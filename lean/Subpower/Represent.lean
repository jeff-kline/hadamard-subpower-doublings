module

public import Subpower.Approx

/-!
# Section 4 of the draft: exact representation by bands and the balanced tree

`SumsLe f N x`: `x` is a sum of between one and `N` lengths in `C_{2^f}`.
`band_step` is the draft's count within one band; `rep` collects the bands
`0, …, i`; `tree_mem` is the balanced binary tree; `hadamard_of_c` is the
discrete form of Theorem 1 with `b = 2^c` and top level `k = c`.
-/

@[expose] public section

namespace Subpower

/-- `x` is a sum of between one and `N` elements of `C_{2^f}`. -/
def SumsLe (f N x : ℕ) : Prop :=
  ∃ l : List ℕ, l ≠ [] ∧ l.length ≤ N ∧ (∀ u ∈ l, InC (2 ^ f) u) ∧ l.sum = x

theorem SumsLe.mono {f N N' x : ℕ} (h : SumsLe f N x) (hN : N ≤ N') : SumsLe f N' x := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  exact ⟨l, h1, h2.trans hN, h3, h4⟩

/-- Width exponent after `h` levels of the balanced tree: `F_0 = f`, `F_{h+1} = 2 F_h + 1`. -/
def treeExp (f : ℕ) : ℕ → ℕ
  | 0 => f
  | h + 1 => 2 * treeExp f h + 1

theorem treeExp_succ_eq (f h : ℕ) : treeExp f h + 1 = 2 ^ h * (f + 1) := by
  induction h with
  | zero => simp [treeExp]
  | succ h ih =>
    have e : treeExp f (h + 1) = 2 * treeExp f h + 1 := rfl
    rw [e, pow_succ]
    linarith

/-- Balanced binary tree: a sum of at most `2^h` lengths in `C_{2^f}` lies in
`C_{2^{F_h}}`; an unpaired input is promoted. -/
theorem tree_mem {f : ℕ} (h : ℕ) : ∀ l : List ℕ, l ≠ [] → l.length ≤ 2 ^ h →
    (∀ u ∈ l, InC (2 ^ f) u) → InC (2 ^ treeExp f h) l.sum := by
  induction h with
  | zero =>
    intro l hl hlen hmem
    rcases l with _ | ⟨u, _ | ⟨v, w⟩⟩
    · exact absurd rfl hl
    · have hu := hmem u (List.mem_singleton_self u)
      simpa [treeExp] using hu
    · simp at hlen <;> omega
  | succ h ih =>
    intro l hl hlen hmem
    by_cases hshort : l.length ≤ 2 ^ h
    · have := ih l hl hshort hmem
      exact promote_le (show treeExp f h ≤ 2 * treeExp f h + 1 by omega) this
    · push_neg at hshort
      have h1 : l.take (2 ^ h) ≠ [] := by
        intro hc
        rcases List.take_eq_nil_iff.mp hc with hc | hc
        · exact (by positivity : (2:ℕ) ^ h ≠ 0) hc
        · exact hl hc
      have h2 : l.drop (2 ^ h) ≠ [] := by
        intro hc
        exact absurd (List.drop_eq_nil_iff.mp hc) (not_le.mpr hshort)
      have hA := ih (l.take (2 ^ h)) h1 (List.length_take_le _ _)
        (fun u hu => hmem u (List.mem_of_mem_take hu))
      have hB := ih (l.drop (2 ^ h)) h2 (by rw [List.length_drop]; rw [pow_succ] at hlen; omega)
        (fun u hu => hmem u (List.mem_of_mem_drop hu))
      have := sum_mem_aux hA hB
      rw [List.sum_take_add_sum_drop] at this
      exact this

/-- One band of the draft: within `T_i ≤ log x < T_i + t J_i` at most `t` further
summands are needed. -/
theorem band_step (b i f Nprev : ℕ) (hi : ew i ≤ f)
    (hprev : ∀ x, 1 ≤ x → x < 2 ^ Tp b i → SumsLe f Nprev x) :
    ∀ t x, 1 ≤ x → x < 2 ^ (Tp b i + t * b ^ i) → SumsLe f (Nprev + t) x := by
  intro t
  induction t with
  | zero =>
    intro x hx1 hx2
    rw [zero_mul, add_zero] at hx2
    rw [add_zero]
    exact hprev x hx1 hx2
  | succ t ih =>
    intro x hx1 hx2
    by_cases hlow : x < 2 ^ (Tp b i + t * b ^ i)
    · exact (ih x hx1 hlow).mono (by omega)
    · push_neg at hlow
      have hx0 : x ≠ 0 := by omega
      have hB1 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 hx0
      have hB2 : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
      have hTB : Tp b i ≤ Nat.log 2 x := by
        have h3 : 2 ^ (Tp b i + t * b ^ i) < 2 ^ (Nat.log 2 x + 1) := lt_of_le_of_lt hlow hB2
        have h4 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h3
        omega
      obtain ⟨u, hu, hux, huJ⟩ := approx_nat b i hTB hB1 hB2
      have hu' : InC (2 ^ f) u := promote_le hi hu
      by_cases hux' : u = x
      · refine ⟨[u], List.cons_ne_nil _ _, ?_, ?_, ?_⟩
        · rw [List.length_singleton]; omega
        · intro v hv
          rw [List.mem_singleton] at hv
          rw [hv]; exact hu'
        · rw [List.sum_singleton]; exact hux'
      · have hx'1 : 1 ≤ x - u := by omega
        have hx'2 : x - u < 2 ^ (Tp b i + t * b ^ i) := by
          have h5 : 2 ^ (b ^ i) * (x - u) < 2 ^ (b ^ i) * 2 ^ (Tp b i + t * b ^ i) := by
            calc 2 ^ (b ^ i) * (x - u) ≤ x := huJ
              _ < 2 ^ (Tp b i + (t + 1) * b ^ i) := hx2
              _ = 2 ^ (b ^ i) * 2 ^ (Tp b i + t * b ^ i) := by
                ring
          exact lt_of_mul_lt_mul_left h5 (Nat.zero_le _)
        obtain ⟨l, hl1, hl2, hl3, hl4⟩ := ih (x - u) hx'1 hx'2
        refine ⟨u :: l, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
        · rw [List.length_cons]; omega
        · intro v hv
          rcases List.mem_cons.mp hv with hv | hv
          · rw [hv]; exact hu'
          · exact hl3 v hv
        · rw [List.sum_cons, hl4]; omega

/-- `T_i + 8·2^i ≤ i b^{i+1} + 8 b^i`, the draft's bound (cost) in integers. -/
theorem Tp_bound {b : ℕ} (hb : 4 ≤ b) (i : ℕ) :
    Tp b i + 8 * 2 ^ i ≤ i * b ^ (i + 1) + 8 * b ^ i := by
  induction i with
  | zero => simp [Tp]
  | succ i ih =>
    have hT : Tp b (i + 1) = b * Tp b i + b * b ^ (i + 1) + b * (ew (i + 1) + 1) := by
      show b * (Tp b i + b ^ (i + 1) + ew (i + 1) + 1) = _
      ring
    rw [hT, ew_succ_eq (i + 1)]
    have eQ1 : b ^ (i + 1) = b * b ^ i := by ring
    have eQ2 : b ^ (i + 1 + 1) = b * (b * b ^ i) := by ring
    have eP2 : 2 ^ (i + 1 + 1) = 4 * 2 ^ i := by ring
    have eP1 : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
    rw [eQ2, eQ1, eP2, eP1]
    rw [eQ1] at ih
    have h1 : b * (Tp b i + 8 * 2 ^ i) ≤ b * (i * (b * b ^ i) + 8 * b ^ i) :=
      Nat.mul_le_mul_left b ih
    have h2 : 16 * 2 ^ i ≤ 4 * (b * 2 ^ i) := by
      have := Nat.mul_le_mul_right (2 ^ i) hb
      linarith
    linarith

theorem Tp_succ_le {b : ℕ} (hb : 4 ≤ b) (i : ℕ) :
    Tp b (i + 1) ≤ b * ((i + 1) * b + 8) * b ^ i := by
  have h := Tp_bound hb (i + 1)
  have e : (i + 1) * b ^ (i + 1 + 1) + 8 * b ^ (i + 1) = b * ((i + 1) * b + 8) * b ^ i := by
    ring
  calc Tp b (i + 1) ≤ Tp b (i + 1) + 8 * 2 ^ (i + 1) := Nat.le_add_right _ _
    _ ≤ (i + 1) * b ^ (i + 1 + 1) + 8 * b ^ (i + 1) := h
    _ = b * ((i + 1) * b + 8) * b ^ i := e

theorem pow_le_Tp {b : ℕ} (hb : 1 ≤ b) (K : ℕ) : b ^ (K + 1) ≤ Tp b (K + 1) := by
  show b ^ (K + 1) ≤ b * (Tp b K + b ^ (K + 1) + ew (K + 1) + 1)
  calc b ^ (K + 1) ≤ Tp b K + b ^ (K + 1) + ew (K + 1) + 1 := by omega
    _ ≤ b * (Tp b K + b ^ (K + 1) + ew (K + 1) + 1) := Nat.le_mul_of_pos_left _ hb

/-- Number of summands allowed for the bands `0, …, i`. -/
def Nc (b i : ℕ) : ℕ := (i + 1) * (b * ((i + 1) * b + 8))

/-- Exact representation: every `1 ≤ x < 2^{T_{i+1}}` is a sum of at most
`Nc b i` lengths, each promoted to `C_{2^{e_K}}` (`i ≤ K`). -/
theorem rep {b : ℕ} (hb : 4 ≤ b) (K : ℕ) : ∀ i, i ≤ K → ∀ x, 1 ≤ x →
    x < 2 ^ Tp b (i + 1) → SumsLe (ew K) (Nc b i) x := by
  intro i
  induction i with
  | zero =>
    intro _ x hx1 hx2
    have hprev : ∀ x, 1 ≤ x → x < 2 ^ Tp b 0 → SumsLe (ew K) 0 x := by
      intro x hx1 hx2
      have hT : Tp b 0 = 0 := rfl
      rw [hT, pow_zero] at hx2
      exfalso
      omega
    have hT1 : Tp b (0 + 1) ≤ Tp b 0 + b * ((0 + 1) * b + 8) * b ^ 0 := by
      have := Tp_succ_le hb 0
      omega
    have hx2' : x < 2 ^ (Tp b 0 + b * ((0 + 1) * b + 8) * b ^ 0) :=
      lt_of_lt_of_le hx2 (Nat.pow_le_pow_right (by norm_num) hT1)
    have := band_step b 0 (ew K) 0 (ew_mono (Nat.zero_le K)) hprev _ x hx1 hx2'
    refine this.mono (le_of_eq ?_)
    unfold Nc
    ring
  | succ i ih =>
    intro hiK x hx1 hx2
    have hprev := ih (by omega)
    have hT1 : Tp b (i + 1 + 1) ≤ Tp b (i + 1) + b * ((i + 1 + 1) * b + 8) * b ^ (i + 1) := by
      have := Tp_succ_le hb (i + 1)
      omega
    have hx2' : x < 2 ^ (Tp b (i + 1) + b * ((i + 1 + 1) * b + 8) * b ^ (i + 1)) :=
      lt_of_lt_of_le hx2 (Nat.pow_le_pow_right (by norm_num) hT1)
    have := band_step b (i + 1) (ew K) (Nc b i) (ew_mono hiK) hprev _ x hx1 hx2'
    refine this.mono ?_
    unfold Nc
    nlinarith [Nat.zero_le (i * b * b), Nat.zero_le (b * b)]

theorem inC_of_bound {b : ℕ} (hb : 4 ≤ b) (K q : ℕ) (hq1 : 1 ≤ q)
    (hq : q < 2 ^ Tp b (K + 1)) :
    InC (2 ^ treeExp (ew K) (Nat.log 2 (Nc b K) + 1)) q := by
  obtain ⟨l, hl1, hl2, hl3, hl4⟩ := rep hb K K le_rfl q hq1 hq
  have hlen : l.length ≤ 2 ^ (Nat.log 2 (Nc b K) + 1) :=
    hl2.trans (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have := tree_mem (Nat.log 2 (Nc b K) + 1) l hl1 hlen hl3
  rwa [hl4] at this

theorem treeExp_bound {b : ℕ} (hb : 4 ≤ b) (K : ℕ) :
    treeExp (ew K) (Nat.log 2 (Nc b K) + 1) + 1 ≤ 4 * Nc b K * 2 ^ K := by
  rw [treeExp_succ_eq, ew_succ_eq]
  have hN : Nc b K ≠ 0 := by
    unfold Nc
    exact Nat.mul_ne_zero (Nat.succ_ne_zero K)
      (Nat.mul_ne_zero (by omega) (by positivity))
  have h := Nat.pow_log_le_self 2 hN
  calc 2 ^ (Nat.log 2 (Nc b K) + 1) * 2 ^ (K + 1) = 4 * 2 ^ Nat.log 2 (Nc b K) * 2 ^ K := by
        ring
    _ ≤ 4 * Nc b K * 2 ^ K := by gcongr

theorem exp_bound (c : ℕ) (hc : 2 ≤ c) :
    treeExp (ew c) (Nat.log 2 (Nc (2 ^ c) c) + 1) ≤ 2 ^ (5 * c + 6) := by
  have hb : 4 ≤ 2 ^ c := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc
  have h1 := treeExp_bound hb c
  have hc0 : c < 2 ^ c := Nat.lt_two_pow_self
  have hc1 : c + 1 ≤ 2 ^ c := by omega
  have hPP : 1 ≤ 2 ^ c * 2 ^ c := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hN : Nc (2 ^ c) c ≤ 2 ^ c * (2 ^ c * (9 * (2 ^ c * 2 ^ c))) := by
    unfold Nc
    calc (c + 1) * (2 ^ c * ((c + 1) * 2 ^ c + 8))
        ≤ 2 ^ c * (2 ^ c * (2 ^ c * 2 ^ c + 8)) := by gcongr
      _ ≤ 2 ^ c * (2 ^ c * (9 * (2 ^ c * 2 ^ c))) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        omega
  have h2 : 4 * Nc (2 ^ c) c * 2 ^ c ≤ 4 * (2 ^ c * (2 ^ c * (9 * (2 ^ c * 2 ^ c)))) * 2 ^ c := by
    gcongr
  have e : 2 ^ (5 * c + 6) = 64 * (2 ^ c * (2 ^ c * (2 ^ c * 2 ^ c)) * 2 ^ c) := by ring
  have e2 : 4 * (2 ^ c * (2 ^ c * (9 * (2 ^ c * 2 ^ c)))) * 2 ^ c =
      36 * (2 ^ c * (2 ^ c * (2 ^ c * 2 ^ c)) * 2 ^ c) := by ring
  omega

/-- Discrete Theorem 1: with `b = 2^c` and top level `c`, every `1 ≤ q < 2^{2^{c(c+1)}}`
has `2^{2^{5c+6}} q` as a Hadamard order. -/
theorem hadamard_of_c (c : ℕ) (hc : 2 ≤ c) (q : ℕ) (hq1 : 1 ≤ q)
    (hq : q < 2 ^ (2 ^ (c * (c + 1)))) : HadamardOrder (2 ^ (2 ^ (5 * c + 6)) * q) := by
  have hb : 4 ≤ 2 ^ c := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc
  have hT : 2 ^ (c * (c + 1)) ≤ Tp (2 ^ c) (c + 1) := by
    rw [pow_mul]; exact pow_le_Tp (by omega) c
  have hq' : q < 2 ^ Tp (2 ^ c) (c + 1) :=
    lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num) hT)
  have hmem := inC_of_bound hb c q hq1 hq'
  have hH := hadamardOrder_of_mem_aux (by positivity) hmem
  have hE := exp_bound c hc
  have := hH.two_pow_mul (2 ^ (5 * c + 6) - treeExp (ew c) (Nat.log 2 (Nc (2 ^ c) c) + 1))
  rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hE] at this

end Subpower
