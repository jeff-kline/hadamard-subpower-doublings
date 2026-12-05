module

public import Subpower.Work

/-!
# Section 3 of the draft: the quantitative iteration

Fix an integer `b`. Level `i` uses the precision `J_i = b^i`, the width exponent
`e_i = 2^{i+1} - 1` (`ew i`) and `T_i` binary places (`Tp b i`), with
`T_0 = 0` and `T_{i+1} = b (T_i + J_{i+1} + 1 + e_{i+1})`.

`ApproxAt b i` is Lemma `approx` of the draft at level `i`, scaled by `2^{T_i}`:
every real `X ∈ [2^{T_i}, 2^{T_i+1}]` has a length `u ∈ C_{2^{e_i}}` with
`(1 - 2^{-J_i}) X ≤ u ≤ X`. The draft states it for `1 ≤ y < 2`; we allow the
closed interval `[1, 2]`, which costs nothing and is what the induction uses.
-/

@[expose] public section

namespace Subpower

/-- Width exponents `e_0 = 1`, `e_{i+1} = 2 e_i + 1`, so `e_i = 2^{i+1} - 1`. -/
def ew : ℕ → ℕ
  | 0 => 1
  | i + 1 => 2 * ew i + 1

/-- Binary places: `T_0 = 0`, `T_{i+1} = b (T_i + b^{i+1} + e_{i+1} + 1)`. -/
def Tp (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => b * (Tp b i + b ^ (i + 1) + ew (i + 1) + 1)

theorem ew_succ_eq (i : ℕ) : ew i + 1 = 2 ^ (i + 1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : ew (i + 1) = 2 * ew i + 1 := rfl
    rw [h, pow_succ, ← ih]
    ring

theorem one_le_ew (i : ℕ) : 1 ≤ ew i := by
  cases i with
  | zero => exact le_refl 1
  | succ i =>
    have h : ew (i + 1) = 2 * ew i + 1 := rfl
    omega

theorem ew_mono {i j : ℕ} (h : i ≤ j) : ew i ≤ ew j := by
  have h1 := ew_succ_eq i
  have h2 := ew_succ_eq j
  have h3 : 2 ^ (i + 1) ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Repeated length doubling at a fixed dyadic width. -/
theorem two_pow_mul_mem {e n : ℕ} (he : 1 ≤ e) (h : InC (2 ^ e) n) (a : ℕ) :
    InC (2 ^ e) (2 ^ a * n) := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    have h2 : 2 ^ (a + 1) * n = 2 * (2 ^ a * n) := by ring
    rw [h2]
    exact double_mem_aux he ih

/-- Promotion to any larger dyadic width. -/
theorem promote_le {e f n : ℕ} (hef : e ≤ f) (h : InC (2 ^ e) n) : InC (2 ^ f) n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hef
  exact promote_mem_aux h

/-- A power of two scales any `0 < R ≤ c` into the window `[c, 2c]`. -/
theorem exists_pow_window {R c : ℝ} (hR : 0 < R) (hRc : R ≤ c) :
    ∃ a : ℕ, c ≤ 2 ^ a * R ∧ 2 ^ a * R ≤ 2 * c := by
  classical
  have hex : ∃ a : ℕ, c ≤ 2 ^ a * R := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (c / R) (by norm_num : (1:ℝ) < 2)
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hR] at hn
    exact hn.le
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero, one_mul]
    linarith
  · obtain ⟨a, ha⟩ : ∃ a, Nat.find hex = a + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hlt := Nat.find_min hex (show a < Nat.find hex by omega)
    push_neg at hlt
    have e2 : (2:ℝ) ^ (a + 1) * R = 2 * (2 ^ a * R) := by ring
    rw [ha, e2]
    linarith

/-- Lemma `approx` at level `i`, scaled by `2^{T_i}`. -/
def ApproxAt (b i : ℕ) : Prop :=
  ∀ X : ℝ, (2:ℝ) ^ Tp b i ≤ X → X ≤ 2 ^ (Tp b i + 1) →
    ∃ u : ℕ, InC (2 ^ ew i) u ∧ (u : ℝ) ≤ X ∧ (2:ℝ) ^ (b ^ i) * (X - u) ≤ X

theorem approxAt_zero (b : ℕ) : ApproxAt b 0 := by
  intro X h1 h2
  have hT : Tp b 0 = 0 := rfl
  rw [hT, pow_zero] at h1
  rw [hT, zero_add, pow_one] at h2
  refine ⟨1, one_mem_aux _, ?_, ?_⟩
  · rw [Nat.cast_one]; exact h1
  · rw [pow_zero, pow_one, Nat.cast_one]
    linarith

/-- The inner loop of the draft's proof at level `i + 1`: after `r` steps the
running length `n ∈ C_{D_{i+1}}` approximates `2^s y` from below, with relative
error at most `2^{-J_i r}` unless it is already at most `2^{-J_{i+1}}`. -/
theorem inner_loop {b i : ℕ} (hprev : ApproxAt b i) {y : ℝ} (hy1 : 1 ≤ y) (hy2 : y ≤ 2)
    (r : ℕ) : ∃ n s : ℕ, InC (2 ^ ew (i + 1)) n ∧
      s ≤ r * (ew (i + 1) + (Tp b i + b ^ (i + 1) + 1)) ∧
      (n : ℝ) ≤ 2 ^ s * y ∧
      ((2:ℝ) ^ (b ^ i * r) * (2 ^ s * y - n) ≤ n ∨
        (2:ℝ) ^ (b ^ (i + 1)) * (2 ^ s * y - n) ≤ n) := by
  induction r with
  | zero =>
    refine ⟨1, 0, one_mem_aux _, Nat.zero_le _, ?_, Or.inl ?_⟩
    · simp only [pow_zero, one_mul, Nat.cast_one]; exact hy1
    · simp only [mul_zero, pow_zero, one_mul, Nat.cast_one]
      linarith
  | succ r ih =>
    obtain ⟨n, s, hn, hs, hle, hres⟩ := ih
    by_cases hdone : (2:ℝ) ^ (b ^ (i + 1)) * (2 ^ s * y - n) ≤ n
    · exact ⟨n, s, hn, le_trans hs (Nat.mul_le_mul (Nat.le_succ r) le_rfl), hle, Or.inr hdone⟩
    · push_neg at hdone
      have hleft : (2:ℝ) ^ (b ^ i * r) * (2 ^ s * y - n) ≤ n := by
        rcases hres with h | h
        · exact h
        · exact absurd h (not_le.mpr hdone)
      have hn0 : (0:ℝ) < n := by exact_mod_cast hn.1
      have hRpos : 0 < (2:ℝ) ^ s * y - n :=
        pos_of_mul_pos_right (lt_trans hn0 hdone) (by positivity)
      have hRn : (2:ℝ) ^ s * y - n ≤ n :=
        le_trans (le_mul_of_one_le_left hRpos.le (one_le_pow₀ (by norm_num))) hleft
      have hRc : (2:ℝ) ^ s * y - n ≤ 2 ^ Tp b i * n :=
        le_trans hRn (le_mul_of_one_le_left hn0.le (one_le_pow₀ (by norm_num)))
      obtain ⟨a, ha1, ha2⟩ := exists_pow_window hRpos hRc
      -- the exponent of the power of two is at most `T_i + J_{i+1} + 1`
      have ha : a ≤ Tp b i + b ^ (i + 1) + 1 := by
        have hlt : (2:ℝ) ^ a * (2 ^ s * y - n) <
            2 ^ (Tp b i + b ^ (i + 1) + 1) * (2 ^ s * y - n) := by
          have e1 : (2:ℝ) ^ (Tp b i + b ^ (i + 1) + 1) * (2 ^ s * y - n) =
              2 * 2 ^ Tp b i * (2 ^ (b ^ (i + 1)) * (2 ^ s * y - n)) := by ring
          rw [e1]
          have h2 : (0:ℝ) < 2 * 2 ^ Tp b i := by positivity
          calc (2:ℝ) ^ a * (2 ^ s * y - n) ≤ 2 * (2 ^ Tp b i * n) := ha2
            _ = 2 * 2 ^ Tp b i * n := by ring
            _ < 2 * 2 ^ Tp b i * (2 ^ (b ^ (i + 1)) * (2 ^ s * y - n)) :=
              mul_lt_mul_of_pos_left hdone h2
        have hpow : (2:ℝ) ^ a < 2 ^ (Tp b i + b ^ (i + 1) + 1) :=
          lt_of_mul_lt_mul_right hlt hRpos.le
        have := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hpow
        omega
      -- apply the previous level to the normalized residual
      obtain ⟨X', hX'⟩ : ∃ X' : ℝ, X' = 2 ^ a * (2 ^ s * y - n) / n := ⟨_, rfl⟩
      have hXn : X' * n = 2 ^ a * (2 ^ s * y - n) := by
        rw [hX']; exact div_mul_cancel₀ _ hn0.ne'
      have hX1 : (2:ℝ) ^ Tp b i ≤ X' := by
        rw [hX', le_div_iff₀ hn0]; exact ha1
      have hX2 : X' ≤ (2:ℝ) ^ (Tp b i + 1) := by
        rw [hX', div_le_iff₀ hn0, pow_succ]
        calc (2:ℝ) ^ a * (2 ^ s * y - n) ≤ 2 * (2 ^ Tp b i * n) := ha2
          _ = 2 ^ Tp b i * 2 * n := by ring
      obtain ⟨g, hg, hgX, hgJ⟩ := hprev X' hX1 hX2
      have hgn : (g : ℝ) * n ≤ 2 ^ a * (2 ^ s * y - n) := by
        rw [← hXn]; exact mul_le_mul_of_nonneg_right hgX hn0.le
      have hgJ' : (2:ℝ) ^ (b ^ i) * (2 ^ a * (2 ^ s * y - n) - g * n) ≤
          2 ^ a * (2 ^ s * y - n) := by
        rw [← hXn]
        have h := mul_le_mul_of_nonneg_right hgJ hn0.le
        calc (2:ℝ) ^ (b ^ i) * (X' * n - g * n) = 2 ^ (b ^ i) * (X' - g) * n := by ring
          _ ≤ X' * n := h
      -- the new length
      have hA : InC (2 ^ ew i) (2 ^ a) := by
        simpa using two_pow_mul_mem (one_le_ew i) (one_mem_aux (ew i)) a
      have hsum : InC (2 ^ ew (i + 1)) (2 ^ a + g) := sum_mem_aux hA hg
      have hnew : InC (2 ^ ew (i + 1)) (2 ^ ew (i + 1) * n * (2 ^ a + g)) :=
        prod_mem_of_pos (by positivity) hn hsum
      refine ⟨2 ^ ew (i + 1) * n * (2 ^ a + g), s + ew (i + 1) + a, hnew, ?_, ?_, Or.inl ?_⟩
      · have e : (r + 1) * (ew (i + 1) + (Tp b i + b ^ (i + 1) + 1)) =
            r * (ew (i + 1) + (Tp b i + b ^ (i + 1) + 1)) +
              (ew (i + 1) + (Tp b i + b ^ (i + 1) + 1)) := by ring
        omega
      · have hE : (0:ℝ) ≤ 2 ^ ew (i + 1) := by positivity
        have key := mul_le_mul_of_nonneg_left hgn hE
        have e : (2:ℝ) ^ (s + ew (i + 1) + a) * y = 2 ^ ew (i + 1) * 2 ^ a * (2 ^ s * y) := by
          ring
        rw [e]
        push_cast
        linarith [key]
      · have hE : (0:ℝ) ≤ 2 ^ ew (i + 1) := by positivity
        have hP : (0:ℝ) ≤ 2 ^ (b ^ i * r) := by positivity
        have hAa : (0:ℝ) ≤ 2 ^ a := by positivity
        have hg0 : (0:ℝ) ≤ g := Nat.cast_nonneg g
        have h1 := mul_le_mul_of_nonneg_left hgJ' (mul_nonneg hE hP)
        have h2 := mul_le_mul_of_nonneg_left hleft (mul_nonneg hE hAa)
        have h3 : (0:ℝ) ≤ 2 ^ ew (i + 1) * n * g := by positivity
        have e : (2:ℝ) ^ (s + ew (i + 1) + a) * y = 2 ^ ew (i + 1) * 2 ^ a * (2 ^ s * y) := by
          ring
        have e2 : (2:ℝ) ^ (b ^ i * (r + 1)) = 2 ^ (b ^ i * r) * 2 ^ (b ^ i) := by
          ring
        rw [e, e2]
        push_cast
        linarith [h1, h2, h3]

theorem approxAt_succ {b i : ℕ} (hprev : ApproxAt b i) : ApproxAt b (i + 1) := by
  intro X hX1 hX2
  have hT : (0:ℝ) < 2 ^ Tp b (i + 1) := by positivity
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = X / 2 ^ Tp b (i + 1) := ⟨_, rfl⟩
  have hXy : X = 2 ^ Tp b (i + 1) * y := by
    rw [hy, mul_comm]; exact (div_mul_cancel₀ X hT.ne').symm
  have hy1 : 1 ≤ y := by
    rw [hy, le_div_iff₀ hT]; linarith
  have hy2 : y ≤ 2 := by
    rw [hy, div_le_iff₀ hT]; rw [pow_succ] at hX2; linarith
  obtain ⟨n, s, hn, hs, hle, hres⟩ := inner_loop hprev hy1 hy2 b
  have hsT : s ≤ Tp b (i + 1) := by
    have e : b * (ew (i + 1) + (Tp b i + b ^ (i + 1) + 1)) = Tp b (i + 1) := by
      show _ = b * (Tp b i + b ^ (i + 1) + ew (i + 1) + 1)
      ring
    omega
  have hJ : b ^ i * b = b ^ (i + 1) := (pow_succ b i).symm
  rw [hJ] at hres
  have hres' : (2:ℝ) ^ (b ^ (i + 1)) * (2 ^ s * y - n) ≤ n := hres.elim id id
  obtain ⟨d, hd⟩ : ∃ d, Tp b (i + 1) = s + d := ⟨Tp b (i + 1) - s, by omega⟩
  have hTd : (2:ℝ) ^ Tp b (i + 1) = 2 ^ d * 2 ^ s := by rw [hd]; ring
  have hd0 : (0:ℝ) ≤ 2 ^ d := by positivity
  refine ⟨2 ^ d * n, two_pow_mul_mem (one_le_ew _) hn d, ?_, ?_⟩
  · rw [hXy, hTd]
    push_cast
    have := mul_le_mul_of_nonneg_left hle hd0
    linarith [this]
  · rw [hXy, hTd]
    push_cast
    have h1 := mul_le_mul_of_nonneg_left hres' hd0
    have h2 := mul_le_mul_of_nonneg_left hle hd0
    linarith [h1, h2]

theorem approxAt_all (b i : ℕ) : ApproxAt b i := by
  induction i with
  | zero => exact approxAt_zero b
  | succ i ih => exact approxAt_succ ih

/-- Lemma `approx` in integers: if `2^B ≤ x < 2^{B+1}` and `T_i ≤ B`, some
`u ∈ C_{2^{e_i}}` has `u ≤ x` and `2^{J_i} (x - u) ≤ x`. -/
theorem approx_nat (b i : ℕ) {x B : ℕ} (hB : Tp b i ≤ B) (hx1 : 2 ^ B ≤ x)
    (hx2 : x < 2 ^ (B + 1)) :
    ∃ u : ℕ, InC (2 ^ ew i) u ∧ u ≤ x ∧ 2 ^ (b ^ i) * (x - u) ≤ x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hB
  have hd : (0:ℝ) < 2 ^ d := by positivity
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (x : ℝ) / 2 ^ d := ⟨_, rfl⟩
  have hxz : (x : ℝ) = 2 ^ d * z := by
    rw [hz, mul_comm]; exact (div_mul_cancel₀ _ hd.ne').symm
  have hxr1 : (2:ℝ) ^ (Tp b i + d) ≤ x := by exact_mod_cast hx1
  have hxr2 : (x : ℝ) ≤ 2 ^ (Tp b i + d + 1) := by exact_mod_cast hx2.le
  have hz1 : (2:ℝ) ^ Tp b i ≤ z := by
    have e0 : (2:ℝ) ^ (Tp b i + d) = 2 ^ d * 2 ^ Tp b i := by ring
    rw [hxz, e0] at hxr1
    have : 2 ^ d * 2 ^ Tp b i ≤ 2 ^ d * z := hxr1
    exact le_of_mul_le_mul_left this hd
  have hz2 : z ≤ (2:ℝ) ^ (Tp b i + 1) := by
    have e : (2:ℝ) ^ (Tp b i + d + 1) = 2 ^ d * 2 ^ (Tp b i + 1) := by
      ring
    rw [hxz, e] at hxr2
    exact le_of_mul_le_mul_left hxr2 hd
  obtain ⟨u, hu, hux, huJ⟩ := approxAt_all b i z hz1 hz2
  have hle : 2 ^ d * u ≤ x := by
    have : ((2 ^ d * u : ℕ) : ℝ) ≤ x := by
      push_cast
      rw [hxz]
      exact mul_le_mul_of_nonneg_left hux hd.le
    exact_mod_cast this
  refine ⟨2 ^ d * u, two_pow_mul_mem (one_le_ew i) hu d, hle, ?_⟩
  have : ((2 ^ (b ^ i) * (x - 2 ^ d * u) : ℕ) : ℝ) ≤ x := by
    rw [Nat.cast_mul, Nat.cast_sub hle]
    push_cast
    rw [hxz]
    have h1 := mul_le_mul_of_nonneg_left huJ hd.le
    linarith [h1]
  exact_mod_cast this

end Subpower
