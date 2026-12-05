module

public import Subpower.Defs

/-!
# Proofs for Section 2 of the draft and the Section 4 transfer

A witness `U` for `n ∈ C_D` is turned into a `D × D` matrix `P` of Laurent
polynomials whose entries have `±1` coefficients on `[0, n)` (predicate `Bin`)
and which satisfies `P * adj P = (D n) • 1`, where `adj` is the transpose with
`z ↦ z⁻¹` applied entrywise (`IsPCode`). The operations of the draft are
proved at the matrix level and transported back to `SquareCode`.
-/

@[expose] public section

namespace Subpower

open LaurentPolynomial (C T invert)
open scoped Matrix Kronecker

local notation "Lz" => LaurentPolynomial ℤ

/-! ## Coefficients -/

theorem coeff_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Lz) (x : ℤ) :
    (∑ i ∈ s, f i).coeff x = ∑ i ∈ s, (f i).coeff x := by
  simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']

theorem coeff_single_apply (m r x : ℤ) :
    (AddMonoidAlgebra.single m r : Lz).coeff x = if m = x then r else 0 := by
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem coeff_add_apply (f g : Lz) (x : ℤ) : (f + g).coeff x = f.coeff x + g.coeff x := by
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

theorem coeff_neg_apply (f : Lz) (x : ℤ) : (-f).coeff x = -f.coeff x := by
  simp only [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]

theorem coeff_zero_apply (x : ℤ) : (0 : Lz).coeff x = 0 := by
  simp

theorem coeff_T_mul (k : ℤ) (f : Lz) (x : ℤ) : (T k * f).coeff x = f.coeff (x - k) := by
  rw [show (T k : Lz) = AddMonoidAlgebra.single k 1 from rfl,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

theorem coeff_C_mul (r : ℤ) (f : Lz) (x : ℤ) : (C r * f).coeff x = r * f.coeff x := by
  rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply, neg_zero,
    zero_add]

theorem coeff_one_apply (x : ℤ) : (1 : Lz).coeff x = if x = 0 then 1 else 0 := by
  rw [← LaurentPolynomial.single_zero_one_eq_one, coeff_single_apply]
  by_cases h : x = 0
  · subst h; simp
  · simp [h, Ne.symm h]

theorem C_two : (C 2 : Lz) = 2 := map_ofNat C 2

theorem T_mul_T_neg (k : ℤ) : (T k : Lz) * T (-k) = 1 := by
  rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

theorem T_mul_invert (k : ℤ) : (T k : Lz) * invert (T k) = 1 := by
  rw [LaurentPolynomial.invert_T, T_mul_T_neg]

theorem invert_single (t r : ℤ) :
    invert (AddMonoidAlgebra.single t r : Lz) = AddMonoidAlgebra.single (-t) r := by
  simp only [LaurentPolynomial.single_eq_C_mul_T, map_mul,
    LaurentPolynomial.invert_C, LaurentPolynomial.invert_T]

theorem isRegular_C {c : ℤ} (hc : c ≠ 0) : IsRegular (C c : Lz) := by
  have hl : IsLeftRegular (C c : Lz) := by
    intro f g hfg
    change C c * f = C c * g at hfg
    apply LaurentPolynomial.ext
    intro x
    have h := congrArg (fun p : Lz => p.coeff x) hfg
    simp only [coeff_C_mul] at h
    exact mul_left_cancel₀ hc h
  refine ⟨hl, fun f g hfg => hl ?_⟩
  change f * C c = g * C c at hfg
  change C c * f = C c * g
  rw [mul_comm, hfg, mul_comm]

/-! ## Sequences as Laurent polynomials -/

noncomputable def pol {n : ℕ} (a : Fin n → ℤ) : Lz :=
  ∑ u : Fin n, AddMonoidAlgebra.single ((u : ℕ) : ℤ) (a u)

theorem coeff_pol {n : ℕ} (a : Fin n → ℤ) (x : ℤ) :
    (pol a).coeff x = ∑ u : Fin n, if ((u : ℕ) : ℤ) = x then a u else 0 := by
  unfold pol
  rw [coeff_sum_apply]
  simp only [coeff_single_apply]

theorem coeff_pol_nat {n : ℕ} (a : Fin n → ℤ) (t : ℕ) (ht : t < n) :
    (pol a).coeff (t : ℤ) = a ⟨t, ht⟩ := by
  rw [coeff_pol, Finset.sum_eq_single (⟨t, ht⟩ : Fin n)]
  · simp
  · intro u _ hu
    have hne : ¬ (((u : ℕ) : ℤ) = (t : ℤ)) := by
      intro h; apply hu; apply Fin.ext; exact_mod_cast h
    rw [if_neg hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem coeff_pol_mul_invert {n : ℕ} (a b : Fin n → ℤ) (s : ℤ) :
    (pol a * invert (pol b)).coeff s = corr a b s := by
  have h : pol a * invert (pol b) = ∑ u : Fin n, ∑ t : Fin n,
      AddMonoidAlgebra.single (((u : ℕ) : ℤ) + -((t : ℕ) : ℤ)) (a u * b t) := by
    unfold pol
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [invert_single, AddMonoidAlgebra.single_mul_single]
  rw [h, coeff_sum_apply]
  unfold corr
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [coeff_sum_apply]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [coeff_single_apply]
  by_cases hut : ((u : ℕ) : ℤ) = ((t : ℕ) : ℤ) + s
  · have h1 : ((u : ℕ) : ℤ) + -((t : ℕ) : ℤ) = s := by omega
    rw [if_pos h1, if_pos hut]
  · have h1 : ¬ (((u : ℕ) : ℤ) + -((t : ℕ) : ℤ) = s) := by omega
    rw [if_neg h1, if_neg hut]

/-! ## Binary Laurent polynomials of a given length -/

/-- `f` has coefficients `±1` on `[0, n)` and `0` elsewhere. -/
structure Bin (n : ℕ) (f : Lz) : Prop where
  sgn : ∀ t : ℕ, t < n → f.coeff (t : ℤ) = 1 ∨ f.coeff (t : ℤ) = -1
  out : ∀ s : ℤ, (s < 0 ∨ (n : ℤ) ≤ s) → f.coeff s = 0

theorem Bin.of_eq {n : ℕ} {f g : Lz} (hf : Bin n f) (h : f = g) : Bin n g := h ▸ hf

theorem Bin.of_len {n n' : ℕ} {f : Lz} (hf : Bin n f) (h : n = n') : Bin n' f := h ▸ hf

theorem bin_zero : Bin 0 (0 : Lz) :=
  ⟨fun t ht => absurd ht (Nat.not_lt_zero t), fun s _ => coeff_zero_apply s⟩

theorem bin_one : Bin 1 (1 : Lz) := by
  refine ⟨fun t ht => ?_, fun s hs => ?_⟩
  · left
    have ht0 : t = 0 := by omega
    subst ht0
    rw [coeff_one_apply]
    simp
  · rw [coeff_one_apply]
    have hs0 : s ≠ 0 := by omega
    rw [if_neg hs0]

theorem Bin.neg {n : ℕ} {f : Lz} (hf : Bin n f) : Bin n (-f) := by
  refine ⟨fun t ht => ?_, fun s hs => ?_⟩
  · rw [coeff_neg_apply]
    rcases hf.sgn t ht with h | h
    · right; rw [h]
    · left; rw [h, neg_neg]
  · rw [coeff_neg_apply, hf.out s hs, neg_zero]

theorem Bin.C_mul {n : ℕ} {f : Lz} (hf : Bin n f) {r : ℤ} (hr : r = 1 ∨ r = -1) :
    Bin n (C r * f) := by
  refine ⟨fun t ht => ?_, fun s hs => ?_⟩
  · rw [coeff_C_mul]
    rcases hr with rfl | rfl <;> rcases hf.sgn t ht with h | h <;> rw [h] <;> norm_num
  · rw [coeff_C_mul, hf.out s hs, mul_zero]

theorem bin_C {r : ℤ} (hr : r = 1 ∨ r = -1) : Bin 1 (C r) := by
  have h := bin_one.C_mul hr
  rwa [mul_one] at h

theorem Bin.append {a b : ℕ} {f g : Lz} (hf : Bin a f) (hg : Bin b g) :
    Bin (a + b) (f + T (a : ℤ) * g) := by
  refine ⟨fun t ht => ?_, fun s hs => ?_⟩
  · rw [coeff_add_apply, coeff_T_mul]
    by_cases h : t < a
    · rw [hg.out ((t : ℤ) - a) (by omega), add_zero]
      exact hf.sgn t h
    · have h1 : (t : ℤ) - a = ((t - a : ℕ) : ℤ) := by omega
      rw [hf.out (t : ℤ) (by omega), zero_add, h1]
      exact hg.sgn (t - a) (by omega)
  · rw [coeff_add_apply, coeff_T_mul, hf.out s (by omega), hg.out (s - a) (by omega), add_zero]

theorem Bin.append' {a b n : ℕ} {k : ℤ} {f g : Lz} (hf : Bin a f) (hg : Bin b g)
    (hk : k = a) (hn : n = a + b) : Bin n (f + T k * g) := by
  subst hk; subst hn; exact hf.append hg

theorem Bin.rev {n : ℕ} {f : Lz} (hf : Bin n f) : Bin n (T ((n : ℤ) - 1) * invert f) := by
  refine ⟨fun t ht => ?_, fun s hs => ?_⟩
  · rw [coeff_T_mul, LaurentPolynomial.invert_apply]
    have h1 : -((t : ℤ) - ((n : ℤ) - 1)) = ((n - 1 - t : ℕ) : ℤ) := by omega
    rw [h1]
    exact hf.sgn _ (by omega)
  · rw [coeff_T_mul, LaurentPolynomial.invert_apply]
    exact hf.out _ (by omega)

theorem Bin.concat {m : ℕ} (l : ℕ) (h : Fin l → Lz) (hh : ∀ s, Bin m (h s)) :
    Bin (l * m) (∑ s : Fin l, T (((s : ℕ) : ℤ) * m) * h s) := by
  induction l with
  | zero =>
    rw [Fin.sum_univ_zero, Nat.zero_mul]
    exact bin_zero
  | succ l ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    exact Bin.append' (ih (fun s => h (Fin.castSucc s)) (fun s => hh _)) (hh (Fin.last l))
      (by simp) (by ring)

theorem bin_pol {n : ℕ} (a : Fin n → ℤ) (ha : ∀ t, a t = 1 ∨ a t = -1) : Bin n (pol a) := by
  refine ⟨fun t ht => ?_, fun s hs => ?_⟩
  · rw [coeff_pol_nat a t ht]; exact ha _
  · rw [coeff_pol]
    refine Finset.sum_eq_zero (fun u _ => ?_)
    have hu := u.isLt
    have hne : ¬ (((u : ℕ) : ℤ) = s) := by omega
    rw [if_neg hne]

theorem eq_pol {n : ℕ} {f : Lz} (hf : Bin n f) :
    f = pol (fun t : Fin n => f.coeff ((t : ℕ) : ℤ)) := by
  apply LaurentPolynomial.ext
  intro x
  rw [coeff_pol]
  by_cases hx : 0 ≤ x ∧ x < n
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, x = (t : ℤ) := ⟨x.toNat, (Int.toNat_of_nonneg hx.1).symm⟩
    have ht : t < n := by omega
    rw [Finset.sum_eq_single (⟨t, ht⟩ : Fin n)]
    · simp
    · intro u _ hu
      have hne : ¬ (((u : ℕ) : ℤ) = (t : ℤ)) := by
        intro h; apply hu; apply Fin.ext; exact_mod_cast h
      rw [if_neg hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hf.out x (by omega)]
    symm
    refine Finset.sum_eq_zero (fun u _ => ?_)
    have hu := u.isLt
    have hne : ¬ (((u : ℕ) : ℤ) = x) := by omega
    rw [if_neg hne]

theorem corr_coeff {n : ℕ} {f g : Lz} (hf : Bin n f) (hg : Bin n g) (s : ℤ) :
    corr (fun t : Fin n => f.coeff ((t : ℕ) : ℤ)) (fun t : Fin n => g.coeff ((t : ℕ) : ℤ)) s =
      (f * invert g).coeff s := by
  rw [← coeff_pol_mul_invert, ← eq_pol hf, ← eq_pol hg]

/-! ## The conjugate transpose `adj` -/

noncomputable def adj {ι κ : Type*} (M : Matrix ι κ Lz) : Matrix κ ι Lz :=
  Matrix.of fun j i => invert (M i j)

theorem adj_mul {ι κ ν : Type*} [Fintype κ] (M : Matrix ι κ Lz) (N : Matrix κ ν Lz) :
    adj (M * N) = adj N * adj M := by
  apply Matrix.ext; intro i j
  show invert ((M * N) j i) = (adj N * adj M) i j
  rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  show invert (M j k * N k i) = invert (N k i) * invert (M j k)
  rw [map_mul, mul_comm]

theorem adj_adj {ι κ : Type*} (M : Matrix ι κ Lz) : adj (adj M) = M := by
  apply Matrix.ext; intro i j
  show invert (invert (M i j)) = M i j
  exact LaurentPolynomial.involutive_invert _

theorem adj_smul {ι κ : Type*} (s : Lz) (M : Matrix ι κ Lz) : adj (s • M) = invert s • adj M := by
  apply Matrix.ext; intro i j
  show invert ((s • M) j i) = invert s • invert (M j i)
  rw [Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]

theorem adj_neg {ι κ : Type*} (M : Matrix ι κ Lz) : adj (-M) = -adj M := by
  apply Matrix.ext; intro i j
  show invert ((-M) j i) = -invert (M j i)
  rw [Matrix.neg_apply, map_neg]

theorem adj_zero {ι κ : Type*} : adj (0 : Matrix ι κ Lz) = 0 := by
  apply Matrix.ext; intro i j
  show invert ((0 : Matrix ι κ Lz) j i) = 0
  rw [Matrix.zero_apply, map_zero]

theorem adj_one {ι : Type*} [DecidableEq ι] : adj (1 : Matrix ι ι Lz) = 1 := by
  apply Matrix.ext; intro i j
  show invert ((1 : Matrix ι ι Lz) j i) = (1 : Matrix ι ι Lz) i j
  by_cases h : i = j
  · subst h; rw [Matrix.one_apply_eq, map_one]
  · rw [Matrix.one_apply_ne (Ne.symm h), Matrix.one_apply_ne h, map_zero]

theorem adj_fromBlocks {ι κ μ ν : Type*} (A : Matrix ι μ Lz) (B : Matrix ι ν Lz)
    (C' : Matrix κ μ Lz) (D' : Matrix κ ν Lz) :
    adj (Matrix.fromBlocks A B C' D') =
      Matrix.fromBlocks (adj A) (adj C') (adj B) (adj D') := by
  apply Matrix.ext
  rintro (i | i) (j | j) <;> rfl

theorem adj_kronecker {ι ι' κ κ' : Type*} (X : Matrix ι ι' Lz) (Y : Matrix κ κ' Lz) :
    adj (X ⊗ₖ Y) = adj X ⊗ₖ adj Y := by
  apply Matrix.ext
  rintro ⟨i, k⟩ ⟨j, l⟩
  show invert (X j i * Y l k) = invert (X j i) * invert (Y l k)
  exact map_mul _ _ _

/-! ## Matrices with a scalar Gram matrix -/

theorem smul_one_eq {ι : Type*} [DecidableEq ι] {a b : ℤ} (h : a = b) :
    (C a • (1 : Matrix ι ι Lz)) = C b • 1 := by rw [h]

theorem smul_one_coeff {ι : Type*} [DecidableEq ι] (c : ℤ) (i j : ι) (s : ℤ) :
    ((C c • (1 : Matrix ι ι Lz)) i j).coeff s = if i = j ∧ s = 0 then c else 0 := by
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : i = j
  · rw [if_pos h, mul_one, LaurentPolynomial.C_apply]
    by_cases hs : s = 0
    · rw [if_pos hs, if_pos (And.intro h hs)]
    · have h' : ¬ (i = j ∧ s = 0) := fun h'' => hs h''.2
      rw [if_neg hs, if_neg h']
  · have h' : ¬ (i = j ∧ s = 0) := fun h'' => h h''.1
    rw [if_neg h, mul_zero, coeff_zero_apply, if_neg h']

theorem smul_mul_smul' {ι : Type*} [Fintype ι] (r s : Lz) (X Y : Matrix ι ι Lz) :
    (r • X) * (s • Y) = (r * s) • (X * Y) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

theorem gram_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι Lz} {a b : ℤ}
    (hP : P * adj P = C a • 1) (hQ : Q * adj Q = C b • 1) :
    (P * Q) * adj (P * Q) = C (a * b) • 1 := by
  rw [adj_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, smul_mul_assoc, Matrix.one_mul,
    mul_smul_comm, hP, smul_smul, ← map_mul, mul_comm b a]

/-- Row orthogonality implies column orthogonality (determinant regularity). -/
theorem adj_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι Lz} {c : ℤ}
    (hc : c ≠ 0) (h : P * adj P = C c • 1) : adj P * P = C c • 1 := by
  have hdet : IsRegular (P.det * (adj P).det) := by
    rw [← Matrix.det_mul, h, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (isRegular_C hc).pow _
  have hreg : IsLeftRegular P :=
    (Matrix.isRegular_of_isLeftRegular_det hdet.of_mul_left.left).left
  exact hreg <| show P * (adj P * P) = P * (C c • 1) by
    rw [← mul_assoc, h, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

theorem one_gram {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (1 : Matrix ι ι Lz) * adj 1 = C (1 : ℤ) • 1 := by
  rw [adj_one, Matrix.one_mul, map_one, one_smul]

theorem kron_gram {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι ι Lz} {Y : Matrix κ κ Lz} {x y : ℤ}
    (hX : X * adj X = C x • 1) (hY : Y * adj Y = C y • 1) :
    (X ⊗ₖ Y) * adj (X ⊗ₖ Y) = C (x * y) • 1 := by
  rw [adj_kronecker, ← Matrix.mul_kronecker_mul, hX, hY, Matrix.smul_kronecker,
    Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul, ← map_mul]

theorem diag_gram {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → Lz)
    (hd : ∀ i, d i * invert (d i) = 1) :
    Matrix.diagonal d * adj (Matrix.diagonal d) = C (1 : ℤ) • 1 := by
  apply Matrix.ext; intro i j
  rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.one_apply, map_one, smul_eq_mul, one_mul]
  show d i * invert (Matrix.diagonal d j i) = _
  rw [Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; rw [if_pos rfl, if_pos rfl, hd]
  · rw [if_neg (Ne.symm h), if_neg h, map_zero, mul_zero]

theorem blocks_diag_gram {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι Lz} {x : ℤ}
    (hX : X * adj X = C x • 1) :
    Matrix.fromBlocks X 0 0 X * adj (Matrix.fromBlocks X 0 0 X) = C x • 1 := by
  rw [adj_fromBlocks, adj_zero, Matrix.fromBlocks_multiply, hX, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_smul]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, smul_zero]

noncomputable def hmat (ι : Type*) [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) Lz :=
  Matrix.fromBlocks 1 1 1 (-1)

theorem hmat_gram {ι : Type*} [Fintype ι] [DecidableEq ι] :
    hmat ι * adj (hmat ι) = C (2 : ℤ) • 1 := by
  unfold hmat
  rw [adj_fromBlocks, adj_neg, adj_one, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_smul]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
    add_neg_cancel, neg_add_cancel, smul_zero]
  rw [C_two, two_smul]

/-- The `2 × 2` block construction of Lemma `sum` (before the fibre twist). -/
theorem block_gram {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι Lz} {x y : ℤ}
    (s1 s2 s3 : Lz)
    (hA : A * adj A = C x • 1) (hA' : adj A * A = C x • 1)
    (hB : B * adj B = C y • 1) (hB' : adj B * B = C y • 1) (hAB : A * B = B * A)
    (h1 : s1 * invert s1 = 1) (h2 : s2 * invert s2 = 1) (h3 : s3 * invert s3 = 1)
    (h12 : invert s2 + s1 * invert s3 = 0) (h21 : s2 + s3 * invert s1 = 0) :
    Matrix.fromBlocks A (s1 • B) (s2 • adj B) (s3 • adj A) *
      adj (Matrix.fromBlocks A (s1 • B) (s2 • adj B) (s3 • adj A)) = C (x + y) • 1 := by
  rw [adj_fromBlocks, adj_smul, adj_smul, adj_smul, adj_adj, adj_adj, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero, Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [smul_mul_smul', h1, one_smul, hA, hB, ← add_smul, ← map_add]
  · rw [smul_mul_smul', mul_smul_comm, ← hAB, ← add_smul, h12, zero_smul]
  · rw [smul_mul_smul', smul_mul_assoc, ← adj_mul, ← adj_mul, ← hAB, ← add_smul, h21, zero_smul]
  · rw [smul_mul_smul', smul_mul_smul', h2, h3, one_smul, one_smul, hB', hA', ← add_smul,
      ← map_add, add_comm y x]

/-! ## Polynomial codes -/

/-- A square matrix of binary length-`n` Laurent polynomials with `P adj P = (card ι) n • 1`. -/
structure IsPCode {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (P : Matrix ι ι Lz) : Prop where
  bin : ∀ i j, Bin n (P i j)
  gram : P * adj P = C ((Fintype.card ι : ℤ) * n) • 1

noncomputable def codeMat {D n : ℕ} (S : SquareCode D n) : Matrix (Fin D) (Fin D) Lz :=
  Matrix.of fun i k => pol (S.U i k)

theorem pcode_of_code {D n : ℕ} (S : SquareCode D n) : IsPCode n (codeMat S) := by
  refine ⟨fun i k => bin_pol _ (S.sign i k), ?_⟩
  refine Matrix.ext (fun i j => LaurentPolynomial.ext (fun s => ?_))
  rw [smul_one_coeff, Fintype.card_fin, Matrix.mul_apply, coeff_sum_apply, ← S.gram i j s]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact coeff_pol_mul_invert (S.U i k) (S.U j k) s

noncomputable def codeOf {D n : ℕ} {P : Matrix (Fin D) (Fin D) Lz} (hP : IsPCode n P) :
    SquareCode D n where
  U i k t := (P i k).coeff ((t : ℕ) : ℤ)
  sign i k t := (hP.bin i k).sgn t t.isLt
  gram i j s := by
    have h : ((P * adj P) i j).coeff s =
        ((C ((Fintype.card (Fin D) : ℤ) * n) • (1 : Matrix (Fin D) (Fin D) Lz)) i j).coeff s := by
      rw [hP.gram]
    rw [smul_one_coeff, Fintype.card_fin, Matrix.mul_apply, coeff_sum_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    exact corr_coeff (hP.bin i k) (hP.bin j k) s

theorem IsPCode.reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {n : ℕ} {P : Matrix ι ι Lz} (hP : IsPCode n P) (e : ι ≃ κ) :
    IsPCode n (Matrix.reindex e e P) := by
  refine ⟨fun i j => hP.bin _ _, ?_⟩
  have hadj : adj (Matrix.reindex e e P) = Matrix.reindex e e (adj P) :=
    Matrix.ext fun i j => rfl
  rw [hadj, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hP.gram,
    Fintype.card_congr e]
  apply Matrix.ext; intro i j
  rw [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.smul_apply]
  by_cases h : i = j
  · subst h; rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne (fun h'' => h (e.symm.injective h'')), Matrix.one_apply_ne h]

theorem inC_of_pcode {ι : Type*} [Fintype ι] [DecidableEq ι] {D n : ℕ} (hn : 0 < n)
    (hcard : Fintype.card ι = D) {P : Matrix ι ι Lz} (hP : IsPCode n P) : InC D n :=
  ⟨hn, ⟨codeOf (hP.reindex (Fintype.equivFinOfCardEq hcard))⟩⟩

/-! ## Constant matrices: `1 ∈ C_D` and promotion -/

noncomputable def cst {κ : Type*} (W : Matrix κ κ ℤ) : Matrix κ κ Lz :=
  Matrix.of fun i j => C (W i j)

theorem cst_gram {κ : Type*} [Fintype κ] [DecidableEq κ] {W : Matrix κ κ ℤ}
    (hW : W.IsHadamard) : cst W * adj (cst W) = C (Fintype.card κ : ℤ) • 1 := by
  apply Matrix.ext; intro i j
  have h := congrFun (congrFun hW.mul_conjTranspose i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  have hk : ∀ k, cst W i k * adj (cst W) k j = C (W i k * W j k) := by
    intro k
    show C (W i k) * invert (C (W j k)) = C (W i k * W j k)
    rw [LaurentPolynomial.invert_C, map_mul]
  simp only [hk]
  rw [← map_sum, h]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij]
  · rw [if_neg hij, if_neg hij, map_zero]

theorem one_pcode {κ : Type*} [Fintype κ] [DecidableEq κ] {W : Matrix κ κ ℤ}
    (hW : W.IsHadamard) : IsPCode 1 (cst W) := by
  refine ⟨fun i j => bin_C (Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hW.apply_mem i j)), ?_⟩
  refine (cst_gram hW).trans (smul_one_eq ?_)
  rw [Nat.cast_one, mul_one]

theorem IsPCode.kron {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {n : ℕ} {P : Matrix ι ι Lz} (hP : IsPCode n P) {W : Matrix κ κ ℤ} (hW : W.IsHadamard) :
    IsPCode n (P ⊗ₖ cst W) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, k⟩ ⟨j, l⟩
    show Bin n (P i j * C (W k l))
    rw [mul_comm]
    exact (hP.bin i j).C_mul (Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hW.apply_mem k l))
  · refine (kron_gram hP.gram (cst_gram hW)).trans (smul_one_eq ?_)
    rw [Fintype.card_prod]
    first | (push_cast; ring) | push_cast | ring

/-! ## Doubling -/

noncomputable def dbl {ρ κ : Type*} (n : ℕ) (P : Matrix ρ (κ ⊕ κ) Lz) : Matrix ρ (κ ⊕ κ) Lz :=
  Matrix.of fun r => Sum.elim (fun k => P r (Sum.inl k) + T (n : ℤ) * P r (Sum.inr k))
    (fun k => P r (Sum.inl k) - T (n : ℤ) * P r (Sum.inr k))

theorem dbl_gram {ρ κ : Type*} [Fintype κ] (n : ℕ) (P : Matrix ρ (κ ⊕ κ) Lz) :
    dbl n P * adj (dbl n P) = (2 : Lz) • (P * adj P) := by
  apply Matrix.ext; intro r s
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_sum_type,
    Fintype.sum_sum_type, smul_eq_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  show (P r (Sum.inl k) + T (n : ℤ) * P r (Sum.inr k)) *
        invert (P s (Sum.inl k) + T (n : ℤ) * P s (Sum.inr k)) +
      (P r (Sum.inl k) - T (n : ℤ) * P r (Sum.inr k)) *
        invert (P s (Sum.inl k) - T (n : ℤ) * P s (Sum.inr k)) =
      2 * (P r (Sum.inl k) * invert (P s (Sum.inl k)) +
        P r (Sum.inr k) * invert (P s (Sum.inr k)))
  rw [map_add, map_sub, map_mul, LaurentPolynomial.invert_T]
  linear_combination (2 * P r (Sum.inr k) * invert (P s (Sum.inr k))) * T_mul_T_neg (n : ℤ)

theorem IsPCode.double {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    {P : Matrix (κ ⊕ κ) (κ ⊕ κ) Lz} (hP : IsPCode n P) : IsPCode (2 * n) (dbl n P) := by
  refine ⟨fun r c => ?_, ?_⟩
  · rcases c with k | k
    · show Bin (2 * n) (P r (Sum.inl k) + T (n : ℤ) * P r (Sum.inr k))
      exact Bin.append' (hP.bin r (Sum.inl k)) (hP.bin r (Sum.inr k)) rfl (two_mul n)
    · show Bin (2 * n) (P r (Sum.inl k) - T (n : ℤ) * P r (Sum.inr k))
      refine Bin.of_eq (Bin.append' (hP.bin r (Sum.inl k)) (hP.bin r (Sum.inr k)).neg rfl
        (two_mul n)) ?_
      ring
  · rw [dbl_gram, hP.gram, smul_smul, ← C_two, ← map_mul]
    exact smul_one_eq (by first | (push_cast; ring) | push_cast | ring)

/-! ## Delayed product -/

noncomputable def sig (N : ℕ) : Lz →+* Lz :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (N : ℤ))

theorem sig_single (N : ℕ) (k r : ℤ) :
    sig N (AddMonoidAlgebra.single k r) = AddMonoidAlgebra.single ((N : ℤ) * k) r := by
  change AddMonoidAlgebra.mapDomain (AddMonoidHom.mulLeft (N : ℤ))
    (AddMonoidAlgebra.single k r) = _
  exact AddMonoidAlgebra.mapDomain_single

theorem sig_C (N : ℕ) (r : ℤ) : sig N (C r) = C r := by
  rw [← LaurentPolynomial.single_eq_C, sig_single, mul_zero]

theorem sig_invert (N : ℕ) (f : Lz) : sig N (invert f) = invert (sig N f) := by
  have h : ((sig N).comp (invert : Lz ≃ₐ[ℤ] Lz).toRingHom).toAddMonoidHom =
      ((invert : Lz ≃ₐ[ℤ] Lz).toRingHom.comp (sig N)).toAddMonoidHom := by
    apply AddMonoidAlgebra.addMonoidHom_ext
    intro k a
    change sig N (invert (AddMonoidAlgebra.single k a)) =
      invert (sig N (AddMonoidAlgebra.single k a))
    rw [invert_single, sig_single, sig_single, invert_single, mul_neg]
  exact DFunLike.congr_fun h f

theorem sig_pol (N : ℕ) {l : ℕ} (a : Fin l → ℤ) :
    sig N (pol a) = ∑ s : Fin l, T (((s : ℕ) : ℤ) * N) * C (a s) := by
  unfold pol
  rw [map_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [sig_single, LaurentPolynomial.single_eq_C_mul_T, mul_comm (C (a s)), mul_comm (N : ℤ)]

theorem map_smul_one (N : ℕ) {ι : Type*} [DecidableEq ι] (c : ℤ) :
    (C c • (1 : Matrix ι ι Lz)).map (sig N) = C c • 1 := by
  apply Matrix.ext; intro i j
  rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, sig_C, Matrix.one_apply]
  by_cases h : i = j
  · rw [if_pos h, map_one]
  · rw [if_neg h, map_zero]

theorem map_gram (N : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι Lz} {x : ℤ}
    (h : U * adj U = C x • 1) : U.map (sig N) * adj (U.map (sig N)) = C x • 1 := by
  have hadj : adj (U.map (sig N)) = (adj U).map (sig N) := by
    apply Matrix.ext; intro i j
    show invert (sig N (U j i)) = sig N (invert (U j i))
    rw [sig_invert]
  rw [hadj, ← Matrix.map_mul, h, map_smul_one]

noncomputable def prodMat {D : ℕ} (n : ℕ) (U V : Matrix (Fin D) (Fin D) Lz) :
    Matrix (Fin D) (Fin D) Lz :=
  U.map (sig (D * n)) * Matrix.diagonal (fun j : Fin D => T (((j : ℕ) : ℤ) * n)) * V

theorem IsPCode.prod {D l n : ℕ} {U V : Matrix (Fin D) (Fin D) Lz} (hU : IsPCode l U)
    (hV : IsPCode n V) : IsPCode (D * l * n) (prodMat n U V) := by
  refine ⟨fun i k => ?_, ?_⟩
  · have hj : ∀ j : Fin D, sig (D * n) (U i j) =
        ∑ s : Fin l, T (((s : ℕ) : ℤ) * ((D * n : ℕ) : ℤ)) * C ((U i j).coeff ((s : ℕ) : ℤ)) :=
      fun j => (congrArg (sig (D * n)) (eq_pol (hU.bin i j))).trans (sig_pol (D * n) _)
    have hentry : prodMat n U V i k = ∑ s : Fin l, T (((s : ℕ) : ℤ) * ((D * n : ℕ) : ℤ)) *
        ∑ j : Fin D, T (((j : ℕ) : ℤ) * (n : ℤ)) * (C ((U i j).coeff ((s : ℕ) : ℤ)) * V j k) := by
      unfold prodMat
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.map_apply, hj, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun j _ => ?_))
      ring
    rw [hentry]
    refine Bin.of_len (Bin.concat l _ (fun s => Bin.concat D _
      (fun j => (hV.bin j k).C_mul ((hU.bin i j).sgn s s.isLt)))) ?_
    ring
  · unfold prodMat
    refine (gram_mul (gram_mul (map_gram (D * n) hU.gram)
      (diag_gram (fun j : Fin D => T (((j : ℕ) : ℤ) * n)) (fun j => T_mul_invert _)))
      hV.gram).trans (smul_one_eq ?_)
    rw [Fintype.card_fin]
    first | (push_cast; ring) | push_cast | ring

/-! ## Lemma `sum` -/

section SumLemma

variable {D : ℕ} [NeZero D]

/-- Fibre matrix: row `(c, w)` has entry `W w i` at column `(i, i + c)`. -/
noncomputable def fmat (W : Matrix (Fin D) (Fin D) ℤ) :
    Matrix (Fin D × Fin D) (Fin D × Fin D) Lz :=
  Matrix.of fun r x => if x.2 = x.1 + r.1 then C (W r.2 x.1) else 0

theorem fmat_mul_apply (W : Matrix (Fin D) (Fin D) ℤ)
    (X : Matrix (Fin D × Fin D) (Fin D × Fin D) Lz) (c w : Fin D) (y : Fin D × Fin D) :
    (fmat W * X) (c, w) y = ∑ i : Fin D, C (W w i) * X (i, i + c) y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single (i + c)]
  · show (if i + c = i + c then C (W w i) else 0) * X (i, i + c) y = _
    rw [if_pos rfl]
  · intro j _ hj
    show (if j = i + c then C (W w i) else 0) * X (i, j) y = 0
    rw [if_neg hj, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem fmat_gram {W : Matrix (Fin D) (Fin D) ℤ} (hW : W.IsHadamard) :
    fmat W * adj (fmat W) = C (D : ℤ) • 1 := by
  have hrow : ∀ w w' : Fin D, ∑ i : Fin D, W w i * W w' i = if w = w' then (D : ℤ) else 0 := by
    intro w w'
    have h := congrFun (congrFun hW.mul_conjTranspose w) w'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
      Matrix.one_apply, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
    exact h
  apply Matrix.ext
  rintro ⟨c, w⟩ ⟨c', w'⟩
  rw [fmat_mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hc : c = c'
  · have hterm : ∀ i : Fin D, C (W w i) * adj (fmat W) (i, i + c) (c', w') =
        C (W w i * W w' i) := by
      intro i
      show C (W w i) * invert (if i + c = i + c' then C (W w' i) else 0) = _
      have hi : i + c = i + c' := by rw [hc]
      rw [if_pos hi, LaurentPolynomial.invert_C, map_mul]
    simp only [hterm]
    rw [← map_sum, hrow]
    by_cases hw : w = w'
    · have hp : (c, w) = (c', w') := by rw [hc, hw]
      rw [if_pos hw, if_pos hp, mul_one]
    · have hp : ¬ ((c, w) = (c', w')) := fun h => hw (congrArg Prod.snd h)
      rw [if_neg hw, if_neg hp, mul_zero, map_zero]
  · have hterm : ∀ i : Fin D, C (W w i) * adj (fmat W) (i, i + c) (c', w') = 0 := by
      intro i
      show C (W w i) * invert (if i + c = i + c' then C (W w' i) else 0) = _
      have hi : ¬ (i + c = i + c') := fun h => hc (add_left_cancel h)
      rw [if_neg hi, map_zero, mul_zero]
    simp only [hterm, Finset.sum_const_zero]
    have hp : ¬ ((c, w) = (c', w')) := fun h => hc (congrArg Prod.fst h)
    rw [if_neg hp, mul_zero]

noncomputable def sX (W : Matrix (Fin D) (Fin D) ℤ) (U : Matrix (Fin D) (Fin D) Lz) :
    Matrix (Fin D × Fin D) (Fin D × Fin D) Lz :=
  Matrix.of fun r y => C (W r.2 (y.2 - r.1)) * U (y.2 - r.1) y.1

noncomputable def sY (W : Matrix (Fin D) (Fin D) ℤ) (V : Matrix (Fin D) (Fin D) Lz) :
    Matrix (Fin D × Fin D) (Fin D × Fin D) Lz :=
  Matrix.of fun r y => C (W r.2 y.1) * V (y.1 + r.1) y.2

noncomputable def sZ (W : Matrix (Fin D) (Fin D) ℤ) (V : Matrix (Fin D) (Fin D) Lz) :
    Matrix (Fin D × Fin D) (Fin D × Fin D) Lz :=
  Matrix.of fun r y => C (W r.2 y.1) * invert (V y.2 (y.1 + r.1))

noncomputable def sW (W : Matrix (Fin D) (Fin D) ℤ) (U : Matrix (Fin D) (Fin D) Lz) :
    Matrix (Fin D × Fin D) (Fin D × Fin D) Lz :=
  Matrix.of fun r y => C (W r.2 (y.2 - r.1)) * invert (U y.1 (y.2 - r.1))

theorem fmat_mul_A (W : Matrix (Fin D) (Fin D) ℤ) (U : Matrix (Fin D) (Fin D) Lz) :
    fmat W * (U ⊗ₖ (1 : Matrix (Fin D) (Fin D) Lz)) = sX W U := by
  apply Matrix.ext
  rintro ⟨c, w⟩ ⟨p, q⟩
  rw [fmat_mul_apply, Finset.sum_eq_single (q - c)]
  · show C (W w (q - c)) * (U (q - c) p * (1 : Matrix (Fin D) (Fin D) Lz) (q - c + c) q) =
      C (W w (q - c)) * U (q - c) p
    rw [sub_add_cancel, Matrix.one_apply_eq, mul_one]
  · intro i _ hi
    show C (W w i) * (U i p * (1 : Matrix (Fin D) (Fin D) Lz) (i + c) q) = 0
    have hq : i + c ≠ q := fun h => hi (eq_sub_of_add_eq h)
    rw [Matrix.one_apply_ne hq, mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem fmat_mul_B (W : Matrix (Fin D) (Fin D) ℤ) (V : Matrix (Fin D) (Fin D) Lz) :
    fmat W * ((1 : Matrix (Fin D) (Fin D) Lz) ⊗ₖ V) = sY W V := by
  apply Matrix.ext
  rintro ⟨c, w⟩ ⟨p, q⟩
  rw [fmat_mul_apply, Finset.sum_eq_single p]
  · show C (W w p) * ((1 : Matrix (Fin D) (Fin D) Lz) p p * V (p + c) q) =
      C (W w p) * V (p + c) q
    rw [Matrix.one_apply_eq, one_mul]
  · intro i _ hi
    show C (W w i) * ((1 : Matrix (Fin D) (Fin D) Lz) i p * V (i + c) q) = 0
    rw [Matrix.one_apply_ne hi, zero_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem fmat_mul_adjB (W : Matrix (Fin D) (Fin D) ℤ) (V : Matrix (Fin D) (Fin D) Lz) :
    fmat W * adj ((1 : Matrix (Fin D) (Fin D) Lz) ⊗ₖ V) = sZ W V := by
  apply Matrix.ext
  rintro ⟨c, w⟩ ⟨p, q⟩
  rw [fmat_mul_apply, Finset.sum_eq_single p]
  · show C (W w p) * invert ((1 : Matrix (Fin D) (Fin D) Lz) p p * V q (p + c)) =
      C (W w p) * invert (V q (p + c))
    rw [Matrix.one_apply_eq, one_mul]
  · intro i _ hi
    show C (W w i) * invert ((1 : Matrix (Fin D) (Fin D) Lz) p i * V q (i + c)) = 0
    rw [Matrix.one_apply_ne (Ne.symm hi), zero_mul, map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem fmat_mul_adjA (W : Matrix (Fin D) (Fin D) ℤ) (U : Matrix (Fin D) (Fin D) Lz) :
    fmat W * adj (U ⊗ₖ (1 : Matrix (Fin D) (Fin D) Lz)) = sW W U := by
  apply Matrix.ext
  rintro ⟨c, w⟩ ⟨p, q⟩
  rw [fmat_mul_apply, Finset.sum_eq_single (q - c)]
  · show C (W w (q - c)) * invert (U p (q - c) * (1 : Matrix (Fin D) (Fin D) Lz) q (q - c + c)) =
      C (W w (q - c)) * invert (U p (q - c))
    rw [sub_add_cancel, Matrix.one_apply_eq, mul_one]
  · intro i _ hi
    show C (W w i) * invert (U p i * (1 : Matrix (Fin D) (Fin D) Lz) q (i + c)) = 0
    have hq : q ≠ i + c := fun h => hi (eq_sub_of_add_eq h.symm)
    rw [Matrix.one_apply_ne hq, mul_zero, map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

noncomputable def sumM (a b : ℕ) (U V : Matrix (Fin D) (Fin D) Lz) :
    Matrix ((Fin D × Fin D) ⊕ (Fin D × Fin D)) ((Fin D × Fin D) ⊕ (Fin D × Fin D)) Lz :=
  Matrix.fromBlocks (U ⊗ₖ (1 : Matrix (Fin D) (Fin D) Lz))
    ((T (a : ℤ) : Lz) • ((1 : Matrix (Fin D) (Fin D) Lz) ⊗ₖ V))
    ((-(T ((b : ℤ) - 1)) : Lz) • adj ((1 : Matrix (Fin D) (Fin D) Lz) ⊗ₖ V))
    ((T ((a : ℤ) + b - 1) : Lz) • adj (U ⊗ₖ (1 : Matrix (Fin D) (Fin D) Lz)))

noncomputable def sumS (a b : ℕ) (W : Matrix (Fin D) (Fin D) ℤ) (U V : Matrix (Fin D) (Fin D) Lz) :
    Matrix ((Fin D × Fin D) ⊕ (Fin D × Fin D)) ((Fin D × Fin D) ⊕ (Fin D × Fin D)) Lz :=
  Matrix.fromBlocks (fmat W) 0 0 (fmat W) * sumM a b U V * hmat (Fin D × Fin D)

theorem sumS_eq (a b : ℕ) (W : Matrix (Fin D) (Fin D) ℤ) (U V : Matrix (Fin D) (Fin D) Lz) :
    sumS a b W U V = Matrix.fromBlocks
      (sX W U + (T (a : ℤ) : Lz) • sY W V) (sX W U - (T (a : ℤ) : Lz) • sY W V)
      ((-(T ((b : ℤ) - 1)) : Lz) • sZ W V + (T ((a : ℤ) + b - 1) : Lz) • sW W U)
      ((-(T ((b : ℤ) - 1)) : Lz) • sZ W V - (T ((a : ℤ) + b - 1) : Lz) • sW W U) := by
  unfold sumS sumM hmat
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, add_zero, zero_add, mul_smul_comm, fmat_mul_A,
    fmat_mul_B, fmat_mul_adjA, fmat_mul_adjB, Matrix.mul_one, Matrix.mul_neg, sub_eq_add_neg,
    smul_zero, neg_zero]

theorem IsPCode.sum {a b : ℕ} {U V : Matrix (Fin D) (Fin D) Lz} {W : Matrix (Fin D) (Fin D) ℤ}
    (hU : IsPCode a U) (hV : IsPCode b V) (hW : W.IsHadamard) (ha : 0 < a) (hb : 0 < b) :
    IsPCode (a + b) (sumS a b W U V) := by
  have hWpm : ∀ i j, W i j = 1 ∨ W i j = -1 := fun i j =>
    Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hW.apply_mem i j)
  refine ⟨fun r y => ?_, ?_⟩
  · have hTab : (T ((a : ℤ) + b - 1) : Lz) = T (b : ℤ) * T ((a : ℤ) - 1) := by
      rw [← LaurentPolynomial.T_add]; congr 1; ring
    rw [sumS_eq]
    rcases r with ⟨c, w⟩ | ⟨c, w⟩ <;> rcases y with ⟨p, q⟩ | ⟨p, q⟩
    · show Bin (a + b) (C (W w (q - c)) * U (q - c) p + T (a : ℤ) * (C (W w p) * V (p + c) q))
      exact ((hU.bin (q - c) p).C_mul (hWpm w (q - c))).append
        ((hV.bin (p + c) q).C_mul (hWpm w p))
    · show Bin (a + b) (C (W w (q - c)) * U (q - c) p - T (a : ℤ) * (C (W w p) * V (p + c) q))
      refine Bin.of_eq (((hU.bin (q - c) p).C_mul (hWpm w (q - c))).append
        ((hV.bin (p + c) q).C_mul (hWpm w p)).neg) ?_
      ring
    · show Bin (a + b) (-(T ((b : ℤ) - 1)) * (C (W w p) * invert (V q (p + c))) +
        T ((a : ℤ) + b - 1) * (C (W w (q - c)) * invert (U p (q - c))))
      refine Bin.of_eq (Bin.append' (n := a + b) (((hV.bin q (p + c)).rev.C_mul (hWpm w p)).neg)
        ((hU.bin p (q - c)).rev.C_mul (hWpm w (q - c))) rfl (by omega)) ?_
      linear_combination (-(C (W w (q - c)) * invert (U p (q - c)))) * hTab
    · show Bin (a + b) (-(T ((b : ℤ) - 1)) * (C (W w p) * invert (V q (p + c))) -
        T ((a : ℤ) + b - 1) * (C (W w (q - c)) * invert (U p (q - c))))
      refine Bin.of_eq (Bin.append' (n := a + b) (((hV.bin q (p + c)).rev.C_mul (hWpm w p)).neg)
        (((hU.bin p (q - c)).rev.C_mul (hWpm w (q - c))).neg) rfl (by omega)) ?_
      linear_combination (C (W w (q - c)) * invert (U p (q - c))) * hTab
  · have hD : (D : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne D
    have hxa : ((Fintype.card (Fin D) : ℕ) : ℤ) * (a : ℤ) * 1 ≠ 0 := by
      rw [Fintype.card_fin, mul_one]; exact mul_ne_zero hD (by exact_mod_cast ha.ne')
    have hxb : 1 * (((Fintype.card (Fin D) : ℕ) : ℤ) * (b : ℤ)) ≠ 0 := by
      rw [Fintype.card_fin, one_mul]; exact mul_ne_zero hD (by exact_mod_cast hb.ne')
    have hA := kron_gram hU.gram (one_gram (ι := Fin D))
    have hB := kron_gram (one_gram (ι := Fin D)) hV.gram
    have hA' := adj_mul_self hxa hA
    have hB' := adj_mul_self hxb hB
    have hAB : (U ⊗ₖ (1 : Matrix (Fin D) (Fin D) Lz)) * ((1 : Matrix (Fin D) (Fin D) Lz) ⊗ₖ V) =
        ((1 : Matrix (Fin D) (Fin D) Lz) ⊗ₖ V) * (U ⊗ₖ (1 : Matrix (Fin D) (Fin D) Lz)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp only [Matrix.mul_one, Matrix.one_mul]
    have hs1 : (T (a : ℤ) : Lz) * invert (T (a : ℤ)) = 1 := T_mul_invert _
    have hs2 : (-(T ((b : ℤ) - 1)) : Lz) * invert (-(T ((b : ℤ) - 1))) = 1 := by
      rw [map_neg, neg_mul_neg, T_mul_invert]
    have hs3 : (T ((a : ℤ) + b - 1) : Lz) * invert (T ((a : ℤ) + b - 1)) = 1 := T_mul_invert _
    have h12 : invert (-(T ((b : ℤ) - 1)) : Lz) + T (a : ℤ) * invert (T ((a : ℤ) + b - 1)) = 0 := by
      rw [map_neg, LaurentPolynomial.invert_T, LaurentPolynomial.invert_T,
        ← LaurentPolynomial.T_add, show (a : ℤ) + -((a : ℤ) + b - 1) = -((b : ℤ) - 1) by ring,
        neg_add_cancel]
    have h21 : (-(T ((b : ℤ) - 1)) : Lz) + T ((a : ℤ) + b - 1) * invert (T (a : ℤ)) = 0 := by
      rw [LaurentPolynomial.invert_T, ← LaurentPolynomial.T_add,
        show (a : ℤ) + b - 1 + -(a : ℤ) = (b : ℤ) - 1 by ring, neg_add_cancel]
    have hM := block_gram (T (a : ℤ)) (-(T ((b : ℤ) - 1))) (T ((a : ℤ) + b - 1))
      hA hA' hB hB' hAB hs1 hs2 hs3 h12 h21
    have hG := blocks_diag_gram (fmat_gram hW)
    unfold sumS
    refine (gram_mul (gram_mul hG hM) hmat_gram).trans (smul_one_eq ?_)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    first | (push_cast; ring) | push_cast | ring

end SumLemma

/-! ## Wrappers for the pinned statements -/

theorem one_mem_aux (e : ℕ) : InC (2 ^ e) 1 := by
  obtain ⟨W, hW⟩ := (hadamardOrder_two_pow e).2
  exact inC_of_pcode Nat.one_pos (Fintype.card_fin _) (one_pcode hW)

theorem double_mem_aux {e n : ℕ} (he : 1 ≤ e) (h : InC (2 ^ e) n) : InC (2 ^ e) (2 * n) := by
  obtain ⟨hn, ⟨S⟩⟩ := h
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have hcard : Fintype.card (Fin (2 ^ (e' + 1))) =
      Fintype.card (Fin (2 ^ e') ⊕ Fin (2 ^ e')) := by
    simp only [Fintype.card_fin, Fintype.card_sum]; ring
  have hP := (pcode_of_code S).reindex (Fintype.equivOfCardEq hcard)
  exact inC_of_pcode (by omega) (by simp only [Fintype.card_sum, Fintype.card_fin]; ring)
    hP.double

theorem promote_mem_aux {e f n : ℕ} (h : InC (2 ^ e) n) : InC (2 ^ (e + f)) n := by
  obtain ⟨hn, ⟨S⟩⟩ := h
  obtain ⟨W, hW⟩ := (hadamardOrder_two_pow f).2
  exact inC_of_pcode hn (by simp only [Fintype.card_prod, Fintype.card_fin]; ring)
    ((pcode_of_code S).kron hW)

theorem sum_mem_aux {e a b : ℕ} (ha : InC (2 ^ e) a) (hb : InC (2 ^ e) b) :
    InC (2 ^ (2 * e + 1)) (a + b) := by
  obtain ⟨ha0, ⟨SA⟩⟩ := ha
  obtain ⟨hb0, ⟨SB⟩⟩ := hb
  haveI : NeZero (2 ^ e) := ⟨pow_ne_zero e two_ne_zero⟩
  obtain ⟨W, hW⟩ := (hadamardOrder_two_pow e).2
  exact inC_of_pcode (by omega)
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring)
    ((pcode_of_code SA).sum (pcode_of_code SB) hW ha0 hb0)

/-- Lemma `prod` for positive width. The pinned `prod_mem` omits `0 < D` and is false at
`D = 0`: see `prod_mem_counterexample`. -/
theorem prod_mem_of_pos {D l n : ℕ} (hD : 0 < D) (hl : InC D l) (hn : InC D n) :
    InC D (D * l * n) := by
  obtain ⟨hl0, ⟨SL⟩⟩ := hl
  obtain ⟨hn0, ⟨SN⟩⟩ := hn
  exact inC_of_pcode (Nat.mul_pos (Nat.mul_pos hD hl0) hn0) (Fintype.card_fin D)
    ((pcode_of_code SL).prod (pcode_of_code SN))

/-- `InC 0 1` holds vacuously while `InC 0 (0 * 1 * 1)` fails, so the pinned `prod_mem`
is false as stated. -/
theorem prod_mem_counterexample : InC 0 1 ∧ ¬ InC 0 (0 * 1 * 1) := by
  refine ⟨⟨Nat.one_pos, ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩⟩, ?_⟩
  rintro ⟨h, _⟩
  omega

/-! ## Section 4 transfer: circulant substitution -/

theorem fin_add_cases {m : ℕ} [NeZero m] (t c : Fin m) :
    ((((t + c : Fin m) : ℕ) : ℤ) = ((t : ℕ) : ℤ) + ((c : ℕ) : ℤ) ∧ (t : ℕ) + c < m) ∨
    ((((t + c : Fin m) : ℕ) : ℤ) = ((t : ℕ) : ℤ) + (((c : ℕ) : ℤ) - m) ∧ m ≤ (t : ℕ) + c) := by
  have hv : ((t + c : Fin m) : ℕ) = ((t : ℕ) + c) % m := Fin.val_add t c
  have ht := t.isLt
  have hc := c.isLt
  by_cases h : (t : ℕ) + c < m
  · left
    refine ⟨?_, h⟩
    rw [hv, Nat.mod_eq_of_lt h]
    omega
  · right
    refine ⟨?_, by omega⟩
    have h3 : (t : ℕ) + c ≥ m := by omega
    have h4 : (t : ℕ) + c - m < m := by omega
    rw [hv, Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt h4]
    omega

theorem periodic_term {m : ℕ} [NeZero m] (a b : Fin m → ℤ) (c t u : Fin m) :
    ((if ((u : ℕ) : ℤ) = ((t : ℕ) : ℤ) + ((c : ℕ) : ℤ) then a u * b t else 0) +
      (if ((u : ℕ) : ℤ) = ((t : ℕ) : ℤ) + (((c : ℕ) : ℤ) - m) then a u * b t else 0)) =
    if u = t + c then a u * b t else 0 := by
  have hu := u.isLt
  rcases fin_add_cases t c with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases hu' : u = t + c
    · have e1 : ((u : ℕ) : ℤ) = ((t : ℕ) : ℤ) + ((c : ℕ) : ℤ) := by rw [hu', h1]
      have e2 : ¬ (((u : ℕ) : ℤ) = ((t : ℕ) : ℤ) + (((c : ℕ) : ℤ) - m)) := by omega
      rw [if_pos e1, if_neg e2, if_pos hu', add_zero]
    · have e1 : ¬ (((u : ℕ) : ℤ) = ((t : ℕ) : ℤ) + ((c : ℕ) : ℤ)) := by
        intro h; apply hu'; apply Fin.ext; rw [← h1] at h; exact_mod_cast h
      have e2 : ¬ (((u : ℕ) : ℤ) = ((t : ℕ) : ℤ) + (((c : ℕ) : ℤ) - m)) := by omega
      rw [if_neg e1, if_neg e2, if_neg hu', add_zero]
  · by_cases hu' : u = t + c
    · have e2 : ((u : ℕ) : ℤ) = ((t : ℕ) : ℤ) + (((c : ℕ) : ℤ) - m) := by rw [hu', h1]
      have e1 : ¬ (((u : ℕ) : ℤ) = ((t : ℕ) : ℤ) + ((c : ℕ) : ℤ)) := by omega
      rw [if_neg e1, if_pos e2, if_pos hu', zero_add]
    · have e2 : ¬ (((u : ℕ) : ℤ) = ((t : ℕ) : ℤ) + (((c : ℕ) : ℤ) - m)) := by
        intro h; apply hu'; apply Fin.ext; rw [← h1] at h; exact_mod_cast h
      have e1 : ¬ (((u : ℕ) : ℤ) = ((t : ℕ) : ℤ) + ((c : ℕ) : ℤ)) := by omega
      rw [if_neg e1, if_neg e2, if_neg hu', add_zero]

/-- Periodic correlation is the sum of two aperiodic correlations. -/
theorem periodic_eq {m : ℕ} [NeZero m] (a b : Fin m → ℤ) (c : Fin m) :
    ∑ t : Fin m, a (t + c) * b t = corr a b ((c : ℕ) : ℤ) + corr a b (((c : ℕ) : ℤ) - m) := by
  unfold corr
  simp only [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  simp only [periodic_term a b c t]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

def circ {D m : ℕ} (U : Fin D → Fin D → Fin m → ℤ) :
    Matrix (Fin D × Fin m) (Fin D × Fin m) ℤ :=
  Matrix.of fun r s => U r.1 s.1 (r.2 - s.2)

theorem circ_row {D m : ℕ} [NeZero m] (U : Fin D → Fin D → Fin m → ℤ) (i i' j : Fin D)
    (x x' : Fin m) :
    ∑ y : Fin m, U i j (x - y) * U i' j (x' - y) = ∑ t : Fin m, U i j (t + (x - x')) * U i' j t := by
  refine Fintype.sum_equiv (Equiv.subLeft x') _ _ (fun y => ?_)
  show U i j (x - y) * U i' j (x' - y) = U i j ((x' - y) + (x - x')) * U i' j (x' - y)
  have h : x - y = (x' - y) + (x - x') := by abel
  rw [← h]

theorem fin_sub_cast_eq_zero {m : ℕ} [NeZero m] (x x' : Fin m) :
    (((x - x' : Fin m) : ℕ) : ℤ) = 0 ↔ x = x' := by
  rw [Nat.cast_eq_zero, Fin.val_eq_zero_iff, sub_eq_zero]

theorem circ_gram {D m : ℕ} [NeZero m] (S : SquareCode D m) :
    circ S.U * (circ S.U)ᴴ = ((D * m : ℕ) : ℤ) • (1 : Matrix (Fin D × Fin m) (Fin D × Fin m) ℤ) := by
  apply Matrix.ext
  rintro ⟨i, x⟩ ⟨i', x'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, star_trivial, circ, Matrix.of_apply]
  have hj : ∀ j : Fin D, ∑ y : Fin m, S.U i j (x - y) * S.U i' j (x' - y) =
      corr (S.U i j) (S.U i' j) (((x - x' : Fin m) : ℕ) : ℤ) +
        corr (S.U i j) (S.U i' j) ((((x - x' : Fin m) : ℕ) : ℤ) - m) := by
    intro j
    rw [circ_row, periodic_eq (S.U i j) (S.U i' j) (x - x')]
  simp only [hj]
  rw [Finset.sum_add_distrib, S.gram, S.gram]
  have hne : ¬ (i = i' ∧ (((x - x' : Fin m) : ℕ) : ℤ) - m = 0) := by
    intro h
    have h1 := (x - x').isLt
    have h2 := h.2
    omega
  rw [if_neg hne, add_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hii : i = i'
  · by_cases hxx : x = x'
    · have h1 : i = i' ∧ (((x - x' : Fin m) : ℕ) : ℤ) = 0 :=
        ⟨hii, (fin_sub_cast_eq_zero x x').2 hxx⟩
      have h2 : (i, x) = (i', x') := by rw [hii, hxx]
      rw [if_pos h1, if_pos h2, mul_one, Nat.cast_mul]
    · have h1 : ¬ (i = i' ∧ (((x - x' : Fin m) : ℕ) : ℤ) = 0) := fun h =>
        hxx ((fin_sub_cast_eq_zero x x').1 h.2)
      have h2 : ¬ ((i, x) = (i', x')) := fun h => hxx (congrArg Prod.snd h)
      rw [if_neg h1, if_neg h2, mul_zero]
  · have h1 : ¬ (i = i' ∧ (((x - x' : Fin m) : ℕ) : ℤ) = 0) := fun h => hii h.1
    have h2 : ¬ ((i, x) = (i', x')) := fun h => hii (congrArg Prod.fst h)
    rw [if_neg h1, if_neg h2, mul_zero]

theorem hadamardOrder_of_code {D m : ℕ} (hD : 0 < D) (hm : 0 < m) (S : SquareCode D m) :
    HadamardOrder (D * m) := by
  haveI : NeZero m := ⟨by omega⟩
  have hH : (circ S.U).IsHadamard := by
    refine Matrix.IsHadamard.of_mul_conjTranspose (fun r s => ?_) ?_ ?_
    · rw [Unitary.mem_iff_eq_one_or_eq_neg_one]; exact S.sign _ _ _
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact circ_gram S
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact IsRegular.of_ne_zero (by exact_mod_cast (Nat.mul_pos hD hm).ne')
  exact ⟨Nat.mul_pos hD hm, ⟨_, hH.reindex finProdFinEquiv finProdFinEquiv⟩⟩

theorem hadamardOrder_of_mem_aux {D m : ℕ} (hD : 0 < D) (h : InC D m) :
    HadamardOrder (D * m) := by
  obtain ⟨hm, ⟨S⟩⟩ := h
  exact hadamardOrder_of_code hD hm S

end Subpower
