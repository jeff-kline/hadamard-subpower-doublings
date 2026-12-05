module

public import Subpower.Basic
public import Subpower.Work
public import Subpower.Main
public import Mathlib

/-!
# Statements: Hadamard orders with subpower doublings

Formal statements for `paper/main.tex` in the same release of
jeff-kline/hadamard-subpower-doublings. The statements were first written against
v0.1.0 (commit a5acc6adad6c); the theorem, lemma and corollary statements of
v0.2.0 are unchanged. The definitions `corr`, `SquareCode` and `InC` live verbatim in
`Subpower.Defs`; proofs are in `Subpower.Work`. The theorems of Sections 3 and 4
are proved in `Subpower.Approx`, `Subpower.Represent`, `Subpower.Rate` and `Subpower.Main`.

`HadamardOrder`, `HasExponent` and `tau` are reused unchanged from
`Subpower.Basic`, copied from J. Mark's HadamardBound (Apache-2.0).
-/

@[expose] public section

namespace Subpower

/-! ## Section 2 of the draft: operations on `C_D` (dyadic widths `D = 2^e`) -/

/-- Sylvester's Walsh matrix: `1 ∈ C_D`. -/
theorem one_mem (e : ℕ) : InC (2 ^ e) 1 := by
  exact one_mem_aux e

/-- Length doubling at fixed width (split the columns into two equal groups). -/
theorem double_mem {e n : ℕ} (he : 1 ≤ e) (h : InC (2 ^ e) n) : InC (2 ^ e) (2 * n) := by
  exact double_mem_aux he h

/-- Promotion to a larger dyadic width (tensor with a constant Walsh matrix). -/
theorem promote_mem {e f n : ℕ} (h : InC (2 ^ e) n) : InC (2 ^ (e + f)) n := by
  exact promote_mem_aux h

/-- Lemma `sum`: if `a, b ∈ C_D` then `a + b ∈ C_{2D²}`, here with `D = 2^e`. -/
theorem sum_mem {e a b : ℕ} (he : 1 ≤ e) (ha : InC (2 ^ e) a) (hb : InC (2 ^ e) b) :
    InC (2 ^ (2 * e + 1)) (a + b) := by
  exact sum_mem_aux ha hb

/-- Lemma `prod` (delayed product): if `l, n ∈ C_D` then `D l n ∈ C_D`. -/
theorem prod_mem {D l n : ℕ} (hD : 0 < D) (hl : InC D l) (hn : InC D n) :
    InC D (D * l * n) := by
  exact prod_mem_of_pos hD hl hn

/-- Section 4 transfer: substituting the cyclic shift of order `m` for `z` turns a
witness for `m ∈ C_D` into a real Hadamard matrix of order `D m`. -/
theorem hadamardOrder_of_mem {D m : ℕ} (hD : 0 < D) (h : InC D m) :
    HadamardOrder (D * m) := by
  exact hadamardOrder_of_mem_aux hD h

/-! ## The theorem and its corollary (logarithms to base 2, as in the draft) -/

/-- Theorem 1: for an absolute `C` and all sufficiently large odd `m`, some
`t ≤ 2^{C √(log log m)}` makes `2^t m` a Hadamard order. -/
def SubpowerBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ m : ℕ, N ≤ m → Odd m →
    ∃ t : ℕ, HadamardOrder (2 ^ t * m) ∧
      (t : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 (Real.logb 2 m)))

theorem subpowerBound : SubpowerBound := by
  exact subpowerBound_aux

/-- The same bound for the least exponent `τ(m)`; existence is supplied by
`subpowerBound`, so the statement is not vacuous. -/
theorem tau_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ m : ℕ, N ≤ m → Odd m → ∀ h : HasExponent m,
      (tau m h : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 (Real.logb 2 m))) := by
  exact tau_bound_aux

/-- Corollary (natural starting points): for all large `x`, every `y ≤ x` has a
Hadamard order in `(y, y + exp(exp(C' √(log log x)))]`. -/
theorem gap_bound :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N : ℕ, ∀ x : ℕ, N ≤ x → ∀ y : ℕ, y ≤ x →
      ∃ h : ℕ, HadamardOrder h ∧ y < h ∧
        (h : ℝ) ≤ y + Real.exp (Real.exp (C' * Real.sqrt (Real.logb 2 (Real.logb 2 x)))) := by
  exact gap_bound_aux

/-! ## Explicit constants (Section 5 of the paper, from version 0.2.0)

The proofs give `C = C' = 26` with threshold `4`, and do not use that `m` is odd. -/

/-- Theorem 1 with `C = 26`, for every `m ≥ 4`. -/
theorem subpowerBound_explicit {m : ℕ} (hm : 4 ≤ m) :
    ∃ t : ℕ, HadamardOrder (2 ^ t * m) ∧
      (t : ℝ) ≤ (2 : ℝ) ^ ((26 : ℝ) * Real.sqrt (Real.logb 2 (Real.logb 2 m))) := by
  exact ⟨2 ^ (5 * cOf m + 6), uniform_exponent hm (by omega) (by omega), U_bound hm⟩

/-- The bound for the least exponent `τ(m)` with `C = 26`, for every `m ≥ 4`. -/
theorem tau_bound_explicit {m : ℕ} (hm : 4 ≤ m) (h : HasExponent m) :
    (tau m h : ℝ) ≤ (2 : ℝ) ^ ((26 : ℝ) * Real.sqrt (Real.logb 2 (Real.logb 2 m))) := by
  exact (Nat.cast_le.mpr (tau_le h (uniform_exponent hm (by omega) (by omega)))).trans
    (U_bound hm)

/-- The corollary with `C' = 26`, for every `x ≥ 4` and natural `y ≤ x`. -/
theorem gap_bound_explicit {x : ℕ} (hx : 4 ≤ x) {y : ℕ} (hy : y ≤ x) :
    ∃ h : ℕ, HadamardOrder h ∧ y < h ∧
      (h : ℝ) ≤ y + Real.exp (Real.exp ((26 : ℝ) * Real.sqrt (Real.logb 2 (Real.logb 2 x)))) := by
  exact gap_explicit_aux hx hy

end Subpower
