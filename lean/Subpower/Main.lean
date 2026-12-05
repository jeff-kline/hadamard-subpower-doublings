module

public import Subpower.Represent
public import Subpower.Rate

/-!
# Theorem 1 and the Corollary

`uniform_exponent`: for `x ≥ 4`, every `1 ≤ q ≤ 2x` has `2^{2^{5c+6}} q` as a
Hadamard order, `c = ⌈√(log₂ log₂ x)⌉ + 2`. With `U_bound` and `M_bound` this
gives the pinned `SubpowerBound` (`C = 26`, `N = 4`), the bound for `τ`, and the
gap corollary (`C' = 26`, `N = 4`). Oddness is not needed.
-/

@[expose] public section

namespace Subpower

theorem uniform_exponent {x : ℕ} (hx : 4 ≤ x) {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 2 * x) :
    HadamardOrder (2 ^ (2 ^ (5 * cOf x + 6)) * q) :=
  hadamard_of_c (cOf x) (two_le_cOf x) q hq1 (q_bound hx hq)

theorem subpowerBound_aux : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ m : ℕ, N ≤ m → Odd m →
    ∃ t : ℕ, HadamardOrder (2 ^ t * m) ∧
      (t : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 (Real.logb 2 m))) :=
  ⟨26, by norm_num, 4, fun m hm _ =>
    ⟨2 ^ (5 * cOf m + 6), uniform_exponent hm (by omega) (by omega), U_bound hm⟩⟩

theorem tau_bound_aux :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ m : ℕ, N ≤ m → Odd m → ∀ h : HasExponent m,
      (tau m h : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 (Real.logb 2 m))) := by
  refine ⟨26, by norm_num, 4, fun m hm _ h => ?_⟩
  have h1 := tau_le h (uniform_exponent hm (by omega) (by omega))
  exact (Nat.cast_le.mpr h1).trans (U_bound hm)

theorem gap_explicit_aux {x : ℕ} (hx : 4 ≤ x) {y : ℕ} (hy : y ≤ x) :
    ∃ h : ℕ, HadamardOrder h ∧ y < h ∧
      (h : ℝ) ≤ y + Real.exp (Real.exp ((26:ℝ) * Real.sqrt (Real.logb 2 (Real.logb 2 x)))) := by
  have hH : ∀ q, 1 ≤ q → q ≤ 2 * x → HadamardOrder (2 ^ (2 ^ (5 * cOf x + 6)) * q) :=
    fun q h1 h2 => uniform_exponent hx h1 h2
  have hMb := M_bound hx
  obtain ⟨M, hM⟩ : ∃ M, 2 ^ (2 ^ (5 * cOf x + 6)) = M := ⟨_, rfl⟩
  rw [hM] at hH hMb
  have hMpos : 0 < M := by rw [← hM]; positivity
  refine ⟨M * (y / M + 1), hH _ (Nat.le_add_left 1 _) ?_, Nat.lt_mul_div_succ y hMpos, ?_⟩
  · have := Nat.div_le_self y M
    omega
  · have h1 : M * (y / M + 1) ≤ y + M := by
      have := Nat.mul_div_le y M
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have h2 : ((M * (y / M + 1) : ℕ) : ℝ) ≤ ((y + M : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2 ⊢
    linarith

theorem gap_bound_aux :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N : ℕ, ∀ x : ℕ, N ≤ x → ∀ y : ℕ, y ≤ x →
      ∃ h : ℕ, HadamardOrder h ∧ y < h ∧
        (h : ℝ) ≤ y + Real.exp (Real.exp (C' * Real.sqrt (Real.logb 2 (Real.logb 2 x)))) :=
  ⟨26, by norm_num, 4, fun _ hx _ hy => gap_explicit_aux hx hy⟩

end Subpower
