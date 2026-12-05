module

public import Subpower.Basic
public import Mathlib

/-!
# The rate estimate of Section 4

With `ℓ(x) = log₂ log₂ x` and `c(x) = ⌈√ℓ(x)⌉ + 2`, the construction runs with
`b = 2^c` and top level `k = c`. This file proves the real inequalities:
every `q ≤ 2x` satisfies `q < 2^{2^{c(c+1)}}`, and
`2^{5c+6} ≤ 2^{26 √ℓ(x)}`, `2^{2^{5c+6}} ≤ exp(exp(26 √ℓ(x)))` for `x ≥ 4`.
The draft uses `b = max(4, 2^{⌈√log(L+2)⌉})` with `k = ⌊log_b L⌋`; the choice
here differs only in constants.
-/

@[expose] public section

namespace Subpower

/-- `ℓ(x) = log₂ log₂ x`. -/
noncomputable def ell (x : ℕ) : ℝ := Real.logb 2 (Real.logb 2 x)

/-- The parameter `c(x) = ⌈√ℓ(x)⌉ + 2`. -/
noncomputable def cOf (x : ℕ) : ℕ := ⌈Real.sqrt (ell x)⌉₊ + 2

theorem two_le_cOf (x : ℕ) : 2 ≤ cOf x := by
  unfold cOf; omega

theorem two_le_logb {x : ℕ} (hx : 4 ≤ x) : 2 ≤ Real.logb 2 x := by
  have hx0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  rw [Real.le_logb_iff_rpow_le (b := 2) (by norm_num) hx0, Real.rpow_two]
  have h4 : (4:ℝ) ≤ x := by exact_mod_cast hx
  have e : (2:ℝ) ^ 2 = 4 := by norm_num
  rw [e]
  exact h4

theorem one_le_ell {x : ℕ} (hx : 4 ≤ x) : 1 ≤ ell x := by
  unfold ell
  have h2 := two_le_logb hx
  have h0 : (0:ℝ) < Real.logb 2 x := by linarith
  rw [Real.le_logb_iff_rpow_le (b := 2) (by norm_num) h0, Real.rpow_one]
  exact h2

theorem logb_eq_rpow_ell {x : ℕ} (hx : 4 ≤ x) : Real.logb 2 x = (2:ℝ) ^ ell x := by
  unfold ell
  have h0 : (0:ℝ) < Real.logb 2 x := by linarith [two_le_logb hx]
  rw [Real.rpow_logb (b := 2) (by norm_num) (by norm_num) h0]

theorem x_eq_rpow {x : ℕ} (hx : 4 ≤ x) : (x : ℝ) = (2:ℝ) ^ Real.logb 2 x := by
  have h0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  rw [Real.rpow_logb (b := 2) (by norm_num) (by norm_num) h0]

theorem cOf_ge (x : ℕ) : Real.sqrt (ell x) + 2 ≤ (cOf x : ℝ) := by
  unfold cOf
  push_cast
  linarith [Nat.le_ceil (Real.sqrt (ell x))]

theorem cOf_lt (x : ℕ) : (cOf x : ℝ) < Real.sqrt (ell x) + 3 := by
  unfold cOf
  push_cast
  linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (ell x))]

/-- Every `q ≤ 2x` is below `2^{2^{c(c+1)}}`, i.e. `log₂ q < b^{k+1}` for `b = 2^c`, `k = c`. -/
theorem q_bound {x : ℕ} (hx : 4 ≤ x) {q : ℕ} (hq : q ≤ 2 * x) :
    q < 2 ^ (2 ^ (cOf x * (cOf x + 1))) := by
  have hℓ := one_le_ell hx
  have hlam := two_le_logb hx
  have hs0 := Real.sqrt_nonneg (ell x)
  have hss : Real.sqrt (ell x) ^ 2 = ell x := Real.sq_sqrt (by linarith)
  have hcge := cOf_ge x
  have hcc : ell x + 2 ≤ ((cOf x * (cOf x + 1) : ℕ) : ℝ) := by
    have hprod := mul_le_mul hcge (show Real.sqrt (ell x) + 3 ≤ (cOf x : ℝ) + 1 by linarith)
      (by linarith) (by linarith)
    push_cast
    nlinarith [hprod, hss, hs0]
  have hM : 4 * Real.logb 2 x ≤ ((2 ^ (cOf x * (cOf x + 1)) : ℕ) : ℝ) := by
    have h1 : (2:ℝ) ^ (ell x + 2) ≤ (2:ℝ) ^ (((cOf x * (cOf x + 1) : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hcc
    rw [Real.rpow_natCast, Real.rpow_add (by norm_num : (0:ℝ) < 2),
      ← logb_eq_rpow_ell hx] at h1
    have e : (2:ℝ) ^ (2:ℝ) = 4 := by rw [Real.rpow_two]; norm_num
    rw [e] at h1
    push_cast
    linarith
  have hq' : (q : ℝ) < ((2 ^ (2 ^ (cOf x * (cOf x + 1))) : ℕ) : ℝ) := by
    have hqx : (q : ℝ) ≤ 2 * x := by exact_mod_cast hq
    rw [x_eq_rpow hx] at hqx
    have e1 : (2:ℝ) * 2 ^ Real.logb 2 x = 2 ^ (Real.logb 2 x + 1) := by
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]; ring
    have h2 : (2:ℝ) ^ (Real.logb 2 x + 1) < 2 ^ (((2 ^ (cOf x * (cOf x + 1)) : ℕ) : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_natCast] at h2
    push_cast
    linarith
  exact_mod_cast hq'

/-- The exponent `2^{5c+6}` is at most `2^{26 √(log₂ log₂ x)}`. -/
theorem U_bound {x : ℕ} (hx : 4 ≤ x) :
    ((2 ^ (5 * cOf x + 6) : ℕ) : ℝ) ≤
      (2:ℝ) ^ ((26:ℝ) * Real.sqrt (Real.logb 2 (Real.logb 2 x))) := by
  have hs1 : 1 ≤ Real.sqrt (ell x) := by
    have h := Real.sqrt_le_sqrt (one_le_ell hx)
    rwa [Real.sqrt_one] at h
  have hc := cOf_lt x
  have h : ((5 * cOf x + 6 : ℕ) : ℝ) ≤ 26 * Real.sqrt (ell x) := by
    push_cast; linarith
  have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h
  rw [Real.rpow_natCast] at h2
  push_cast
  exact h2

/-- The step `2^{2^{5c+6}}` is at most `exp(exp(26 √(log₂ log₂ x)))`. -/
theorem M_bound {x : ℕ} (hx : 4 ≤ x) :
    ((2 ^ (2 ^ (5 * cOf x + 6)) : ℕ) : ℝ) ≤
      Real.exp (Real.exp ((26:ℝ) * Real.sqrt (Real.logb 2 (Real.logb 2 x)))) := by
  have hU := U_bound hx
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (26:ℝ) * Real.sqrt (Real.logb 2 (Real.logb 2 x)) := ⟨_, rfl⟩
  rw [← hz] at hU ⊢
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  have h2z : (2:ℝ) ^ z ≤ Real.exp z := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hl : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_right hl hz0
    linarith
  have hUe : ((2 ^ (5 * cOf x + 6) : ℕ) : ℝ) ≤ Real.exp z := hU.trans h2z
  have h2e : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  calc ((2 ^ (2 ^ (5 * cOf x + 6)) : ℕ) : ℝ) = (2:ℝ) ^ (2 ^ (5 * cOf x + 6)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (Real.exp 1) ^ (2 ^ (5 * cOf x + 6)) := pow_le_pow_left₀ (by norm_num) h2e _
    _ = Real.exp ((2 ^ (5 * cOf x + 6) : ℕ) : ℝ) := Real.exp_one_pow _
    _ ≤ Real.exp (Real.exp z) := Real.exp_le_exp.mpr hUe

end Subpower
