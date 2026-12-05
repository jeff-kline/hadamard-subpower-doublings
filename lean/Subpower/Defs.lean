module

public import Subpower.Basic
public import Mathlib

/-!
# Definitions: aperiodic correlation, square binary codes, `C_D`

Moved verbatim from `Subpower.Statement` so that proofs in `Subpower.Work` can
use them; `Subpower.Statement` imports this file and keeps every theorem
statement unchanged.
-/

@[expose] public section

namespace Subpower

/-- Aperiodic correlation of two length-`n` sequences at integer lag `s`:
`∑_t a(t+s) b(t)`, entries outside `[0, n)` counting as zero. This is the
coefficient of `z^s` in `a(z) b(z⁻¹)`. -/
def corr {n : ℕ} (a b : Fin n → ℤ) (s : ℤ) : ℤ :=
  ∑ u : Fin n, ∑ t : Fin n,
    if ((u : ℕ) : ℤ) = ((t : ℕ) : ℤ) + s then a u * b t else 0

/-- A witness that `n ∈ C_D` (draft §2): a `D × D` matrix `U(z) = ∑_{j<n} U_j z^j`
whose coefficients `U_j` are sign matrices and which satisfies `U U^* = D n I`.
Entry `(i, j)` of `U U^*` has `z^s` coefficient `∑_k corr (U i k) (U j k) s`. -/
structure SquareCode (D n : ℕ) where
  U : Fin D → Fin D → Fin n → ℤ
  sign : ∀ i k t, U i k t = 1 ∨ U i k t = -1
  gram : ∀ (i j : Fin D) (s : ℤ),
    ∑ k : Fin D, corr (U i k) (U j k) s = if i = j ∧ s = 0 then (D : ℤ) * n else 0

/-- The draft's `C_D`: positive lengths of square binary codes of width `D`. -/
def InC (D n : ℕ) : Prop := 0 < n ∧ Nonempty (SquareCode D n)

end Subpower
