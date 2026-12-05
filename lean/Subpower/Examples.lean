module

public import Subpower.Statement

/-!
# Non-vacuity instances

`3 ∈ C_8` from `2 = 2 · 1 ∈ C_2` and `1 ∈ C_2` by Lemma `sum` (`2 · 2² = 8`), and
the transfer gives a Hadamard matrix of order `24 = 8 · 3`. Both use only the
pinned statements of `Subpower.Statement`.
-/

@[expose] public section

namespace Subpower

theorem three_mem_eight : InC 8 3 :=
  sum_mem (e := 1) le_rfl (double_mem le_rfl (one_mem 1)) (one_mem 1)

theorem hadamardOrder_24 : HadamardOrder 24 :=
  hadamardOrder_of_mem (by norm_num) three_mem_eight

end Subpower
