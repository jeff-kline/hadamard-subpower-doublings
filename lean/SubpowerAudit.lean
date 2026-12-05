import Subpower
open Subpower
-- Pin the main statement against an independent restatement of the draft's Theorem 1.
example : SubpowerBound ↔
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ m : ℕ, N ≤ m → Odd m →
      ∃ t : ℕ, HadamardOrder (2 ^ t * m) ∧
        (t : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 (Real.logb 2 m))) := Iff.rfl
#print axioms Subpower.subpowerBound
#print axioms Subpower.one_mem
#print axioms Subpower.double_mem
#print axioms Subpower.promote_mem
#print axioms Subpower.sum_mem
#print axioms Subpower.prod_mem
#print axioms Subpower.prod_mem_of_pos
#print axioms Subpower.prod_mem_counterexample
#print axioms Subpower.hadamardOrder_of_mem
#print axioms Subpower.three_mem_eight
#print axioms Subpower.hadamardOrder_24
#print axioms Subpower.tau_bound
#print axioms Subpower.gap_bound
#print axioms Subpower.subpowerBound_explicit
#print axioms Subpower.tau_bound_explicit
#print axioms Subpower.gap_bound_explicit
#print axioms Subpower.approxAt_all
#print axioms Subpower.approx_nat
#print axioms Subpower.tree_mem
#print axioms Subpower.rep
#print axioms Subpower.hadamard_of_c
#print axioms Subpower.q_bound
#print axioms Subpower.U_bound
#print axioms Subpower.M_bound
#print axioms Subpower.uniform_exponent
