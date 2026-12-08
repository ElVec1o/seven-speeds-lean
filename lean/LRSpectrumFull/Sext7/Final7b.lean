import LRSpectrumFull.Sext7.Final7
import LRSpectrumFull.Sext7.Discharge7
import LRSpectrumFull.Sext7.Converse7

/-
Main theorems, seven positive integer speeds (repetitions allowed):

* `theoremA7_unconditional`: if `ML v <= 1/8` then `v` is a positive integer multiple of a permutation of
  `(1,2,3,4,5,6,7)`, `(1,2,3,4,5,7,12)` or `(1,4,5,6,7,11,13)`;
* `theoremA7prim_unconditional`: the primitive form;
* `theoremA7_iff_unconditional`: the equivalence;
* `ML_shapes7_eq_unconditional`: each of the three has `ML = 1/8`.

The mathematical statement is not claimed as new; see the README for the earlier announcements.
-/
namespace LRSpectrumFull
namespace Sext7

theorem theoremA7_unconditional : TheoremA7 := theoremA7_cond residueData7_P27

theorem theoremA7prim_unconditional : TheoremA7prim := theoremA7prim_cond residueData7_P27

theorem theoremA7_iff_unconditional (v : Fin 7 → ℤ) (hpos : ∀ i, 0 < v i) :
    ML v ≤ 1 / 8 ↔
      ∃ c : ℤ, ∃ x ∈ shapes7, ∃ σ : Equiv.Perm (Fin 7), 0 < c ∧ ∀ j, v (σ j) = c * x.getD j 0 :=
  theoremA7_iff_of theoremA7_unconditional v hpos

theorem ML_shapes7_eq_unconditional : ∀ x ∈ shapes7, ML (shapeVec x) = 1 / 8 := ML_shape_eq

end Sext7
end LRSpectrumFull

#print axioms LRSpectrumFull.Sext7.theoremA7_unconditional
#print axioms LRSpectrumFull.Sext7.theoremA7prim_unconditional
#print axioms LRSpectrumFull.Sext7.theoremA7_iff_unconditional
#print axioms LRSpectrumFull.Sext7.ML_shapes7_eq_unconditional
