import LRSpectrumFull.Sext7.Assembly
import LRSpectrumFull.Sext7.NonVac8
import LRSpectrumFull.Sext6.Gen.LRC6

/-
`theoremA7_cond`: the classification assuming the per-prime statements for the 27 primes (discharged in
`Sext7.Discharge7`, used in `Sext7.Final7b`).  `theoremA7_partial127`: the single-prime case `p = 127`.
-/
namespace LRSpectrumFull
namespace Sext7

/-- Theorem A7 (dilation form) from the residue data for the 27 primes `P27`; `LRC 6` is supplied. -/
theorem theoremA7_cond (hP27 : ResidueData7 P27) : TheoremA7 :=
  theoremA7_of_residue Sext6.LRC6_sext P27 hP27 P27_nodup count_P27

/-- the primitive form from the same hypothesis. -/
theorem theoremA7prim_cond (hP27 : ResidueData7 P27) : TheoremA7prim :=
  TheoremA7prim_of Sext6.LRC6_sext P27 hP27 P27_nodup count_P27

/-- UNCONDITIONAL partial statement at the single prime `127`. -/
theorem theoremA7_partial127 (v : Fin 7 → ℤ) (hpos : ∀ i, 0 < v i) (hprim : Sext6.Primitive v)
    (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((127 : ℕ) : ℤ) ∣ v i) :
    ∃ x ∈ shapes7, ∃ σ : Equiv.Perm (Fin 7), ∀ j, v (σ j) = x.getD j 0 :=
  partial127 Sext6.LRC6_sext v hpos hprim hML hnd

end Sext7
end LRSpectrumFull
