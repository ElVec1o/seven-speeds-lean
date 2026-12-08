import LRSpectrumFull.Sext7.Assembly
import LRSpectrumFull.Sext7.TierA127

/-
# Sext7.NonVac8: non-vacuity of the assembly at the single prime `127`

`tierA7_127 : TierA7 127` is kernel-certified, so `ResidueData7 [127]` holds.  The hypotheses of
`TheoremA7prim_of` for `P = [127]` are therefore all satisfied EXCEPT the count `28^42 < 420 * P.prod`,
which FAILS for `[127]` (`hcnt_fails_127`: `420 * 127 = 53,340 < 28^42`).  Consequently
`theoremA7prim_127_of_cnt` below is a typechecked instance whose last hypothesis is false; it is NOT a proof of
Theorem A7.  The content actually available at one prime is `partial127`: a primitive positive `v` with
`ML v <= 1/8` and `127` dividing no speed is a permutation of a shape (hypothesis `Sext6.LRC 6` only).
-/
namespace LRSpectrumFull
namespace Sext7

theorem residueData7_127 : ResidueData7 [127] := by
  intro p hp
  have h : p = 127 := by simpa using hp
  subst h
  exact ⟨by norm_num, by norm_num, tierA7_127⟩

theorem nodup_127 : ([127] : List ℕ).Nodup := by decide

/-- the count hypothesis FAILS for `[127]` (do not read `theoremA7prim_127_of_cnt` as a theorem about all `v`). -/
theorem hcnt_fails_127 : ¬ ((28 : ℕ) ^ 42 < 420 * ([127] : List ℕ).prod) := by decide +kernel

/-- the assembly typechecks with `ResidueData7 [127]`; its remaining hypothesis `hcnt` is false (`hcnt_fails_127`). -/
theorem theoremA7prim_127_of_cnt (hL : Sext6.LRC 6) (hcnt : (28 : ℕ) ^ 42 < 420 * ([127] : List ℕ).prod) :
    TheoremA7prim :=
  TheoremA7prim_of hL [127] residueData7_127 nodup_127 hcnt

/-- what the assembly gives at the single prime `127`: no height bound and no count are needed. -/
theorem partial127 (hL : Sext6.LRC 6) (v : Fin 7 → ℤ) (hpos : ∀ i, 0 < v i) (hprim : Sext6.Primitive v)
    (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((127 : ℕ) : ℤ) ∣ v i) :
    ∃ x ∈ shapes7, ∃ σ : Equiv.Perm (Fin 7), ∀ j, v (σ j) = x.getD j 0 :=
  theoremA7prim_at_prime hL 127 (by norm_num) tierA7_127 v hpos hprim hML hnd

end Sext7
end LRSpectrumFull
