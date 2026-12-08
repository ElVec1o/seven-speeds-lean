import LRSpectrumFull.Sext6.Dilation
import LRSpectrumFull.Sext6.Statement
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat

/-
# Sext7.Reduce: reduction to primitive vectors and permutation invariance, for any number of speeds

Generalises `Sext6.gcd_reduce` / `Sext6.ML_reduce` (Box.lean, `Fin 6`, injective) to `Fin (k + 1)`
and drops the injectivity hypothesis.
* `gcd_reduce_gen` : a positive vector is `g` times a positive primitive vector.
* `ML_reduce_gen`  : `ML v' = ML v` when `v = g v'`, `g > 0` (equality, from `Sext6.ML_smul`).
* `gap_perm_gen`, `ML_perm_gen` : `ML (v ∘ σ) = ML v` for a permutation `σ` of the coordinates.
* `prim_comp_perm` : primitivity is invariant under a permutation of the coordinates.
-/
namespace LRSpectrumFull
namespace Sext7

theorem gcd_reduce_gen {k : ℕ} (v : Fin (k + 1) → ℤ) (hpos : ∀ i, 0 < v i) :
    ∃ (g : ℤ) (v' : Fin (k + 1) → ℤ), 0 < g ∧ (∀ i, v i = g * v' i) ∧ (∀ i, 0 < v' i) ∧
      Sext6.Primitive v' := by
  set g : ℕ := Finset.univ.gcd (fun i => (v i).natAbs) with hg
  have hgdvd : ∀ i, (g : ℤ) ∣ v i := by
    intro i
    apply Int.ofNat_dvd_left.mpr
    exact Finset.gcd_dvd (Finset.mem_univ i)
  have hgpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · exfalso
      have := hgdvd 0
      rw [h0] at this
      have := zero_dvd_iff.mp (by simpa using this)
      have := hpos 0
      omega
    · exact h0
  have hgz : (0 : ℤ) < g := by exact_mod_cast hgpos
  choose v' hv' using hgdvd
  have hpos' : ∀ i, 0 < v' i := by
    intro i
    by_contra h
    push_neg at h
    have h1 : (g : ℤ) * v' i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hgz.le h
    have := hpos i
    rw [hv' i] at this
    linarith
  have hprim' : Sext6.Primitive v' := by
    intro d hd
    have hd0 : d ≠ 0 := by
      rintro rfl
      have := hd 0
      have := zero_dvd_iff.mp (by simpa using this)
      have := hpos' 0
      omega
    have hdg : d * g ∣ g := by
      have : ∀ i ∈ Finset.univ, d * g ∣ (fun i => (v i).natAbs) i := by
        intro i _
        obtain ⟨c, hc⟩ := hd i
        apply Int.ofNat_dvd_left.mp
        refine ⟨c, ?_⟩
        push_cast
        rw [hv' i, hc]; ring
      exact Finset.dvd_gcd this
    have := Nat.le_of_dvd hgpos hdg
    have h1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    nlinarith
  exact ⟨g, v', hgz, hv', hpos', hprim'⟩

/-- `ML v' = ML v` when `v = g v'` with `g > 0`. -/
theorem ML_reduce_gen {k : ℕ} (g : ℤ) (hg : 0 < g) (v v' : Fin (k + 1) → ℤ)
    (hv : ∀ i, v i = g * v' i) : ML v' = ML v := by
  have hvg : (fun i => g * v' i) = v := funext (fun i => (hv i).symm)
  have h := Sext6.ML_smul g hg.ne' v'
  rw [hvg] at h
  exact h.symm

theorem gap_perm_gen {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (v : Fin (k + 1) → ℤ) (t : ℝ) :
    gap (fun i => v (σ i)) t = gap v t := by
  apply le_antisymm
  · apply le_gap v t
    intro i
    simpa using gap_le (fun i => v (σ i)) t (σ.symm i)
  · apply le_gap (fun i => v (σ i)) t
    intro i
    exact gap_le v t (σ i)

/-- Permutation invariance of `ML`. -/
theorem ML_perm_gen {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (v : Fin (k + 1) → ℤ) :
    ML (fun i => v (σ i)) = ML v := by
  have h : gap (fun i => v (σ i)) = gap v := funext (gap_perm_gen σ v)
  simp only [ML, h]

/-- Primitivity is invariant under a permutation of the coordinates. -/
theorem prim_comp_perm {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) {v : Fin (k + 1) → ℤ}
    (h : Sext6.Primitive v) : Sext6.Primitive (fun j => v (σ j)) := by
  intro d hd
  apply h d
  intro i
  simpa using hd (σ.symm i)

end Sext7
end LRSpectrumFull
