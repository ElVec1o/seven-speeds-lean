import LRSpectrumFull.Sext7.Statement
import LRSpectrumFull.Sext7.Reduce
import LRSpectrumFull.Sext7.Lift
import LRSpectrumFull.Sext7.Count
import LRSpectrumFull.Sext6.Gen.Height

/-
# Sext7.Assembly: Theorem A7 (tier A) from `LRC 6` and residue data

Hypotheses of the assembly: `Sext6.LRC 6` (as the hypothesis `hL`, so this module does not import `Gen.LRC6`), and
`ResidueData7 P` for a list `P` of distinct primes with `28^42 < 420 * P.prod`.

Chain:
1. `Sext6.heightBound28_of_LRC6`: a primitive positive `v` with `ML v <= 1/8` has all entries `<= 28^6`.
2. `exists_good_prime` (Count): some `p` in `P` divides no speed.
3. `TierA7 p`: a shape `x`, a permutation `sigma`, signs `eps` and a multiplier `beta` with
   `6 p | beta * v (sigma j) - eps_j * x_j`.
4. `lift_six_p` (Lift, `Mod = 6 p`, `p >= 61`, entries of the shape in `[1, 13]`, `x_0 = 1`): `v (sigma j) = x_j`.
Then `TheoremA7_of_prim` obtains the dilation form from the primitive form (`gcd_reduce_gen`, `ML_reduce_gen`).

* `theoremA7prim_at_prime` : steps 3-4 at one prime `p` that divides no speed (no height, no count).
* `TheoremA7prim_of`, `TheoremA7_of_prim`.
* `theoremA7_of_residue` : the two combined.
-/
namespace LRSpectrumFull
namespace Sext7

/-- steps 3 and 4: at one prime `p >= 61` with `TierA7 p` that divides no speed. -/
theorem theoremA7prim_at_prime (hL : Sext6.LRC 6) (p : ℕ) (hp61 : 61 ≤ p) (hT : TierA7 p)
    (v : Fin 7 → ℤ) (hpos : ∀ i, 0 < v i) (hprim : Sext6.Primitive v) (hML : ML v ≤ 1 / 8)
    (hnd : ∀ i, ¬ (p : ℤ) ∣ v i) :
    ∃ x ∈ shapes7, ∃ σ : Equiv.Perm (Fin 7), ∀ j, v (σ j) = x.getD j 0 := by
  obtain ⟨x, hx, σ, ε, β, hε, hβ⟩ := hT v hprim hML hnd
  obtain ⟨-, -, h0, hb⟩ := shapes7_props x hx
  refine ⟨x, hx, σ, ?_⟩
  exact lift_six_p hL v hpos hprim hML (fun j : Fin 7 => x.getD j 0)
    (fun j => (hb j).1) (fun j => (hb j).2) 0 h0 σ ε hε p hp61 β hβ

theorem TheoremA7prim_of (hL : Sext6.LRC 6) (P : List ℕ) (hP : ResidueData7 P) (hnd : P.Nodup)
    (hcnt : (28 : ℕ) ^ 42 < 420 * P.prod) : TheoremA7prim := by
  intro v hpos hprim hML
  have hbox : ∀ i, v i ≤ 28 ^ 6 := Sext6.heightBound28_of_LRC6 hL v hpos hprim hML
  have hP' : ∀ p ∈ P, p.Prime ∧ 7 < p := fun p hp => ⟨(hP p hp).1, by have := (hP p hp).2.1; omega⟩
  obtain ⟨p, hpP, hpnd⟩ := exists_good_prime P hP' hnd hcnt v hpos hbox hML
  obtain ⟨-, hp61, hT⟩ := hP p hpP
  exact theoremA7prim_at_prime hL p hp61 hT v hpos hprim hML hpnd

theorem TheoremA7_of_prim (h : TheoremA7prim) : TheoremA7 := by
  intro v hpos hML
  obtain ⟨g, v', hg, hv, hpos', hprim'⟩ := gcd_reduce_gen v hpos
  have hML' : ML v' ≤ 1 / 8 := by rw [ML_reduce_gen g hg v v' hv]; exact hML
  obtain ⟨x, hx, σ, hσ⟩ := h v' hpos' hprim' hML'
  exact ⟨g, x, hx, σ, hg, fun j => by rw [hv (σ j), hσ j]⟩

theorem theoremA7_of_residue (hL : Sext6.LRC 6) (P : List ℕ) (hP : ResidueData7 P) (hnd : P.Nodup)
    (hcnt : (28 : ℕ) ^ 42 < 420 * P.prod) : TheoremA7 :=
  TheoremA7_of_prim (TheoremA7prim_of hL P hP hnd hcnt)

end Sext7
end LRSpectrumFull
