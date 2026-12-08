import LRSpectrumFull.Sext7.TierA

/-
# Sext7.Statement: the statement of Theorem A7 (tight seven speeds) and the residue-data predicate

`shapes7` and `TierA7` live in `Sext7.TierA`.

* `TheoremA7prim` : primitive form (what the certificates prove).  A positive primitive `v : Fin 7 -> Z` with
  `ML v <= 1/8` is a permutation of one of the three shapes: there are `x` in `shapes7` and a permutation
  `sigma` of `Fin 7` with `v (sigma j) = x_j` for every `j`.  No injectivity hypothesis (the shapes have
  distinct entries, so injectivity is a consequence).
* `TheoremA7` : dilation form, matching `Sext6.TheoremA` up to the shape list: every positive `v` with
  `ML v <= 1/8` is `c` times a permutation of a shape, `c > 0`.
* `ResidueData7 P` : every `p` in `P` is a prime `>= 61` with the modular statement `TierA7 p`.
-/
namespace LRSpectrumFull
namespace Sext7

/-- Primitive form of Theorem A7 (no injectivity hypothesis). -/
def TheoremA7prim : Prop :=
  ∀ v : Fin 7 → ℤ, (∀ i, 0 < v i) → Sext6.Primitive v → ML v ≤ 1 / 8 →
    ∃ x ∈ shapes7, ∃ σ : Equiv.Perm (Fin 7), ∀ j, v (σ j) = x.getD j 0

/-- Dilation form of Theorem A7. -/
def TheoremA7 : Prop :=
  ∀ v : Fin 7 → ℤ, (∀ i, 0 < v i) → ML v ≤ 1 / 8 →
    ∃ c : ℤ, ∃ x ∈ shapes7, ∃ σ : Equiv.Perm (Fin 7), 0 < c ∧ ∀ j, v (σ j) = c * x.getD j 0

/-- Residue data for a list of primes: each is a prime `>= 61` and satisfies the tier-A modular statement. -/
def ResidueData7 (P : List ℕ) : Prop := ∀ p ∈ P, p.Prime ∧ 61 ≤ p ∧ TierA7 p

/-- Fidelity facts on the shape list: three shapes, each of length 7 with pairwise distinct entries, containing `1`
at index `0`, all entries in `[1, 13]`. -/
theorem shapes7_props (x : List ℤ) (hx : x ∈ shapes7) :
    x.length = 7 ∧ x.Nodup ∧ x.getD 0 0 = 1 ∧ ∀ j : Fin 7, 0 < x.getD j 0 ∧ x.getD j 0 ≤ 13 := by
  simp only [shapes7, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide⟩

theorem shapes7_length : shapes7.length = 3 := by decide

end Sext7
end LRSpectrumFull
