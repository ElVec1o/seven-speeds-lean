import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P149.Top
/-
# K7B.P149.Clean: `CleanPrime7 149 Rl149`, from the kernel-checked generated modules at p = 149

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P149`
(`n149 = 74`, `W149 = 75`, `M149 = 2^75`, `T149`, reps `Rl149` (37 reps), dilation certificates `Dl149`,
sub-roots `Lg149` (265), split depth m = 4, d = 2).  Hypotheses used: `tabT149` (table check),
`hL149` (the sub-root DFS theorems), `top149` (top assembly).
Non-vacuity at p = 149: `Env8` holds (`env149`), the set `{1,..,7}` is a closed hitting set mod 149
(`hit8_149`, so `CleanPrime7 149 R` is not trivially true), and consequently `CleanPrime7 149 []` is false
(`not_clean7_149_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_149 : CleanPrime7 149 Rl149 :=
  chk7_sound_split 149 n149 T149 M149 W149 Rl149 Dl149 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT149 4 2 rfl Lg149 hL149 top149

/-- the hypotheses of the soundness chain are satisfied at p = 149. -/
theorem env149 : Env8 149 n149 T149 M149 W149 :=
  env8_of_tabOK 149 n149 T149 M149 W149 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT149

theorem hit8_nat149 : ∀ b ∈ List.range 149, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 149) (149 - (r * b) % 149) ≤ 149 := by decide +kernel

theorem hit8_149 : Hit8 149 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 149 := ⟨(a % 149).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 149 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat149 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 149 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((149 : ℕ) : ℤ) = (((r * b) % 149 : ℕ) : ℤ) := by
      rw [show ((149 : ℕ) : ℤ) = 149 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 149 < 149 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 149 = X at h hlt ⊢
    omega

theorem not_clean7_149_nil : ¬ CleanPrime7 149 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_149
  simp at hj

/-- end to end at p = 149: seven speeds with `ML <= 1/8`, none divisible by 149, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_149`). -/
theorem label7_149 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((149 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl149.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((149 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((149 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl149.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 149 (by norm_num) (by norm_num) Rl149 repsOK149 cleanPrime7_149 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_149
#print axioms K7B.env149
#print axioms K7B.hit8_149
#print axioms K7B.not_clean7_149_nil
#print axioms K7B.label7_149
