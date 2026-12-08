import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P233.Top
/-
# K7B.P233.Clean: `CleanPrime7 233 Rl233`, from the kernel-checked generated modules at p = 233

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P233`
(`n233 = 116`, `W233 = 117`, `M233 = 2^117`, `T233`, reps `Rl233` (14 reps), dilation certificates `Dl233`,
sub-roots `Lg233` (683), split depth m = 4, d = 2).  Hypotheses used: `tabT233` (table check),
`hL233` (the sub-root DFS theorems), `top233` (top assembly).
Non-vacuity at p = 233: `Env8` holds (`env233`), the set `{1,..,7}` is a closed hitting set mod 233
(`hit8_233`, so `CleanPrime7 233 R` is not trivially true), and consequently `CleanPrime7 233 []` is false
(`not_clean7_233_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_233 : CleanPrime7 233 Rl233 :=
  chk7_sound_split 233 n233 T233 M233 W233 Rl233 Dl233 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT233 4 2 rfl Lg233 hL233 top233

/-- the hypotheses of the soundness chain are satisfied at p = 233. -/
theorem env233 : Env8 233 n233 T233 M233 W233 :=
  env8_of_tabOK 233 n233 T233 M233 W233 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT233

theorem hit8_nat233 : ∀ b ∈ List.range 233, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 233) (233 - (r * b) % 233) ≤ 233 := by decide +kernel

theorem hit8_233 : Hit8 233 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 233 := ⟨(a % 233).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 233 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat233 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 233 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((233 : ℕ) : ℤ) = (((r * b) % 233 : ℕ) : ℤ) := by
      rw [show ((233 : ℕ) : ℤ) = 233 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 233 < 233 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 233 = X at h hlt ⊢
    omega

theorem not_clean7_233_nil : ¬ CleanPrime7 233 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_233
  simp at hj

/-- end to end at p = 233: seven speeds with `ML <= 1/8`, none divisible by 233, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_233`). -/
theorem label7_233 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((233 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl233.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((233 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((233 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl233.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 233 (by norm_num) (by norm_num) Rl233 repsOK233 cleanPrime7_233 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_233
#print axioms K7B.env233
#print axioms K7B.hit8_233
#print axioms K7B.not_clean7_233_nil
#print axioms K7B.label7_233
