import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P223.Top
/-
# K7B.P223.Clean: `CleanPrime7 223 Rl223`, from the kernel-checked generated modules at p = 223

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P223`
(`n223 = 111`, `W223 = 112`, `M223 = 2^112`, `T223`, reps `Rl223` (5 reps), dilation certificates `Dl223`,
sub-roots `Lg223` (546), split depth m = 4, d = 2).  Hypotheses used: `tabT223` (table check),
`hL223` (the sub-root DFS theorems), `top223` (top assembly).
Non-vacuity at p = 223: `Env8` holds (`env223`), the set `{1,..,7}` is a closed hitting set mod 223
(`hit8_223`, so `CleanPrime7 223 R` is not trivially true), and consequently `CleanPrime7 223 []` is false
(`not_clean7_223_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_223 : CleanPrime7 223 Rl223 :=
  chk7_sound_split 223 n223 T223 M223 W223 Rl223 Dl223 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT223 4 2 rfl Lg223 hL223 top223

/-- the hypotheses of the soundness chain are satisfied at p = 223. -/
theorem env223 : Env8 223 n223 T223 M223 W223 :=
  env8_of_tabOK 223 n223 T223 M223 W223 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT223

theorem hit8_nat223 : ∀ b ∈ List.range 223, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 223) (223 - (r * b) % 223) ≤ 223 := by decide +kernel

theorem hit8_223 : Hit8 223 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 223 := ⟨(a % 223).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 223 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat223 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 223 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((223 : ℕ) : ℤ) = (((r * b) % 223 : ℕ) : ℤ) := by
      rw [show ((223 : ℕ) : ℤ) = 223 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 223 < 223 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 223 = X at h hlt ⊢
    omega

theorem not_clean7_223_nil : ¬ CleanPrime7 223 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_223
  simp at hj

/-- end to end at p = 223: seven speeds with `ML <= 1/8`, none divisible by 223, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_223`). -/
theorem label7_223 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((223 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl223.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((223 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((223 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl223.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 223 (by norm_num) (by norm_num) Rl223 repsOK223 cleanPrime7_223 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_223
#print axioms K7B.env223
#print axioms K7B.hit8_223
#print axioms K7B.not_clean7_223_nil
#print axioms K7B.label7_223
