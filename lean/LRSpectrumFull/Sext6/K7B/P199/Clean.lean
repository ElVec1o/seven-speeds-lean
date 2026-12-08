import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P199.Top
/-
# K7B.P199.Clean: `CleanPrime7 199 Rl199`, from the kernel-checked generated modules at p = 199

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P199`
(`n199 = 99`, `W199 = 100`, `M199 = 2^100`, `T199`, reps `Rl199` (5 reps), dilation certificates `Dl199`,
sub-roots `Lg199` (445), split depth m = 4, d = 2).  Hypotheses used: `tabT199` (table check),
`hL199` (the sub-root DFS theorems), `top199` (top assembly).
Non-vacuity at p = 199: `Env8` holds (`env199`), the set `{1,..,7}` is a closed hitting set mod 199
(`hit8_199`, so `CleanPrime7 199 R` is not trivially true), and consequently `CleanPrime7 199 []` is false
(`not_clean7_199_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_199 : CleanPrime7 199 Rl199 :=
  chk7_sound_split 199 n199 T199 M199 W199 Rl199 Dl199 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT199 4 2 rfl Lg199 hL199 top199

/-- the hypotheses of the soundness chain are satisfied at p = 199. -/
theorem env199 : Env8 199 n199 T199 M199 W199 :=
  env8_of_tabOK 199 n199 T199 M199 W199 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT199

theorem hit8_nat199 : ∀ b ∈ List.range 199, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 199) (199 - (r * b) % 199) ≤ 199 := by decide +kernel

theorem hit8_199 : Hit8 199 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 199 := ⟨(a % 199).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 199 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat199 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 199 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((199 : ℕ) : ℤ) = (((r * b) % 199 : ℕ) : ℤ) := by
      rw [show ((199 : ℕ) : ℤ) = 199 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 199 < 199 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 199 = X at h hlt ⊢
    omega

theorem not_clean7_199_nil : ¬ CleanPrime7 199 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_199
  simp at hj

/-- end to end at p = 199: seven speeds with `ML <= 1/8`, none divisible by 199, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_199`). -/
theorem label7_199 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((199 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl199.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((199 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((199 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl199.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 199 (by norm_num) (by norm_num) Rl199 repsOK199 cleanPrime7_199 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_199
#print axioms K7B.env199
#print axioms K7B.hit8_199
#print axioms K7B.not_clean7_199_nil
#print axioms K7B.label7_199
