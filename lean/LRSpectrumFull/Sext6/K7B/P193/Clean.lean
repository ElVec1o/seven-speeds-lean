import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P193.Top
/-
# K7B.P193.Clean: `CleanPrime7 193 Rl193`, from the kernel-checked generated modules at p = 193

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P193`
(`n193 = 96`, `W193 = 97`, `M193 = 2^97`, `T193`, reps `Rl193` (33 reps), dilation certificates `Dl193`,
sub-roots `Lg193` (463), split depth m = 4, d = 2).  Hypotheses used: `tabT193` (table check),
`hL193` (the sub-root DFS theorems), `top193` (top assembly).
Non-vacuity at p = 193: `Env8` holds (`env193`), the set `{1,..,7}` is a closed hitting set mod 193
(`hit8_193`, so `CleanPrime7 193 R` is not trivially true), and consequently `CleanPrime7 193 []` is false
(`not_clean7_193_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_193 : CleanPrime7 193 Rl193 :=
  chk7_sound_split 193 n193 T193 M193 W193 Rl193 Dl193 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT193 4 2 rfl Lg193 hL193 top193

/-- the hypotheses of the soundness chain are satisfied at p = 193. -/
theorem env193 : Env8 193 n193 T193 M193 W193 :=
  env8_of_tabOK 193 n193 T193 M193 W193 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT193

theorem hit8_nat193 : ∀ b ∈ List.range 193, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 193) (193 - (r * b) % 193) ≤ 193 := by decide +kernel

theorem hit8_193 : Hit8 193 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 193 := ⟨(a % 193).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 193 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat193 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 193 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((193 : ℕ) : ℤ) = (((r * b) % 193 : ℕ) : ℤ) := by
      rw [show ((193 : ℕ) : ℤ) = 193 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 193 < 193 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 193 = X at h hlt ⊢
    omega

theorem not_clean7_193_nil : ¬ CleanPrime7 193 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_193
  simp at hj

/-- end to end at p = 193: seven speeds with `ML <= 1/8`, none divisible by 193, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_193`). -/
theorem label7_193 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((193 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl193.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((193 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((193 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl193.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 193 (by norm_num) (by norm_num) Rl193 repsOK193 cleanPrime7_193 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_193
#print axioms K7B.env193
#print axioms K7B.hit8_193
#print axioms K7B.not_clean7_193_nil
#print axioms K7B.label7_193
