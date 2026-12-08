import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P101.Top
/-
# K7B.P101.Clean: `CleanPrime7 101 Rl101`, from the kernel-checked generated modules at p = 101

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P101`
(`n101 = 50`, `W101 = 51`, `M101 = 2^51`, `T101`, reps `Rl101` (133 reps), dilation certificates `Dl101`,
sub-roots `Lg101` (12), split depth m = 5, d = 1).  Hypotheses used: `tabT101` (table check),
`hL101` (the sub-root DFS theorems), `top101` (top assembly).
Non-vacuity at p = 101: `Env8` holds (`env101`), the set `{1,..,7}` is a closed hitting set mod 101
(`hit8_101`, so `CleanPrime7 101 R` is not trivially true), and consequently `CleanPrime7 101 []` is false
(`not_clean7_101_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_101 : CleanPrime7 101 Rl101 :=
  chk7_sound_split 101 n101 T101 M101 W101 Rl101 Dl101 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT101 5 1 rfl Lg101 hL101 top101

/-- the hypotheses of the soundness chain are satisfied at p = 101. -/
theorem env101 : Env8 101 n101 T101 M101 W101 :=
  env8_of_tabOK 101 n101 T101 M101 W101 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT101

theorem hit8_nat101 : ∀ b ∈ List.range 101, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 101) (101 - (r * b) % 101) ≤ 101 := by decide +kernel

theorem hit8_101 : Hit8 101 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 101 := ⟨(a % 101).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 101 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat101 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 101 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((101 : ℕ) : ℤ) = (((r * b) % 101 : ℕ) : ℤ) := by
      rw [show ((101 : ℕ) : ℤ) = 101 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 101 < 101 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 101 = X at h hlt ⊢
    omega

theorem not_clean7_101_nil : ¬ CleanPrime7 101 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_101
  simp at hj

/-- end to end at p = 101: seven speeds with `ML <= 1/8`, none divisible by 101, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_101`). -/
theorem label7_101 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((101 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl101.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((101 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((101 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl101.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 101 (by norm_num) (by norm_num) Rl101 repsOK101 cleanPrime7_101 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_101
#print axioms K7B.env101
#print axioms K7B.hit8_101
#print axioms K7B.not_clean7_101_nil
#print axioms K7B.label7_101
