import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P157.Top
/-
# K7B.P157.Clean: `CleanPrime7 157 Rl157`, from the kernel-checked generated modules at p = 157

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P157`
(`n157 = 78`, `W157 = 79`, `M157 = 2^79`, `T157`, reps `Rl157` (32 reps), dilation certificates `Dl157`,
sub-roots `Lg157` (297), split depth m = 4, d = 2).  Hypotheses used: `tabT157` (table check),
`hL157` (the sub-root DFS theorems), `top157` (top assembly).
Non-vacuity at p = 157: `Env8` holds (`env157`), the set `{1,..,7}` is a closed hitting set mod 157
(`hit8_157`, so `CleanPrime7 157 R` is not trivially true), and consequently `CleanPrime7 157 []` is false
(`not_clean7_157_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_157 : CleanPrime7 157 Rl157 :=
  chk7_sound_split 157 n157 T157 M157 W157 Rl157 Dl157 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT157 4 2 rfl Lg157 hL157 top157

/-- the hypotheses of the soundness chain are satisfied at p = 157. -/
theorem env157 : Env8 157 n157 T157 M157 W157 :=
  env8_of_tabOK 157 n157 T157 M157 W157 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT157

theorem hit8_nat157 : ∀ b ∈ List.range 157, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 157) (157 - (r * b) % 157) ≤ 157 := by decide +kernel

theorem hit8_157 : Hit8 157 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 157 := ⟨(a % 157).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 157 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat157 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 157 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((157 : ℕ) : ℤ) = (((r * b) % 157 : ℕ) : ℤ) := by
      rw [show ((157 : ℕ) : ℤ) = 157 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 157 < 157 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 157 = X at h hlt ⊢
    omega

theorem not_clean7_157_nil : ¬ CleanPrime7 157 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_157
  simp at hj

/-- end to end at p = 157: seven speeds with `ML <= 1/8`, none divisible by 157, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_157`). -/
theorem label7_157 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((157 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl157.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((157 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((157 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl157.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 157 (by norm_num) (by norm_num) Rl157 repsOK157 cleanPrime7_157 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_157
#print axioms K7B.env157
#print axioms K7B.hit8_157
#print axioms K7B.not_clean7_157_nil
#print axioms K7B.label7_157
