import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P229.Top
/-
# K7B.P229.Clean: `CleanPrime7 229 Rl229`, from the kernel-checked generated modules at p = 229

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P229`
(`n229 = 114`, `W229 = 115`, `M229 = 2^115`, `T229`, reps `Rl229` (4 reps), dilation certificates `Dl229`,
sub-roots `Lg229` (624), split depth m = 4, d = 2).  Hypotheses used: `tabT229` (table check),
`hL229` (the sub-root DFS theorems), `top229` (top assembly).
Non-vacuity at p = 229: `Env8` holds (`env229`), the set `{1,..,7}` is a closed hitting set mod 229
(`hit8_229`, so `CleanPrime7 229 R` is not trivially true), and consequently `CleanPrime7 229 []` is false
(`not_clean7_229_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_229 : CleanPrime7 229 Rl229 :=
  chk7_sound_split 229 n229 T229 M229 W229 Rl229 Dl229 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT229 4 2 rfl Lg229 hL229 top229

/-- the hypotheses of the soundness chain are satisfied at p = 229. -/
theorem env229 : Env8 229 n229 T229 M229 W229 :=
  env8_of_tabOK 229 n229 T229 M229 W229 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT229

theorem hit8_nat229 : ∀ b ∈ List.range 229, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 229) (229 - (r * b) % 229) ≤ 229 := by decide +kernel

theorem hit8_229 : Hit8 229 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 229 := ⟨(a % 229).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 229 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat229 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 229 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((229 : ℕ) : ℤ) = (((r * b) % 229 : ℕ) : ℤ) := by
      rw [show ((229 : ℕ) : ℤ) = 229 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 229 < 229 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 229 = X at h hlt ⊢
    omega

theorem not_clean7_229_nil : ¬ CleanPrime7 229 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_229
  simp at hj

/-- end to end at p = 229: seven speeds with `ML <= 1/8`, none divisible by 229, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_229`). -/
theorem label7_229 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((229 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl229.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((229 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((229 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl229.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 229 (by norm_num) (by norm_num) Rl229 repsOK229 cleanPrime7_229 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_229
#print axioms K7B.env229
#print axioms K7B.hit8_229
#print axioms K7B.not_clean7_229_nil
#print axioms K7B.label7_229
