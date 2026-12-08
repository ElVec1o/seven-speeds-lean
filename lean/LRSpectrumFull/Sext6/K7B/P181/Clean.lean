import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P181.Top
/-
# K7B.P181.Clean: `CleanPrime7 181 Rl181`, from the kernel-checked generated modules at p = 181

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P181`
(`n181 = 90`, `W181 = 91`, `M181 = 2^91`, `T181`, reps `Rl181` (37 reps), dilation certificates `Dl181`,
sub-roots `Lg181` (378), split depth m = 4, d = 2).  Hypotheses used: `tabT181` (table check),
`hL181` (the sub-root DFS theorems), `top181` (top assembly).
Non-vacuity at p = 181: `Env8` holds (`env181`), the set `{1,..,7}` is a closed hitting set mod 181
(`hit8_181`, so `CleanPrime7 181 R` is not trivially true), and consequently `CleanPrime7 181 []` is false
(`not_clean7_181_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_181 : CleanPrime7 181 Rl181 :=
  chk7_sound_split 181 n181 T181 M181 W181 Rl181 Dl181 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT181 4 2 rfl Lg181 hL181 top181

/-- the hypotheses of the soundness chain are satisfied at p = 181. -/
theorem env181 : Env8 181 n181 T181 M181 W181 :=
  env8_of_tabOK 181 n181 T181 M181 W181 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT181

theorem hit8_nat181 : ∀ b ∈ List.range 181, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 181) (181 - (r * b) % 181) ≤ 181 := by decide +kernel

theorem hit8_181 : Hit8 181 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 181 := ⟨(a % 181).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 181 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat181 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 181 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((181 : ℕ) : ℤ) = (((r * b) % 181 : ℕ) : ℤ) := by
      rw [show ((181 : ℕ) : ℤ) = 181 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 181 < 181 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 181 = X at h hlt ⊢
    omega

theorem not_clean7_181_nil : ¬ CleanPrime7 181 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_181
  simp at hj

/-- end to end at p = 181: seven speeds with `ML <= 1/8`, none divisible by 181, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_181`). -/
theorem label7_181 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((181 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl181.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((181 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((181 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl181.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 181 (by norm_num) (by norm_num) Rl181 repsOK181 cleanPrime7_181 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_181
#print axioms K7B.env181
#print axioms K7B.hit8_181
#print axioms K7B.not_clean7_181_nil
#print axioms K7B.label7_181
