import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P131.Top
/-
# K7B.P131.Clean: `CleanPrime7 131 Rl131`, from the kernel-checked generated modules at p = 131

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P131`
(`n131 = 65`, `W131 = 66`, `M131 = 2^66`, `T131`, reps `Rl131` (106 reps), dilation certificates `Dl131`,
sub-roots `Lg131` (208), split depth m = 4, d = 2).  Hypotheses used: `tabT131` (table check),
`hL131` (the sub-root DFS theorems), `top131` (top assembly).
Non-vacuity at p = 131: `Env8` holds (`env131`), the set `{1,..,7}` is a closed hitting set mod 131
(`hit8_131`, so `CleanPrime7 131 R` is not trivially true), and consequently `CleanPrime7 131 []` is false
(`not_clean7_131_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_131 : CleanPrime7 131 Rl131 :=
  chk7_sound_split 131 n131 T131 M131 W131 Rl131 Dl131 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT131 4 2 rfl Lg131 hL131 top131

/-- the hypotheses of the soundness chain are satisfied at p = 131. -/
theorem env131 : Env8 131 n131 T131 M131 W131 :=
  env8_of_tabOK 131 n131 T131 M131 W131 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT131

theorem hit8_nat131 : ∀ b ∈ List.range 131, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 131) (131 - (r * b) % 131) ≤ 131 := by decide +kernel

theorem hit8_131 : Hit8 131 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 131 := ⟨(a % 131).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 131 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat131 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 131 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((131 : ℕ) : ℤ) = (((r * b) % 131 : ℕ) : ℤ) := by
      rw [show ((131 : ℕ) : ℤ) = 131 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 131 < 131 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 131 = X at h hlt ⊢
    omega

theorem not_clean7_131_nil : ¬ CleanPrime7 131 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_131
  simp at hj

/-- end to end at p = 131: seven speeds with `ML <= 1/8`, none divisible by 131, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_131`). -/
theorem label7_131 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((131 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl131.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((131 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((131 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl131.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 131 (by norm_num) (by norm_num) Rl131 repsOK131 cleanPrime7_131 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_131
#print axioms K7B.env131
#print axioms K7B.hit8_131
#print axioms K7B.not_clean7_131_nil
#print axioms K7B.label7_131
