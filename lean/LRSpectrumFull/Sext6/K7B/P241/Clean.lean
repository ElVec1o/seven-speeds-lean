import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P241.Top
/-
# K7B.P241.Clean: `CleanPrime7 241 Rl241`, from the kernel-checked generated modules at p = 241

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P241`
(`n241 = 120`, `W241 = 121`, `M241 = 2^121`, `T241`, reps `Rl241` (16 reps), dilation certificates `Dl241`,
sub-roots `Lg241` (713), split depth m = 4, d = 2).  Hypotheses used: `tabT241` (table check),
`hL241` (the sub-root DFS theorems), `top241` (top assembly).
Non-vacuity at p = 241: `Env8` holds (`env241`), the set `{1,..,7}` is a closed hitting set mod 241
(`hit8_241`, so `CleanPrime7 241 R` is not trivially true), and consequently `CleanPrime7 241 []` is false
(`not_clean7_241_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_241 : CleanPrime7 241 Rl241 :=
  chk7_sound_split 241 n241 T241 M241 W241 Rl241 Dl241 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT241 4 2 rfl Lg241 hL241 top241

/-- the hypotheses of the soundness chain are satisfied at p = 241. -/
theorem env241 : Env8 241 n241 T241 M241 W241 :=
  env8_of_tabOK 241 n241 T241 M241 W241 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT241

theorem hit8_nat241 : ∀ b ∈ List.range 241, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 241) (241 - (r * b) % 241) ≤ 241 := by decide +kernel

theorem hit8_241 : Hit8 241 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 241 := ⟨(a % 241).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 241 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat241 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 241 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((241 : ℕ) : ℤ) = (((r * b) % 241 : ℕ) : ℤ) := by
      rw [show ((241 : ℕ) : ℤ) = 241 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 241 < 241 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 241 = X at h hlt ⊢
    omega

theorem not_clean7_241_nil : ¬ CleanPrime7 241 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_241
  simp at hj

/-- end to end at p = 241: seven speeds with `ML <= 1/8`, none divisible by 241, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_241`). -/
theorem label7_241 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((241 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl241.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((241 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((241 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl241.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 241 (by norm_num) (by norm_num) Rl241 repsOK241 cleanPrime7_241 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_241
#print axioms K7B.env241
#print axioms K7B.hit8_241
#print axioms K7B.not_clean7_241_nil
#print axioms K7B.label7_241
