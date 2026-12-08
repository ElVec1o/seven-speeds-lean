import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P163.Top
/-
# K7B.P163.Clean: `CleanPrime7 163 Rl163`, from the kernel-checked generated modules at p = 163

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P163`
(`n163 = 81`, `W163 = 82`, `M163 = 2^82`, `T163`, reps `Rl163` (31 reps), dilation certificates `Dl163`,
sub-roots `Lg163` (333), split depth m = 4, d = 2).  Hypotheses used: `tabT163` (table check),
`hL163` (the sub-root DFS theorems), `top163` (top assembly).
Non-vacuity at p = 163: `Env8` holds (`env163`), the set `{1,..,7}` is a closed hitting set mod 163
(`hit8_163`, so `CleanPrime7 163 R` is not trivially true), and consequently `CleanPrime7 163 []` is false
(`not_clean7_163_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_163 : CleanPrime7 163 Rl163 :=
  chk7_sound_split 163 n163 T163 M163 W163 Rl163 Dl163 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT163 4 2 rfl Lg163 hL163 top163

/-- the hypotheses of the soundness chain are satisfied at p = 163. -/
theorem env163 : Env8 163 n163 T163 M163 W163 :=
  env8_of_tabOK 163 n163 T163 M163 W163 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT163

theorem hit8_nat163 : ∀ b ∈ List.range 163, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 163) (163 - (r * b) % 163) ≤ 163 := by decide +kernel

theorem hit8_163 : Hit8 163 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 163 := ⟨(a % 163).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 163 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat163 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 163 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((163 : ℕ) : ℤ) = (((r * b) % 163 : ℕ) : ℤ) := by
      rw [show ((163 : ℕ) : ℤ) = 163 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 163 < 163 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 163 = X at h hlt ⊢
    omega

theorem not_clean7_163_nil : ¬ CleanPrime7 163 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_163
  simp at hj

/-- end to end at p = 163: seven speeds with `ML <= 1/8`, none divisible by 163, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_163`). -/
theorem label7_163 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((163 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl163.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((163 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((163 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl163.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 163 (by norm_num) (by norm_num) Rl163 repsOK163 cleanPrime7_163 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_163
#print axioms K7B.env163
#print axioms K7B.hit8_163
#print axioms K7B.not_clean7_163_nil
#print axioms K7B.label7_163
