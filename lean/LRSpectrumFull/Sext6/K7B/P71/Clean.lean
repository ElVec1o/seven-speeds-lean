import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P71.Top
/-
# K7B.P71.Clean: `CleanPrime7 71 Rl71`, from the kernel-checked generated modules at p = 71

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P71`
(`n71 = 35`, `W71 = 36`, `M71 = 2^36`, `T71`, reps `Rl71` (89 reps), dilation certificates `Dl71`,
sub-roots `Lg71` (8), split depth m = 5, d = 1).  Hypotheses used: `tabT71` (table check),
`hL71` (the sub-root DFS theorems), `top71` (top assembly).
Non-vacuity at p = 71: `Env8` holds (`env71`), the set `{1,..,7}` is a closed hitting set mod 71
(`hit8_71`, so `CleanPrime7 71 R` is not trivially true), and consequently `CleanPrime7 71 []` is false
(`not_clean7_71_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_71 : CleanPrime7 71 Rl71 :=
  chk7_sound_split 71 n71 T71 M71 W71 Rl71 Dl71 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT71 5 1 rfl Lg71 hL71 top71

/-- the hypotheses of the soundness chain are satisfied at p = 71. -/
theorem env71 : Env8 71 n71 T71 M71 W71 :=
  env8_of_tabOK 71 n71 T71 M71 W71 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT71

theorem hit8_nat71 : ∀ b ∈ List.range 71, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 71) (71 - (r * b) % 71) ≤ 71 := by decide +kernel

theorem hit8_71 : Hit8 71 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 71 := ⟨(a % 71).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 71 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat71 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 71 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((71 : ℕ) : ℤ) = (((r * b) % 71 : ℕ) : ℤ) := by
      rw [show ((71 : ℕ) : ℤ) = 71 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 71 < 71 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 71 = X at h hlt ⊢
    omega

theorem not_clean7_71_nil : ¬ CleanPrime7 71 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_71
  simp at hj

/-- end to end at p = 71: seven speeds with `ML <= 1/8`, none divisible by 71, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_71`). -/
theorem label7_71 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((71 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl71.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((71 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((71 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl71.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 71 (by norm_num) (by norm_num) Rl71 repsOK71 cleanPrime7_71 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_71
#print axioms K7B.env71
#print axioms K7B.hit8_71
#print axioms K7B.not_clean7_71_nil
#print axioms K7B.label7_71
