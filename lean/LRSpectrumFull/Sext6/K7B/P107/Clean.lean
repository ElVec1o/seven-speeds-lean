import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P107.Top
/-
# K7B.P107.Clean: `CleanPrime7 107 Rl107`, from the kernel-checked generated modules at p = 107

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P107`
(`n107 = 53`, `W107 = 54`, `M107 = 2^54`, `T107`, reps `Rl107` (106 reps), dilation certificates `Dl107`,
sub-roots `Lg107` (13), split depth m = 5, d = 1).  Hypotheses used: `tabT107` (table check),
`hL107` (the sub-root DFS theorems), `top107` (top assembly).
Non-vacuity at p = 107: `Env8` holds (`env107`), the set `{1,..,7}` is a closed hitting set mod 107
(`hit8_107`, so `CleanPrime7 107 R` is not trivially true), and consequently `CleanPrime7 107 []` is false
(`not_clean7_107_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_107 : CleanPrime7 107 Rl107 :=
  chk7_sound_split 107 n107 T107 M107 W107 Rl107 Dl107 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT107 5 1 rfl Lg107 hL107 top107

/-- the hypotheses of the soundness chain are satisfied at p = 107. -/
theorem env107 : Env8 107 n107 T107 M107 W107 :=
  env8_of_tabOK 107 n107 T107 M107 W107 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT107

theorem hit8_nat107 : ∀ b ∈ List.range 107, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 107) (107 - (r * b) % 107) ≤ 107 := by decide +kernel

theorem hit8_107 : Hit8 107 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 107 := ⟨(a % 107).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 107 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat107 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 107 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((107 : ℕ) : ℤ) = (((r * b) % 107 : ℕ) : ℤ) := by
      rw [show ((107 : ℕ) : ℤ) = 107 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 107 < 107 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 107 = X at h hlt ⊢
    omega

theorem not_clean7_107_nil : ¬ CleanPrime7 107 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_107
  simp at hj

/-- end to end at p = 107: seven speeds with `ML <= 1/8`, none divisible by 107, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_107`). -/
theorem label7_107 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((107 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl107.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((107 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((107 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl107.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 107 (by norm_num) (by norm_num) Rl107 repsOK107 cleanPrime7_107 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_107
#print axioms K7B.env107
#print axioms K7B.hit8_107
#print axioms K7B.not_clean7_107_nil
#print axioms K7B.label7_107
