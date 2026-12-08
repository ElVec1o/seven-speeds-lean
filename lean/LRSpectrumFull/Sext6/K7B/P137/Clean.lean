import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P137.Top
/-
# K7B.P137.Clean: `CleanPrime7 137 Rl137`, from the kernel-checked generated modules at p = 137

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P137`
(`n137 = 68`, `W137 = 69`, `M137 = 2^69`, `T137`, reps `Rl137` (87 reps), dilation certificates `Dl137`,
sub-roots `Lg137` (235), split depth m = 4, d = 2).  Hypotheses used: `tabT137` (table check),
`hL137` (the sub-root DFS theorems), `top137` (top assembly).
Non-vacuity at p = 137: `Env8` holds (`env137`), the set `{1,..,7}` is a closed hitting set mod 137
(`hit8_137`, so `CleanPrime7 137 R` is not trivially true), and consequently `CleanPrime7 137 []` is false
(`not_clean7_137_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_137 : CleanPrime7 137 Rl137 :=
  chk7_sound_split 137 n137 T137 M137 W137 Rl137 Dl137 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT137 4 2 rfl Lg137 hL137 top137

/-- the hypotheses of the soundness chain are satisfied at p = 137. -/
theorem env137 : Env8 137 n137 T137 M137 W137 :=
  env8_of_tabOK 137 n137 T137 M137 W137 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT137

theorem hit8_nat137 : ∀ b ∈ List.range 137, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 137) (137 - (r * b) % 137) ≤ 137 := by decide +kernel

theorem hit8_137 : Hit8 137 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 137 := ⟨(a % 137).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 137 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat137 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 137 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((137 : ℕ) : ℤ) = (((r * b) % 137 : ℕ) : ℤ) := by
      rw [show ((137 : ℕ) : ℤ) = 137 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 137 < 137 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 137 = X at h hlt ⊢
    omega

theorem not_clean7_137_nil : ¬ CleanPrime7 137 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_137
  simp at hj

/-- end to end at p = 137: seven speeds with `ML <= 1/8`, none divisible by 137, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_137`). -/
theorem label7_137 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((137 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl137.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((137 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((137 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl137.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 137 (by norm_num) (by norm_num) Rl137 repsOK137 cleanPrime7_137 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_137
#print axioms K7B.env137
#print axioms K7B.hit8_137
#print axioms K7B.not_clean7_137_nil
#print axioms K7B.label7_137
