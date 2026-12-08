import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P103.Top
/-
# K7B.P103.Clean: `CleanPrime7 103 Rl103`, from the kernel-checked generated modules at p = 103

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P103`
(`n103 = 51`, `W103 = 52`, `M103 = 2^52`, `T103`, reps `Rl103` (34 reps), dilation certificates `Dl103`,
sub-roots `Lg103` (12), split depth m = 5, d = 1).  Hypotheses used: `tabT103` (table check),
`hL103` (the sub-root DFS theorems), `top103` (top assembly).
Non-vacuity at p = 103: `Env8` holds (`env103`), the set `{1,..,7}` is a closed hitting set mod 103
(`hit8_103`, so `CleanPrime7 103 R` is not trivially true), and consequently `CleanPrime7 103 []` is false
(`not_clean7_103_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_103 : CleanPrime7 103 Rl103 :=
  chk7_sound_split 103 n103 T103 M103 W103 Rl103 Dl103 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT103 5 1 rfl Lg103 hL103 top103

/-- the hypotheses of the soundness chain are satisfied at p = 103. -/
theorem env103 : Env8 103 n103 T103 M103 W103 :=
  env8_of_tabOK 103 n103 T103 M103 W103 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT103

theorem hit8_nat103 : ∀ b ∈ List.range 103, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 103) (103 - (r * b) % 103) ≤ 103 := by decide +kernel

theorem hit8_103 : Hit8 103 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 103 := ⟨(a % 103).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 103 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat103 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 103 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((103 : ℕ) : ℤ) = (((r * b) % 103 : ℕ) : ℤ) := by
      rw [show ((103 : ℕ) : ℤ) = 103 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 103 < 103 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 103 = X at h hlt ⊢
    omega

theorem not_clean7_103_nil : ¬ CleanPrime7 103 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_103
  simp at hj

/-- end to end at p = 103: seven speeds with `ML <= 1/8`, none divisible by 103, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_103`). -/
theorem label7_103 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((103 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl103.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((103 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((103 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl103.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 103 (by norm_num) (by norm_num) Rl103 repsOK103 cleanPrime7_103 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_103
#print axioms K7B.env103
#print axioms K7B.hit8_103
#print axioms K7B.not_clean7_103_nil
#print axioms K7B.label7_103
