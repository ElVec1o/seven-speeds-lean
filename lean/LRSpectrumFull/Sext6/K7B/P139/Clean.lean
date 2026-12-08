import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P139.Top
/-
# K7B.P139.Clean: `CleanPrime7 139 Rl139`, from the kernel-checked generated modules at p = 139

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P139`
(`n139 = 69`, `W139 = 70`, `M139 = 2^70`, `T139`, reps `Rl139` (52 reps), dilation certificates `Dl139`,
sub-roots `Lg139` (237), split depth m = 4, d = 2).  Hypotheses used: `tabT139` (table check),
`hL139` (the sub-root DFS theorems), `top139` (top assembly).
Non-vacuity at p = 139: `Env8` holds (`env139`), the set `{1,..,7}` is a closed hitting set mod 139
(`hit8_139`, so `CleanPrime7 139 R` is not trivially true), and consequently `CleanPrime7 139 []` is false
(`not_clean7_139_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_139 : CleanPrime7 139 Rl139 :=
  chk7_sound_split 139 n139 T139 M139 W139 Rl139 Dl139 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT139 4 2 rfl Lg139 hL139 top139

/-- the hypotheses of the soundness chain are satisfied at p = 139. -/
theorem env139 : Env8 139 n139 T139 M139 W139 :=
  env8_of_tabOK 139 n139 T139 M139 W139 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT139

theorem hit8_nat139 : ∀ b ∈ List.range 139, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 139) (139 - (r * b) % 139) ≤ 139 := by decide +kernel

theorem hit8_139 : Hit8 139 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 139 := ⟨(a % 139).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 139 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat139 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 139 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((139 : ℕ) : ℤ) = (((r * b) % 139 : ℕ) : ℤ) := by
      rw [show ((139 : ℕ) : ℤ) = 139 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 139 < 139 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 139 = X at h hlt ⊢
    omega

theorem not_clean7_139_nil : ¬ CleanPrime7 139 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_139
  simp at hj

/-- end to end at p = 139: seven speeds with `ML <= 1/8`, none divisible by 139, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_139`). -/
theorem label7_139 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((139 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl139.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((139 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((139 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl139.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 139 (by norm_num) (by norm_num) Rl139 repsOK139 cleanPrime7_139 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_139
#print axioms K7B.env139
#print axioms K7B.hit8_139
#print axioms K7B.not_clean7_139_nil
#print axioms K7B.label7_139
