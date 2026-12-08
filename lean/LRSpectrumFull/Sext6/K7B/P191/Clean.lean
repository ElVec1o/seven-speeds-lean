import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P191.Top
/-
# K7B.P191.Clean: `CleanPrime7 191 Rl191`, from the kernel-checked generated modules at p = 191

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P191`
(`n191 = 95`, `W191 = 96`, `M191 = 2^96`, `T191`, reps `Rl191` (7 reps), dilation certificates `Dl191`,
sub-roots `Lg191` (406), split depth m = 4, d = 2).  Hypotheses used: `tabT191` (table check),
`hL191` (the sub-root DFS theorems), `top191` (top assembly).
Non-vacuity at p = 191: `Env8` holds (`env191`), the set `{1,..,7}` is a closed hitting set mod 191
(`hit8_191`, so `CleanPrime7 191 R` is not trivially true), and consequently `CleanPrime7 191 []` is false
(`not_clean7_191_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_191 : CleanPrime7 191 Rl191 :=
  chk7_sound_split 191 n191 T191 M191 W191 Rl191 Dl191 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT191 4 2 rfl Lg191 hL191 top191

/-- the hypotheses of the soundness chain are satisfied at p = 191. -/
theorem env191 : Env8 191 n191 T191 M191 W191 :=
  env8_of_tabOK 191 n191 T191 M191 W191 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT191

theorem hit8_nat191 : ∀ b ∈ List.range 191, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 191) (191 - (r * b) % 191) ≤ 191 := by decide +kernel

theorem hit8_191 : Hit8 191 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 191 := ⟨(a % 191).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 191 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat191 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 191 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((191 : ℕ) : ℤ) = (((r * b) % 191 : ℕ) : ℤ) := by
      rw [show ((191 : ℕ) : ℤ) = 191 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 191 < 191 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 191 = X at h hlt ⊢
    omega

theorem not_clean7_191_nil : ¬ CleanPrime7 191 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_191
  simp at hj

/-- end to end at p = 191: seven speeds with `ML <= 1/8`, none divisible by 191, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_191`). -/
theorem label7_191 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((191 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl191.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((191 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((191 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl191.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 191 (by norm_num) (by norm_num) Rl191 repsOK191 cleanPrime7_191 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_191
#print axioms K7B.env191
#print axioms K7B.hit8_191
#print axioms K7B.not_clean7_191_nil
#print axioms K7B.label7_191
