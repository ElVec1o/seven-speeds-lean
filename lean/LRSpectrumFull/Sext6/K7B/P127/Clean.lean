import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P127.Top
/-
# K7B.P127.Clean: `CleanPrime7 127 Rl127`, from the kernel-checked generated modules at p = 127

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P127`
(`n127 = 63`, `W127 = 64`, `M127 = 2^64`, `T127`, reps `Rl127` (42 reps), dilation certificates `Dl127`,
sub-roots `Lg127` (179), split depth m = 4, d = 2).  Hypotheses used: `tabT127` (table check),
`hL127` (the 179 sub-root DFS theorems), `top127` (top assembly).
Non-vacuity at p = 127: `Env8` holds (`env127`), the set `{1,..,7}` is a closed hitting set mod 127
(`hit8_127`, so `CleanPrime7 127 R` is not trivially true), and consequently `CleanPrime7 127 []` is false
(`not_clean7_127_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_127 : CleanPrime7 127 Rl127 :=
  chk7_sound_split 127 n127 T127 M127 W127 Rl127 Dl127 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT127 4 2 rfl Lg127 hL127 top127

/-- the hypotheses of the soundness chain are satisfied at p = 127. -/
theorem env127 : Env8 127 n127 T127 M127 W127 :=
  env8_of_tabOK 127 n127 T127 M127 W127 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT127

theorem hit8_nat127 : ∀ b ∈ List.range 127, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 127) (127 - (r * b) % 127) ≤ 127 := by decide +kernel

theorem hit8_127 : Hit8 127 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 127 := ⟨(a % 127).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 127 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat127 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 127 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((127 : ℕ) : ℤ) = (((r * b) % 127 : ℕ) : ℤ) := by
      rw [show ((127 : ℕ) : ℤ) = 127 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 127 < 127 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 127 = X at h hlt ⊢
    omega

theorem not_clean7_127_nil : ¬ CleanPrime7 127 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_127
  simp at hj

/-- end to end at p = 127: seven speeds with `ML <= 1/8`, none divisible by 127, carry a signed-permutation label
    against one of the 42 certified reps (`label7_of_clean` applied to `cleanPrime7_127`). -/
theorem label7_127 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((127 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl127.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((127 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((127 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl127.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 127 (by norm_num) (by norm_num) Rl127 repsOK127 cleanPrime7_127 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_127
#print axioms K7B.env127
#print axioms K7B.hit8_127
#print axioms K7B.not_clean7_127_nil
#print axioms K7B.label7_127
