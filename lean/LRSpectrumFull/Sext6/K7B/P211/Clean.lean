import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P211.Top
/-
# K7B.P211.Clean: `CleanPrime7 211 Rl211`, from the kernel-checked generated modules at p = 211

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P211`
(`n211 = 105`, `W211 = 106`, `M211 = 2^106`, `T211`, reps `Rl211` (39 reps), dilation certificates `Dl211`,
sub-roots `Lg211` (534), split depth m = 4, d = 2).  Hypotheses used: `tabT211` (table check),
`hL211` (the sub-root DFS theorems), `top211` (top assembly).
Non-vacuity at p = 211: `Env8` holds (`env211`), the set `{1,..,7}` is a closed hitting set mod 211
(`hit8_211`, so `CleanPrime7 211 R` is not trivially true), and consequently `CleanPrime7 211 []` is false
(`not_clean7_211_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_211 : CleanPrime7 211 Rl211 :=
  chk7_sound_split 211 n211 T211 M211 W211 Rl211 Dl211 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT211 4 2 rfl Lg211 hL211 top211

/-- the hypotheses of the soundness chain are satisfied at p = 211. -/
theorem env211 : Env8 211 n211 T211 M211 W211 :=
  env8_of_tabOK 211 n211 T211 M211 W211 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT211

theorem hit8_nat211 : ∀ b ∈ List.range 211, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 211) (211 - (r * b) % 211) ≤ 211 := by decide +kernel

theorem hit8_211 : Hit8 211 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 211 := ⟨(a % 211).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 211 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat211 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 211 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((211 : ℕ) : ℤ) = (((r * b) % 211 : ℕ) : ℤ) := by
      rw [show ((211 : ℕ) : ℤ) = 211 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 211 < 211 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 211 = X at h hlt ⊢
    omega

theorem not_clean7_211_nil : ¬ CleanPrime7 211 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_211
  simp at hj

/-- end to end at p = 211: seven speeds with `ML <= 1/8`, none divisible by 211, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_211`). -/
theorem label7_211 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((211 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl211.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((211 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((211 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl211.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 211 (by norm_num) (by norm_num) Rl211 repsOK211 cleanPrime7_211 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_211
#print axioms K7B.env211
#print axioms K7B.hit8_211
#print axioms K7B.not_clean7_211_nil
#print axioms K7B.label7_211
