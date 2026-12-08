import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P179.Top
/-
# K7B.P179.Clean: `CleanPrime7 179 Rl179`, from the kernel-checked generated modules at p = 179

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P179`
(`n179 = 89`, `W179 = 90`, `M179 = 2^90`, `T179`, reps `Rl179` (39 reps), dilation certificates `Dl179`,
sub-roots `Lg179` (396), split depth m = 4, d = 2).  Hypotheses used: `tabT179` (table check),
`hL179` (the sub-root DFS theorems), `top179` (top assembly).
Non-vacuity at p = 179: `Env8` holds (`env179`), the set `{1,..,7}` is a closed hitting set mod 179
(`hit8_179`, so `CleanPrime7 179 R` is not trivially true), and consequently `CleanPrime7 179 []` is false
(`not_clean7_179_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_179 : CleanPrime7 179 Rl179 :=
  chk7_sound_split 179 n179 T179 M179 W179 Rl179 Dl179 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT179 4 2 rfl Lg179 hL179 top179

/-- the hypotheses of the soundness chain are satisfied at p = 179. -/
theorem env179 : Env8 179 n179 T179 M179 W179 :=
  env8_of_tabOK 179 n179 T179 M179 W179 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT179

theorem hit8_nat179 : ∀ b ∈ List.range 179, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 179) (179 - (r * b) % 179) ≤ 179 := by decide +kernel

theorem hit8_179 : Hit8 179 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 179 := ⟨(a % 179).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 179 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat179 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 179 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((179 : ℕ) : ℤ) = (((r * b) % 179 : ℕ) : ℤ) := by
      rw [show ((179 : ℕ) : ℤ) = 179 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 179 < 179 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 179 = X at h hlt ⊢
    omega

theorem not_clean7_179_nil : ¬ CleanPrime7 179 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_179
  simp at hj

/-- end to end at p = 179: seven speeds with `ML <= 1/8`, none divisible by 179, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_179`). -/
theorem label7_179 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((179 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl179.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((179 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((179 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl179.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 179 (by norm_num) (by norm_num) Rl179 repsOK179 cleanPrime7_179 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_179
#print axioms K7B.env179
#print axioms K7B.hit8_179
#print axioms K7B.not_clean7_179_nil
#print axioms K7B.label7_179
