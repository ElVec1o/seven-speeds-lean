import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P227.Top
/-
# K7B.P227.Clean: `CleanPrime7 227 Rl227`, from the kernel-checked generated modules at p = 227

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P227`
(`n227 = 113`, `W227 = 114`, `M227 = 2^114`, `T227`, reps `Rl227` (15 reps), dilation certificates `Dl227`,
sub-roots `Lg227` (628), split depth m = 4, d = 2).  Hypotheses used: `tabT227` (table check),
`hL227` (the sub-root DFS theorems), `top227` (top assembly).
Non-vacuity at p = 227: `Env8` holds (`env227`), the set `{1,..,7}` is a closed hitting set mod 227
(`hit8_227`, so `CleanPrime7 227 R` is not trivially true), and consequently `CleanPrime7 227 []` is false
(`not_clean7_227_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_227 : CleanPrime7 227 Rl227 :=
  chk7_sound_split 227 n227 T227 M227 W227 Rl227 Dl227 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT227 4 2 rfl Lg227 hL227 top227

/-- the hypotheses of the soundness chain are satisfied at p = 227. -/
theorem env227 : Env8 227 n227 T227 M227 W227 :=
  env8_of_tabOK 227 n227 T227 M227 W227 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT227

theorem hit8_nat227 : ∀ b ∈ List.range 227, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 227) (227 - (r * b) % 227) ≤ 227 := by decide +kernel

theorem hit8_227 : Hit8 227 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 227 := ⟨(a % 227).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 227 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat227 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 227 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((227 : ℕ) : ℤ) = (((r * b) % 227 : ℕ) : ℤ) := by
      rw [show ((227 : ℕ) : ℤ) = 227 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 227 < 227 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 227 = X at h hlt ⊢
    omega

theorem not_clean7_227_nil : ¬ CleanPrime7 227 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_227
  simp at hj

/-- end to end at p = 227: seven speeds with `ML <= 1/8`, none divisible by 227, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_227`). -/
theorem label7_227 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((227 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl227.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((227 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((227 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl227.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 227 (by norm_num) (by norm_num) Rl227 repsOK227 cleanPrime7_227 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_227
#print axioms K7B.env227
#print axioms K7B.hit8_227
#print axioms K7B.not_clean7_227_nil
#print axioms K7B.label7_227
