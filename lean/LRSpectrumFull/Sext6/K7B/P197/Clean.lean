import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P197.Top
/-
# K7B.P197.Clean: `CleanPrime7 197 Rl197`, from the kernel-checked generated modules at p = 197

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P197`
(`n197 = 98`, `W197 = 99`, `M197 = 2^99`, `T197`, reps `Rl197` (6 reps), dilation certificates `Dl197`,
sub-roots `Lg197` (458), split depth m = 4, d = 2).  Hypotheses used: `tabT197` (table check),
`hL197` (the sub-root DFS theorems), `top197` (top assembly).
Non-vacuity at p = 197: `Env8` holds (`env197`), the set `{1,..,7}` is a closed hitting set mod 197
(`hit8_197`, so `CleanPrime7 197 R` is not trivially true), and consequently `CleanPrime7 197 []` is false
(`not_clean7_197_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_197 : CleanPrime7 197 Rl197 :=
  chk7_sound_split 197 n197 T197 M197 W197 Rl197 Dl197 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT197 4 2 rfl Lg197 hL197 top197

/-- the hypotheses of the soundness chain are satisfied at p = 197. -/
theorem env197 : Env8 197 n197 T197 M197 W197 :=
  env8_of_tabOK 197 n197 T197 M197 W197 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT197

theorem hit8_nat197 : ∀ b ∈ List.range 197, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 197) (197 - (r * b) % 197) ≤ 197 := by decide +kernel

theorem hit8_197 : Hit8 197 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 197 := ⟨(a % 197).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 197 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat197 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 197 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((197 : ℕ) : ℤ) = (((r * b) % 197 : ℕ) : ℤ) := by
      rw [show ((197 : ℕ) : ℤ) = 197 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 197 < 197 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 197 = X at h hlt ⊢
    omega

theorem not_clean7_197_nil : ¬ CleanPrime7 197 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_197
  simp at hj

/-- end to end at p = 197: seven speeds with `ML <= 1/8`, none divisible by 197, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_197`). -/
theorem label7_197 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((197 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl197.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((197 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((197 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl197.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 197 (by norm_num) (by norm_num) Rl197 repsOK197 cleanPrime7_197 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_197
#print axioms K7B.env197
#print axioms K7B.hit8_197
#print axioms K7B.not_clean7_197_nil
#print axioms K7B.label7_197
