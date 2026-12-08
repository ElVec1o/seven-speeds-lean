import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P173.Top
/-
# K7B.P173.Clean: `CleanPrime7 173 Rl173`, from the kernel-checked generated modules at p = 173

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P173`
(`n173 = 86`, `W173 = 87`, `M173 = 2^87`, `T173`, reps `Rl173` (7 reps), dilation certificates `Dl173`,
sub-roots `Lg173` (356), split depth m = 4, d = 2).  Hypotheses used: `tabT173` (table check),
`hL173` (the sub-root DFS theorems), `top173` (top assembly).
Non-vacuity at p = 173: `Env8` holds (`env173`), the set `{1,..,7}` is a closed hitting set mod 173
(`hit8_173`, so `CleanPrime7 173 R` is not trivially true), and consequently `CleanPrime7 173 []` is false
(`not_clean7_173_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_173 : CleanPrime7 173 Rl173 :=
  chk7_sound_split 173 n173 T173 M173 W173 Rl173 Dl173 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT173 4 2 rfl Lg173 hL173 top173

/-- the hypotheses of the soundness chain are satisfied at p = 173. -/
theorem env173 : Env8 173 n173 T173 M173 W173 :=
  env8_of_tabOK 173 n173 T173 M173 W173 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT173

theorem hit8_nat173 : ∀ b ∈ List.range 173, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 173) (173 - (r * b) % 173) ≤ 173 := by decide +kernel

theorem hit8_173 : Hit8 173 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 173 := ⟨(a % 173).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 173 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat173 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 173 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((173 : ℕ) : ℤ) = (((r * b) % 173 : ℕ) : ℤ) := by
      rw [show ((173 : ℕ) : ℤ) = 173 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 173 < 173 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 173 = X at h hlt ⊢
    omega

theorem not_clean7_173_nil : ¬ CleanPrime7 173 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_173
  simp at hj

/-- end to end at p = 173: seven speeds with `ML <= 1/8`, none divisible by 173, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_173`). -/
theorem label7_173 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((173 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl173.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((173 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((173 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl173.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 173 (by norm_num) (by norm_num) Rl173 repsOK173 cleanPrime7_173 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_173
#print axioms K7B.env173
#print axioms K7B.hit8_173
#print axioms K7B.not_clean7_173_nil
#print axioms K7B.label7_173
