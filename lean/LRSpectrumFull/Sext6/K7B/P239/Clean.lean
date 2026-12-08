import Mathlib.Tactic.NormNum.Prime
import LRSpectrumFull.Sext6.K7B.SoundP
import LRSpectrumFull.Sext6.K7B.Label
import LRSpectrumFull.Sext6.K7B.P239.Top
/-
# K7B.P239.Clean: `CleanPrime7 239 Rl239`, from the kernel-checked generated modules at p = 239

Instantiation of `K7B.chk7_sound_split` with the generated data of `K7B/P239`
(`n239 = 119`, `W239 = 120`, `M239 = 2^120`, `T239`, reps `Rl239` (6 reps), dilation certificates `Dl239`,
sub-roots `Lg239` (640), split depth m = 4, d = 2).  Hypotheses used: `tabT239` (table check),
`hL239` (the sub-root DFS theorems), `top239` (top assembly).
Non-vacuity at p = 239: `Env8` holds (`env239`), the set `{1,..,7}` is a closed hitting set mod 239
(`hit8_239`, so `CleanPrime7 239 R` is not trivially true), and consequently `CleanPrime7 239 []` is false
(`not_clean7_239_nil`).
-/
namespace K7B
open LRSpectrumFull LRSpectrumFull.Sext6

theorem cleanPrime7_239 : CleanPrime7 239 Rl239 :=
  chk7_sound_split 239 n239 T239 M239 W239 Rl239 Dl239 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT239 4 2 rfl Lg239 hL239 top239

/-- the hypotheses of the soundness chain are satisfied at p = 239. -/
theorem env239 : Env8 239 n239 T239 M239 W239 :=
  env8_of_tabOK 239 n239 T239 M239 W239 (by decide +kernel) (by decide +kernel) (by decide +kernel) tabT239

theorem hit8_nat239 : ∀ b ∈ List.range 239, b = 0 ∨ ∃ r ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
    8 * min ((r * b) % 239) (239 - (r * b) % 239) ≤ 239 := by decide +kernel

theorem hit8_239 : Hit8 239 ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) := by
  intro a ha
  obtain ⟨b, hbz⟩ : ∃ b : ℕ, (b : ℤ) = a % 239 := ⟨(a % 239).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb : b < 239 := by omega
  have hb0 : b ≠ 0 := by
    intro h; apply ha; omega
  obtain ⟨r, hr, h⟩ := (hit8_nat239 b (List.mem_range.2 hb)).resolve_left hb0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨(r : ℤ), ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · unfold bdist
    have hr7 : (r : ℤ) % 239 = r := Int.emod_eq_of_lt (by omega) (by omega)
    have e : ((r : ℤ) * a) % ((239 : ℕ) : ℤ) = (((r * b) % 239 : ℕ) : ℤ) := by
      rw [show ((239 : ℕ) : ℤ) = 239 from rfl, Int.mul_emod, hr7, ← hbz]
      norm_cast
    rw [e]
    have hlt : (r * b) % 239 < 239 := Nat.mod_lt _ (by norm_num)
    generalize (r * b) % 239 = X at h hlt ⊢
    omega

theorem not_clean7_239_nil : ¬ CleanPrime7 239 [] := by
  intro hc
  obtain ⟨j, hj, _⟩ := hc ({1, 2, 3, 4, 5, 6, 7} : Finset ℤ) (by decide)
    (by intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega) hit8_239
  simp at hj

/-- end to end at p = 239: seven speeds with `ML <= 1/8`, none divisible by 239, carry a signed-permutation label
    against one of the certified reps (`label7_of_clean` applied to `cleanPrime7_239`). -/
theorem label7_239 (v : Fin 7 → ℤ) (hML : ML v ≤ 1 / 8) (hnd : ∀ i, ¬ ((239 : ℕ) : ℤ) ∣ v i) :
    ∃ j < Rl239.length, ∃ (u : ℤ) (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ),
      ¬ ((239 : ℕ) : ℤ) ∣ u ∧ (∀ m, ε m = 1 ∨ ε m = -1) ∧
      ∀ m : Fin 7, ((239 : ℕ) : ℤ) ∣ ε m * v (σ m) - u * (((Rl239.getD j []).getD m 0 : ℕ) : ℤ) :=
  label7_of_clean 239 (by norm_num) (by norm_num) Rl239 repsOK239 cleanPrime7_239 v hML hnd

end K7B

#print axioms K7B.cleanPrime7_239
#print axioms K7B.env239
#print axioms K7B.hit8_239
#print axioms K7B.not_clean7_239_nil
#print axioms K7B.label7_239
