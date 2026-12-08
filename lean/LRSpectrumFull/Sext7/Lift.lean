import LRSpectrumFull.Sext6.Gen.TwoDir
import LRSpectrumFull.Sext7.Reduce

/-
# Sext7.Lift: the lift lemma for seven speeds, generic modulus

Central idea: if `beta * w_j` is within `x_j / Mod` of a multiple of `Mod` (a rounding of `(beta/Mod) w` with
error `delta = max x_j / Mod < 1/28`), then either `w` and the rounding `z` are not parallel, and the
two-direction bound (`Sext6.two_dir_gen`, `k = 6`, from `LRC 6`) gives `ML w >= 1/7 - delta/2 > 1/8`,
contradicting `ML w <= 1/8`; or they are parallel, and primitivity pins `w` to `x`.

* `lift_core` : the statement for a vector `w` (no permutation).
* `lift_one`  : the statement with the permutation `sigma`.
* `lift_six_p`: the tier-A instance `Mod = 6 p`, `p >= 61`, entries of `x` at most `13`.

The hypothesis `28 * x_j < Mod` is exactly what the argument needs: `1/7 - delta/2 > 1/8` iff `delta < 1/28` (`1/7 - 1/8 = 1/56`).
-/
namespace LRSpectrumFull
namespace Sext7

theorem lift_core (hL : Sext6.LRC 6) (w : Fin 7 → ℤ) (hwpos : ∀ i, 0 < w i)
    (hprim : Sext6.Primitive w) (hML : ML w ≤ 1 / 8)
    (x : Fin 7 → ℤ) (hx : ∀ j, 0 < x j) (j0 : Fin 7) (hx0 : x j0 = 1)
    (ε : Fin 7 → ℤ) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (Mod : ℕ) (hMod : ∀ j, (28 : ℤ) * x j < (Mod : ℤ)) (β : ℤ)
    (hβ : ∀ j, (Mod : ℤ) ∣ β * w j - ε j * x j) : ∀ j, w j = x j := by
  have hMod0 : (0 : ℤ) < (Mod : ℤ) := by
    have h1 := hMod j0
    have h2 := hx j0
    omega
  have hMod0R : (0 : ℝ) < (Mod : ℝ) := by exact_mod_cast hMod0
  choose z hz using hβ
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (β : ℝ) / (Mod : ℝ) := ⟨_, rfl⟩
  have hzR : ∀ i, (z i : ℝ) - t * (w i : ℝ) = -((ε i : ℝ) * (x i : ℝ)) / (Mod : ℝ) := by
    intro i
    have hR : (β : ℝ) * (w i : ℝ) - (ε i : ℝ) * (x i : ℝ) = (Mod : ℝ) * (z i : ℝ) := by
      exact_mod_cast hz i
    have hz' : (z i : ℝ) = ((β : ℝ) * (w i : ℝ) - (ε i : ℝ) * (x i : ℝ)) / (Mod : ℝ) := by
      rw [eq_div_iff hMod0R.ne']
      linarith
    rw [hz', ht]
    ring
  have habs : ∀ i, |(z i : ℝ) - t * (w i : ℝ)| = (x i : ℝ) / (Mod : ℝ) := by
    intro i
    rw [hzR i, abs_div, abs_neg, abs_mul, abs_of_pos hMod0R]
    have h1 : |(ε i : ℝ)| = 1 := by rcases hε i with h | h <;> simp [h]
    have h2 : (0 : ℝ) < (x i : ℝ) := by exact_mod_cast hx i
    rw [h1, one_mul, abs_of_pos h2]
  obtain ⟨k0, -, hk0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 7))
    (fun i => (x i : ℝ) / (Mod : ℝ)) ⟨0, Finset.mem_univ _⟩
  have he : ∀ i, |(z i : ℝ) - t * (w i : ℝ)| ≤ (x k0 : ℝ) / (Mod : ℝ) := by
    intro i
    rw [habs i]
    exact hk0 i (Finset.mem_univ _)
  have hδ : (x k0 : ℝ) / (Mod : ℝ) < 1 / 28 := by
    rw [div_lt_iff₀ hMod0R]
    have : (28 : ℝ) * (x k0 : ℝ) < (Mod : ℝ) := by exact_mod_cast hMod k0
    linarith
  by_cases hnp : ∃ i j, w i * z j - w j * z i ≠ 0
  · exfalso
    have h := Sext6.two_dir_gen 6 (by norm_num) hL w z (fun i => (hwpos i).ne') t _ he hnp
    have e : ((6 : ℕ) : ℝ) + 1 = 7 := by norm_num
    rw [e] at h
    linarith
  · push_neg at hnp
    have hrel : ∀ j, ε j0 * w j = ε j * x j * w j0 := by
      intro j
      have h1 := hnp j0 j
      have e : (Mod : ℤ) * (w j0 * z j - w j * z j0) =
          ε j0 * x j0 * w j - ε j * x j * w j0 := by
        linear_combination (-(w j0)) * hz j + (w j) * hz j0
      rw [h1, mul_zero, hx0] at e
      linear_combination (-1 : ℤ) * e
    have e2 : ε j0 * ε j0 = 1 := by rcases hε j0 with h | h <;> rw [h] <;> norm_num
    have hform : ∀ j, w j = w j0 * (ε j0 * ε j * x j) := by
      intro j
      have h := hrel j
      linear_combination (ε j0) * h - (w j) * e2
    have ha1 : (w j0).natAbs = 1 :=
      hprim (w j0).natAbs (fun i => Int.natAbs_dvd.2 ⟨_, hform i⟩)
    have hw1 : w j0 = 1 := by
      have := hwpos j0
      omega
    intro j
    have hj := hform j
    rw [hw1] at hj
    have hwj := hwpos j
    have hxj := hx j
    rcases hε j0 with h0 | h0 <;> rcases hε j with h1 | h1 <;> rw [h0, h1] at hj <;>
      linarith

theorem lift_one (hL : Sext6.LRC 6) (v : Fin 7 → ℤ) (hpos : ∀ i, 0 < v i)
    (hprim : Sext6.Primitive v) (hML : ML v ≤ 1 / 8)
    (x : Fin 7 → ℤ) (hx : ∀ j, 0 < x j) (j0 : Fin 7) (hx0 : x j0 = 1)
    (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (Mod : ℕ) (hMod : ∀ j, (28 : ℤ) * x j < (Mod : ℤ)) (β : ℤ)
    (hβ : ∀ j, (Mod : ℤ) ∣ β * v (σ j) - ε j * x j) : ∀ j, v (σ j) = x j :=
  lift_core hL (fun j => v (σ j)) (fun j => hpos _) (prim_comp_perm σ hprim)
    (by rw [ML_perm_gen]; exact hML) x hx j0 hx0 ε hε Mod hMod β hβ

/-- Tier-A instance: modulus `6 p` with `p >= 61` and entries of the shape at most `13`
(`28 * 13 = 364 < 366 <= 6 p`). -/
theorem lift_six_p (hL : Sext6.LRC 6) (v : Fin 7 → ℤ) (hpos : ∀ i, 0 < v i)
    (hprim : Sext6.Primitive v) (hML : ML v ≤ 1 / 8)
    (x : Fin 7 → ℤ) (hx : ∀ j, 0 < x j) (hx13 : ∀ j, x j ≤ 13) (j0 : Fin 7) (hx0 : x j0 = 1)
    (σ : Equiv.Perm (Fin 7)) (ε : Fin 7 → ℤ) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (p : ℕ) (hp : 61 ≤ p) (β : ℤ)
    (hβ : ∀ j, ((6 * p : ℕ) : ℤ) ∣ β * v (σ j) - ε j * x j) : ∀ j, v (σ j) = x j := by
  refine lift_one hL v hpos hprim hML x hx j0 hx0 σ ε hε (6 * p) ?_ β hβ
  intro j
  have h1 := hx13 j
  have h2 : ((6 * p : ℕ) : ℤ) = 6 * (p : ℤ) := by push_cast; ring
  have h3 : (61 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  rw [h2]
  omega

end Sext7
end LRSpectrumFull
