

import LRSpectrumFull.DValue
import Mathlib.Data.Fin.VecNotation

namespace LRSpectrumFull

/-- **The reduction.** If the covering-radius inequality `ML ≥ 1/3 − 3/(4·s)`
holds for the triple (here `s = p+q+r > 0`), then `D ≥ 3/14` forces the
coordinate sum to be at most `15`. Pure arithmetic from `D = 1/2 − ML`. -/
theorem sum_le_of_ML_bound (p q r : ℤ) (hs : 0 < p + q + r)
    (hbound : (1 : ℝ) / 3 - 3 / (4 * ((p + q + r : ℤ) : ℝ)) ≤ ML ![p, q, r])
    (hD : (3 : ℝ) / 14 ≤ D ![p, q, r]) :
    p + q + r ≤ 15 := by
  have hsr : (0 : ℝ) < ((p + q + r : ℤ) : ℝ) := by exact_mod_cast hs
  -- D ≥ 3/14 ⟹ ML ≤ 2/7
  have hML : ML ![p, q, r] ≤ 2 / 7 := by simp only [D] at hD; linarith
  -- chain: 1/3 − 3/(4s) ≤ ML ≤ 2/7
  have hchain : (1 : ℝ) / 3 - 3 / (4 * ((p + q + r : ℤ) : ℝ)) ≤ 2 / 7 := le_trans hbound hML
  -- ⟹ 1/21 ≤ 3/(4s)
  have h121 : (1 : ℝ) / 21 ≤ 3 / (4 * ((p + q + r : ℤ) : ℝ)) := by linarith
  -- ⟹ 4s ≤ 63
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ((p + q + r : ℤ) : ℝ))] at h121
  have hreal : (4 : ℝ) * ((p + q + r : ℤ) : ℝ) ≤ 63 := by linarith
  have hint : 4 * (p + q + r) ≤ 63 := by exact_mod_cast hreal
  omega

/-- The full reduction, packaged: the covering-radius inequality for a triple
implies the coordinate sum is `≤ 15` whenever `D ≥ 3/14` — hence (with
`D3Classify`, coords `≤ 30 ⊇ sum ≤ 15`) the entire `L₃` classification follows
from this one inequality. -/
theorem D_ge_threshold_sum_bounded (p q r : ℤ) (hs : 0 < p + q + r)
    (hbound : (1 : ℝ) / 3 - 3 / (4 * ((p + q + r : ℤ) : ℝ)) ≤ ML ![p, q, r])
    (hD : (3 : ℝ) / 14 ≤ D ![p, q, r]) :
    p + q + r ≤ 15 ∧ p ≤ 13 ∧ q ≤ 13 ∧ r ≤ 13 ∨ ¬ (0 < p ∧ 0 < q ∧ 0 < r) := by
  by_cases hpos : 0 < p ∧ 0 < q ∧ 0 < r
  · left
    obtain ⟨hp, hq, hr⟩ := hpos
    have hsum := sum_le_of_ML_bound p q r hs hbound hD
    refine ⟨hsum, ?_, ?_, ?_⟩ <;> omega
  · right; exact hpos

end LRSpectrumFull
