

import LRSpectrumFull.DValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace LRSpectrumFull

/-- **Runner coincidence at the pair-sum point.** At `t = k/(p+r)`, the
`r`-runner and the `p`-runner are equidistant from the integers. -/
theorem nid_runner_swap (p r k : ℤ) (hpr : ((p + r : ℤ) : ℝ) ≠ 0) :
    nearestIntDist ((r : ℝ) * ((k : ℝ) / ((p + r : ℤ) : ℝ)))
      = nearestIntDist ((p : ℝ) * ((k : ℝ) / ((p + r : ℤ) : ℝ))) := by
  have e : (r : ℝ) * ((k : ℝ) / ((p + r : ℤ) : ℝ))
      = -((p : ℝ) * ((k : ℝ) / ((p + r : ℤ) : ℝ))) + ((k : ℤ) : ℝ) := by
    field_simp
    push_cast
    ring
  rw [e, nearestIntDist_add_int, nearestIntDist_neg]

/-- **The pair-sum construction.** If at the parameter `t = k/(p+r)` both the
`p`-runner and the `q`-runner are at distance `≥ c` from the integers, then
`ML(p,q,r) ≥ c`. (The `r`-runner is automatically `≥ c` by `nid_runner_swap`,
so all three runners clear `c` and the gap — hence `ML` — does too.) -/
theorem ML_ge_at_pairsum (p q r k : ℤ) (c : ℝ) (hpr : ((p + r : ℤ) : ℝ) ≠ 0)
    (hp : c ≤ nearestIntDist ((p : ℝ) * ((k : ℝ) / ((p + r : ℤ) : ℝ))))
    (hq : c ≤ nearestIntDist ((q : ℝ) * ((k : ℝ) / ((p + r : ℤ) : ℝ)))) :
    c ≤ ML ![p, q, r] := by
  refine le_trans ?_ (gap_le_ML ![p, q, r] ((k : ℝ) / ((p + r : ℤ) : ℝ)))
  apply le_gap
  intro i
  fin_cases i
  · show c ≤ nearestIntDist ((![p, q, r] 0 : ℝ) * ((k : ℝ) / ((p + r : ℤ) : ℝ)))
    simpa using hp
  · show c ≤ nearestIntDist ((![p, q, r] 1 : ℝ) * ((k : ℝ) / ((p + r : ℤ) : ℝ)))
    simpa using hq
  · show c ≤ nearestIntDist ((![p, q, r] 2 : ℝ) * ((k : ℝ) / ((p + r : ℤ) : ℝ)))
    rw [show ((![p, q, r] 2 : ℤ) : ℝ) = (r : ℝ) by simp, nid_runner_swap p r k hpr]
    exact hp

end LRSpectrumFull
