
import LRSpectrumFull.DSignFlip
import Mathlib.Data.Fin.VecNotation

namespace LRSpectrumFull

theorem D_flip0 (a b c : ℤ) : D ![-a, b, c] = D ![a, b, c] := by
  have h := D_sign_flip ![a, b, c] 0; simpa using h

theorem D_flip1 (a b c : ℤ) : D ![a, -b, c] = D ![a, b, c] := by
  have h := D_sign_flip ![a, b, c] 1; simpa using h

theorem D_flip2 (a b c : ℤ) : D ![a, b, -c] = D ![a, b, c] := by
  have h := D_sign_flip ![a, b, c] 2; simpa using h

/-- **Sign normalization (the `(ℤ/2)³` part of W(B₃)).** `D` is invariant under
componentwise absolute value. -/
theorem D_abs3 (a b c : ℤ) : D ![|a|, |b|, |c|] = D ![a, b, c] := by
  rcases abs_choice a with ha | ha <;> rcases abs_choice b with hb | hb <;>
    rcases abs_choice c with hc | hc <;> rw [ha, hb, hc] <;>
    simp only [D_flip0, D_flip1, D_flip2]

end LRSpectrumFull
