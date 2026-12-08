/-
`LRC6_sext : Sext6.LRC 6` (six distinct positive speeds have `ML >= 1/7`), a theorem of Barajas and Serra,
from the formal proof `BarajasSerra.LRC6_barajasSerra`.
-/
import LRSpectrumFull.Sext6.Height
import LRSpectrumFull.BarajasSerraLRC6Plan

namespace LRSpectrumFull
namespace Sext6

theorem LRC6_sext : Sext6.LRC 6 := by
  intro k hk v _ hpos
  have hk5 : k = 5 := by omega
  subst hk5
  have h := LRSpectrumFull.BarajasSerra.LRC6_barajasSerra v hpos
  have e : (1 : ℝ) / (((6 : ℕ) : ℝ) + 1) = 1 / ((5 : ℝ) + 2) := by norm_num
  exact e.trans_le h

end Sext6
end LRSpectrumFull

#print axioms LRSpectrumFull.Sext6.LRC6_sext
