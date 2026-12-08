import LRSpectrumFull.Sext6.K7B.P71.Base
namespace K7B
-- negative controls at p = 71: every theorem below must be a REJECTION (= false)
theorem neg71_noShape0 : repOKA (shapesN.filter (· != Rl71.getD 0 [])) 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 0 []) = false := by decide +kernel
theorem neg71_noShape1 : repOKA (shapesN.filter (· != Rl71.getD 1 [])) 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 1 []) = false := by decide +kernel
theorem neg71_noShape2 : repOKA (shapesN.filter (· != Rl71.getD 69 [])) 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 69 []) = false := by decide +kernel
theorem neg71_emptyShapes : repOKA [] 71 WT2_71 WT3_71 WT6_71 (Rl71.getD 0 []) = false := by decide +kernel
end K7B
