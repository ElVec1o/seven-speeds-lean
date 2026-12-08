import LRSpectrumFull.Sext6.K7B.P199.Base
namespace K7B
-- negative controls at p = 199: every theorem below must be a REJECTION (= false)
theorem neg199_noShape0 : repOKA (shapesN.filter (· != Rl199.getD 0 [])) 199 WT2_199 WT3_199 WT6_199 (Rl199.getD 0 []) = false := by decide +kernel
theorem neg199_noShape1 : repOKA (shapesN.filter (· != Rl199.getD 1 [])) 199 WT2_199 WT3_199 WT6_199 (Rl199.getD 1 []) = false := by decide +kernel
theorem neg199_noShape2 : repOKA (shapesN.filter (· != Rl199.getD 4 [])) 199 WT2_199 WT3_199 WT6_199 (Rl199.getD 4 []) = false := by decide +kernel
theorem neg199_emptyShapes : repOKA [] 199 WT2_199 WT3_199 WT6_199 (Rl199.getD 0 []) = false := by decide +kernel
end K7B
