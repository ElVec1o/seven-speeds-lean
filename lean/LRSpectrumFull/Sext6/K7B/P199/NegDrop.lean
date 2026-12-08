import LRSpectrumFull.Sext6.K7B.P199.Base
namespace K7B
-- drop every dilation certificate of shape 0 = (1..7), in the sub-root 0 (9174 Lean nodes) that contains a leaf of its class: must be rejected
theorem neg199_dropD0_g0 : dfsG (leafB7 199 Rl199 (Dl199.filter (fun e => e.2.1 != 0))) T199 M199 W199 4 78614025843652407689243262976 2 194 = false := by decide +kernel
end K7B
