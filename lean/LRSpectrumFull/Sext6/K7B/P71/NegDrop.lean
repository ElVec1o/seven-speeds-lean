import LRSpectrumFull.Sext6.K7B.P71.Base
namespace K7B
-- drop every dilation certificate of shape 0 = (1..7), in the sub-root 0 (2886 Lean nodes) that contains a leaf of its class: must be rejected
theorem neg71_dropD0_g0 : dfsG (leafB7 71 Rl71 (Dl71.filter (fun e => e.2.1 != 0))) T71 M71 W71 5 65495101440 2 130 = false := by decide +kernel
end K7B
