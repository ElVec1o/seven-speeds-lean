import LRSpectrumFull.Sext6.K7B.P71.Base
namespace K7B
-- wrong dilation multiplier u+1 on every certificate, sub-root 7 (1265 Lean nodes): must be rejected
theorem neg71_wrongU_g7 : dfsG (leafB7 71 Rl71 (Dl71.map fun e => (e.1, e.2.1, e.2.2 + 1))) T71 M71 W71 5 66029614080 2172748162 4294967298 = false := by decide +kernel
end K7B
