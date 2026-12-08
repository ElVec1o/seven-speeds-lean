import LRSpectrumFull.Sext6.K7B.P199.Base
namespace K7B
-- wrong dilation multiplier u+1 on every certificate, sub-root 340 (3487 Lean nodes): must be rejected
theorem neg199_wrongU_g340 : dfsG (leafB7 199 Rl199 (Dl199.map fun e => (e.1, e.2.1, e.2.2 + 1))) T199 M199 W199 4 1002640755519145815065170542592 58258394282919740531900802 2475884800937243419443462146 = false := by decide +kernel
end K7B
