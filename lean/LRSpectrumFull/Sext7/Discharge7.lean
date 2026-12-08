import LRSpectrumFull.Sext7.Statement
import LRSpectrumFull.Sext7.Count
import LRSpectrumFull.Sext7.TierA71
import LRSpectrumFull.Sext7.TierA101
import LRSpectrumFull.Sext7.TierA103
import LRSpectrumFull.Sext7.TierA107
import LRSpectrumFull.Sext7.TierA127
import LRSpectrumFull.Sext7.TierA131
import LRSpectrumFull.Sext7.TierA137
import LRSpectrumFull.Sext7.TierA139
import LRSpectrumFull.Sext7.TierA149
import LRSpectrumFull.Sext7.TierA151
import LRSpectrumFull.Sext7.TierA157
import LRSpectrumFull.Sext7.TierA163
import LRSpectrumFull.Sext7.TierA167
import LRSpectrumFull.Sext7.TierA173
import LRSpectrumFull.Sext7.TierA179
import LRSpectrumFull.Sext7.TierA181
import LRSpectrumFull.Sext7.TierA191
import LRSpectrumFull.Sext7.TierA193
import LRSpectrumFull.Sext7.TierA197
import LRSpectrumFull.Sext7.TierA199
import LRSpectrumFull.Sext7.TierA211
import LRSpectrumFull.Sext7.TierA223
import LRSpectrumFull.Sext7.TierA227
import LRSpectrumFull.Sext7.TierA229
import LRSpectrumFull.Sext7.TierA233
import LRSpectrumFull.Sext7.TierA239
import LRSpectrumFull.Sext7.TierA241

/-
`residueData7_P27`: the per-prime statement `TierA7 p` for the 27 primes `p` of `Sext7.Count`, from the
kernel-checked certificates (`Sext7.TierA<p>`, `Sext6.K7B.P<p>`).
-/
namespace LRSpectrumFull
namespace Sext7

theorem residueData7_P27 : ResidueData7 P27 := by
  intro p hp
  unfold P27 at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by norm_num, tierA7_71⟩
  · exact ⟨by norm_num, by norm_num, tierA7_101⟩
  · exact ⟨by norm_num, by norm_num, tierA7_103⟩
  · exact ⟨by norm_num, by norm_num, tierA7_107⟩
  · exact ⟨by norm_num, by norm_num, tierA7_127⟩
  · exact ⟨by norm_num, by norm_num, tierA7_131⟩
  · exact ⟨by norm_num, by norm_num, tierA7_137⟩
  · exact ⟨by norm_num, by norm_num, tierA7_139⟩
  · exact ⟨by norm_num, by norm_num, tierA7_149⟩
  · exact ⟨by norm_num, by norm_num, tierA7_151⟩
  · exact ⟨by norm_num, by norm_num, tierA7_157⟩
  · exact ⟨by norm_num, by norm_num, tierA7_163⟩
  · exact ⟨by norm_num, by norm_num, tierA7_167⟩
  · exact ⟨by norm_num, by norm_num, tierA7_173⟩
  · exact ⟨by norm_num, by norm_num, tierA7_179⟩
  · exact ⟨by norm_num, by norm_num, tierA7_181⟩
  · exact ⟨by norm_num, by norm_num, tierA7_191⟩
  · exact ⟨by norm_num, by norm_num, tierA7_193⟩
  · exact ⟨by norm_num, by norm_num, tierA7_197⟩
  · exact ⟨by norm_num, by norm_num, tierA7_199⟩
  · exact ⟨by norm_num, by norm_num, tierA7_211⟩
  · exact ⟨by norm_num, by norm_num, tierA7_223⟩
  · exact ⟨by norm_num, by norm_num, tierA7_227⟩
  · exact ⟨by norm_num, by norm_num, tierA7_229⟩
  · exact ⟨by norm_num, by norm_num, tierA7_233⟩
  · exact ⟨by norm_num, by norm_num, tierA7_239⟩
  · exact ⟨by norm_num, by norm_num, tierA7_241⟩

end Sext7
end LRSpectrumFull

#print axioms LRSpectrumFull.Sext7.residueData7_P27
