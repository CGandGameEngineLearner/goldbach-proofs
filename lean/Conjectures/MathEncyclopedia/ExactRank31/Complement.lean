import Conjectures.MathEncyclopedia.ExactRank31.Project

namespace Elkies31.Cert.Stored
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem passedB : partB cfg data chart second = true := by decide +kernel
end Elkies31.Cert.Stored
