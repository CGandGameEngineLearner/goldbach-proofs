import Conjectures.MathEncyclopedia.ExactRank31.Inputs

namespace Elkies31.Cert.Stored
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem passedA : partA cfg data first = true := by decide +kernel
end Elkies31.Cert.Stored
