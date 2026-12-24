import Conjectures.MathEncyclopedia.ExactRank30.Inputs

namespace Elkies30.Cert.Stored
set_option maxRecDepth 70000 in
theorem passedB : partB cfg data chart second = true := by decide +kernel
end Elkies30.Cert.Stored
