import Conjectures.TriangleLogSaving.Pa03.Prune
namespace PA3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
theorem pairChecked : ((triples 181).all fun x => (triples 182).all (excludePair x)) = true := by decide +kernel
end PA3
