import Conjectures.TriangleLogSaving.Ol02.Quotient
import Conjectures.TriangleLogSaving.Ol02.Seal

namespace Trip

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma incl : allpacks.all (fun p => includes p.1) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma cov : coversAll allpacks = true := by decide +kernel

end Trip

namespace Trip
set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
lemma checkSeeds : verifiedBatch (allpacks.map Prod.fst) = true := by
  have e : allpacks.map Prod.fst = seedsA ++ (seedsB ++ seedsC) := by rfl
  rw [e]
  exact seal_append verifiedA (seal_append verifiedB verifiedC)
end Trip
