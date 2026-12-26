import Conjectures.TriangleLogSaving.Oj02.Normals
import Conjectures.TriangleLogSaving.Oj02.PackProof
import Conjectures.TriangleLogSaving.Oj02.HistCount
import Conjectures.TriangleLogSaving.Oj02.Join
import Conjectures.TriangleLogSaving.Oj02.Tally

namespace OJ
open Alg
open scoped Classical
theorem done :
    allG.card = 15707520 ∧ survivors.card = 34924 ∧
      (X.powerset.filter fun t => ∃ g ∈ survivors, (175,t) ∈ g).card = 68 :=
  tally sums.1 sums.2.1 sums.2.2 (choices_nodup 175 (by decide)) rules_last
    (fun _ hm => (last_shape _ hm).1) full_correct (Pack.result_correct Pack.hist_count)
end OJ
