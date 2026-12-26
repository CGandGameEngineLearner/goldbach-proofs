import Conjectures.TriangleLogSaving.Oj02.Aggregate
import Conjectures.TriangleLogSaving.Oj02.Count0
import Conjectures.TriangleLogSaving.Oj02.Count4
import Conjectures.TriangleLogSaving.Oj02.Count8
import Conjectures.TriangleLogSaving.Oj02.Count12
import Conjectures.TriangleLogSaving.Oj02.Count16
import Conjectures.TriangleLogSaving.Oj02.Count20
import Conjectures.TriangleLogSaving.Oj02.Count24
import Conjectures.TriangleLogSaving.Oj02.Count28
import Conjectures.TriangleLogSaving.Oj02.Count32
import Conjectures.TriangleLogSaving.Oj02.Count36
import Conjectures.TriangleLogSaving.Oj02.Count40
import Conjectures.TriangleLogSaving.Oj02.Count44
import Conjectures.TriangleLogSaving.Oj02.Count48
import Conjectures.TriangleLogSaving.Oj02.Count52
import Conjectures.TriangleLogSaving.Oj02.Count56
import Conjectures.TriangleLogSaving.Oj02.Count60
import Conjectures.TriangleLogSaving.Oj02.Count64
import Conjectures.TriangleLogSaving.Oj02.Count68
import Conjectures.TriangleLogSaving.Oj02.Count72
namespace OJ.Alg
def records : List Rec := entries0 ++ entries4 ++ entries8 ++ entries12 ++ entries16 ++ entries20 ++ entries24 ++ entries28 ++ entries32 ++ entries36 ++ entries40 ++ entries44 ++ entries48 ++ entries52 ++ entries56 ++ entries60 ++ entries64 ++ entries68 ++ entries72

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem sums :
    (last.map fullCount).sum = 15707520 ∧
    (last.map Pack.result).sum = 34924 ∧
    (last.filter (fun m => Pack.result m != 0)).length = 68 := by
  refine aggregate records (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [records,List.all_append,test0,test4,test8,test12,test16,test20,test24,test28,test32,test36,test40,test44,test48,test52,test56,test60,test64,test68,test72,Bool.and_self]
end OJ.Alg
