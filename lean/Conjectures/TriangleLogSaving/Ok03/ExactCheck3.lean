import Conjectures.TriangleLogSaving.Ok03.ExactDataO
import Conjectures.TriangleLogSaving.Ok03.ExactDataA
import Conjectures.TriangleLogSaving.Ok03.ExactCheck1

/- SPDX-License-Identifier: Apache-2.0 -/

namespace Conjectures.TriangleLogSaving.Ok03.ExactCheck3

open Conjectures.TriangleLogSaving.Ok03.ExactDataO
open Conjectures.TriangleLogSaving.Ok03.ExactDataA
open Conjectures.TriangleLogSaving.Ok03.ExactCheck1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem a5List_all_ok_c0 : ((a5List.drop 0).take 400).all (checkDetZero true) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem a5List_all_ok_c1 : ((a5List.drop 400).take 400).all (checkDetZero true) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem a5List_all_ok_c2 : ((a5List.drop 800).take 400).all (checkDetZero true) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem a5List_all_ok_c3 : ((a5List.drop 1200).take 400).all (checkDetZero true) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem a5List_all_ok_c4 : ((a5List.drop 1600).take 400).all (checkDetZero true) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem a5List_all_ok_c5 : ((a5List.drop 2000).take 400).all (checkDetZero true) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem a5List_all_ok_c6 : ((a5List.drop 2400).take 400).all (checkDetZero true) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem a5List_all_ok_c7 : ((a5List.drop 2800).take 400).all (checkDetZero true) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem a5List_all_ok_c8 : ((a5List.drop 3200).take 400).all (checkDetZero true) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem a5List_all_ok_c9 : ((a5List.drop 3600).take 400).all (checkDetZero true) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem a5List_all_ok_end : (a5List.drop 4000).all (checkDetZero true) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
theorem a5List_all_ok : a5List.all (checkDetZero true) = true := list_all_eq_drop_take (checkDetZero true) a5List 0 400 a5List_all_ok_c0 (list_all_eq_drop_take (checkDetZero true) a5List 400 400 a5List_all_ok_c1 (list_all_eq_drop_take (checkDetZero true) a5List 800 400 a5List_all_ok_c2 (list_all_eq_drop_take (checkDetZero true) a5List 1200 400 a5List_all_ok_c3 (list_all_eq_drop_take (checkDetZero true) a5List 1600 400 a5List_all_ok_c4 (list_all_eq_drop_take (checkDetZero true) a5List 2000 400 a5List_all_ok_c5 (list_all_eq_drop_take (checkDetZero true) a5List 2400 400 a5List_all_ok_c6 (list_all_eq_drop_take (checkDetZero true) a5List 2800 400 a5List_all_ok_c7 (list_all_eq_drop_take (checkDetZero true) a5List 3200 400 a5List_all_ok_c8 (list_all_eq_drop_take (checkDetZero true) a5List 3600 400 a5List_all_ok_c9 (a5List_all_ok_end))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem fpAList_all_ok_c0 : ((fpAList.drop 0).take 400).all (checkDetNZ true) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem fpAList_all_ok_c1 : ((fpAList.drop 400).take 400).all (checkDetNZ true) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem fpAList_all_ok_c2 : ((fpAList.drop 800).take 400).all (checkDetNZ true) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem fpAList_all_ok_c3 : ((fpAList.drop 1200).take 400).all (checkDetNZ true) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem fpAList_all_ok_c4 : ((fpAList.drop 1600).take 400).all (checkDetNZ true) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem fpAList_all_ok_end : (fpAList.drop 2000).all (checkDetNZ true) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
theorem fpAList_all_ok : fpAList.all (checkDetNZ true) = true := list_all_eq_drop_take (checkDetNZ true) fpAList 0 400 fpAList_all_ok_c0 (list_all_eq_drop_take (checkDetNZ true) fpAList 400 400 fpAList_all_ok_c1 (list_all_eq_drop_take (checkDetNZ true) fpAList 800 400 fpAList_all_ok_c2 (list_all_eq_drop_take (checkDetNZ true) fpAList 1200 400 fpAList_all_ok_c3 (list_all_eq_drop_take (checkDetNZ true) fpAList 1600 400 fpAList_all_ok_c4 (fpAList_all_ok_end)))))

end Conjectures.TriangleLogSaving.Ok03.ExactCheck3
