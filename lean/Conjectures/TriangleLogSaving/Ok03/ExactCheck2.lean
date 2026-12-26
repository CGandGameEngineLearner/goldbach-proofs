import Conjectures.TriangleLogSaving.Ok03.ExactDataO
import Conjectures.TriangleLogSaving.Ok03.ExactDataA
import Conjectures.TriangleLogSaving.Ok03.ExactCheck1

/- SPDX-License-Identifier: Apache-2.0 -/

namespace Conjectures.TriangleLogSaving.Ok03.ExactCheck2

open Conjectures.TriangleLogSaving.Ok03.ExactDataO
open Conjectures.TriangleLogSaving.Ok03.ExactDataA
open Conjectures.TriangleLogSaving.Ok03.ExactCheck1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem o5List_all_ok_c0 : ((o5List.drop 0).take 400).all (checkDetZero false) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem o5List_all_ok_c1 : ((o5List.drop 400).take 400).all (checkDetZero false) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem o5List_all_ok_c2 : ((o5List.drop 800).take 400).all (checkDetZero false) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem o5List_all_ok_c3 : ((o5List.drop 1200).take 400).all (checkDetZero false) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem o5List_all_ok_c4 : ((o5List.drop 1600).take 400).all (checkDetZero false) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem o5List_all_ok_c5 : ((o5List.drop 2000).take 400).all (checkDetZero false) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem o5List_all_ok_c6 : ((o5List.drop 2400).take 400).all (checkDetZero false) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem o5List_all_ok_c7 : ((o5List.drop 2800).take 400).all (checkDetZero false) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem o5List_all_ok_end : (o5List.drop 3200).all (checkDetZero false) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
theorem o5List_all_ok : o5List.all (checkDetZero false) = true := list_all_eq_drop_take (checkDetZero false) o5List 0 400 o5List_all_ok_c0 (list_all_eq_drop_take (checkDetZero false) o5List 400 400 o5List_all_ok_c1 (list_all_eq_drop_take (checkDetZero false) o5List 800 400 o5List_all_ok_c2 (list_all_eq_drop_take (checkDetZero false) o5List 1200 400 o5List_all_ok_c3 (list_all_eq_drop_take (checkDetZero false) o5List 1600 400 o5List_all_ok_c4 (list_all_eq_drop_take (checkDetZero false) o5List 2000 400 o5List_all_ok_c5 (list_all_eq_drop_take (checkDetZero false) o5List 2400 400 o5List_all_ok_c6 (list_all_eq_drop_take (checkDetZero false) o5List 2800 400 o5List_all_ok_c7 (o5List_all_ok_end))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem fpOList_all_ok_c0 : ((fpOList.drop 0).take 400).all (checkDetNZ false) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem fpOList_all_ok_c1 : ((fpOList.drop 400).take 400).all (checkDetNZ false) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem fpOList_all_ok_c2 : ((fpOList.drop 800).take 400).all (checkDetNZ false) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem fpOList_all_ok_c3 : ((fpOList.drop 1200).take 400).all (checkDetNZ false) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem fpOList_all_ok_c4 : ((fpOList.drop 1600).take 400).all (checkDetNZ false) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem fpOList_all_ok_c5 : ((fpOList.drop 2000).take 400).all (checkDetNZ false) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem fpOList_all_ok_end : (fpOList.drop 2400).all (checkDetNZ false) = true := Eq.refl true
set_option maxHeartbeats 8000000 in
theorem fpOList_all_ok : fpOList.all (checkDetNZ false) = true := list_all_eq_drop_take (checkDetNZ false) fpOList 0 400 fpOList_all_ok_c0 (list_all_eq_drop_take (checkDetNZ false) fpOList 400 400 fpOList_all_ok_c1 (list_all_eq_drop_take (checkDetNZ false) fpOList 800 400 fpOList_all_ok_c2 (list_all_eq_drop_take (checkDetNZ false) fpOList 1200 400 fpOList_all_ok_c3 (list_all_eq_drop_take (checkDetNZ false) fpOList 1600 400 fpOList_all_ok_c4 (list_all_eq_drop_take (checkDetNZ false) fpOList 2000 400 fpOList_all_ok_c5 (fpOList_all_ok_end))))))

end Conjectures.TriangleLogSaving.Ok03.ExactCheck2
