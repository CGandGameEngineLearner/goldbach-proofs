import Conjectures.TriangleLogSaving.Ow03.MidBase

namespace OW03.Mid

private def ids : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41]
private theorem ids_eq : ids = List.range 42 := by decide +kernel

private def partners (r b : ℕ) := ids.filter fun c => (group b c).testBit r

def quick (i j k r : ℕ) : Bool :=
  ids.all fun b =>
    (partners r b).all fun c => combined i j k b c == tags i j k

def simple (x : Trio × ℕ) : Bool :=
  let i := x.1.1
  let j := x.1.2.1
  let k := x.1.2.2
  if det2 u p i j == 0 then quick i k j x.2 else quick i j k x.2
def block (lo n : ℕ) : Bool :=
  ((plans.drop lo).take n).all simple

theorem merge {a l n : ℕ} (x : block a l = true) (y : block (a+l) n = true) :
    block a (l+n) = true := by
  unfold block at *
  rw [List.take_add,List.all_append,List.drop_drop,x,y,Bool.true_and]

private theorem verifies {i j k r : ℕ} (good : quick i j k r = true) : test i j k r = true := by
  apply List.all_eq_true.mpr
  intro bc hbc
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp hbc
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
  unfold quick partners at good
  rw [ids_eq] at good
  exact List.all_eq_true.mp (List.all_eq_true.mp good b hb) c hc

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem plans_size : plans.length = 1032 := by decide +kernel

theorem complete (h : block 0 1032 = true) : plans.all check = true := by
  rw [block,List.drop_zero,← plans_size,List.take_length] at h
  refine List.all_eq_true.mpr fun tr ht => ?_
  have test := List.all_eq_true.mp h tr ht
  dsimp only [simple] at test
  dsimp only [check]
  split at test
  · rename_i swap
    rw [ite_eq_left swap]
    exact verifies test
  · rename_i swap
    rw [ite_eq_right swap]
    exact verifies test

end OW03.Mid
