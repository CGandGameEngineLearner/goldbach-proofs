import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.Check0
import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.Check1
import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.Check2
import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.Check3
import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.Check4
import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.Check5
import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.Check6
import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.Check7
import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.Check8
import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.Check9
import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.Check10
import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.Check11
import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.Check12
import Conjectures.Cuts.Refute522bdefa1faf0945fb3569e7.Check13

namespace KAO
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 780000000 in
lemma allRoots : (List.range 178).all goodRoot = true := by
  change ([0,1] ++
    [2] ++
    [3] ++
    [4] ++
    [5] ++
    [6] ++
    [7] ++
    [8] ++
    [9] ++
    [10,11,12] ++
    [13,14,15] ++
    [16,17,18] ++
    [19,20,21,22,23,24,25,26] ++
    [27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177]).all goodRoot = true
  simp only [List.all_append,root0,root1,root2,root3,root4,root5,root6,root7,root8,root9,root10,root11,root12,root13,Bool.and_self]

lemma rootOK : ∀ i ∈ I, goodRoot i = true := by
  intro i hi
  exact List.all_eq_true.mp allRoots i (List.mem_range.mpr (mem_range.mp hi))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 780000000 in
lemma emptyOK : valid [] = true := by decide +kernel

end KAO
