import Conjectures.ArxivProblems.BalancedDenseHalf.Network
import Conjectures.ArxivProblems.BalancedDenseHalf.Orbit0
import Conjectures.ArxivProblems.BalancedDenseHalf.Orbit1
import Conjectures.ArxivProblems.BalancedDenseHalf.Orbit2
import Conjectures.ArxivProblems.BalancedDenseHalf.Orbit3
import Conjectures.ArxivProblems.BalancedDenseHalf.Orbit4
import Conjectures.ArxivProblems.BalancedDenseHalf.Orbit5
import Conjectures.ArxivProblems.BalancedDenseHalf.Orbit6
import Conjectures.ArxivProblems.BalancedDenseHalf.Orbit7
import Conjectures.ArxivProblems.BalancedDenseHalf.Reach0
import Conjectures.ArxivProblems.BalancedDenseHalf.Reach1
import Conjectures.ArxivProblems.BalancedDenseHalf.Reach2
import Conjectures.ArxivProblems.BalancedDenseHalf.Reach3

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH.Flag

def reps : List ℕ := [
    0, 1, 3, 11, 12, 13, 30, 75, 76, 77, 86, 94,
    222, 236, 1099, 1100, 1101, 1108, 1109, 1110, 1118, 1182, 1184, 1185,
    1187, 1196, 1197, 1246, 1260, 1456, 1457, 1459, 3294, 3308, 3440, 3448,
    3576, 7672]

theorem cover_exact : (reps.map (fun m => marks (net m))).foldr Nat.lor 0 = covered := by
  simp only [reps,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,
    result0.2, result1.2, result3.2, result11.2, result12.2, result13.2, result30.2, result75.2, result76.2, result77.2, result86.2, result94.2, result222.2, result236.2, result1099.2, result1100.2, result1101.2, result1108.2, result1109.2, result1110.2, result1118.2, result1182.2, result1184.2, result1185.2, result1187.2, result1196.2, result1197.2, result1246.2, result1260.2, result1456.2, result1457.2, result1459.2, result3294.2, result3308.2, result3440.2, result3448.2, result3576.2, result7672.2]
  decide +kernel

theorem all_gains (m : ℕ) (h : m ∈ reps) : 0 ≤ gain (net m) := by
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact result0.1
  · exact result1.1
  · exact result3.1
  · exact result11.1
  · exact result12.1
  · exact result13.1
  · exact result30.1
  · exact result75.1
  · exact result76.1
  · exact result77.1
  · exact result86.1
  · exact result94.1
  · exact result222.1
  · exact result236.1
  · exact result1099.1
  · exact result1100.1
  · exact result1101.1
  · exact result1108.1
  · exact result1109.1
  · exact result1110.1
  · exact result1118.1
  · exact result1182.1
  · exact result1184.1
  · exact result1185.1
  · exact result1187.1
  · exact result1196.1
  · exact result1197.1
  · exact result1246.1
  · exact result1260.1
  · exact result1456.1
  · exact result1457.1
  · exact result1459.1
  · exact result3294.1
  · exact result3308.1
  · exact result3440.1
  · exact result3448.1
  · exact result3576.1
  · exact result7672.1

theorem panels (i : ℕ) (hi : i < 32) : panel i = true := by
  match i with
  | 0 => exact pass0
  | 1 => exact pass1
  | 2 => exact pass2
  | 3 => exact pass3
  | 4 => exact pass4
  | 5 => exact pass5
  | 6 => exact pass6
  | 7 => exact pass7
  | 8 => exact pass8
  | 9 => exact pass9
  | 10 => exact pass10
  | 11 => exact pass11
  | 12 => exact pass12
  | 13 => exact pass13
  | 14 => exact pass14
  | 15 => exact pass15
  | 16 => exact pass16
  | 17 => exact pass17
  | 18 => exact pass18
  | 19 => exact pass19
  | 20 => exact pass20
  | 21 => exact pass21
  | 22 => exact pass22
  | 23 => exact pass23
  | 24 => exact pass24
  | 25 => exact pass25
  | 26 => exact pass26
  | 27 => exact pass27
  | 28 => exact pass28
  | 29 => exact pass29
  | 30 => exact pass30
  | 31 => exact pass31
  | n + 32 => omega

theorem exhaustive (m : ℕ) (hm : m < 32768) : testMask m = true := by
  have h := panels (m/1024) (by omega)
  unfold panel at h
  have hh := List.all_eq_true.mp h (m % 1024) (List.mem_range.mpr (by omega))
  rw [Nat.div_add_mod] at hh
  exact hh

theorem triangle_edge {m t : ℕ} (h : rejected m t = true)
    {i j : Index} (he : net t i j = true) : net m i j = true := by
  have hd := congrArg (fun x => net x i j) (show m &&& t = t from beq_iff_eq.mp h)
  simp only [net,Nat.testBit_and] at hd he
  simpa [net,he] using hd

theorem gain_nonneg {B : Net} (hs : Symm B)
    (ht : ∀ i j k, B i j = true → B j k = true → B i k = true → False) :
    0 ≤ gain B := by
  have he := exhaustive _ (code_lt B)
  rw [testMask,Bool.or_eq_true] at he
  rcases he with h|h
  · rw [← cover_exact] at h
    obtain ⟨l,hl,hm⟩ := bit_in_fold _ _ h
    obtain ⟨m,hmem,rfl⟩ := List.mem_map.mp hl
    rw [reached hs hm]
    exact all_gains m hmem
  obtain ⟨t,ht',hr⟩ := List.any_eq_true.mp h
  obtain ⟨i,j,k,hij,hjk,hik,a,b,c⟩ := forbidden_edges _ ht'
  exact (ht i j k ((code_edge hs hij).symm.trans (triangle_edge hr a))
    ((code_edge hs hjk).symm.trans (triangle_edge hr b))
    ((code_edge hs hik).symm.trans (triangle_edge hr c))).elim

end BDH.Flag
