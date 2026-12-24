import Conjectures.TriangleLogSaving.Ny04.ProjProof
import Conjectures.TriangleLogSaving.Ny04.ProjPass00
import Conjectures.TriangleLogSaving.Ny04.ProjPass01
import Conjectures.TriangleLogSaving.Ny04.ProjPass02
import Conjectures.TriangleLogSaving.Ny04.ProjPass03
import Conjectures.TriangleLogSaving.Ny04.ProjPass04
import Conjectures.TriangleLogSaving.Ny04.ProjPass05
import Conjectures.TriangleLogSaving.Ny04.ProjPass06
import Conjectures.TriangleLogSaving.Ny04.ProjPass07
import Conjectures.TriangleLogSaving.Ny04.ProjPass08
import Conjectures.TriangleLogSaving.Ny04.ProjPass09
import Conjectures.TriangleLogSaving.Ny04.ProjPass10
import Conjectures.TriangleLogSaving.Ny04.ProjPass11
import Conjectures.TriangleLogSaving.Ny04.ProjPass12

namespace XFour.Projection

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma finalRows : ∀ n : Fin 65, goodRow (114+n.val) [] := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma allRows {i j k : ℕ} (ht : Tri i j k) : Certificate i j k := by
  have ub : i < 179 := Finset.mem_range.mp ht.1
  by_cases h : 114 ≤ i
  · have test : goodRow (114+(i-114)) [] := finalRows ⟨i-114, by omega⟩
    rw [show 114 + (i-114) = i by omega] at test
    exact row_ok test ht
  have hi : i < 114 := by omega
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass113 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass112 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass111 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass110 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass109 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass108 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass107 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass106 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass105 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass104 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass103 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass102 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass101 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass100 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass99 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass98 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass97 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass96 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass95 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass94 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass93 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass92 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass91 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass90 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass89 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass88 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass87 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass86 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass85 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass84 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass83 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass82 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass81 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass80 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass79 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass78 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass77 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass76 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass75 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass74 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass73 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass72 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass71 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass70 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass69 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass68 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass67 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass66 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass65 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass64 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass63 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass62 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass61 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass60 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass59 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass58 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass57 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass56 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass55 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass54 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass53 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass52 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass51 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass50 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass49 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass48 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass47 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass46 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass45 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass44 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass43 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass42 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass41 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass40 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass39 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass38 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass37 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass36 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass35 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass34 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass33 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass32 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass31 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass30 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass29 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass28 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass27 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass26 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass25 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass24 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass23 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass22 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass21 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass20 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass19 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass18 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass17 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass16 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass15 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass14 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass13 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass12 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass11 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass10 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass9 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass8 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass7 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass6 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass5 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass4 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass3 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass2 ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi
  · exact row_ok pass1 ht
  have eq : i = 0 := by omega
  subst i
  exact row_ok pass0 ht
end XFour.Projection

namespace XFour
open Projection

lemma safe_proj (i j k : ℕ) (ht : Tri i j k) (x y : ℕ)
    (hx : x ∈ I) (hy : y ∈ I) (_hxy : x < y) (hs : goodPair x y) (a b c d e : ℝ)
    (h : ∀ t : Fin 8, a * (adj (171 + t.val) i : ℝ) + b * (adj (171 + t.val) j : ℝ) +
      c * (adj (171 + t.val) k : ℝ) + d * (adj (171 + t.val) x : ℝ) +
      e * (adj (171 + t.val) y : ℝ) = 0) :
    (x ∉ ({i,j,k}:Finset ℕ) → d = 0) ∧ (y ∉ ({i,j,k}:Finset ℕ) → e = 0) := by
  obtain ⟨hj,hk,u,v,tape,n,ok⟩ := allRows ht
  exact safe_core i j k x y ht.1 hj hk hx hy hs ok a b c d e h
end XFour
