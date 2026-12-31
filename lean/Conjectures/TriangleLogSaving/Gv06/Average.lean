import Conjectures.TriangleLogSaving.Gv06.Tag
import Conjectures.TriangleLogSaving.Gv06.Dirty
import Conjectures.TriangleLogSaving.Gv06.Clash
import Conjectures.TriangleLogSaving.Gv06.Sum
import Conjectures.TriangleLogSaving.Gv06.Tot

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairG

open scoped Topology

open CellP

private theorem room {N b m Q : ℕ} {δ C : ℝ} {E : Finset Row}
    (h : Frame N b m Q) (hp : 0 < δ) (hd : 4000000 * δ ≤ 1)
    (hf : Few N δ) (f : Fair C N b)
    (hs : Supply N b m Q E) (e : Row) (he : e ∈ E) :
    (N:ℝ) ≤ 16000 * tau N ^ 2 * (fine b m E e).card := by
  let X := starts b
  let Y := X.filter fun x => ¬Clean (x+e.u) m e
  let Z := X.filter fun x => ¬Alone b E e x
  have hsub : X ⊆ fine b m E e ∪ (Y ∪ Z) := by
    intro x hx
    simp only [mem_union, Y, Z, fine, mem_filter]
    exact (or_iff_not_imp_left.mpr fun ho => by
      by_cases h1 : Clean (x+e.u) m e
      · exact .inr ⟨hx,fun h2 => ho ⟨hx,h1,h2⟩⟩
      exact .inl ⟨hx,h1⟩)
  have hcard : (X.card:ℝ) ≤ (fine b m E e).card + ((Y.card:ℝ)+Z.card) := by
    exact_mod_cast ((card_le_card hsub).trans (card_union_le _ _)).trans
      (Nat.add_le_add_left (card_union_le _ _) _)
  have h1 := dirty h hp hf e (hs.1 e he)
  have h2 := clash h hp hf hs e he
  change (Y.card:ℝ)*tau N^2 ≤ _ at h1
  change (Z.card:ℝ)*tau N^2 ≤ _ at h2
  have hstart : (b:ℝ) ≤ 2*tau N^2 * X.card := baseX h f
  have hn : (N:ℝ) ≤ 4000*b := by exact_mod_cast h.hi
  linarith only [h1,h2,hstart,hn,mul_le_mul_of_nonneg_right hcard (sq_nonneg (tau N)),
    mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg N),mul_nonneg hp.le (Nat.cast_nonneg N)]

theorem extract {N b m Q : ℕ} {δ C : ℝ} {E : Finset Row}
    (h : Frame N b m Q) (hc : 1 ≤ C) (hp : 0 < δ) (hd : 4000000 * δ ≤ 1)
    (hf : Few N δ) (f : Fair C N b)
    (hs : Supply N b m Q E) (hb : (N:ℝ) ≤ 40000*C * tau N^2 * E.card) :
    ∃ n ∈ Icc 1 N, (active b m E n).Nonempty ∧
      (N:ℝ)*adj n ≤ 2560000000*C * tau N^4 * (active b m E n).card := by
  have hn : 0 < N := by have := h.lo; have := h.bn; omega
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have ht := frame_t h
  have hc0 : 0 < C := by linarith
  have hsum := sum_le_sum (room h hp hd hf f hs)
  rw [sum_const,nsmul_eq_mul,← mul_sum,← Nat.cast_sum, ← sum_active h hs] at hsum
  let S := Icc 1 N
  let w := fun n => ((active b m E n).card:ℝ)
  have hmass : (N:ℝ)^2 ≤ 640000000*C * tau N^4 * ∑ n ∈ S, w n := by
    unfold w S
    rw [← Nat.cast_sum]
    linarith only [mul_le_mul_of_nonneg_left hsum (show 0 ≤ 40000*C*tau N^2 by positivity),
      mul_le_mul_of_nonneg_right hb hn'.le]
  by_contra! hh
  have hlt (n : ℕ) (hmem : n ∈ S) :
      2560000000*C * tau N^4 * w n < N*adj n := by
    by_cases hne : (active b m E n).Nonempty
    · exact hh n hmem hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hn0 : 0 < n := (mem_Icc.mp hmem).1
    have hphi := Nat.totient_pos.mpr hn0
    simp only [w,hne,card_empty,Nat.cast_zero,mul_zero,adj]
    positivity
  have hlt' := sum_lt_sum_of_nonempty (show S.Nonempty from ⟨N,mem_Icc.mpr ⟨hn,le_rfl⟩⟩) hlt
  rw [← mul_sum,← mul_sum] at hlt'
  have htot : (∑ n ∈ S, adj n) ≤ 4*(N:ℝ) := totalAdj N
  linarith only [hlt',hmass,mul_le_mul_of_nonneg_left htot hn'.le]

end PairG
