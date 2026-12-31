import Conjectures.TriangleLogSaving.Gv06.Trim
import Conjectures.TriangleLogSaving.Gv06.Make

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairG

open scoped Topology

open CellP

private lemma each {N b m Q d : ℕ} {δ C : ℝ} (h : Frame N b m Q) (hc : 1 ≤ C)
    (hp : 0 < δ) (hs : 240*C*δ ≤ 1) (hf : Few N δ) (ht : Thin N δ)
    (f : Fair C N b) (hd : step b m d) :
    ∃ R : Finset Row, Trim N b m Q d R ∧ (N:ℝ) ≤ 80*C * tau N^3 * R.card := by
  obtain ⟨Z,hZ,hz⟩ := make h f hc hd
  obtain ⟨R,hR,hr⟩ := thin_out h hp hf ht hd hZ
  refine ⟨R,hR,?_⟩
  have hc0 : 0 < C := by linarith
  linarith only [hz, mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_left hr (show 0 ≤ 80*C by positivity)]

theorem supply {N b m Q : ℕ} {δ C : ℝ} (h : Frame N b m Q) (hc : 1 ≤ C)
    (hp : 0 < δ) (hs : 240*C*δ ≤ 1) (hf : Few N δ) (ht : Thin N δ)
    (f : Fair C N b) :
    ∃ E : Finset Row, Supply N b m Q E ∧ (N:ℝ) ≤ 40000*C * tau N^2 * E.card := by
  obtain ⟨D,hD,hlo,_⟩ := steps h
  have hall (d : ℕ) (hd : d ∈ D) := each h hc hp hs hf ht f ((hD d).mp hd)
  choose! R hR hsize using hall
  let E := D.biUnion R
  have mem (e : Row) (he : e ∈ E) :
      step b m e.d ∧ e ∈ R e.d ∧ Trim N b m Q e.d (R e.d) := by
    obtain ⟨d,hd,her⟩ := mem_biUnion.mp he
    have hr := hR d hd
    rw [(hr.1 e her).1]
    exact ⟨(hD d).mp hd,her,hr⟩
  refine ⟨E,⟨?_,?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨_,he,hr⟩ := mem e he
    exact (hr.1 e he).2.1
  · intro e he a ha hea
    obtain ⟨_,he,hr⟩ := mem e he
    obtain ⟨ha',ha,hr'⟩ := mem a ha
    have heq : e.d = a.d := by
      by_contra hd
      apply (hr.1 e he).2.2 a.d ha' hd
      rw [hea]
      exact (hr'.1 a ha).2.1.2.2.2.2.2.2.2.1
    exact hr.2.1 he (show a ∈ R e.d by rwa [heq]) hea
  · intro e he a ha hea
    obtain ⟨_,he,hr⟩ := mem e he
    obtain ⟨_,ha,_⟩ := mem a ha
    have hh : e.d = a.d ∧ e.y = a.y := Prod.mk.inj hea
    exact hr.2.2 he (show a ∈ R e.d by rwa [hh.1]) hh.2
  · have hdis : Set.PairwiseDisjoint (D : Set ℕ) R := by
      intro d hd c hc' hdc
      refine disjoint_left.mpr fun e he he' => hdc ?_
      exact ((hR d hd).1 e he).1.symm.trans ((hR c hc').1 e he').1
    have hsum := sum_le_sum hsize
    rw [sum_const,nsmul_eq_mul,← mul_sum] at hsum
    unfold E
    rw [card_biUnion hdis, Nat.cast_sum]
    apply le_of_mul_le_mul_left _ (frame_t h)
    linarith only [hsum,mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg N)]

end PairG
