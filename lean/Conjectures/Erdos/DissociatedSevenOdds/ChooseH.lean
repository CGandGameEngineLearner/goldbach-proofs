import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.Count
import Conjectures.Erdos.DissociatedSevenOdds.ChooseModel
import Conjectures.Erdos.DissociatedSevenOdds.ChooseExact

/-! Bounds on how many targets can be missed on only one total of
balanced-free fours. -/

namespace SevenOdd
open Finset

variable {S L F : ZS} {p w k : ℤ}

namespace Shape

/-- Center and double all targets first, then divide the resulting set
of bad targets by the scale of the signed template. -/
private lemma transfer (hs : 5 ≤ S.card) (hf : 5 ≤ F.card) (hk : k ≠ 0)
    (eq : affine (-w) 2 S = affine 0 k F)
    (hl : ∀ v ∈ L, ∃ h : ℤ, Bad S v h) : L.card ≤ (candidates F).card := by
  have two : (2 : ℤ) ≠ 0 := by decide
  have hs' : 5 ≤ (affine (-w) 2 S).card := by rw [card_affine two]; exact hs
  have hh : ∀ u ∈ affine (2*(-w)) 2 L, ∃ h : ℤ, Bad (affine (-w) 2 S) u h := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_affine.mp hu
    obtain ⟨h,b⟩ := hl _ hv
    exact ⟨_,b.affine_push (-w) two⟩
  obtain ⟨M,_,nm,hm⟩ := transport_bad_targets eq hk (selectFour _ hs') hh
  rw [card_affine two] at nm
  exact nm.ge.trans (card_candidates hf hm)

private lemma four_magnitudes (hn : 6 ≤ S.card)
    (h : ∀ w ∈ L, (magnitudes S w).card < 5) : L.card ≤ hBound S.card := by
  have few (w : ℤ) (hw : w ∈ L) : S.card + (S \ matched S w).card ≤ 8 := by
    rw [few_unmatched]
    have := h w hw
    omega
  by_cases n6 : S.card = 6
  · have he : ∀ w ∈ L, (S \ matched S w).card ≤ 2 := by
      intro w hw
      have := few w hw
      omega
    rw [n6]
    exact (endpoint_count (by omega) he).trans (by decide)
  by_cases n7 : S.card = 7
  · have he : ∀ w ∈ L, (S \ matched S w).card ≤ 1 := by
      intro w hw
      have := few w hw
      omega
    rw [n7]
    exact (endpoint_count (by omega) he).trans (by decide)
  by_cases n8 : S.card = 8
  · have he : ∀ w ∈ L, (S \ matched S w).card ≤ 0 := by
      intro w hw
      have := few w hw
      omega
    rw [n8]
    exact (endpoint_count (by omega) he).trans (by decide)
  have empty : L = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have := few w hw
    omega
  rw [empty,card_empty]
  exact Nat.zero_le _

private lemma distinct_magnitudes (hw : w ∉ sums 2 S) :
    (magnitudes S w).card = S.card := by
  apply card_image_of_injOn
  intro x hx y hy he
  rcases abs_eq_abs.mp he with eq | eq
  · omega
  · by_contra ne
    apply hw
    refine mem_sums.mpr ⟨{x,y}, insert_subset hx (singleton_subset_iff.mpr hy), card_pair ne, ?_⟩
    rw [sum_pair ne,id_eq,id_eq]
    omega

private lemma pairs_preserved (hk : k ≠ 0) (eq : affine (-w) 2 S = affine 0 k F) :
    (sums 2 S).card = (sums 2 F).card := by
  have two : (2 : ℤ) ≠ 0 := by decide
  have h := congrArg (sums 2) eq
  rw [affine_sums two,affine_sums hk] at h
  have he := congrArg Finset.card h
  rwa [card_affine two,card_affine hk] at he

private lemma wrong_parity {t x : ℤ} (hp : residue S p 2) (ht : 2 ∣ t-(p+1))
    (hw : w = t-x) (hk : k ≠ 0)
    (eq : affine (-w) 2 S = affine 0 k {1,3,5,7,9})
    (hb : Bad (affine (-w) 2 S) 0 (4*(-w)+2*(t+x))) : False := by
  rw [eq] at hb
  have hs := positive_total hk hb
  have hm : 0+k*1 ∈ affine (-w) 2 S := by
    rw [eq]
    exact mem_affine_of_mem _ _ (by simp)
  obtain ⟨z,hz,ez⟩ := mem_affine.mp hm
  have := hp z hz
  omega

end Shape

/-- At six or more points the only case beyond the endpoint count
is the six-point signed template. -/
theorem H_bound (hn : 6 ≤ S.card) (h : ∀ w ∈ L, ∃ h : ℤ, Bad S w h) :
    L.card ≤ hBound S.card := by
  by_cases exc : ∃ w ∈ L, 5 ≤ (magnitudes S w).card
  · obtain ⟨w,hw,big⟩ := exc
    obtain ⟨v,hv⟩ := h w hw
    obtain ⟨m⟩ := Shape.model hv big
    have n : S.card = 6 := le_antisymm m.card_le hn
    have hf := Shape.transfer (show 5 ≤ S.card by omega)
      (m.outer_card.ge.trans' (by decide : 5 ≤ 6)) m.nz (m.eq_six hn) h
    rw [n]
    exact hf.trans (Shape.six_cases m.hi m.hl m.hn)
  · push Not at exc
    exact Shape.four_magnitudes hn exc

/-- In the five-point parity variant a bad target outside the ordinary
pair sums forces a template. The positive template has the wrong parity. -/
theorem H_five (hs : S.card = 5) (hp : residue S p 2)
    (h : ∀ w ∈ L, ∃ t x : ℤ, 2 ∣ t-(p+1) ∧ 2 ∣ x-(p+1) ∧
      w = t-x ∧ Bad S w (t+x)) : L.card ≤ (sums 2 S).card := by
  by_cases sub : L ⊆ sums 2 S
  · exact card_le_card sub
  obtain ⟨w,hw,nw⟩ := not_subset.mp sub
  obtain ⟨t,x,ht,_,eq,b⟩ := h w hw
  have hm := (Shape.distinct_magnitudes nw).trans hs
  obtain ⟨m⟩ := Shape.model b hm.ge
  have he := m.eq_five hs
  have centered : Bad (affine (-w) 2 S) 0 (4*(-w)+2*(t+x)) := by
    have hb := b.affine_push (-w) (by decide : (2 : ℤ) ≠ 0)
    rwa [show 2*(-w)+2*w = 0 by ring] at hb
  have pull := centered
  rw [he] at pull
  have hz : 0 ∈ Shape.candidates {m.i,m.j,m.l,m.n,9} := by
    apply Shape.mem_candidates m.inner_card.ge (h := ((4*(-w)+2*(t+x))-4*0)/m.scale)
    apply Bad.pull _ m.nz
    simpa only [mul_zero, add_zero] using pull
  rcases Shape.five_cases m.hi m.hj m.hl m.hn hz with le | pos
  · have hall : ∀ v ∈ L, ∃ h : ℤ, Bad S v h := by
      intro v hv
      obtain ⟨u,y,_,_,_,bh⟩ := h v hv
      exact ⟨u+y,bh⟩
    rw [Shape.pairs_preserved m.nz he]
    exact (Shape.transfer hs.ge m.inner_card.ge m.nz he hall).trans le
  · rw [pos] at he
    exact (Shape.wrong_parity hp ht eq m.nz he centered).elim

end SevenOdd
