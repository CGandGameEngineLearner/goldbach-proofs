import Conjectures.TriangleLogSaving.Ks05.Separate
import Conjectures.TriangleLogSaving.Ks05.SweepData

/- SPDX-License-Identifier: Apache-2.0
   The support argument follows KBScene.recover_bucket in Separate,
   adapted from fyyyaug's JD05. The second set here is the new pair. -/
namespace KAO
open Finset KBScene SweepCert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
private lemma screens : ∀ p ∈ parents, screen (rowList p ++ [70,145]) = true := by
  decide +kernel

private lemma sweepGap (p : ℕ) (hp : p ∈ parents) (A : Finset ℕ)
    (ha : A ⊆ r p ∪ {70,145}) (hc : 1 < A.card) (e : ℕ)
    (ne : ∀ x ∈ A, ∀ i ∈ J, i ≠ e → r i ∩ (r p ∪ {70,145}) ≠ {x}) :
    clash e (r p ∪ {70,145}) A := by
  have eq : (rowList p ++ [70,145]).toFinset = r p ∪ {70,145} := by
    rw [List.toFinset_append,(tableOk p (indices_ok.2 hp)).1]
    simp
  rw [← eq] at ha ne ⊢
  exact screen_ok (screens p hp) ha hc e (fun x hx i hi he =>
    Classical.byContradiction fun h => ne x hx i hi h he)

private lemma spareGap (e p : ℕ) (hp : p ∈ parents) :
    ∃ k ∈ J, k ≠ e ∧ Disjoint (r k) (r p ∪ {70,145}) := by
  by_cases h : e < 68
  · obtain ⟨i,hi,_⟩ := spare₂ p hp p hp
    have da : ∀ j : Fin 5, Disjoint (r (68+j.val)) ({70,145} : Finset ℕ) := by decide +kernel
    exact ⟨68+i.val,mem_range.mpr (by omega),by omega,disjoint_union_right.mpr ⟨hi,da i⟩⟩
  obtain ⟨i,hi,_⟩ := spare₁ p hp p hp
  have da : ∀ j : Fin 6, Disjoint (r (28+j.val)) ({70,145} : Finset ℕ) := by decide +kernel
  exact ⟨28+i.val,mem_range.mpr (by omega),by omega,disjoint_union_right.mpr ⟨hi,da i⟩⟩

open scoped Classical in
private lemma recoverGap {e p : ℕ} {m d : ℕ → ℝ}
    (h : Scene e m d) (pairs : pairOK) (hp : p ∈ parents)
    (hs : live m ⊆ r p ∪ {70,145}) : ∀ x ∈ D, d x = 0 := by
  have vac := spareGap e p hp
  intro x hx
  by_contra hn
  have hz := total_zero h hs vac
  have hc := many h pairs hz ⟨x,mem_filter.mpr ⟨hx,hn⟩⟩
  have ha := light_size h hc
  have sub := h.incl.trans hs
  obtain ⟨i,hi,ie,j,hj,je,oi,oj,ds⟩ :=
    sweepGap p hp (light m d) ((filter_subset ..).trans sub) ha e (expose_light h hz hs)
  have hd : diff d = light m d := by
    refine Subset.antisymm ?_ (filter_subset ..)
    intro y hy
    refine mem_filter.mpr ⟨hy,fun u => ?_⟩
    by_cases iy : y ∈ r i
    · apply no_bright h hz ha hj je oj hy u
      exact fun jy => disjoint_left.mp ds (mem_inter.mpr ⟨iy,sub hy⟩) (mem_inter.mpr ⟨jy,sub hy⟩)
    exact no_bright h hz ha hi ie oi hy u iy
  rw [← hd] at oi oj
  have hh := full h (inter_subset_left.trans (inside hi)) (inter_subset_left.trans (inside hj))
    (restrict_bal h hs hi (iso_bal h hz hi ie oi)) (restrict_bal h hs hj (iso_bal h hz hj je oj)) ds
  have le : diff d ⊆ (r i ∩ diff d) ∪ (r j ∩ diff d) := by
    intro z hz'
    rcases mem_union.mp (hh (h.incl hz')) with hi'|hj'
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hi').1,hz'⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hj').1,hz'⟩)
  have le' := (hc.trans (card_le_card le)).trans (card_union_le _ _)
  omega

lemma noGap (e : ℕ) (w v : ℕ → ℝ) (hw : Good w) (hv : Good v)
    (hg : ∀ i ∈ J, i ≠ e → sc w (r i) ^ 2 = sc v (r i) ^ 2)
    (hn : ¬ ∀ x ∈ D, w x = v x) (pair : pairOK)
    (hpair : sc w {70,145} ^ 2 = sc v {70,145} ^ 2)
    (i : ℕ) (hi : i ∈ J) (ine : i ≠ e) (hnz : sc (w-v) (r i) ≠ 0)
    (dis : Disjoint (r i) ({70,145} : Finset ℕ)) : sc (w-v) {70,145} = 0 := by
  by_contra hgap
  have h : Scene e (w+v) (w-v) := make_scene hw.1 hv.1 hw.2 (by
    intro k hk ke
    rw [← readout w hk, ← readout v hk]
    exact hg k hk ke)
  have sx : ({70,145} : Finset ℕ) ⊆ D := by decide
  have half : Half (w+v) {70,145} := by
    have eq := sq_eq_sq_iff_eq_or_eq_neg.mp hpair
    simp only [readSet _ sx,Half,Pi.sub_apply,Pi.add_apply,sum_add_distrib,sum_sub_distrib] at eq hgap ⊢
    rcases eq with eq|eq
    · exact (hgap (by linarith only [eq])).elim
    · linarith only [eq]
  rw [readout (w-v) hi] at hnz
  have sub := full h (inside hi) sx (h.bal i hi ine hnz) half dis
  obtain ⟨p,hp,hu⟩ := parentOK i hi
  have hz := recoverGap h pair hp (sub.trans (union_subset_union hu Subset.rfl))
  exact hn fun x hx => sub_eq_zero.mp (hz x hx)

end KAO
