import Mathlib
import Conjectures.TriangleLogSaving.Kb03.Rank
import Conjectures.TriangleLogSaving.Kb03.Support

/- SPDX-License-Identifier: Apache-2.0
A modification of the JD05 support argument (Jr06, alkaid910).
A collision must affect the omitted last row, or JD05 would
already separate it. This restricts all the necessary regions. -/
namespace OnePoint
open Finset Extra
open JRSeven (D)
noncomputable section
open scoped Classical
variable {e p q : ℕ} {m d : ℕ → ℝ}

lemma prefix_bal (h : Data e m d) (hz : (∑ x ∈ D, d x) = 0) {i} (hi : i ∈ I)
    (ht : i ≠ 175) (he : i ≠ e) (one : (R i ∩ diff d).card = 1) : Half m (R i) := by
  have nh := one_nonzero (inside i) one
  exact h.halves i (add_moving hi he ht (by simp [score,hz,nh]))


lemma blank (hp : p < 38) (hq : q < 38) (e : ℕ) :
    ∃ i ∈ I, i ≠ 175 ∧ i ≠ e ∧ Disjoint (R i) (R (block p) ∪ R (block q)) := by
  obtain ⟨a,b,ne,ha,hb⟩ := vacancy ⟨p,hp⟩ ⟨q,hq⟩
  obtain ⟨i,he,hz⟩ : ∃ i : Fin 35, i.val ≠ e ∧
      rb i &&& (rb (block p) ||| rb (block q)) = 0 := by
    by_cases eq : a.val = e
    · exact ⟨b,fun u => ne (Fin.ext (eq.trans u.symm)),hb⟩
    exact ⟨a,eq,ha⟩
  have hi : i.val ∈ I := mem_range.mpr (by omega)
  refine ⟨_,hi,by omega,he,disjoint_left.mpr ?_⟩
  intro x hx hy
  have z : (rb i &&& (rb (block p) ||| rb (block q))).testBit x = true := by
    rw [Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true,bit hi,bit (bin hp),
      bit (bin hq)]
    exact ⟨hx,mem_union.mp hy⟩
  simp [hz] at z

set_option maxRecDepth 4096 in
lemma zero_sum (h : Data e m d) (hp : p < 38) (hq : q < 38)
    (hs : live m ⊆ R (block p) ∪ R (block q)) : (∑ x ∈ D, d x) = 0 := by
  obtain ⟨i,hi,ht,he,out⟩ := blank hp hq e
  have empty := disjoint_iff_inter_eq_empty.mp out
  have dz := restrict_sum (inside i) (h.liveD.trans hs)
  rw [empty,sum_empty] at dz
  by_contra hn
  have nz : score d i ≠ 0 := by simpa [score,←dz] using hn
  have hh := restrict_bal h.mass hs (h.halves i (add_moving hi he ht nz))
  rw [Half,empty,sum_empty,mul_zero] at hh
  exact (mass_pos h.mass).ne hh

lemma three (h : Data e m d) (pass : Solos) (hz : (∑ x ∈ D, d x) = 0)
    {x} (hx : x ∈ R 175) (ax : x ∈ diff d) : 3 ≤ (diff d).card := by
  have lower : 0 < (diff d).card := card_pos.mpr ⟨x,ax⟩
  have neq : (diff d).card ≠ 1 := fun u =>
    one_nonzero (Subset.rfl : D ⊆ D) (by rw [inter_eq_right.mpr (supp_in d),u]) hz
  by_contra small
  have er : ((diff d).erase x).card = 1 := by rw [card_erase_of_mem ax]; omega
  obtain ⟨y,hy⟩ := card_eq_one.mp er
  obtain ⟨n,ay⟩ := mem_erase.mp (show y ∈ (diff d).erase x by rw [hy];simp)
  have eq : diff d = {x,y} := by rw [← hy,insert_erase ax]
  obtain ⟨V,act,limit⟩ := pair_set pass hx (supp_in d ay) (Ne.symm n) e
  have halves (i) (hi : i ∈ V) : Half m (R i) := by
    obtain ⟨a,b,c,u⟩ := act i hi
    exact prefix_bal h hz a b c (by rw [eq];exact u)
  have le : live m ⊆ ({x,y} : Finset ℕ) := by
    intro z hz
    have hz' := pos_in m hz
    have confined : (box V).testBit z = true :=
      meet_ok hz' fun i hi => meet_ok hz' fun j hj =>
        bound_ok hz' (act i hi).1 (act j hj).1 (bind h.mass (halves i hi) (halves j hj) hz)
    rw [limit,mark] at confined
    simpa using confined
  have bound := h.mass.size.trans (card_le_card le)
  rw [card_pair (Ne.symm n)] at bound
  omega

lemma lit_unique (h : Data e m d) {x y} (hx : x ∈ diff d) (hy : y ∈ diff d)
    (u : Half m {x}) (v : Half m {y}) : x = y := by
  by_contra ne
  have sub := full h.mass (singleton_subset_iff.mpr (supp_in d hx))
    (singleton_subset_iff.mpr (supp_in d hy)) u v (by simpa using ne)
  have bound := h.mass.size.trans (card_le_card sub)
  simp [card_pair ne] at bound

lemma two_dim (h : Data e m d) (hd : 3 ≤ (diff d).card) : 1 < (light m d).card := by
  have one : (diff d \ light m d).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x hx y hy
    simp only [light,mem_sdiff,mem_filter,not_and,not_not] at hx hy
    exact lit_unique h hx.1 hy.1 (hx.2 hx.1) (hy.2 hy.1)
  have := card_sdiff_add_card_eq_card (show light m d ⊆ diff d from filter_subset ..)
  omega


lemma exposed_out (h : Data e m d) (hz : (∑ x ∈ D, d x) = 0)
    {S} (hs : live m ⊆ S) (x) (hx : x ∈ light m d)
    (i) (hi : i ∈ I) (ht : i ≠ 175) (iso : R i ∩ S = {x}) : i = e := by
  by_contra ne
  obtain ⟨dx,small⟩ := mem_filter.mp hx
  have sub := inter_subset_inter (Subset.rfl : R i ⊆ R i) (h.liveD.trans hs)
  rw [iso] at sub
  have rx := (mem_inter.mp (show x ∈ R i ∩ S by rw [iso]; simp)).1
  have one := Subset.antisymm sub (singleton_subset_iff.mpr (mem_inter.mpr ⟨rx,dx⟩))
  have bal := prefix_bal h hz hi ht ne (by rw [one,card_singleton])
  exact small (iso ▸ restrict_bal h.mass hs bal)

lemma avoid (h : Data e m d) (hz : (∑ x ∈ D, d x) = 0) (size : 1 < (light m d).card)
    {i} (hi : i ∈ I) (ht : i ≠ 175) (he : i ≠ e) (one : (R i ∩ light m d).card = 1)
    {x} (hx : x ∈ diff d) (lit : Half m {x}) : x ∈ R i := by
  by_contra out
  have eq : R i ∩ diff d = R i ∩ light m d := by
    refine Subset.antisymm ?_ (inter_subset_inter Subset.rfl (filter_subset ..))
    intro z h
    obtain ⟨rz,dz⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨rz,mem_filter.mpr ⟨dz,fun l => out (lit_unique ‹Data e m d› dz hx l lit ▸ rz)⟩⟩
  have bal := prefix_bal h hz hi ht he (by rw [eq,one])
  have sub := full h.mass (inside i) (singleton_subset_iff.mpr (supp_in d hx))
    bal lit (by simpa using out)
  have all : light m d ⊆ R i := by
    intro z hz
    obtain ⟨dz,small⟩ := mem_filter.mp hz
    exact (mem_union.mp (sub (h.liveD dz))).resolve_right fun hz =>
      small ((mem_singleton.mp hz).symm ▸ lit)
  rw [inter_eq_right.mpr all] at one
  omega

lemma no_clash (h : Data e m d) (hz : (∑ x ∈ D, d x) = 0)
    {S} (hs : live m ⊆ S) (large : 3 ≤ (diff d).card)
    (hit : ClashIn S (light m d) e) : False := by
  obtain ⟨i,hi,it,ie,j,hj,jt,je,oi,oj,disj⟩ := hit
  have few := two_dim h large
  have sub := h.liveD.trans hs
  have eq : light m d = diff d := by
    refine Subset.antisymm (filter_subset ..) ?_
    intro x hx
    refine mem_filter.mpr ⟨hx,fun lit => ?_⟩
    exact disjoint_left.mp disj
      (mem_inter.mpr ⟨avoid h hz few hi it ie oi hx lit,sub hx⟩)
      (mem_inter.mpr ⟨avoid h hz few hj jt je oj hx lit,sub hx⟩)
  rw [eq] at oi oj
  have a := restrict_bal h.mass hs (prefix_bal h hz hi it ie oi)
  have b := restrict_bal h.mass hs (prefix_bal h hz hj jt je oj)
  have both := full h.mass (inter_subset_left.trans (inside i))
    (inter_subset_left.trans (inside j)) a b disj
  have le : diff d ⊆ (R i ∩ diff d) ∪ (R j ∩ diff d) := by
    intro x hx
    rcases mem_union.mp (both (h.liveD hx)) with rx|rx
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp rx).1,hx⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp rx).1,hx⟩)
  have bound := (large.trans (card_le_card le)).trans (card_union_le _ _)
  omega

lemma bucket (good : Safe) (pass : Solos) (h : Data e m d)
    (hp : p < 38) (hq : q < 38) (hs : live m ⊆ R (block p) ∪ R (block q)) :
    ∀ x ∈ D, d x = 0 := by
  by_cases quiet : score d 175 = 0
  · have valid : e ∈ I := mem_range.mpr (lt_trans h.valid (by decide))
    apply recover collision valid (m:=m)
    refine ⟨h.mass.nn,h.liveD,h.mass.size,?_⟩
    intro i hi
    obtain ⟨hi,nz⟩ := mem_filter.mp hi
    obtain ⟨he,hi⟩ := mem_erase.mp hi
    exact h.halves i (add_moving hi he (fun t => nz (t.symm ▸ quiet)) nz)
  have hz := zero_sum h hp hq hs
  have non : (R 175 ∩ diff d).Nonempty := by
    by_contra n
    have a := restrict_sum (inside 175) (Subset.rfl : diff d ⊆ diff d)
    rw [not_nonempty_iff_eq_empty.mp n,sum_empty] at a
    exact quiet (by rw [score,hz,← a];ring)
  obtain ⟨x,hx⟩ := non
  obtain ⟨rx,dx⟩ := mem_inter.mp hx
  have large := three h pass hz rx dx
  obtain ⟨s,eq,t⟩ := region_ok good hp hq rx (hs (h.liveD dx))
  rw [← eq] at hs
  have sub : light m d ⊆ s.toFinset := (filter_subset ..).trans (h.liveD.trans hs)
  exact (no_clash h hz hs large (check_ok t sub (two_dim h large) e (exposed_out h hz hs))).elim

lemma recover_all (test : Passed) (good : Safe) (pass : Solos) (h : Data e m d) :
    ∀ x ∈ D,d x = 0 := by
  rcases h.eyeTest with zero|half
  · by_cases pairs : ∀ i ∈ moving e d, ∀ j ∈ moving e d, touch i j
    · exact clique test h zero pairs
    push Not at pairs
    obtain ⟨i,hi,j,hj,out⟩ := pairs
    have sub := full h.mass (inside i) (inside j)
      (h.halves i hi) (h.halves j hj) (not_not.mp out)
    obtain ⟨pi,si⟩ := grouped (mv hi).1
    obtain ⟨pj,sj⟩ := grouped (mv hj).1
    exact bucket good pass h pi pj (sub.trans (union_subset_union si sj))
  by_cases all : ∀ i ∈ moving e d, 154 ∈ R i
  · exact radial h half all
  push Not at all
  obtain ⟨i,hi,out⟩ := all
  have sub := full h.mass (inside i) (singleton_subset_iff.mpr (by decide : 154 ∈ D))
    (h.halves i hi) half (by simpa using out)
  obtain ⟨pi,si⟩ := grouped (mv hi).1
  have h2 : 2 < 38 := by decide
  have with154 : 154 ∈ R (block 2) := by
    rw [← Extra.bit (bin h2)]
    decide +kernel
  exact bucket good pass h pi h2 (sub.trans (union_subset_union si
    (singleton_subset_iff.mpr with154)))


def read (U : Finset ℕ) (w : ℕ → ℝ) :=
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2

lemma eye_read (w : ℕ → ℝ) : read {154} w = eye w ^ 2 := by
  have t (x : ℕ) : (if x ∈ ({154} : Finset ℕ) then -w x else w x) =
      w x - 2 * (if x ∈ ({154} : Finset ℕ) then w x else 0) := by split <;> ring
  unfold read eye
  simp_rw [t]
  rw [sum_sub_distrib,← mul_sum,sum_ite_mem,
    inter_eq_right.mpr (singleton_subset_iff.mpr (by decide : 154 ∈ D)),sum_singleton]

lemma measurements {w v : ℕ → ℝ}
    (he : e ∈ range 175) (hw : ∀ x ∈ D, 0 ≤ w x) (hv : ∀ x ∈ D, 0 ≤ v x)
    (hc : 3 ≤ (live w).card)
    (agree : read {154} w = read {154} v)
    (other : ∀ i ∈ range 175, i ≠ e → read (R i) w = read (R i) v) :
    Data e (w+v) (w-v) := by
  have sub : live w ⊆ live (w+v) := by
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,add_pos_of_pos_of_nonneg hp (hv _ hx)⟩
  refine ⟨mem_range.mp he,⟨fun x hx => add_nonneg (hw x hx) (hv x hx),?_,
    hc.trans (card_le_card sub),?_⟩,?_,?_,?_⟩
  · simp [diff]
  · simp [active,score]
  · intro x hx
    obtain ⟨hx,nz⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,?_⟩
    change w x - v x ≠ 0 at nz
    change 0 < w x + v x
    rcases nz.lt_or_gt with l|l <;> linarith [hw x hx,hv x hx]
  · intro i hi
    obtain ⟨gi,ne,ht,nz⟩ := mv hi
    have t := other i (mem_range.mpr (by have : i < 176 := mem_range.mp gi;omega)) ne
    rw [read,read,readout,readout] at t
    have f := sq_eq_sq_iff_eq_or_eq_neg.mp t
    simp only [score,Half,Pi.sub_apply,Pi.add_apply,sum_add_distrib,sum_sub_distrib] at f nz ⊢
    rcases f with f|f
    · exact (nz (by linarith only [f])).elim
    linarith only [f]
  · rw [eye_read,eye_read] at agree
    have f := sq_eq_sq_iff_eq_or_eq_neg.mp agree
    simp only [eye,Half,Pi.sub_apply,Pi.add_apply,sum_add_distrib,sum_sub_distrib,
      sum_singleton] at f ⊢
    rcases f with f|f
    · left; linarith only [f]
    right; linarith only [f]

end
end OnePoint
