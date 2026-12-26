import Conjectures.TriangleLogSaving.Og04.Sparse
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Complete
import Conjectures.TriangleLogSaving.Og04.Propagation
import Conjectures.TriangleLogSaving.Og04.LocalReadings
import Conjectures.TriangleLogSaving.Og04.FourPlan
import Conjectures.TriangleLogSaving.Og04.RowControl

/- Specialization of JD04, CertifiedPart01 (wcwishson). Only the recovery-dependent
   arguments change. The original finite certificates are imported unchanged. -/

section
open Finset BalancedCuts
namespace TapeRigidity.JD04.Wide
variable {f : ℕ → ℕ} {L W U X : Block} {H : Family} {i j p : ℕ}

private lemma faceWide_tests (g : TestState f L H) (u : U ∈ H)
    (wide : ∀ q ∈ par, ¬ U ⊆ row q) (h : X = U ∨ X = pts \ U) :
    ∀ q ∈ par, ¬ X ⊆ row q := by
  rcases h with rfl|rfl
  · exact wide
  intro q hq s
  have c := card_le_card s
  have w := g.short _ u
  have n := card_sdiff_add_card_eq_card (mem_powerset.mp (g.dom u))
  have b := (sizes.1 _ hq).2
  rw [pcard] at n
  omega

private lemma spare_tests {A : Block} (small : A.card ≤ 85) (z : ℕ) :
    ∃ t ∈ pts, t ≠ z ∧ t ∉ A := by
  have n : ¬ pts ⊆ insert z A := by
    intro e
    have h := card_le_card e
    rw [pcard] at h
    have := card_insert_le z A
    omega
  obtain ⟨t,td,nt⟩ := not_subset.mp n
  exact ⟨t,td,by simpa [not_or] using nt⟩

private lemma otherRoute_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (pj : j ∈ pairs) :
    ∃ r ∈ carrierRows L, row r ∈ H ∧ row (mate j) ⊆ row r ∧
      row r ⊆ row (owner (mate j)) := by
  have m := mateP pj
  have c := child (pair_kid m)
  by_cases h : owner (mate j) ∈ L
  · have a : mate j ∈ wideKids L := mem_wideKids.mpr ⟨pair_kid m,h⟩
    exact ⟨mate j,mem_union_right _ a,g.ret _ (kids_rows (pair_kid m)) (wideKid_kept su a),
      Subset.refl _,inside c⟩
  · have hr := mem_sdiff.mpr ⟨own (mate j),h⟩
    exact ⟨owner (mate j),mem_union_left _ hr,g.ret _ (par_rows (own _)) h,inside c,Subset.refl _⟩

theorem blocked_gap_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (u : U ∈ H) (wide : ∀ q ∈ par, ¬ U ⊆ row q) (side : X = U ∨ X = pts \ U)
    (pi : i ∈ pairs) (pj : j ∈ pairs) (keep : j ∉ L) (eo : owner i = owner j)
    (w : W ∈ H) (loc : Local (owner i) W) (wi : pivot i ∈ W)
    (splitW : W ∩ row j = {pivot j}) (x : pivot j ∈ X)
    (noPiv : pivot i ∉ X) (noTip : tip j ∉ X) :
    ∃ r ∈ carrierRows L, pivot j ∈ row r ∧ row r ⊆ X := by
  have m := mateP pj
  obtain ⟨r,hr,rh,mr,ro⟩ := otherRoute_tests g su pj
  have jr : ({pivot j,tip j} : Block) ∈ H := by
    rw [← pair_row pj]
    exact g.ret _ (kids_rows (pair_kid pj)) keep
  have xw : pivot j ∈ W := (mem_inter.mp (show pivot j ∈ W ∩ row j by simp [splitW])).1
  have xm : pivot j ∈ row (mate j) := by rw [← pivot_mate pj]; exact (in_pair m).1
  have xr := mr xm
  have xt := gap_tip (baseP pj) pj
  have zW : tip j ∉ W := fun e => xt (mem_singleton.mp
    (splitW ▸ mem_inter.mpr ⟨e,(in_pair pj).2⟩ : tip j ∈ ({pivot j} : Block))).symm
  have zR : tip j ∉ row r := fun e => xt
    (transversal (pair_kid pj) (own _) (own_ne pj) (in_pair pj).1 (ro xr) (in_pair pj).2 (ro e))
  have qm : owner i ≠ owner (mate j) := eo ▸ own_ne pj
  have req : ¬ row r ⊆ W := by
    intro e
    have y := (in_pair m).2
    exact gap_tip (baseP pj) m
      (transversal (pair_kid m) (own i) qm.symm xm (loc.1 xw) y (loc.1 (e (mr y))))
  have wr : ¬ W ⊆ row r := fun e => qm (loc.2 _ (own _) (e.trans ro)).symm
  have xwide := faceWide_tests g u wide side
  have xno : ¬ X ⊆ row r := fun e => xwide _ (own _) (e.trans ro)
  have xf : face pts U (pivot j) = X := by
    rcases side with rfl|rfl
    · exact ite_eq_left x
    · exact ite_eq_right (mem_sdiff.mp x).2
  have wf : face pts W (pivot j) = W := ite_eq_left xw
  have rf : face pts (row r) (pivot j) = row r := ite_eq_left xr
  by_cases inX : row r ⊆ X
  · exact ⟨r,hr,xr,inX⟩
  have nest : W ⊆ X ∨ X ⊆ W := by
    have e := face_chain g.dom g.free rh w u jr
    rw [rf,wf,xf] at e
    exact e zR zW noTip (spare_tests (g.short _ rh) _) (spare_tests (g.short _ w) _)
      ⟨_,gp (baseP pi),gap_tip (baseP pi) pj,noPiv⟩ req wr inX xno
  rcases nest with e|e
  · exact (noPiv (e wi)).elim
  · exact (xwide _ (own _) (e.trans loc.1)).elim

end TapeRigidity.JD04.Wide
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04.Scan
open FourPlan Wide Matching
variable {f : ℕ → ℕ} {L U V X : Block} {H : Family}
  {p q r i j k : ℕ} {s : Bool} {F : ℕ → ℕ}

lemma block_row_tests (g : TestState f L H) (c : Core f L) (l : Lane L k)
    (u : Tagged L H i s V) (b : j ∈ broken L) (a : Active L H j U)
    (e : (blockSide i j s).testBit k = true)
    (x : gap (near j) ∈ face pts V (pivot i)) :
    ∃ r ∈ carrierRows L, gap (near j) ∈ row r ∧ row r ⊆ face pts V (pivot i) := by
  rw [blockSide,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true] at e
  obtain ⟨w,_,loc,wj,_,act⟩ := a
  have pj := broken_pair b
  obtain ⟨pk,eo,_⟩ := otherData pj
  have hit := (Matching.split pj rfl act loc).1
  have clear_tests := u.clear_tests g c.su l
  exact blocked_gap_tests g c.su u.mem u.wide (face_eq V (pivot i)) pj pk
    (otherKept c.su b) eo.symm w loc wj hit x (fun h => clear_tests _ h e.1.1)
    (fun h => clear_tests _ h e.1.2)

lemma block_zero_tests (g : TestState f L H) (c : Core f L) (l : Lane L k) (m : Miss L H i)
    (u : Tagged L H i s V) (b : j ∈ broken L) (a : Active L H j U)
    (e : (blockSide i j s).testBit k = true) : GapZero L V := by
  have side := face_eq V (pivot i)
  have pi := broken_pair m.1
  have good : ¬ (risk Wide.missing i s).testBit k = true := by
    rw [blockSide,Nat.testBit_and,Bool.and_eq_true,l.neg,Nat.testBit_or,Bool.or_eq_true] at e
    exact fun h => e.2 (.inl h)
  have clear_tests := u.clear_tests g c.su l
  obtain ⟨_,onX,_⟩ := side_data_tests g c.su u.mem u.wide side
  have dj : Set.PairwiseDisjoint (↑(possible k (ban i s)) : Set ℕ) row :=
    errors_disjoint good
  let B := (restGaps L k i s).erase (near j)
  have sub : B ⊆ par ∩ L := (erase_subset _ _).trans (filter_subset _ _)
  suffices cover : ∀ x ∈ face pts V (pivot i), (∃ p ∈ B, x = gap p) ∨
      ∃ r ∈ possible k (ban i s), r ∈ carrierRows L ∧ x ∈ row r ∧ row r ⊆ face pts V (pivot i) by
    obtain ⟨J,T,d,h⟩ := makeDecompWithin side dj sub cover
    have z := d.noGap_tests g c.su c.br u.mem ((card_le_card h).trans (block_small l e))
    exact d.gapZero c.su (mem_powerset.mp (g.dom u.mem)) (.inl z)
  intro x hx
  rcases errors_cover l onX clear_tests good x hx with ⟨p,hp,rfl⟩|t
  · by_cases q : p = near j
    · subst p
      obtain ⟨r,hr,t,w⟩ := block_row_tests g c l u b a e hx
      exact .inr ⟨r,whole_possible l clear_tests hr w,hr,t,w⟩
    by_cases t : (anchor i s).testBit (gap p) = true
    · have w := anchorPar pi s
      have z := m.keep c.su
      have h := anchorKept z.1 z.2 s
      have ac : anchorIndex i s ∈ carrierRows L := mem_carrierRows.mpr (.inl ⟨w,h⟩)
      have pos := u.pos
      rw [anchorRow pi] at pos
      have y : gap p ∈ row (anchorIndex i s) := List.mem_toFinset.mpr ((from_bits ..).mp t)
      exact .inr ⟨_,whole_possible l clear_tests ac pos,ac,y,pos⟩
    · refine .inl ⟨p,mem_erase.mpr ⟨q,mem_filter.mpr ⟨hp,?_⟩⟩,rfl⟩
      rw [leftAt,Nat.testBit_and,Bool.and_eq_true,l.code _ (mem_inter.mp hp).1,
        l.neg,Nat.testBit_or,Bool.or_eq_true,l.positive]
      exact ⟨hp,fun z => z.elim (clear_tests _ hx) t⟩
  · exact .inr t

theorem block_impossible_tests (g : TestState f L H) (c : Core f L) (l : Lane L k)
    (m : Miss L H i) (b : j ∈ broken L) (a : Active L H j U) (t : LocalCost L H) :
    ¬ (block i j).testBit k = true := by
  obtain ⟨_,_,x,y,_⟩ := m.tags_tests g c.su
  rw [block,Nat.testBit_or,Bool.or_eq_true]
  rintro (e|e)
  · exact t.notZero_tests g c x.mem x.fresh x.wide (block_zero_tests g c l m x b a e)
  · exact t.notZero_tests g c y.mem y.fresh y.wide (block_zero_tests g c l m y b a e)

end TapeRigidity.JD04.Scan
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Stripe
open JG11
variable {f : ℕ → ℕ} {L : Block} {H : Family}

lemma color_image_tests (g : TestState f L H) (k : ℕ) :
    (colored f k).image f = RGTwo.stripe k := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2
  · intro hx
    have hp := RGTwo.stripeSub k hx
    rw [← g.image] at hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hx⟩,rfl⟩

lemma color_card_tests (g : TestState f L H) (k : ℕ) :
    (colored f k).card = (RGTwo.stripe k).card :=
  (card_image_of_injOn (g.inj.mono (show colored f k ⊆ pts from filter_subset _ _))).symm.trans
    (congrArg card (color_image_tests g k))

lemma color_both_tests (g : TestState f L H) :
    (colored f 0 ∩ colored f 1).card = 43 := by
  have h : (colored f 0 ∩ colored f 1).image f =
      (colored f 0).image f ∩ (colored f 1).image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_inter.mpr ⟨mem_image_of_mem f (mem_inter.mp hy).1,
        mem_image_of_mem f (mem_inter.mp hy).2⟩
    · intro hx
      obtain ⟨h0,h1⟩ := mem_inter.mp hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h0
      obtain ⟨b,hb,hba⟩ := mem_image.mp h1
      have e := g.inj (mem_filter.mp hb).1 (mem_filter.mp ha).1 hba
      subst b
      exact mem_image_of_mem f (mem_inter.mpr ⟨ha,hb⟩)
  rw [← card_image_of_injOn (g.inj.mono (show colored f 0 ∩ colored f 1 ⊆ pts from
    inter_subset_left.trans (filter_subset _ _)))]
  rw [color_image_tests g,color_image_tests g] at h
  exact (congrArg card h).trans stripe_sizes.2.2

lemma color_admissible_tests (g : TestState f L H) (k : ℕ) :
    Admissible L (colored f k) := by
  refine ⟨filter_subset _ _,?_,?_⟩
  · rw [color_card_tests g, ZMod.natCast_eq_zero_iff]
    exact even_iff_two_dvd.mp (RGTwo.stripeEven k)
  · intro i hi h
    have e := congrFun (g.laws _ (g.ret _ hi h)) k
    have e' : (∑ x ∈ row i, label f x k) = 0 :=
      (Finset.sum_apply k (row i) (fun x => label f x)).symm.trans e
    have h0 : (∑ x ∈ row i, if f x ∈ RGTwo.stripe k then (1 : K) else 0) = 0 := e'
    rw [sum_boole] at h0
    have hi' : colored f k ∩ row i = (row i).filter (fun x => f x ∈ RGTwo.stripe k) := by
      ext x
      simp only [colored,mem_inter,mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨rowSub hi h.1,h.2⟩,h.1⟩⟩
    rwa [hi']

end TapeRigidity.JD04.Stripe
end
end
