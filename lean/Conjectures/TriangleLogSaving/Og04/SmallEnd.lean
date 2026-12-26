import Conjectures.TriangleLogSaving.Og04.Sparse
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Complete
import Conjectures.TriangleLogSaving.Og04.FourPlan
import Conjectures.TriangleLogSaving.Og04.Graph
import Conjectures.TriangleLogSaving.Og04.ScalarCover

/- Specialization of JD04, SmallEnd (wcwishson). Only the recovery-dependent
   arguments change. The original finite certificates are imported unchanged. -/

section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04
namespace Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}
variable {D : ℕ → ℕ → ℕ}

lemma Complete.pair_tests (c : Complete D) (b : TestBand f L H k) (w : ¬ FreeWide L H)
    (mi : Miss L H i) (mj : Miss L H j) (ne : i ≠ j) :
    (coldPair D i j).testBit k = true :=
  mi.coldEdge_tests mj ne b w (c.rows _ (broken_pair mi.1)) (c.rows _ (broken_pair mj.1))

lemma Complete.coldBound_tests (c : Complete D) (b : TestBand f L H k) (w : ¬ FreeWide L H) :
    (failures L H).card ≤ 2 := by
  by_contra! a
  obtain ⟨i,hi,j,hj,r,hr,ij,ir,jr⟩ := two_lt_card.mp a
  have mi := mem_failures.mp hi
  have mj := mem_failures.mp hj
  have mr := mem_failures.mp hr
  have h := trisAt (broken_pair mr.1) (c.pair_tests b w mi mj ij)
    (c.pair_tests b w mi mr ir) (c.pair_tests b w mj mr jr)
  simp [(c.info mi mj).1.2] at h

lemma Complete.hotBound_tests (c : Complete D) (b : TestBand f L H k) (w : FreeWide L H)
    (mi : Miss L H i) (mj : Miss L H j) (mr : Miss L H r)
    (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r) :
    i ∈ ({37,42,74} : Block) ∧ par ∩ L = {2,8,22} := by
  have ci := c.rows _ (broken_pair mi.1)
  have cj := c.rows _ (broken_pair mj.1)
  have cr := c.rows _ (broken_pair mr.1)
  have h := trisAt (broken_pair mr.1) (mi.edgeAt_tests mj ij b w ci cj)
    (mi.edgeAt_tests mr ir b w ci cr) (mj.edgeAt_tests mr jr b w cj cr)
  have e := peel b.index (c.info mi mj).2 h
  rw [exceptional] at e
  split at e
  next q =>
    have d := cube_sub b.index e (by decide)
    have size : ({2,8,22} : Block).card = 3 := by decide
    exact ⟨by simpa using q,(eq_of_subset_of_card_le d (b.hi.trans size.ge)).symm⟩
  next => simp at e

lemma Complete.reduction_tests (c : Complete D) (g : TestState f L H)
    (lo : 2 ≤ (par ∩ L).card) (hi : (par ∩ L).card ≤ 3) :
    ∃ x ∈ tables3, BadCase L H x := by
  obtain ⟨_,su,_,br,_,_⟩ := manySplit_tests g lo
  obtain ⟨k,l,two,three,_⟩ := indexOf lo (by omega)
  have b : TestBand f L H k := ⟨g,su,br,l,lo,hi,by omega,two⟩
  obtain ⟨a,d⟩ := count_failures_tests g lo
  by_cases w : FreeWide L H
  · have n := d w
    have count : 3 ≤ (failures L H).card := by omega
    have h : ∀ i ∈ failures L H, i ∈ ({37,42,74} : Block) ∧ par ∩ L = {2,8,22} := by
      intro i ei
      have size := card_erase_of_mem ei
      obtain ⟨j,ej,r,er,jr⟩ := one_lt_card.mp (show 1 < ((failures L H).erase i).card by omega)
      obtain ⟨ji,mj⟩ := mem_erase.mp ej
      obtain ⟨ri,mr⟩ := mem_erase.mp er
      exact c.hotBound_tests b w (mem_failures.mp ei) (mem_failures.mp mj) (mem_failures.mp mr)
        ji.symm ri.symm jr
    have exactF := eq_of_subset_of_card_le (show failures L H ⊆ ({37,42,74} : Block)
      from fun i u => (h i u).1) ((show ({37,42,74} : Block).card ≤ 3 by decide).trans count)
    have mem : (({2,8,22},{37,42,74}) : Block × Block) ∈ tables3 := by decide +kernel
    exact ⟨_,mem,(h 37 (by rw [exactF];decide)).2,exactF,fun _ => w⟩
  · have m := c.coldBound_tests b w
    obtain ⟨i,j,ne,h⟩ := card_eq_two.mp (show (failures L H).card = 2 by omega)
    have mi : Miss L H i := mem_failures.mp (by rw [h];simp)
    have mj : Miss L H j := mem_failures.mp (by rw [h];simp)
    have e := peel b.index (c.info mi mj).1.1 (c.pair_tests b w mi mj ne)
    have u := lookup_sound (List.Subset.refl _) l hi e
    refine ⟨_,u,rfl,h,?_⟩
    change ({i,j} : Block).card = 3 → _
    rw [← h]
    exact fun z => by omega

end Wide
end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.Wide
variable {f : ℕ → ℕ} {L T F U V W : Block} {H : Family} {i j p q : ℕ}

lemma twoRetained_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (sub : F ⊆ broken L) (sing : ∀ i ∈ F, mate i ∉ L)
    (bad : ∀ i ∈ F, ¬ ∃ U ∈ H, Fresh L U ∧ AttackLocal i U)
    (m : (par ∩ L).card = 3)
    (ex : ∃ i ∈ F, ∃ j ∈ F, owner (mate i) ∉ L ∧ owner (mate j) ∉ L ∧
      owner (mate i) ≠ owner (mate j))
    (w : W ∈ H) (nw : Fresh L W) (wide : ∀ p ∈ par, ¬ W ⊆ row p)
    (ctrl : Controlled L W) : False := by
  obtain ⟨i,hi,j,hj,ni,nj,ne⟩ := ex
  rcases Reg.regularOwner_tests g m.ge nj ni ne with h|h
  · exact Reg.noWide_tests g su br (sub hj) (sing _ hj) nj h (bad _ hj) w nw wide ctrl
  · exact Reg.noWide_tests g su br (sub hi) (sing _ hi) ni h (bad _ hi) w nw wide ctrl

lemma twoFailures_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (sub : F ⊆ failures L H) (m : (par ∩ L).card = 3)
    (ex : ∃ i ∈ F, ∃ j ∈ F, owner (mate i) ∉ L ∧ owner (mate j) ∉ L ∧
      owner (mate i) ≠ owner (mate j))
    (fw : FreeWide L H) : False := by
  obtain ⟨W,w,nw,wide,ctrl⟩ := fw
  exact twoRetained_tests g su br (sub.trans failures_sub)
    (fun _ h => (mem_failures.mp (sub h)).2.1)
    (fun _ h => (mem_failures.mp (sub h)).2.2) m ex w nw wide ctrl

lemma oneTouched_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0) (a : Miss L H i) (b : Miss L H j)
    (ne : owner (mate i) ≠ owner (mate j)) :
    owner (mate i) ∈ touched L ∨ owner (mate j) ∈ touched L := by
  by_contra! none
  have ci : owner (mate i) ∈ clean L := mem_sdiff.mpr ⟨own _,none.1⟩
  have cj : owner (mate j) ∈ clean L := mem_sdiff.mpr ⟨own _,none.2⟩
  obtain ⟨U,u,nu,lu,cu⟩ := Reg.extra_tests g su br a.1 a.2.1 (intact ci)
    (fun _ l h => (untouched ci h l).elim) a.2.2
  obtain ⟨V,v,nv,lv,cv⟩ := Reg.extra_tests g su br b.1 b.2.1 (intact cj)
    (fun _ l h => (untouched cj h l).elim) b.2.2
  exact ne (Reg.unique_tests g u nu lu cu v nv lv cv (own _))

lemma clean_82021_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (br : ∀ p ∈ touched L, label f (gap p) ≠ 0)
    (e : par ∩ L = {8,20,21}) (a : Miss L H 57) (b : Miss L H 83)
    (sub : T ⊆ broken L) (sup : ∀ p ∈ par ∩ L, Matching.Supplies L T H p) :
    base 77 ∈ clean L ∨ base 76 ∈ clean L := by
  obtain ⟨i,hi,ei,_⟩ := sup 8 (by rw [e]; decide)
  obtain ⟨j,hj,ej,_⟩ := sup 20 (by rw [e]; decide)
  obtain ⟨k,hk,ek,_⟩ := sup 21 (by rw [e]; decide)
  have bi := sub hi
  have bj := sub hj
  have bk := sub hk
  have h1 : 1 ∈ touched L := by
    rw [← show owner 57 = 1 by decide]
    exact mem_image_of_mem owner (broken_lost a.1)
  have h27 : 27 ∈ touched L := by
    rw [← show owner 83 = 27 by decide]
    exact mem_image_of_mem owner (broken_lost b.1)
  have h22 : 22 ∈ touched L := by
    rcases (nearTable _ (broken_pair bk)).2.2.1 ek with rfl|rfl
    · exact (untouched (broken_base bk) (show owner 57 = base 37 by decide)
        (broken_lost a.1)).elim
    · rw [← show owner 78 = 22 by decide]
      exact mem_image_of_mem owner (broken_lost bk)
  have a8 : owner i ∈ ({24,16} : Block) := by
    rcases (nearTable _ (broken_pair bi)).1 ei with rfl|rfl <;> decide
  have a20 : owner j ∈ ({15,0} : Block) := by
    rcases (nearTable _ (broken_pair bj)).2.1 ej with rfl|rfl <;> decide
  have q := oneTouched_tests g su br a b (by decide)
  have qc : ∃ c ∈ ({7,19} : Block), c ∈ touched L := by
    rcases q with m|m
    · exact ⟨owner (mate 57),by decide,m⟩
    · exact ⟨owner (mate 83),by decide,m⟩
  obtain ⟨c,hc,ct⟩ := qc
  have lost {s} (h : s ∈ ({8,20,21} : Block)) : s ∈ touched L := by
    obtain ⟨hp,l⟩ := mem_inter.mp (e.symm ▸ h : s ∈ par ∩ L)
    exact mem_image.mpr ⟨s,l,own_par hp⟩
  rw [show base 77 = 12 by decide,show base 76 = 18 by decide]
  by_contra! no
  have h12 : 12 ∈ touched L := by
    by_contra n
    exact no.1 (mem_sdiff.mpr ⟨by decide,n⟩)
  have h18 : 18 ∈ touched L := by
    by_contra n
    exact no.2 (mem_sdiff.mpr ⟨by decide,n⟩)
  have many : ({owner i,owner j,c,1,8,12,18,20,21,22,27} : Block) ⊆ touched L := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_image_of_mem owner (broken_lost bi),mem_image_of_mem owner (broken_lost bj),ct,h1,
      lost (by decide),h12,h18,lost (by decide),lost (by decide),h22,h27⟩
  have n := (card_le_card many).trans (card_image_le.trans g.ten)
  rw [eleven _ a8 _ a20 _ hc] at n
  omega

end TapeRigidity.JD04.Wide
end
end
section
noncomputable section
open Finset BalancedCuts
open scoped Classical
namespace TapeRigidity.JD04.Wide
variable {f : ℕ → ℕ} {L : Block} {H : Family} {x : Block × Block}

lemma suppliesAll_tests (g : TestState f L H) (lo : 2 ≤ (par ∩ L).card)
    (tight : (par ∩ L).card + (failures L H).card ≤ 5 ∨
      (par ∩ L).card + (failures L H).card ≤ 6 ∧ FreeWide L H) :
    ∀ p ∈ par ∩ L, Matching.Supplies L (broken L \ failures L H) H p := by
  obtain ⟨_,su,_,br,_,many⟩ := manySplit_tests g lo
  have c := card_sdiff_add_card_eq_card (failures_sub (L := L) (H := H))
  have closed : ∀ i ∈ broken L \ failures L H, mate i ∈ L → mate i ∈ broken L \ failures L H := by
    intro i hi lm
    have bi := (mem_sdiff.mp hi).1
    refine mem_sdiff.mpr ⟨Hybrid.mateBroken bi lm,?_⟩
    intro h
    apply (mem_failures.mp h).2.1
    rw [mate2 (broken_pair bi)]
    exact broken_lost bi
  intro p hp
  obtain ⟨pm,lp⟩ := mem_inter.mp hp
  rcases tight with k|⟨k,W,w,nw,wide,ctrl⟩
  · exact Matching.regular_tests g su br sdiff_subset local_of_rest closed (by omega) pm lp
  · exact Matching.withWide_tests g su br sdiff_subset local_of_rest closed (by omega) w nw wide ctrl pm lp

lemma tableSupplies_tests (g : TestState f L H) (hx : x ∈ tables3) (bad : BadCase L H x) :
    ∀ p ∈ par ∩ L, Matching.Supplies L (broken L \ failures L H) H p := by
  obtain ⟨p,f,c⟩ := bad
  obtain ⟨m,b⟩ := tables3_size _ hx
  apply suppliesAll_tests g
  · rw [p,m]
    decide
  rw [p,m,f]
  rcases b with b|b
  · exact .inl (by omega)
  · exact .inr ⟨by omega,c b⟩

lemma matchPair_tests (g : TestState f L H) (mem : x ∈ tables3) (bad : BadCase L H x)
    (_pair : x.2.card = 2) :
    ∀ p ∈ par ∩ L, Matching.Supplies L (broken L \ failures L H) H p :=
  tableSupplies_tests g mem bad

lemma uncontrolledPair_tests (g : TestState f L H) (mem : x ∈ tables3) (bad : BadCase L H x)
    (pair : x.2.card = 2) :
    ∀ U ∈ H, Fresh L U → (∀ p ∈ par, ¬ U ⊆ row p) → ¬ Controlled L U := by
  obtain ⟨p,f,_⟩ := bad
  have m := (tables3_size _ mem).1
  intro U u nu wide ctrl
  have lo : 2 ≤ (par ∩ L).card := by rw [p,m];decide
  have h := (count_failures_tests g lo).2 ⟨U,u,nu,wide,ctrl⟩
  rw [p,m,f,pair] at h
  omega

lemma noTriple_tests (g : TestState f L H) (mem : x ∈ tables3) (bad : BadCase L H x)
    (triple : x.2.card = 3) : False := by
  have m : (par ∩ L).card = 3 := by rw [bad.1];exact (tables3_size _ mem).1
  have lo : 2 ≤ (par ∩ L).card := by omega
  obtain ⟨_,su,_,br,_⟩ := manySplit_tests g lo
  have sub : x.2 ⊆ failures L H := bad.2.1.symm.subset
  rcases tripleTest _ mem triple with ⟨e,h⟩|⟨i,hi,j,hj,ni,nj,n⟩
  · exact no_2822 (bad.1.trans e) (failures_sub (sub h)) sdiff_subset (tableSupplies_tests g mem bad)
  · apply twoFailures_tests g su br sub m _ (bad.2.2 triple)
    refine ⟨i,hi,j,hj,?_,?_,n⟩
    · exact fun h => ni (bad.1 ▸ mem_inter.mpr ⟨own _,h⟩)
    · exact fun h => nj (bad.1 ▸ mem_inter.mpr ⟨own _,h⟩)

end TapeRigidity.JD04.Wide
end
end
section
noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.Wide
variable {f : ℕ → ℕ} {L : Block} {H : Family}

theorem finalThree_tests (g : TestState f L H) (q : ∃ x ∈ tables3, BadCase L H x) : False := by
  obtain ⟨x,mem,bad⟩ := q
  obtain ⟨m,pair|triple⟩ := tables3_size x mem
  case inr => exact noTriple_tests g mem bad triple
  have lo : 2 ≤ (par ∩ L).card := by rw [bad.1,m];decide
  obtain ⟨_,su,_,br,_⟩ := manySplit_tests g lo
  have sup := matchPair_tests g mem bad pair
  have no : ¬ FreeWide L H := by
    rintro ⟨U,u,n,w,c⟩
    exact uncontrolledPair_tests g mem bad pair _ u n w c
  have sub : x.2 ⊆ failures L H := bad.2.1.symm.subset
  rcases Scalar.classify _ mem pair with ⟨k,h⟩|⟨k,r⟩|⟨z,h,e⟩
  · exact no_2822 (bad.1.trans k) (failures_sub (sub h)) sdiff_subset sup
  · have ek := bad.1.trans k
    have ef := bad.2.1.trans r
    have a : Miss L H 57 := mem_failures.mp (by rw [ef];decide)
    have b : Miss L H 83 := mem_failures.mp (by rw [ef];decide)
    rcases clean_82021_tests g su br ek a b sdiff_subset sup with t|t
    · exact no (Scalar.checked_tests g su br ek ef sup Scalar.arm77_check (fun _ => t))
    · exact no (Scalar.checked_tests g su br ek ef sup Scalar.arm76_check (fun _ => t))
  · obtain ⟨valid,em⟩ := Scalar.ordinary_check _ h
    subst x
    apply no
    refine Scalar.checked_tests g su br bad.1 bad.2.1 sup valid ?_
    rw [em]
    simp

end TapeRigidity.JD04.Wide
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04
namespace Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}

theorem smallBandFalse_tests (g : TestState f L H)
    (lo : 2 ≤ (par ∩ L).card) (hi : (par ∩ L).card ≤ 3) : False := by
  have c : Complete archive := ⟨archive_eq,archive_check⟩
  exact finalThree_tests g (c.reduction_tests g lo hi)

end Wide
end TapeRigidity.JD04
end
end
