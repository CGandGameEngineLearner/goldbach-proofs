import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.SepHop
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MGroup1

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783

variable {d l h R K a n k r : ℕ}

abbrev sepN (h : ℕ) := Fintype.card (Fin h × Bool)

def sepIdx (i : Fin h) (b : Bool) := Fintype.equivFin (Fin h × Bool) (i,b)

def sepOwner (u : Fin (sepN h)) := ((Fintype.equivFin (Fin h × Bool)).symm u).1

def sepRoot (e : Fin h → E d l) (u : Fin (sepN h)) : X d l :=
  if ((Fintype.equivFin (Fin h × Bool)).symm u).2
  then edgeEnd2 (e (sepOwner u)) else (e (sepOwner u)).1

lemma sep_cases (u : Fin (sepN h)) : ∃ i b, sepIdx i b = u := by
  obtain ⟨⟨i,b⟩,hu⟩ := (Fintype.equivFin (Fin h × Bool)).surjective u
  exact ⟨i,b,hu⟩

@[simp] lemma sep_owner (i : Fin h) (b : Bool) :
    sepOwner (sepIdx i b) = i := by simp [sepOwner,sepIdx]

@[simp] lemma sep_F (e : Fin h → E d l) (i : Fin h) :
    sepRoot e (sepIdx i false) = (e i).1 := by simp [sepRoot,sepOwner,sepIdx]

@[simp] lemma sep_T (e : Fin h → E d l) (i : Fin h) :
    sepRoot e (sepIdx i true) = edgeEnd2 (e i) := by simp [sepRoot,sepOwner,sepIdx]

lemma sep_dist (e : Fin h → E d l) (u : Fin (sepN h)) :
    torusDist d (l+3) (e (sepOwner u)).1 (sepRoot e u) ≤ 1 := by
  obtain ⟨i,b,rfl⟩ := sep_cases u
  cases b
  · simp [torusDist,zmodDist]
  · rw [sep_owner,sep_T]
    exact torusDist_eVecT_le_one d l _ _

variable {e : Fin h → E d l} {σ : Perm (X d l)}

def Apart (e : Fin h → E d l) (a : ℕ) (σ : Perm (X d l)) : Prop :=
  ∀ (u v : Fin (sepN h)) (s : ℕ), s ≤ a →
    d0 σ (sepRoot e u) s = sepRoot e v → sepOwner u = sepOwner v

lemma apart_hop {w : Fin n → E d l} (hsep : PairSep d l R h e)
    (hfit : 1 + (a+1)*K < R) (hc : HopClear R K e n w) :
    Apart e a (net d l n w) := by
  intro u v s hs hxy
  have hu := hop_short hfit hc (sepOwner u) _ (sep_dist e u) hs
  unfold d0 at hxy
  rw [hxy] at hu
  have hv := sep_dist e v
  rw [torusDist_symm] at hv
  have ht := torusDist_triangle d (l+3) (e (sepOwner u)).1 (sepRoot e v) (e (sepOwner v)).1
  by_contra hn
  have := hsep _ _ hn
  omega

lemma sep_inj (ha : Apart e a σ) : Function.Injective (sepRoot e) := by
  intro u v hh
  have ho := ha u v 0 (by omega) hh
  obtain ⟨i,b,rfl⟩ := sep_cases u
  obtain ⟨j,c,rfl⟩ := sep_cases v
  simp only [sep_owner] at ho
  subst j
  have hn : (e i).1 ≠ edgeEnd2 (e i) := by
    intro he
    have hw := congrFun he (e i).2
    have : Fact (1 < l+3) := ⟨by omega⟩
    simp [edgeEnd2,NearestArcPrep.eVecT] at hw
  cases b <;> cases c <;> simp only [sep_F,sep_T] at hh <;> first | rfl | exact (hn hh).elim | exact (hn hh.symm).elim

lemma sep_long (ha : Apart e a σ) (i : Fin h) (heff : isEffEdge d l a σ (e i))
    (b : Bool) : a < gap (sepRoot e) σ (sepIdx i b) := by
  by_contra! hg
  obtain ⟨ht,_,⟨v,hv⟩,_⟩ := gap_spec (sepRoot e) σ (sepIdx i b)
  have ho := ha _ _ _ hg hv
  obtain ⟨j,c,rfl⟩ := sep_cases v
  simp only [sep_owner] at ho
  subst j
  obtain ⟨h1,h2,h3⟩ := heff
  have hL := (lt_len_iff_iter_ne σ _).mp h1 _ ht hg
  have hR := (lt_len_iff_iter_ne σ _).mp h2 _ ht hg
  have hh := h3 _ ht hg
  cases b <;> cases c <;> simp only [sep_F, sep_T, d0,edgeEnd2] at hv <;>
    first | exact hL hv | exact hR hv | exact hh.1 hv | exact hh.2 hv

lemma sep_owner_long {T : Fin k → X d l} {hT : Function.Injective T}
    (ha : Apart e a σ) (hs : Safe (sepRoot e) a σ T) {j : Fin k} (i : Fin h)
    (hm : (e i).1 ∈ inArc σ T hT j ∨ edgeEnd2 (e i) ∈ inArc σ T hT j) :
    ∃ u, sepOwner u = i ∧ sepRoot e u ∈ inArc σ T hT j ∧ a < gap (sepRoot e) σ u := by
  let A := (Icc 1 (inLen σ T hT j)).filter fun t =>
    ∃ u, sepOwner u = i ∧ point σ T hT j t = sepRoot e u
  have hA : A.Nonempty := by
    rcases hm with hm|hm
    · obtain ⟨t,ht,hx⟩ := mem_image.mp hm
      exact ⟨t,mem_filter.mpr ⟨ht,sepIdx i false,sep_owner _ _,hx.trans (sep_F e i).symm⟩⟩
    · obtain ⟨t,ht,hx⟩ := mem_image.mp hm
      exact ⟨t,mem_filter.mpr ⟨ht,sepIdx i true,sep_owner _ _,hx.trans (sep_T e i).symm⟩⟩
  let s := A.max' hA
  obtain ⟨ht,u,hu,hp⟩ := mem_filter.mp (A.max'_mem hA)
  obtain ⟨hl,hh⟩ := mem_Icc.mp ht
  refine ⟨u,hu,hp ▸ point_mem hl hh,?_⟩
  have hw := point_diff hs hh hp
  obtain ⟨hg,_,⟨v,hv⟩,_⟩ := gap_spec (sepRoot e) σ u
  by_contra! hle
  have ho := (ha _ _ _ hle hv).symm.trans hu
  rw [← hp,point_step] at hv
  have hs' : s + gap (sepRoot e) σ u ≤ s := A.le_max' _
    (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,v,ho,hv⟩)
  omega

lemma sep_good {z : X d l} {t : BoxInj d l r k} {w : Fin n → E d l}
    (hsep : PairSep d l R h e) (hfit : 1 + (a+1)*K < R) (hc : HopClear R K e n w)
    (hs : Safe (sepRoot e) a (net d l n w) (shiftedCut t z)) :
    GoodH d l r k R a h z t e n w := by
  have ha := apart_hop hsep hfit hc
  have hi := sep_inj ha
  refine ⟨hop_edge_iff hfit hc, ?_, ?_, ?_, ?_⟩
  · intro i s hsa j
    have hp (b : Bool) : d0 (net d l n w) (sepRoot e (sepIdx i b)) s ≠ shiftedCut t z j :=
      fun hq => hs.1 _ _ hsa ⟨j,hq.symm⟩
    simpa only [sep_F,sep_T,d0] using And.intro (hp false) (hp true)
  · intro i j hij s hsa
    have hp (b c : Bool) :
        d0 (net d l n w) (sepRoot e (sepIdx i b)) s ≠ sepRoot e (sepIdx j c) :=
      fun hq => hij (by simpa only [sep_owner] using ha _ _ _ hsa hq)
    simpa only [sep_F,sep_T,d0] using
      And.intro (hp false false) (And.intro (hp false true) (And.intro (hp true false) (hp true true)))
  · intro i he
    have hl := sep_long ha i he
    have hm (b : Bool) := long_mem (shiftedCut_injective t z) hs (hl b)
    refine ⟨by simpa using hm false, by simpa using hm true, ?_⟩
    rintro j ⟨hx,hy⟩
    have hh := long_unique hi hs (hT := shiftedCut_injective t z) (j := j)
      (hl false) (hl true) (by simpa using hx) (by simpa using hy)
    have hbc := (Fintype.equivFin (Fin h × Bool)).injective hh
    simp at hbc
  · rintro i j hij u ⟨hx,hy⟩
    obtain ⟨x,hxi,hx',hlx⟩ := sep_owner_long ha hs i hx
    obtain ⟨y,hyj,hy',hly⟩ := sep_owner_long ha hs j hy
    have he := long_unique hi hs hlx hly hx' hy'
    exact hij (hxi.symm.trans ((congrArg sepOwner he).trans hyj))

end
end Hide801
