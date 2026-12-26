import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecShort
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.StarProduct
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.StateRecognize
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.ZeroSplitData

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.PositiveIncidence
/-! # All incidence relations for subrow differences -/
noncomputable section
namespace D7.Deck
open Trunk

def bright (s : Side) : Bag := (s.filter fun b => label b≠0).map tag

def edges (A : Bag) : Multiset (Kind × ℕ) :=
  A.bind fun a => a.2.map (Prod.mk (childType a))

def incidence (A : Bag) : Multiset (ℕ × ℕ) :=
  A.bind fun a => a.2.map (Prod.mk a.1)

def Good (A B : Bag) := A.map childType=B.map childType ∧ edges A=edges B

lemma bright_types (s : Side) : (bright s).map childType=Zero.neighbours s := by
  rw [bright,Multiset.map_map,Zero.neighbours]

lemma edges_add (A B : Bag) : edges (A+B)=edges A+edges B := by simp [edges]

lemma incidence_add (A B : Bag) : incidence (A+B)=incidence A+incidence B := by
  simp [incidence]

lemma cons_rows (i : ℕ) (W : Multiset Row) :
    (W.map (Multiset.cons i)).sum = W.card • ({i}:Row) + W.sum := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons c W ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.card_cons,Multiset.sum_cons,
      succ_nsmul,←Multiset.singleton_add]
    ac_rfl

lemma total_pick (k : ℕ) (c : Row) :
    (c.powersetCard (k+1)).sum = (c.card-1).choose k • c := by
  induction c using Multiset.induction_on generalizing k with
  | empty =>
    rw [Multiset.powersetCard_eq_empty _ (by simp)]
    simp
  | cons i c ih =>
    cases k with
    | zero =>
      rw [one_pick]
      simp
    | succ k =>
      rw [Multiset.powersetCard_cons,Multiset.sum_add,cons_rows,Multiset.card_powersetCard,
        ih (k+1),ih k,Multiset.card_cons,Nat.add_sub_cancel,←Multiset.singleton_add,
        nsmul_add]
      by_cases h : c=0
      · simp [h]
      have he : c.card.choose (k+1)=(c.card-1).choose k+(c.card-1).choose (k+1) := by
        have hl := Multiset.card_pos.mpr h
        conv => lhs; lhs; rw [←Nat.sub_add_cancel hl]
        rw [Nat.choose_succ_succ]
      conv => rhs; rhs; lhs; rw [he]
      rw [add_nsmul]
      ac_rfl

def select (k : ℕ) (v : Kind × ℕ) :=
  (v.1.1-1).choose k • ({(v.1.2,v.2)} : Multiset (ℕ × ℕ))

lemma copy_map {α β : Type} (n : ℕ) (f : α → β) (s : Multiset α) :
    n • s.map f=s.bind fun a => n • ({f a}:Multiset β) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons,←Multiset.singleton_add,nsmul_add,ih,Multiset.cons_bind]

lemma incidence_pick (k : ℕ) (a : Tag) :
    incidence (pick (k+1) a)=(a.2.map (Prod.mk (childType a))).bind (select k) := by
  have f (s : Multiset Row) :
      incidence (s.map (Prod.mk a.1))=s.sum.map (Prod.mk a.1) := by
    induction s using Multiset.induction_on with
    | empty => simp [incidence]
    | cons c s ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_add,←ih]
      simp [incidence]
  rw [pick,f,total_pick]
  simp only [Multiset.map_nsmul,Multiset.bind_map,select,childType]
  exact copy_map _ _ _

lemma selected (k : ℕ) (A : Bag) :
    incidence (slice (k+1) A)=(edges A).bind (select k) := by
  induction A using Multiset.induction_on with
  | empty => simp [incidence,slice,edges]
  | cons a A ih =>
    rw [one,incidence_add,incidence_pick,ih]
    simp [edges]

theorem Good.all_incidence {A B : Bag} (e : Good A B) (k : ℕ) :
    incidence (slice (k+1) A)=incidence (slice (k+1) B) := by
  rw [selected,selected,e.2]

theorem Good.low {A B : Bag} (e : Good A B) : Below 2 A B := by
  intro k hk
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · have r := congrArg (Multiset.map (fun i : Kind => (i.2,(0:Row)))) e.1
    rw [Multiset.map_map,Multiset.map_map] at r
    rw [slice_zero,slice_zero]
    exact r
  have r := congrArg (Multiset.map (fun v : Kind × ℕ => (v.1.2,({v.2}:Row)))) e.2
  rw [edges,edges,Multiset.map_bind,Multiset.map_bind] at r
  simp only [Multiset.map_map] at r
  rw [slice_one,slice_one]
  exact r

end D7.Deck
end

-- Original module D7.PositiveTypes
/-! # The positive-branch input, with precise multiplicity conventions -/
noncomputable section
namespace D7.Deck
open Trunk

def bucket (A : Bag) (t : Kind) : Multiset Row :=
  (A.filter fun a => childType a=t).map Prod.snd

def typed (A : Bag) (t : Kind) := (bucket A t).sum

lemma edge_fibre (A : Bag) (t : Kind) :
    ((edges A).filter fun a => a.1=t).map Prod.snd=typed A t := by
  induction A using Multiset.induction_on with
  | empty => simp [typed,bucket,edges]
  | cons a A ih =>
    rw [←Multiset.singleton_add,edges_add,Multiset.filter_add,Multiset.map_add,ih]
    have e : edges {a}=a.2.map (Prod.mk (childType a)) := by simp [edges]
    rw [e,Multiset.filter_map]
    by_cases h : childType a=t <;> simp [h,typed,bucket,Multiset.map_map]

lemma count_fibre (S : Multiset (Kind × ℕ)) (t : Kind) (l : ℕ) :
    (((S.filter fun a => a.1=t).map Prod.snd).count l)=S.count (t,l) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    obtain ⟨r,i⟩ := a
    by_cases hr : r=t
    · subst r
      simp [Multiset.count_cons,ih]
    simp [hr,Ne.symm hr,ih]

theorem good_iff (A B : Bag) :
    Good A B ↔ A.map childType=B.map childType ∧ ∀ t, typed A t=typed B t := by
  constructor
  · exact fun e => ⟨e.1,fun t => by rw [←edge_fibre,←edge_fibre,e.2]⟩
  rintro ⟨h,z⟩
  refine ⟨h,Multiset.ext.mpr ?_⟩
  rintro ⟨t,l⟩
  rw [←count_fibre,←count_fibre,edge_fibre,edge_fibre,z]

lemma bucket_card (A : Bag) (t : Kind) : (bucket A t).card=(A.map childType).count t := by
  rw [bucket,Multiset.card_map,Multiset.count_eq_card_filter_eq,Multiset.filter_map,
    Multiset.card_map]
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  exact fun _ _ => eq_comm

lemma row_type {A : Bag} {t : Kind} {c : Row} (h : c∈bucket A t) : c.card=t.1 := by
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp h
  exact congrArg Prod.fst (Multiset.mem_filter.mp ha).2

lemma bucket_filter (A : Bag) (t : Kind) :
    (bucket A t).map (Prod.mk t.2) = A.filter fun a => childType a=t := by
  rw [bucket,Multiset.map_map]
  refine Eq.trans ?_ (Multiset.map_id _)
  apply Multiset.map_congr rfl
  intro a ha
  exact Prod.ext (congrArg Prod.snd (Multiset.mem_filter.mp ha).2.symm) rfl

lemma buckets_injective {A B : Bag} (h : ∀ t, bucket A t=bucket B t) : A=B := by
  apply Multiset.ext.mpr
  intro a
  have r := bucket_filter A (childType a)
  rw [h,bucket_filter] at r
  have f := congrArg (Multiset.count a) r
  simpa using f.symm

def Sparse (A : Bag) := ∀ t : Kind, 2≤t.1 → (A.map childType).count t≤1

lemma sparse_equal {A B : Bag} (e : Good A B) (s : Sparse A) : A=B := by
  apply buckets_injective
  intro t
  have k : (bucket A t).card=(bucket B t).card := by rw [bucket_card,bucket_card,e.1]
  have h : (bucket A t).sum=(bucket B t).sum := ((good_iff _ _).mp e).2 t
  by_cases zero : t.1=0
  · have c (W : Bag) : bucket W t=Multiset.replicate (bucket W t).card 0 := by
      apply Multiset.eq_replicate_card.mpr
      exact fun _ he => Multiset.card_eq_zero.mp ((row_type he).trans zero)
    exact (c A).trans (by rw [k]; exact (c B).symm)
  by_cases one : t.1=1
  · have f (W : Bag) := RowRec.singles_sum (bucket W t) (fun _ he => (row_type he).trans one)
    rw [←f A,←f B,h]
  have l := s t (by omega)
  rw [←bucket_card] at l
  by_cases empty : (bucket A t).card=0
  · rw [Multiset.card_eq_zero.mp empty,Multiset.card_eq_zero.mp (k.symm.trans empty)]
  obtain ⟨a,ha⟩ := Multiset.card_eq_one.mp (show (bucket A t).card=1 by omega)
  obtain ⟨b,hb⟩ := Multiset.card_eq_one.mp (show (bucket B t).card=1 by omega)
  rw [ha,hb,Multiset.sum_singleton,Multiset.sum_singleton] at h
  rw [ha,hb,h]

end D7.Deck
end

-- Original module D7.SeriesChain
/-! # Transporting regular families through additive coefficient maps -/
noncomputable section
open PowerSeries
namespace D7.FD
open Trunk

variable {R S : Type} [CommRing R] [CommRing S]

def lift (L : R →+ S) : R⟦X⟧ →+ S⟦X⟧ where
  toFun p := PowerSeries.mk (fun k => L (coeff k p))
  map_zero' := PowerSeries.ext fun n => by simp
  map_add' p q := PowerSeries.ext fun n => by simp

lemma lift_coeff (L : R →+ S) (p : R⟦X⟧) (k : ℕ) :
    coeff k (lift L p)=L (coeff k p) := coeff_mk k (fun i => L (coeff i p))

lemma lift_const (L : R →+ S) (p : R⟦X⟧) :
    constantCoeff (lift L p)=L (constantCoeff p) := by
  simpa only [coeff_zero_eq_constantCoeff] using lift_coeff L p 0

lemma lift_map (σ : R →+* S) :
    lift σ.toAddMonoidHom=(PowerSeries.map σ).toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro p
  apply PowerSeries.ext
  intro k
  rw [lift_coeff,RingHom.toAddMonoidHom_eq_coe]
  exact (coeff_map σ k p).symm

lemma diff_map (L : R →+ S) (f : Row → R) (T c : Row) :
    diff T (fun d => L (f d)) c=L (diff T f c) := by
  induction T using Multiset.induction_on generalizing c with
  | empty => rw [empty,empty]
  | cons i T ih => rw [step,step,ih,ih,map_sub]

lemma low_lift (L : R →+ S) {p : R⟦X⟧} {k : ℕ} (h : X^k ∣ p) :
    X^k ∣ lift L p := by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [lift_coeff,X_pow_dvd_iff.mp h i hi,map_zero]

lemma Regular.transport {f : Row → R⟦X⟧} (h : Regular f) (L : R →+ S) :
    Regular (fun c => lift L (f c)) := by
  intro T c
  rw [diff_map]
  exact low_lift L (h _ _)

lemma top_lift (L : R →+ S) (f : Row → R⟦X⟧) (T : Row) :
    top (fun c => lift L (f c)) T=L (top f T) := by
  rw [top,diff_map,lift_coeff,top]

lemma Regular.change {f : Row → R⟦X⟧} (h : Regular f) (σ : R →+* S) :
    Regular (fun c => PowerSeries.map σ (f c)) := by
  have e := h.transport σ.toAddMonoidHom
  rw [lift_map] at e
  exact e

lemma top_change (σ : R →+* S) (f : Row → R⟦X⟧) (T : Row) :
    top (fun c => PowerSeries.map σ (f c)) T=σ (top f T) := by
  have e := top_lift σ.toAddMonoidHom f T
  rw [lift_map] at e
  exact e

def linear (q : ℕ → R) (i : ℕ) := 1+X*C (q i)
def chain (r : R) (q : ℕ → R) (c : Row) := C r*(c.map (linear q)).prod

lemma chain_const (r : R) (q : ℕ → R) (c : Row) :
    constantCoeff (chain r q c)=r := by
  simp [chain,map_multiset_prod,Multiset.map_map,linear,Function.comp_def]

lemma chain_diff (r : R) (q : ℕ → R) (T c : Row) :
    diff T (chain r q) c = X^T.card * C (T.map q).prod * chain r q c := by
  induction T using Multiset.induction_on with
  | empty => simp [empty]
  | cons i T ih =>
    have h : (fun s => chain r q (i ::ₘ s)-chain r q s)=
        (fun s => (X*C (q i))*chain r q s) := by
      funext c
      simp only [chain,Multiset.map_cons,Multiset.prod_cons,linear]
      ring
    rw [extension,h,scalar,ih,Multiset.card_cons,pow_succ,Multiset.map_cons,Multiset.prod_cons,map_mul]
    ring

lemma reg_chain (r : R) (q : ℕ → R) : Regular (chain r q) := by
  intro T c
  rw [chain_diff,mul_assoc]
  exact dvd_mul_right _ _

lemma top_chain (r : R) (q : ℕ → R) (T : Row) :
    top (chain r q) T=r*(T.map q).prod := by
  rw [top,chain_diff,mul_assoc,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    coeff_zero_eq_constantCoeff,map_mul,chain_const,constantCoeff_C,mul_comm]

end D7.FD
end

-- Original module D7.SeriesOpen
/-! # Interchanging the open polynomial variable and the scale -/
noncomputable section
open PowerSeries
namespace D7.Machine
open FD

variable {R : Type} [CommRing R]

abbrev Open (R : Type) [CommRing R] := Polynomial R
abbrev scalar : R⟦X⟧ →+* (Open R)⟦X⟧ := PowerSeries.map Polynomial.C

def turn : Polynomial (R⟦X⟧) →+* (Open R)⟦X⟧ :=
  Polynomial.eval₂RingHom scalar (C Polynomial.X)

lemma turn_C (a : R⟦X⟧) : turn (Polynomial.C a)=scalar a := by simp [turn]
lemma turn_X : turn (Polynomial.X : Polynomial (R⟦X⟧))=C Polynomial.X := by simp [turn]

lemma constant_scalar (a : R⟦X⟧) :
    constantCoeff (scalar a)=Polynomial.C (constantCoeff a) := by
  simpa only [coeff_zero_eq_constantCoeff] using coeff_map (Polynomial.C : R →+* Open R) 0 a

lemma linear_pull (p : (Open R)⟦X⟧) (a : R⟦X⟧) (L : Open R →ₗ[R] R) :
    lift L.toAddMonoidHom (scalar a*p)=a*lift L.toAddMonoidHom p := by
  apply PowerSeries.ext
  intro n
  rw [lift_coeff,coeff_mul,coeff_mul,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [lift_coeff,coeff_map]
  exact Hub.scalar L _ _

lemma linear_power (n : ℕ) (L : Open R →ₗ[R] R) :
    lift L.toAddMonoidHom (C Polynomial.X^n)=C (L (Polynomial.X^n)) := by
  apply PowerSeries.ext
  intro k
  rw [lift_coeff,←map_pow,coeff_C,coeff_C]
  split <;> simp

def read (y : ℕ → R) : (Open R)⟦X⟧ →+ R⟦X⟧ :=
  lift (Hub.psi y).toAddMonoidHom

def shut (u : R) (y : ℕ → R) : (Open R)⟦X⟧ →+ R⟦X⟧ :=
  read y + (AddMonoidHom.mulLeft (X*C u)).comp
    (PowerSeries.map Polynomial.constantCoeff).toAddMonoidHom

lemma shut_eq (u : R) (y : ℕ → R) (p : (Open R)⟦X⟧) :
    shut u y p=read y p+X*C u*PowerSeries.map Polynomial.constantCoeff p := rfl

lemma constant_shut (u : R) (y : ℕ → R) (p : (Open R)⟦X⟧) :
    constantCoeff (shut u y p)=Hub.psi y (constantCoeff p) := by
  rw [shut_eq,map_add,map_mul,map_mul,constantCoeff_X,zero_mul,zero_mul,add_zero,read,lift_const]
  rfl

lemma forget (a : R⟦X⟧) : PowerSeries.map Polynomial.constantCoeff (scalar a)=a := by
  apply PowerSeries.ext
  intro k
  rw [coeff_map,coeff_map]
  simp

lemma pull (u : R) (y : ℕ → R) (p : (Open R)⟦X⟧) (a : R⟦X⟧) :
    shut u y (scalar a*p)=a*shut u y p := by
  rw [shut_eq,shut_eq,read,linear_pull,map_mul,forget]
  ring

lemma shut_power (u : R) (y : ℕ → R) (n : ℕ) :
    shut u y (C Polynomial.X^n)=Hub.moments X (C u) (C ∘ y) n := by
  rw [shut_eq,read,linear_power,map_pow (PowerSeries.map Polynomial.constantCoeff),PowerSeries.map_C,
    show Polynomial.constantCoeff (Polynomial.X : Open R)=0 by simp,map_zero]
  by_cases h : n=0
  · subst n
    simp [Hub.psi,Hub.phi_one,Hub.moments]
  rw [Hub.psi,Hub.phi_power _ _ _ h,zero_pow h,mul_zero,add_zero,Hub.moments,ite_eq_right h]
  rfl

theorem specialize (u : R) (y : ℕ → R) (p : Polynomial (R⟦X⟧)) :
    Hub.phi X (C u) (C ∘ y) p=shut u y (turn p) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]
  | monomial i a =>
    rw [←Polynomial.C_mul_X_pow_eq_monomial,Hub.scalar,map_mul,turn_C,map_pow turn,turn_X,pull,
      shut_power,Hub.phi,Hub.on_power]

end D7.Machine
end

-- Original module D7.PositiveModel
/-! # The actual two positive-branch series in star coordinates -/
noncomputable section
open PowerSeries
namespace D7.Machine
open Trunk Deck
open FD (Regular UnitAt chain linear top conv)

variable {R : Type} [CommRing R]

structure Model (R : Type) [CommRing R] where
  u : R
  y : ℕ → R
  b : ℕ → R
  inv : ∀ i, 0 < i → y i*b i=1

variable (M : Model R)

def index (h : ℕ) := max h 1

def root (i : ℕ) : Open R := Polynomial.C (M.b i)*Polynomial.X^i
def terminal (i : ℕ) := Hub.edgeVar M.u*root M i
def openRow (h : ℕ) := chain (root M (index h)) (terminal M)

def cut (h : ℕ) (c : Row) := read M.y (openRow M h c)
def meet (h : ℕ) (c : Row) := C (Hub.edgeVar M.u)*openRow M h c
def attach (h : ℕ) (c : Row) := meet M h c * FD.inv1 (scalar (cut M h c))

lemma root_value (i : ℕ) (hi : 0 < i) : Hub.psi M.y (root M i)=1 := by
  rw [root,Hub.scalar,Hub.psi,Hub.phi_power _ _ _ hi.ne',mul_comm,M.inv i hi]

lemma cut_unit (h : ℕ) : UnitAt (cut M h) := by
  intro c
  rw [cut,read,FD.lift_const,openRow,FD.chain_const]
  exact root_value M _ (by unfold index; omega)

lemma scalar_unit (h : ℕ) : UnitAt (fun c => scalar (cut M h c)) := by
  intro c
  rw [constant_scalar,cut_unit M h c,map_one]

lemma cut_reg (h : ℕ) : Regular (cut M h) :=
  (FD.reg_chain _ _).transport _

lemma open_reg (h : ℕ) : Regular (openRow M h) := FD.reg_chain _ _

lemma meet_reg (h : ℕ) : Regular (meet M h) :=
  (open_reg M h).scale _

lemma attach_reg (h : ℕ) : Regular (attach M h) :=
  ((cut_reg M h).change Polynomial.C).quot (meet_reg M h) (scalar_unit M h)

lemma attach_eq (h : ℕ) (c : Row) : scalar (cut M h c)*attach M h c=meet M h c := by
  rw [attach,mul_left_comm,FD.mul_inv (scalar_unit M h c),mul_one]

lemma attach_equation (h : ℕ) (L : Row) :
    conv (fun T => Polynomial.C (top (cut M h) T)) (top (attach M h)) L =
      Hub.edgeVar M.u*(root M (index h)*(L.map (terminal M)).prod) := by
  have e := congrFun (FD.top_mul ((cut_reg M h).change Polynomial.C) (attach_reg M h)) L
  change top (fun c => scalar (cut M h c)*attach M h c) L =
    conv (top (fun c => PowerSeries.map Polynomial.C (cut M h c))) (top (attach M h)) L at e
  have t : top (fun c => PowerSeries.map Polynomial.C (cut M h c))=
      (fun T => Polynomial.C (top (cut M h) T)) := funext (FD.top_change _ _)
  rw [t,show (fun c => scalar (cut M h c)*attach M h c)=meet M h from funext (attach_eq M h)] at e
  rw [←e,top]
  unfold meet
  rw [FD.scalar,coeff_C_mul]
  exact congrArg (Hub.edgeVar M.u * ·) (FD.top_chain (root M (index h)) (terminal M) L)

lemma cut_top (h : ℕ) (L : Row) :
    top (cut M h) L=Hub.psi M.y (root M (index h)*(L.map (terminal M)).prod) := by
  unfold cut read openRow
  rw [FD.top_lift,FD.top_chain]
  rfl

def free (A : Bag) := FD.pool A (cut M)
def bound (A : Bag) := FD.openPool A (attach M)
def cumulant (h : ℕ) := top (fun c => FD.D (cut M h c))
def marked (h : ℕ) := top (attach M h)

lemma free_unit (A : Bag) : constantCoeff (free M A)=1 := FD.pool_const (cut_unit M) A
lemma bound_unit (A : Bag) : constantCoeff (bound M A)=1 := FD.open_const _ _

variable [IsDomain R] [CharZero R] {j : ℕ} {A B : Bag}

theorem free_first (e : Below j A B) :
    X^j ∣ free M A-free M B ∧
    (j:R)*coeff j (free M A-free M B)=FD.delta (slice j A) (slice j B) (cumulant M) :=
  FD.cut_transfer (cut_reg M) (cut_unit M) e

theorem bound_first (e : Below j A B) :
    X^(j+1) ∣ bound M A-bound M B ∧
    coeff (j+1) (bound M A-bound M B)=FD.delta (slice j A) (slice j B) (marked M) :=
  FD.join_transfer (attach_reg M) e

end D7.Machine
end

-- Original module D7.BranchLink
/-! # Matching the normalized and the graph-derived branch series -/
noncomputable section
open PowerSeries
namespace D7.Machine
open Trunk

variable {R : Type} [CommRing R] (M : Model R)

def edge : (Open R)⟦X⟧ := C (Hub.edgeVar M.u)
def norm (a : Tag) : R := Hub.rate M.b a.1 * Hub.base M.b a.2
def factor (a : Tag) :=
  scalar (C (norm M a))*turn (Hub.attached X (C M.u) (C ∘ M.y) a)

lemma turn_edge : turn (Hub.edgeVar (C M.u))=edge M := by
  rw [Hub.edgeVar,map_sub,turn_X,turn_C,scalar,map_C,edge,Hub.edgeVar,map_sub]

lemma norm_lower (i : ℕ) (hi : 0 < i) :
    scalar (C (M.b i))*turn (Hub.lower X (C M.u) (C ∘ M.y) i)=FD.linear (terminal M) i := by
  simp only [Hub.lower,Hub.shifted,Function.comp_apply,map_add,map_mul,turn_C,turn_edge,
    map_pow turn,turn_X,scalar,PowerSeries.map_C,PowerSeries.map_X,FD.linear,
    terminal,root,map_mul,edge,map_pow C]
  rw [mul_add,←map_mul,←map_mul,mul_comm (M.b i),M.inv i hi,map_one,map_one]
  ring

lemma norm_bundle (c : Row) (hc : ∀ i ∈ c, 0 < i) :
    scalar (C (Hub.base M.b c))*turn (Hub.bundle X (C M.u) (C ∘ M.y) c)=
    (c.map (FD.linear (terminal M))).prod := by
  induction c using Multiset.induction_on with
  | empty => simp [Hub.base,Hub.bundle]
  | cons i c ih =>
    rw [Hub.base_cons,Hub.bundle_cons,map_mul,map_mul,map_mul turn,mul_mul_mul_comm,
      norm_lower M i (hc i (Multiset.mem_cons_self ..)),ih (fun _ h => hc _ (Multiset.mem_cons_of_mem h)),
      Multiset.map_cons,Multiset.prod_cons]

lemma norm_sitting (a : Tag) (ha : 0 < a.1) (hc : ∀ i ∈ a.2, 0 < i) :
    scalar (C (norm M a))*turn (Hub.sitting X (C M.u) (C ∘ M.y) a)=openRow M a.1 a.2 := by
  rw [norm,Hub.rate,ite_eq_right ha.ne',Hub.sitting,map_mul,map_mul scalar,map_mul turn,
    mul_mul_mul_comm,norm_bundle M _ hc,map_pow turn,turn_X,openRow,FD.chain,index,
    max_eq_left ha,root,map_mul C,map_pow C]
  simp only [scalar,PowerSeries.map_C]

lemma zero_root (h : ℕ) (c : Row) : PowerSeries.map Polynomial.constantCoeff (openRow M h c)=0 := by
  have n : index h ≠ 0 := by unfold index;omega
  rw [openRow,FD.chain,map_mul,PowerSeries.map_C,root,map_mul,map_pow]
  simp [n]

lemma close_sitting (a : Tag) (ha : 0 < a.1) (hc : ∀ i ∈ a.2, 0 < i) :
    C (norm M a)*Hub.phi X (C M.u) (C ∘ M.y)
      (Hub.sitting X (C M.u) (C ∘ M.y) a)=cut M a.1 a.2 := by
  rw [specialize,←pull,norm_sitting M a ha hc,shut_eq,zero_root,mul_zero,add_zero]
  rfl

theorem positive_factor (a : Tag) (ha : 0 < a.1) (hc : ∀ i ∈ a.2, 0 < i) :
    factor M a=scalar (cut M a.1 a.2)*FD.join (attach M a.1) a.2 := by
  rw [factor,Hub.attached,ite_eq_right ha.ne',map_add turn,turn_C,map_mul turn,map_mul turn,
    turn_C,turn_edge,mul_add,←map_mul,close_sitting M a ha hc,FD.join,mul_add,mul_one,
    mul_left_comm _ X,attach_eq,meet]
  rw [scalar,PowerSeries.map_X]
  have e := norm_sitting M a ha hc
  unfold scalar at e
  rw [←e,edge]
  ring

lemma empty_factor : factor M (0,0)=C Polynomial.X := by
  simp [factor,norm,Hub.rate,Hub.base,Hub.attached,Hub.bundle,Hub.remainder,
    Hub.quotient,Hub.edgeVar,turn_X]

end D7.Machine
end

-- Original module D7.CentralMachine
/-! # Exact two-centre formula with the positive factors separated -/
noncomputable section
open PowerSeries
namespace D7.Machine
open Trunk Deck

variable {R : Type} [CommRing R] (M : Model R)

def site (l : ℕ) (A : Multiset Row) :=
  scalar (C (Hub.rate M.b l))*C Polynomial.X^l*
    (A.map fun c => factor M (0,c)).prod

def core (s : Side) := site M (leaves s) (zeroRows s)
def half (s : Side) := core M s * bound M (bright s)
def both (p q : (Open R)⟦X⟧) :=
  shut M.u M.y p*shut M.u M.y q+X*shut M.u M.y (edge M*p*q)
def value (s t : Side) := free M (bright s + bright t)*both M (half M s) (half M t)

lemma all_factors (s : Side) :
    scalar (C (Hub.unheaded M.b s))*turn (Hub.arm X (C M.u) (C ∘ M.y) s)=
      ((s.map tag).map (factor M)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [Hub.unheaded,Hub.arm]
  | cons b s ih =>
    simp only [Hub.unheaded,Hub.arm,Multiset.map_cons,Multiset.prod_cons,map_mul] at ih ⊢
    rw [mul_mul_mul_comm,ih]
    rfl

lemma positive_part (A : Bag) (hp : ∀ a ∈ A, 0 < a.1 ∧ ∀ i ∈ a.2, 0 < i) :
    (A.map (factor M)).prod=scalar (free M A)*bound M A := by
  induction A using Multiset.induction_on with
  | empty => simp [free,bound,FD.openPool,FD.pool]
  | cons a A ih =>
    have h := hp a (Multiset.mem_cons_self ..)
    rw [Multiset.map_cons,Multiset.prod_cons,positive_factor M a h.1 h.2,
      ih (fun _ k => hp _ (Multiset.mem_cons_of_mem k))]
    unfold free bound FD.openPool
    rw [FD.pool_cons,FD.pool_cons,map_mul,mul_mul_mul_comm]

lemma bright_valid (s : Side) : ∀ a ∈ bright s, 0 < a.1 ∧ ∀ i ∈ a.2, 0 < i := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
  exact ⟨Nat.pos_of_ne_zero (Multiset.mem_filter.mp hb).2,row_pos b⟩

lemma decomposed (s : Side) :
    ((s.map tag).map (factor M)).prod =
      C Polynomial.X^(leaves s) * ((zeroRows s).map fun c => factor M (0,c)).prod *
        ((bright s).map (factor M)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [leaves,zeroRows,children,bright]
  | cons b s ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,ih]
    by_cases a : b=0
    · subst b
      simp [tag_nil,empty_factor,leaves,Multiset.count_cons_self,zeroRows,children,
        bright,nil_row,label,pow_succ]
      ring
    have q : leaves (b ::ₘ s)=leaves s := by simp [leaves,Ne.symm a]
    rw [q]
    by_cases h : label b=0
    · have ne : row b≠0 := by
        intro e
        exact a (tag_injective ((show tag b=(0,0) from Prod.ext h e).trans tag_nil.symm))
      simp [bright,zeroRows,children,h,ne]
      rw [show tag b=(0,row b) from Prod.ext h rfl]
      ring
    by_cases hr : row b=0 <;> simp [bright,zeroRows,children,h,hr] <;> ring

lemma half_eq (s : Side) :
    scalar (C (Hub.mass M.b s))*turn (Hub.arm X (C M.u) (C ∘ M.y) s)=
      scalar (free M (bright s))*half M s := by
  rw [Hub.mass,map_mul,map_mul, mul_assoc,all_factors,decomposed,
    positive_part M _ (bright_valid s),half,core,site]
  ring

lemma scale_both (p q : (Open R)⟦X⟧) (a b : R⟦X⟧) :
    both M (scalar a*p) (scalar b*q)=a*b*both M p q := by
  rw [both,both,pull,pull,show edge M*(scalar a*p)*(scalar b*q)=
    scalar a*(scalar b*(edge M*p*q)) by ring,pull,pull]
  ring

lemma raw (p q : Polynomial (R⟦X⟧)) :
    Hub.combine X (C M.u) (C ∘ M.y) p q=both M (turn p) (turn q) := by
  rw [Hub.combine,specialize,specialize,specialize,map_mul turn,map_mul turn,turn_edge,both]

lemma machine (s t : Side) :
    C (Hub.mass M.b s*Hub.mass M.b t)*
      Hub.combine X (C M.u) (C ∘ M.y) (Hub.arm X (C M.u) (C ∘ M.y) s)
        (Hub.arm X (C M.u) (C ∘ M.y) t)=value M s t := by
  rw [raw,map_mul C,←scale_both,half_eq,half_eq,scale_both,value]
  simp only [free,FD.pool_add]

theorem identical [IsDomain R] {s t u v : Side} (m : Match s t u v) :
    value M s t=value M u v := by
  have hc : Hub.bareCount s t=Hub.bareCount u v := by
    rcases State.centre_status m with ⟨a,b⟩|⟨a,b⟩ <;>
      unfold State.sameStatus at a b <;> simp only [Hub.bareCount,Hub.nullity,a,b,add_comm]
  rw [←machine,←machine,Hub.mass_invariant M.b m,
    Hub.normalized (C ∘ M.y) m hc (X_ne_zero (R:=R)) (C M.u)]

end D7.Machine
end
