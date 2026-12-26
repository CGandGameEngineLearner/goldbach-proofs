import Conjectures.ChromaticTrees.DiameterSevenReconstruction.CentralMachine
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.PureExpanded
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecLow

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.RowRecMachine
/-!
# The first two scale coefficients at a zero child

Use the original open central expression. The identity for a child
is multiplied by the scale once before coefficient extraction. This
avoids division in the power-series ring.
-/

noncomputable section
open PowerSeries
namespace D7.RowRec

variable {R : Type} [CommRing R]

lemma first_mul (a b : R⟦X⟧) :
    coeff 1 (a*b) = constantCoeff a*coeff 1 b+coeff 1 a*constantCoeff b := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i a * coeff j b)]
  simp [Finset.sum_range_succ,coeff_zero_eq_constantCoeff]

lemma first_X (a : R⟦X⟧) : coeff 1 (X*a)=constantCoeff a := by
  simp

lemma second_X (a : R⟦X⟧) : coeff 2 (X*a)=coeff 1 a := by
  simp

def chains (q : ℕ → R) (c : Row) : R⟦X⟧ := (c.map (FD.linear q)).prod

lemma chains_constant (q : ℕ → R) (c : Row) : constantCoeff (chains q c)=1 := by
  simp [chains,FD.linear,map_multiset_prod,Multiset.map_map,Function.comp_def]

lemma chains_step (q : ℕ → R) (i : ℕ) (c : Row) :
    chains q (i ::ₘ c)=chains q c+X*(C (q i)*chains q c) := by
  rw [chains,Multiset.map_cons,Multiset.prod_cons,FD.linear,add_mul,one_mul,mul_assoc]
  rfl

lemma chains_first (q : ℕ → R) (c : Row) : coeff 1 (chains q c)=form q c := by
  induction c using Multiset.induction_on with
  | empty => simp [chains,form]
  | cons i c ih =>
    rw [chains_step,map_add,first_X,map_mul,constantCoeff_C,chains_constant,mul_one,ih]
    simp [form,add_comm]

def twoPick (q : ℕ → R) (c : Row) := coeff 2 (chains q c)

lemma pick_cons (q : ℕ → R) (i : ℕ) (c : Row) :
    twoPick q (i ::ₘ c)=twoPick q c+q i*form q c := by
  rw [twoPick,chains_step,map_add,second_X,coeff_C_mul,chains_first]
  rfl

lemma pick_empty (q : ℕ → R) : twoPick q 0=0 := by simp [twoPick,chains]

variable (M : Machine.Model R)

lemma zero_child_factor (c : Row) (hc : ∀ i ∈ c, 0 < i) :
    X * Machine.factor M (0,c) =
      Machine.scalar (Machine.shut M.u M.y (chains (Machine.terminal M) c)) +
        X * Machine.edge M * chains (Machine.terminal M) c := by
  let a := C (Hub.base M.b c)
  let P := Hub.bundle X (C M.u) (C ∘ M.y) c
  have hp : chains (Machine.terminal M) c=Machine.scalar a * Machine.turn P :=
    (Machine.norm_bundle M c hc).symm
  have he : Machine.scalar (X : R⟦X⟧)=X := PowerSeries.map_X _
  have hnorm : Machine.norm M (0,c)=Hub.base M.b c := by simp [Machine.norm,Hub.rate]
  rw [hp,Machine.pull,←Machine.specialize,Hub.phi_bundle,Machine.factor,hnorm,Hub.attached,
    ite_eq_left rfl,map_add Machine.turn,Machine.turn_C,map_mul Machine.turn,
    Machine.turn_edge]
  change X * (Machine.scalar a * (Machine.scalar _ + Machine.edge M*Machine.turn P)) =
    Machine.scalar (a*(X*_)) + X*Machine.edge M*(Machine.scalar a*Machine.turn P)
  rw [map_mul Machine.scalar,map_mul Machine.scalar,he]
  ring

lemma terminal_zero (i : ℕ) (hi : 0 < i) :
    Polynomial.constantCoeff (Machine.terminal M i)=0 := by
  simp [Machine.terminal,Machine.root,hi.ne]

lemma chain_forget (c : Row) (hc : ∀ i ∈ c, 0 < i) :
    PowerSeries.map Polynomial.constantCoeff (chains (Machine.terminal M) c)=1 := by
  rw [chains,map_multiset_prod]
  have he : (Multiset.map (PowerSeries.map Polynomial.constantCoeff)
      (c.map (FD.linear (Machine.terminal M))))=c.map (fun _ => 1) := by
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro i hi
    simp [FD.linear,terminal_zero M i (hc i hi)]
  rw [he,Multiset.map_const',Multiset.prod_replicate,one_pow]

def coord (i : ℕ) : R := M.y (i+1)*M.b i-M.u

lemma terminal_value (i : ℕ) (hi : 0 < i) : Hub.psi M.y (Machine.terminal M i)=coord M i := by
  have he : Machine.terminal M i=
      Polynomial.C (M.b i)*(Polynomial.X^(i+1)-Polynomial.C M.u*Polynomial.X^i) := by
    rw [Machine.terminal,Hub.edgeVar,Machine.root,pow_succ]
    ring
  rw [he,Hub.scalar,map_sub,Hub.scalar,Hub.psi,Hub.phi_power _ _ _ (Nat.succ_ne_zero _),
    Hub.phi_power _ _ _ hi.ne',coord]
  linear_combination -M.u*M.inv i hi

lemma read_form (c : Row) (hc : ∀ i ∈ c, 0 < i) :
    Hub.psi M.y (form (Machine.terminal M) c)=form (coord M) c := by
  rw [form,map_multiset_sum,Multiset.map_map,form]
  apply congrArg Multiset.sum
  exact Multiset.map_congr rfl (fun i hi => terminal_value M i (hc _ hi))

lemma factor_head (c : Row) (hc : ∀ i ∈ c, 0 < i) :
    constantCoeff (Machine.factor M (0,c)) =
      Polynomial.X+Polynomial.C (form (coord M) c) := by
  have he := congrArg (coeff 1) (zero_child_factor M c hc)
  rw [first_X,map_add,Machine.scalar,coeff_map,Machine.shut_eq,chain_forget M c hc,
    mul_one,map_add,first_X,constantCoeff_C,Machine.read,FD.lift_coeff,chains_first,
    LinearMap.toAddMonoidHom_coe,read_form M c hc,mul_assoc,first_X,map_mul,
    chains_constant,Machine.edge,constantCoeff_C,Hub.edgeVar,map_add] at he
  linear_combination he

lemma factor_next (c : Row) (hc : ∀ i ∈ c, 0 < i) :
    coeff 1 (Machine.factor M (0,c)) =
      Polynomial.C (Hub.psi M.y (twoPick (Machine.terminal M) c)) +
      Hub.edgeVar M.u * form (Machine.terminal M) c := by
  have he := congrArg (coeff 2) (zero_child_factor M c hc)
  rw [second_X,map_add,Machine.scalar,coeff_map,Machine.shut_eq,chain_forget M c hc,
    mul_one,map_add,second_X,coeff_C,ite_eq_right one_ne_zero,add_zero,Machine.read,
    FD.lift_coeff,mul_assoc,second_X,Machine.edge,coeff_C_mul,chains_first] at he
  exact he

end D7.RowRec
end

-- Original module D7.RowRecOpen
/-! # Marking one row of the open side -/

noncomputable section
open PowerSeries
open scoped Classical
namespace D7.RowRec

variable {R : Type} [CommRing R]

def replaceOne (f g : Row → R) (W : Side) :=
  (W.map fun c => g c*((W.erase c).map f).prod).sum

lemma erase_add (W : Side) (a c : Row) (hc : c∈W) :
    (a ::ₘ W).erase c=a ::ₘ W.erase c := by
  by_cases he : a=c
  · subst a
    rw [Multiset.erase_cons_head,Multiset.cons_erase hc]
  exact Multiset.erase_cons_tail W he

lemma replace_cons (f g : Row → R) (a : Row) (W : Side) :
    replaceOne f g (a ::ₘ W) = g a*(W.map f).prod + f a*replaceOne f g W := by
  rw [replaceOne,Multiset.map_cons,Multiset.sum_cons,Multiset.erase_cons_head,replaceOne,
    ←Multiset.sum_map_mul_left]
  congr 1
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro c hc
  rw [erase_add W a c hc,Multiset.map_cons,Multiset.prod_cons,mul_left_comm]

lemma replace_empty (f g : Row → R) : replaceOne f g 0=0 := by simp [replaceOne]

def headFactor (x : ℕ → R) (c : Row) : Polynomial R :=
  Polynomial.X + Polynomial.C (form x c)

lemma head_prod (x : ℕ → R) (W : Side) : (W.map (headFactor x)).prod=full x W := by
  rw [full,product,Multiset.map_map]
  rfl

def valid (W : Side) := ∀ c∈W, ∀ i∈c, 0 < i

lemma valid_tail {W : Side} {c : Row} (h : valid (c ::ₘ W)) : valid W :=
  fun d hd => h d (Multiset.mem_cons.mpr (Or.inr hd))

lemma valid_rows (s : Trunk.Side) : valid (Trunk.zeroRows s) := by
  intro c hc
  obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp hc
  exact Trunk.row_pos b

variable (M : Machine.Model R)

def bumpRow (c : Row) : Polynomial R :=
  Polynomial.C (Hub.psi M.y (twoPick (Machine.terminal M) c)) +
    Hub.edgeVar M.u * form (Machine.terminal M) c

def armProduct (W : Side) := (W.map fun c => Machine.factor M (0,c)).prod

lemma arm_start (W : Side) (hw : valid W) : constantCoeff (armProduct M W)=full (coord M) W := by
  rw [armProduct,map_multiset_prod,Multiset.map_map,←head_prod]
  apply congrArg Multiset.prod
  exact Multiset.map_congr rfl (fun c hc => factor_head M c (hw _ hc))

lemma arm_first (W : Side) (hw : valid W) :
    coeff 1 (armProduct M W) = replaceOne (headFactor (coord M)) (bumpRow M) W := by
  induction W using Multiset.induction_on with
  | empty => simp [armProduct,replace_empty]
  | cons c W ih =>
    have hc := hw c (Multiset.mem_cons.mpr (Or.inl rfl))
    have h := valid_tail hw
    rw [armProduct,Multiset.map_cons,Multiset.prod_cons,←armProduct,first_mul,arm_start M W h,
      factor_head M c hc,factor_next M c hc,ih h,replace_cons,head_prod,add_comm]
    rfl

lemma attach_start (i : ℕ) (hi : 0 < i) (c : Row) :
    constantCoeff (Machine.attach M i c) = Machine.terminal M i := by
  have h := congrArg constantCoeff (Machine.attach_eq M i c)
  rw [map_mul,Machine.scalar_unit M i c,one_mul,Machine.meet,map_mul,constantCoeff_C,
    Machine.openRow,FD.chain_const,Machine.index,max_eq_left hi] at h
  exact h

lemma bound_linear (A : Deck.Bag) (ha : ∀ a∈A, 0<a.1) :
    coeff 1 (Machine.bound M A)= form (Machine.terminal M) (A.map Prod.fst) := by
  induction A using Multiset.induction_on with
  | empty => simp [Machine.bound,FD.openPool,FD.pool,form]
  | cons a A ih =>
    have h : Machine.bound M (a ::ₘ A)=(1+X*Machine.attach M a.1 a.2)*Machine.bound M A :=
      FD.pool_cons (fun i => FD.join (Machine.attach M i)) a A
    rw [h,first_mul,map_add,constantCoeff_one,map_mul,constantCoeff_X,zero_mul,add_zero,
      one_mul,map_add,coeff_one,ite_eq_right one_ne_zero,zero_add,first_X,attach_start M a.1
      (ha a (Multiset.mem_cons.mpr (Or.inl rfl))),Machine.bound_unit,mul_one,ih
      (fun b hb => ha b (Multiset.mem_cons.mpr (Or.inr hb)))]
    simp [form,add_comm]

def buds (s : Trunk.Side) := (Deck.bright s).map Prod.fst

lemma buds_pos (s : Trunk.Side) : ∀ i∈buds s, 0 < i := by
  intro i hi
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hi
  exact (Machine.bright_valid s a ha).1

lemma bare_half (s : Trunk.Side) (hs : Trunk.leaves s=0) :
    Machine.half M s=armProduct M (Trunk.zeroRows s)*Machine.bound M (Deck.bright s) := by
  simp [Machine.half,Machine.core,Machine.site,hs,Hub.rate,armProduct]

lemma half_start (s : Trunk.Side) (hs : Trunk.leaves s=0) :
    constantCoeff (Machine.half M s)=full (coord M) (Trunk.zeroRows s) := by
  rw [bare_half M s hs,map_mul,arm_start M _ (valid_rows s),Machine.bound_unit,mul_one]

lemma half_first (s : Trunk.Side) (hs : Trunk.leaves s=0) :
    coeff 1 (Machine.half M s)=
      full (coord M) (Trunk.zeroRows s)*form (Machine.terminal M) (buds s) +
      replaceOne (headFactor (coord M)) (bumpRow M) (Trunk.zeroRows s) := by
  rw [bare_half M s hs,first_mul,arm_start M _ (valid_rows s),Machine.bound_unit,
    bound_linear M _ (fun a ha => (Machine.bright_valid s a ha).1),
    arm_first M _ (valid_rows s),mul_one]
  rfl

end D7.RowRec
end

-- Original module D7.RowRecFrame
/-!
# Clearing the common scale in the first correction

The positive moments y_i for i≥2 are d times the auxiliary moments w_i.
A single scaled terminal carries b_i=d/y_i. In the double selection the
open polynomial is divisible by X², so closing it removes one factor d.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

structure Frame (R : Type) [CommRing R] where
  d : R
  u : R
  x : ℕ → R
  y : ℕ → R
  b : ℕ → R
  w : ℕ → R

variable {R : Type} [CommRing R]

def term (F : Frame R) (i : ℕ) := Hub.edgeVar F.u*(C (F.b i)*X^i)

def pairWeight (F : Frame R) (c : Row) := Hub.psi F.w (twoPick (term F) c)

def revised (F : Frame R) (c : Row) : R[X] :=
  C (pairWeight F c)+Hub.edgeVar F.u*form (term F) c

def firstOpen (F : Frame R) (W : Side) (D : Row) :=
  full F.x W*form (term F) D + replaceOne (headFactor F.x) (revised F) W

def firstClosed (F : Frame R) (W : Side) (D : Row) :=
  Hub.psi F.y (firstOpen F W D) + F.d*F.u*Polynomial.constantCoeff (full F.x W)

def whole (F : Frame R) (A B : Side) (L K : Row) :=
  firstClosed F A L*Hub.psi F.y (full F.x B) +
  Hub.psi F.y (full F.x A)*firstClosed F B K +
  F.d*Hub.psi F.y (Hub.edgeVar F.u*full F.x A*full F.x B)

structure Realizes (M : Machine.Model R) (F : Frame R) : Prop where
  nonzero : F.d≠0
  sameU : F.u=M.u
  sameX : F.x=coord M
  sameY : F.y=M.y
  scaled : ∀ i, F.b i=F.d*M.b i
  high : ∀ i, 2 ≤ i → M.y i=F.d*F.w i

lemma form_scalar {R : Type} [CommRing R] (a : R) (x : ℕ → R) (c : Row) :
    form (fun i => a*x i) c=a*form x c := Multiset.sum_map_mul_left

lemma twoPick_scalar (a : R) (x : ℕ → R) (c : Row) :
    twoPick (fun i => a*x i) c=a^2*twoPick x c := by
  induction c using Multiset.induction_on with
  | empty => simp [pick_empty]
  | cons i c ih =>
    rw [pick_cons,pick_cons,form_scalar,ih]
    ring

lemma replace_scalar (a : R) (f g : Row → R) (W : Side) :
    replaceOne f (fun c => a*g c) W=a*replaceOne f g W := by
  induction W using Multiset.induction_on with
  | empty => simp [replace_empty]
  | cons c W ih =>
    rw [replace_cons,replace_cons,ih]
    ring

lemma term_dvd (M : Machine.Model R) (i : ℕ) (hi : 0 < i) :
    X ∣ Machine.terminal M i :=
  dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self X hi.ne') _) _

lemma form_dvd (M : Machine.Model R) (c : Row) (hc : ∀ i∈c, 0 < i) :
    X ∣ form (Machine.terminal M) c := by
  induction c using Multiset.induction_on with
  | empty => simp [form]
  | cons i c ih =>
    rw [form,Multiset.map_cons,Multiset.sum_cons,←form]
    exact dvd_add (term_dvd M i (hc i (Multiset.mem_cons_self ..)))
      (ih (fun n hn => hc n (Multiset.mem_cons_of_mem hn)))

lemma pick_dvd (M : Machine.Model R) (c : Row) (hc : ∀ i∈c, 0 < i) :
    X^2 ∣ twoPick (Machine.terminal M) c := by
  induction c using Multiset.induction_on with
  | empty => rw [pick_empty]; exact dvd_zero _
  | cons i c ih =>
    have h : ∀ j∈c, 0 < j := fun j hj => hc j (Multiset.mem_cons_of_mem hj)
    have hd := form_dvd M c h
    rw [pick_cons]
    apply dvd_add (ih h)
    rw [sq]
    exact mul_dvd_mul (term_dvd M i (hc i (Multiset.mem_cons_self ..))) hd

variable {M : Machine.Model R} {F : Frame R}

lemma Realizes.psi_high (h : Realizes M F) (P : R[X]) (hp : X^2 ∣ P) :
    Hub.psi M.y P=F.d*Hub.psi F.w P := by
  obtain ⟨Q,rfl⟩ := hp
  induction Q using Polynomial.induction_on' with
  | add a b ha hb => rw [mul_add,map_add,map_add,ha,hb,mul_add]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,mul_left_comm,←pow_add,Hub.scalar,Hub.scalar,
      Hub.psi,Hub.psi,Hub.phi_power _ _ _ (by omega),Hub.phi_power _ _ _ (by omega),
      h.high _ (by omega)]
    ring

lemma Realizes.term_eq (h : Realizes M F) :
    term F=(fun i => C F.d*Machine.terminal M i) := by
  funext i
  rw [term,h.sameU,h.scaled,map_mul,Machine.terminal,Machine.root]
  ring

lemma Realizes.revised_eq (h : Realizes M F) (c : Row)
    (hc : ∀ i∈c, 0 < i) : revised F c=C F.d*bumpRow M c := by
  have e : pairWeight F c=F.d*Hub.psi M.y (twoPick (Machine.terminal M) c) := by
    rw [pairWeight,h.term_eq,twoPick_scalar,←map_pow,Hub.scalar,
      h.psi_high _ (pick_dvd M c hc)]
    ring
  rw [revised,e,h.term_eq,form_scalar,h.sameU,bumpRow,map_mul]
  ring

lemma Realizes.replaced (h : Realizes M F) (W : Side) (hw : valid W) :
    replaceOne (headFactor F.x) (revised F) W=
      C F.d*replaceOne (headFactor (coord M)) (bumpRow M) W := by
  rw [←replace_scalar,h.sameX,replaceOne,replaceOne]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro c hc
  rw [h.revised_eq c (hw c hc)]

end D7.RowRec
end

-- Original module D7.RowRecWhole
/-!
# The first correction from equality of the original cut data

The order-zero and order-one selections from the positive pool suffice
to cancel the free factor. Direct neighbors are retained in the open
term; their contribution will vanish only after the specialization.
-/

noncomputable section
open PowerSeries
namespace D7.RowRec
open Trunk (zeroRows leaves)

variable {R : Type} [CommRing R] {M : Machine.Model R} {F : Frame R}

lemma Realizes.open_eq (h : Realizes M F) (s : Trunk.Side) (hs : leaves s=0) :
    firstOpen F (zeroRows s) (buds s) =
      Polynomial.C F.d*coeff 1 (Machine.half M s) := by
  rw [firstOpen,h.replaced _ (valid_rows s),h.sameX,h.term_eq,form_scalar,half_first M s hs]
  ring

lemma Realizes.close_eq (h : Realizes M F) (s : Trunk.Side) (hs : leaves s=0) :
    firstClosed F (zeroRows s) (buds s) =
      F.d*coeff 1 (Machine.shut M.u M.y (Machine.half M s)) := by
  rw [firstClosed,h.open_eq s hs,h.sameY,h.sameX,h.sameU,Hub.scalar,
    Machine.shut_eq,map_add,first_mul,map_mul,constantCoeff_X,zero_mul,zero_mul,
    zero_add,first_X,constantCoeff_C,←coeff_zero_eq_constantCoeff,coeff_map,
    coeff_zero_eq_constantCoeff,half_start M s hs,Machine.read,FD.lift_coeff,LinearMap.toAddMonoidHom_coe]
  ring

lemma Realizes.whole_eq (h : Realizes M F) (s t : Trunk.Side) (hs : leaves s=0)
    (ht : leaves t=0) :
    whole F (zeroRows s) (zeroRows t) (buds s) (buds t)=
      F.d*coeff 1 (Machine.both M (Machine.half M s) (Machine.half M t)) := by
  rw [whole,h.close_eq s hs,h.close_eq t ht,h.sameY,h.sameX,h.sameU,Machine.both,
    map_add,first_mul,Machine.constant_shut,Machine.constant_shut,first_X,
    Machine.constant_shut,map_mul constantCoeff,map_mul constantCoeff,Machine.edge,constantCoeff_C,
    half_start M s hs,half_start M t ht]
  ring

def brightPair (s t : Trunk.Side) := Deck.bright s+Deck.bright t

structure CentralData (s t u v : Trunk.Side) : Prop where
  matchTrees : Trunk.Match s t u v
  left : leaves s=0
  right : leaves t=0
  third : leaves u=0
  fourth : leaves v=0
  initial : Deck.Below 2 (brightPair s t) (brightPair u v)

variable {s t u v : Trunk.Side}

theorem CentralData.coeff_one [IsDomain R] [CharZero R] (e : CentralData s t u v)
    (M : Machine.Model R) :
    coeff 1 (Machine.both M (Machine.half M s) (Machine.half M t))=
      coeff 1 (Machine.both M (Machine.half M u) (Machine.half M v)) := by
  have he := Machine.identical M e.matchTrees
  have h₀ := congrArg constantCoeff he
  have h₁ := congrArg (coeff 1) he
  rw [Machine.value,Machine.value,map_mul,map_mul,Machine.free_unit,Machine.free_unit,
    one_mul,one_mul] at h₀
  have hf := X_pow_dvd_iff.mp (Machine.free_first M e.initial).1 1 (by decide)
  rw [map_sub,sub_eq_zero,brightPair,brightPair] at hf
  rw [Machine.value,Machine.value,first_mul,first_mul,Machine.free_unit,Machine.free_unit,
    one_mul,one_mul,hf,h₀,add_right_cancel_iff] at h₁
  exact h₁

theorem CentralData.correction [IsDomain R] [CharZero R] (e : CentralData s t u v)
    (h : Realizes M F) :
    whole F (zeroRows s) (zeroRows t) (buds s) (buds t)=
      whole F (zeroRows u) (zeroRows v) (buds u) (buds v) := by
  rw [h.whole_eq s t e.left e.right,h.whole_eq u v e.third e.fourth,e.coeff_one M]

end D7.RowRec
end

-- Original module D7.RowRecNatural
/-! # Specializing the cleared correction -/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

def Frame.changeRing (F : Frame R) : Frame S where
  d := φ F.d
  u := φ F.u
  x := φ ∘ F.x
  y := φ ∘ F.y
  b := φ ∘ F.b
  w := φ ∘ F.w

lemma specialize_pick (q : ℕ → R) (c : Row) :
    φ (twoPick q c)=twoPick (φ ∘ q) c := by
  induction c using Multiset.induction_on with
  | empty => simp [pick_empty]
  | cons i c ih =>
    rw [pick_cons,map_add,map_mul,ih,specialize_form,pick_cons,Function.comp_apply]

lemma specialize_replace (f g : Row → R) (W : Side) :
    φ (replaceOne f g W)=replaceOne (φ ∘ f) (φ ∘ g) W := by
  induction W using Multiset.induction_on with
  | empty => simp [replace_empty]
  | cons c W ih =>
    rw [replace_cons,map_add,map_mul,map_mul,ih,replace_cons,D7.HomRules.map_multiset_prod,
      Multiset.map_map,Function.comp_apply,Function.comp_apply]

lemma specialize_psi (y : ℕ → R) (P : R[X]) :
    φ (Hub.psi y P)=Hub.psi (φ ∘ y) (P.map φ) := by
  rw [Hub.psi,Hub.natural_phi,map_zero]
  rfl

variable (F : Frame R)

lemma term_cast : mapRingHom φ ∘ term F=term (F.changeRing φ) := by
  funext i
  simp only [Function.comp_apply,term,Hub.edgeVar,coe_mapRingHom,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_sub,map_C,map_X,Frame.changeRing]

lemma head_cast : mapRingHom φ ∘ headFactor F.x=headFactor (F.changeRing φ).x := by
  funext c
  rw [Function.comp_apply,coe_mapRingHom,headFactor,Polynomial.map_add,map_X,map_C,
    specialize_form]
  rfl

lemma revised_cast : mapRingHom φ ∘ revised F=revised (F.changeRing φ) := by
  funext c
  rw [Function.comp_apply,coe_mapRingHom,revised,Polynomial.map_add,map_C,
    pairWeight,specialize_psi,←coe_mapRingHom,specialize_pick,term_cast,
    map_mul (mapRingHom φ),specialize_form,term_cast,coe_mapRingHom,Hub.edgeVar,
    Polynomial.map_sub,map_X,map_C]
  rfl

lemma open_cast (W : Side) (D : Row) :
    (firstOpen F W D).map φ=firstOpen (F.changeRing φ) W D := by
  rw [firstOpen,Polynomial.map_add,Polynomial.map_mul,specialize_full,←coe_mapRingHom,
    specialize_form,term_cast,specialize_replace,head_cast,revised_cast]
  rfl

lemma closed_cast (W : Side) (D : Row) :
    φ (firstClosed F W D)=firstClosed (F.changeRing φ) W D := by
  rw [firstClosed,map_add φ,specialize_psi,open_cast,map_mul φ,map_mul φ,
    constantCoeff_apply,←coeff_map,specialize_full]
  rfl

theorem whole_cast (A B : Side) (D E : Row) :
    φ (whole F A B D E)=whole (F.changeRing φ) A B D E := by
  rw [whole,map_add φ,map_add φ,map_mul φ,map_mul φ,map_mul φ,closed_cast,closed_cast,
    specialize_psi,specialize_psi,specialize_psi,Polynomial.map_mul,Polynomial.map_mul,
    Hub.edgeVar,Polynomial.map_sub,map_X,map_C]
  simp only [specialize_full]
  rfl

end D7.RowRec
end

-- Original module D7.RowRecBoundary
/-!
# Taking the residue as an ordinary polynomial specialization

Set y_1=1 and y_i=d w_i for i≥2. In the cleared expression every
coefficient is polynomial in d, so agreement at nonzero integer values
gives agreement at zero even over a general rational coefficient domain.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R : Type} [CommRing R]

structure UnitsAt (R : Type) [CommRing R] where
  w : ℕ → R
  b : ℕ → R
  unit : ∀ i, w i*b i=1

def dial (P : UnitsAt R) (d u : R) : Frame R where
  d := d
  u := u
  x := fun i => (if i=0 then 0 else if i=1 then d*P.w 2 else P.w (i+1)*P.b i)-u
  y := fun i => if i=1 then 1 else d*P.w i
  b := fun i => if i=0 then 0 else if i=1 then d else P.b i
  w := P.w

def experiment (P : UnitsAt R) (d e u : R) (unit : d*e=1) : Machine.Model R where
  u := u
  y := (dial P d u).y
  b := fun i => if i=0 then 0 else if i=1 then 1 else e*P.b i
  inv := by
    intro i hi
    by_cases h : i=1
    · simp [dial,h]
    · simp only [dial,ite_eq_right h,ite_eq_right hi.ne']
      rw [mul_mul_mul_comm,unit,P.unit,one_mul]

lemma dial_realized [Nontrivial R] (P : UnitsAt R) (d e u : R) (unit : d*e=1) :
    Realizes (experiment P d e u unit) (dial P d u) := by
  refine ⟨left_ne_zero_of_mul (show d*e≠0 by rw [unit]; exact one_ne_zero),rfl,?_,rfl,?_,?_⟩
  · funext i
    by_cases h₀ : i=0
    · subst i; simp [dial,coord,experiment]
    by_cases h₁ : i=1
    · subst i; simp [dial,coord,experiment]
    simp only [coord,experiment,dial,ite_eq_right h₀,ite_eq_right h₁,
      ite_eq_right (by omega : i+1≠1)]
    rw [mul_mul_mul_comm,unit,one_mul]
  · intro i
    simp only [experiment,dial]
    split_ifs <;> simp [←mul_assoc,unit]
  · intro i hi
    simp [experiment,dial,show i≠1 by omega]

def UnitsAt.up (P : UnitsAt R) : UnitsAt R[X] where
  w := C ∘ P.w
  b := C ∘ P.b
  unit := fun i => by simp only [Function.comp_apply,←map_mul,P.unit,map_one]

lemma dial_eval (P : UnitsAt R) (d u : R) :
    (dial P.up X (C u)).changeRing (evalRingHom d)=dial P d u := by
  have he : ∀ a : R, evalRingHom d (C a)=a := fun _ => eval_C
  have hx : evalRingHom d X=d := eval_X
  have hite (p : Prop) [Decidable p] (a b : R[X]) :
      evalRingHom d (if p then a else b)=if p then evalRingHom d a else evalRingHom d b := by
    split <;> rfl
  unfold Frame.changeRing dial UnitsAt.up
  simp only [Function.comp_def,he,hx,map_sub,hite,map_zero,map_mul,map_one]

variable {s t u v : Trunk.Side}

theorem CentralData.boundary [IsDomain R] [CharZero R] [Algebra ℚ R]
    (e : CentralData s t u v) (P : UnitsAt R) (r : R) :
    whole (dial P 0 r) (Trunk.zeroRows s) (Trunk.zeroRows t) (buds s) (buds t)=
      whole (dial P 0 r) (Trunk.zeroRows u) (Trunk.zeroRows v) (buds u) (buds v) := by
  let f (a b : Trunk.Side) :=
    whole (dial P.up X (C r)) (Trunk.zeroRows a) (Trunk.zeroRows b) (buds a) (buds b)
  have spec (a b : Trunk.Side) (d : R) :
      eval d (f a b)=whole (dial P d r) (Trunk.zeroRows a) (Trunk.zeroRows b) (buds a) (buds b) := by
    change evalRingHom d (f a b)=_
    rw [show f a b=whole (dial P.up X (C r)) (Trunk.zeroRows a) (Trunk.zeroRows b)
      (buds a) (buds b) from rfl,whole_cast,dial_eval]
  have eq : f s t=f u v := by
    apply eq_of_infinite_eval_eq
    let a := fun n : ℕ => algebraMap ℚ R ((n+1:ℕ):ℚ)
    have inj : Function.Injective a :=
      (algebraMap ℚ R).injective.comp (Nat.cast_injective.comp Nat.succ_injective)
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨n,rfl⟩
    change eval (a n) (f s t)=eval (a n) (f u v)
    rw [spec,spec]
    have hn : ((n+1:ℕ):ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    apply e.correction (dial_realized P (a n)
      (algebraMap ℚ R (((n+1:ℕ):ℚ)⁻¹)) r _)
    unfold a
    rw [←map_mul,mul_inv_cancel₀ hn,map_one]
  rw [←spec,←spec,eq]

end D7.RowRec
end

-- Original module D7.RowRecResidueEdge
/-! # Only the closed double selection remains at the boundary -/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R : Type} [CommRing R] (P : UnitsAt R) (r : R)

def ratios (i : ℕ) := if 2 ≤ i then P.w (i+1)*P.b i else 0

def denom (i : ℕ) := if 2 ≤ i then P.b i else 0

def shiftedRatios (i : ℕ) := ratios P i-r

lemma dial_x : (dial P 0 r).x=shiftedRatios P r := by
  funext i
  simp only [dial,shiftedRatios,ratios]
  split_ifs <;> first | rfl | omega | simp

lemma dial_b : (dial P 0 r).b=denom P := by
  funext i
  simp only [dial,denom]
  split_ifs <;> first | rfl | omega

lemma dial_read (Q : R[X]) : Hub.psi (dial P 0 r).y Q=Q.coeff 1 := by
  induction Q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add,coeff_add,ha,hb]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,Hub.scalar,coeff_C_mul_X_pow]
    by_cases hn : n=0
    · subst n
      simp [Hub.psi,Hub.phi_one]
    · rw [Hub.psi,Hub.phi_power _ _ _ hn]
      by_cases he : n=1
      · simp [dial,he]
      · simp [dial,he,Ne.symm he]

lemma dial_term (i : ℕ) : X^2 ∣ term (dial P 0 r) i := by
  rw [term,dial_b,denom]
  split
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow X ‹_›) _) _
  · simp

lemma dial_form (D : Row) : X^2 ∣ form (term (dial P 0 r)) D := by
  induction D using Multiset.induction_on with
  | empty => simp [form]
  | cons i D ih =>
    rw [form,Multiset.map_cons,Multiset.sum_cons,←form]
    exact dvd_add (dial_term P r i) ih

def swing (x : ℕ → R) (f : Row → R) (W : Side) :=
  replaceOne (headFactor x) (fun c => C (f c)) W

def correctionTerm (W : Side) :=
  (swing (shiftedRatios P r) (pairWeight (dial P 0 r)) W).coeff 1

def divisor (W : Side) := (full (shiftedRatios P r) W).coeff 1

lemma replaced_above (W : Side) :
    X^2 ∣ replaceOne (headFactor (dial P 0 r).x) (revised (dial P 0 r)) W -
      swing (dial P 0 r).x (pairWeight (dial P 0 r)) W := by
  induction W using Multiset.induction_on with
  | empty => simp [swing,replace_empty]
  | cons c W ih =>
    rw [swing,replace_cons,replace_cons,add_sub_add_comm,←sub_mul,←mul_sub,
      revised,add_sub_cancel_left]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dial_form P r c) _) _)
      (dvd_mul_of_dvd_right ih _)

lemma closed_boundary (W : Side) (D : Row) :
    firstClosed (dial P 0 r) W D=correctionTerm P r W := by
  have above : X^2 ∣ firstOpen (dial P 0 r) W D -
      swing (dial P 0 r).x (pairWeight (dial P 0 r)) W := by
    rw [firstOpen,add_sub_assoc]
    exact dvd_add (dvd_mul_of_dvd_right (dial_form P r D) _) (replaced_above P r W)
  have he := X_pow_dvd_iff.mp above 1 (by decide)
  rw [coeff_sub,sub_eq_zero,dial_x] at he
  rw [firstClosed,dial_read,he,show (dial P 0 r).d=0 from rfl,zero_mul,zero_mul,add_zero]
  rfl

lemma whole_boundary (A B : Side) (L K : Row) :
    whole (dial P 0 r) A B L K=correctionTerm P r A*divisor P r B+
      divisor P r A*correctionTerm P r B := by
  rw [whole,closed_boundary,closed_boundary,dial_read,dial_read,dial_x,
    show (dial P 0 r).d=0 from rfl,zero_mul,add_zero]
  rfl

theorem CentralData.residue [IsDomain R] [CharZero R] [Algebra ℚ R] {s t u v : Trunk.Side}
    (e : CentralData s t u v) :
    correctionTerm P r (Trunk.zeroRows s)*divisor P r (Trunk.zeroRows t)+
      divisor P r (Trunk.zeroRows s)*correctionTerm P r (Trunk.zeroRows t)=
    correctionTerm P r (Trunk.zeroRows u)*divisor P r (Trunk.zeroRows v)+
      divisor P r (Trunk.zeroRows u)*correctionTerm P r (Trunk.zeroRows v) := by
  have h := e.boundary P r
  rwa [whole_boundary,whole_boundary] at h

end D7.RowRec
end

-- Original module D7.RowRecTensor
/-!
# Ordered label moments

Repeated labels in an ordered moment are independent choices. A single
polarization redistributes one power of a general test vector to a
specified label. Iterating gives every tensor entry below the row count.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def atom (c I : Row) : ℚ := (I.map (col c)).prod

def table (W : Side) (I : Row) : ℚ := (W.map (fun c => atom c I)).sum

def weightedMoment (W : Side) (I : Row) (z : Vector) (k : ℕ) : ℚ :=
  (W.map fun c => atom c I*form z c^k).sum

def weightedLine (W : Side) (I : Row) (z : Vector) (i k : ℕ) : Poly :=
  (W.map fun c => C (atom c I)*(C (form z c)+C (col c i)*X)^(k+1)).sum

lemma atom_cons (c I : Row) (i : ℕ) :
    atom c (i ::ₘ I)=col c i*atom c I := by simp [atom]

lemma weighted_cons (W : Side) (c I : Row) (z : Vector) (k : ℕ) :
    weightedMoment (c ::ₘ W) I z k = atom c I*form z c^k+weightedMoment W I z k := by
  simp [weightedMoment]

lemma line_at (W : Side) (I : Row) (z : Vector) (i k : ℕ) (t : ℚ) :
    eval t (weightedLine W I z i k)=weightedMoment W I (fun j => z j+t*coordinate i j) (k+1) := by
  induction W using Multiset.induction_on with
  | empty => simp [weightedLine,weightedMoment]
  | cons c W ih =>
    rw [weightedLine,Multiset.map_cons,Multiset.sum_cons,eval_add,←weightedLine,ih,
      weighted_cons,form_linear,col_form,eval_mul,eval_pow,eval_add,eval_mul,eval_C,
      eval_C,eval_C,eval_X,mul_comm (col c i)]

lemma line_coeff (W : Side) (I : Row) (z : Vector) (i k : ℕ) :
    (weightedLine W I z i k).coeff 1=((k:ℚ)+1)*weightedMoment W (i ::ₘ I) z k := by
  induction W using Multiset.induction_on with
  | empty => simp [weightedLine,weightedMoment]
  | cons c W ih =>
    rw [weightedLine,Multiset.map_cons,Multiset.sum_cons,coeff_add,←weightedLine,ih,
      weighted_cons,atom_cons,coeff_C_mul,affine_coeff]
    simp
    ring

variable {W U : Side} {m : ℕ}

lemma Below.all_weighted (lw : Below W U m) (card : W.card=U.card) (I : Row)
    (z : Vector) (k : ℕ) (lt : I.card+k<m) :
    weightedMoment W I z k=weightedMoment U I z k := by
  induction I using Multiset.induction_on generalizing z k with
  | empty =>
    rcases eq_zero_or_pos k with rfl|hk
    · simp [weightedMoment,atom,Multiset.map_const',card]
    · simpa [weightedMoment,rowMoment,atom,moment,Multiset.map_map] using
        lw z k hk (by simpa using lt)
  | cons i I ih =>
    rw [Multiset.card_cons] at lt
    have he : weightedLine W I z i k=weightedLine U I z i k := by
      apply Polynomial.funext
      intro t
      rw [line_at,line_at,ih _ (k+1) (by omega)]
    apply mul_left_cancel₀ (show (k:ℚ)+1≠0 by positivity)
    rw [←line_coeff,←line_coeff,he]

theorem Below.all_entries (lw : Below W U m) (card : W.card=U.card) (I : Row)
    (lt : I.card<m) : table W I=table U I := by
  simpa [table,weightedMoment] using lw.all_weighted card I 0 0 (by simpa using lt)

lemma G_lower (same : W.card=U.card) (eq : G labels W=G labels U) :
    Below W U W.card := by
  intro z k hk lt
  have hg : G z W=G z U := by
    have h := congrArg (Polynomial.map (MvPolynomial.eval z)) eq
    have he : (MvPolynomial.eval z) ∘ labels=z := funext fun _ => MvPolynomial.eval_X _
    rwa [specialize_G,specialize_G,he] at h
  rw [G,G,(transform_injective z 1).eq_iff] at hg
  have he (i : ℕ) (hi : i<W.card) :
      (elementary (W.map (form z))).coeff i=(elementary (U.map (form z))).coeff i := by
    rw [←reverse_coeff _ _ (by rw [Multiset.card_map]; omega),
      ←reverse_coeff _ _ (by rw [Multiset.card_map]; omega),Multiset.card_map,Multiset.card_map,
      ←full,←full,←same,show W.card-i=W.card-i-1+1 by omega,←coeff_divX,←coeff_divX,hg]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have h := newton_first (L:=W.map (form z)) (M:=U.map (form z)) hk
      (fun j hj hj' => ih j hj' hj (hj'.trans lt))
    rw [he k lt,sub_self,mul_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

def Agree (W U : Side) (m : ℕ) : Prop := ∀ I : Row, I.card<m → table W I=table U I

lemma table_add (A B : Side) (I : Row) : table (A+B) I=table A I+table B I := by simp [table]

lemma Agree.add {A B : Side} (w : Agree W U m) (a : Agree A B m) :
    Agree (W+A) (U+B) m := by
  intro I lt
  rw [table_add,table_add,w I lt,a I lt]

theorem G_entries (hw : W.card=m) (hu : U.card=m) (eq : G labels W=G labels U) :
    Agree W U m := by
  have same := hw.trans hu.symm
  subst m
  exact (G_lower same eq).all_entries same

end D7.RowRec
end

-- Original module D7.RowRecMasks
/-!
# Lifting coordinate moments to arbitrary coefficient rings

The finite set S need only cover the labels used by the sides. Its
unused entries contribute zero. This allows one common set of indices
for all four lists, including repetitions of a label in one row.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def Covers (W : Side) (S : Finset ℕ) := ∀ c∈W, ∀ i∈c, i∈S

lemma cover_self (W : Side) : Covers W W.sum.toFinset := by
  intro c hc i hi
  obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem hc
  rw [Multiset.sum_cons]
  exact Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hi))

lemma Covers.tail {W : Side} {c : Row} {S : Finset ℕ} (h : Covers (c ::ₘ W) S) : Covers W S :=
  fun d hd => h d (Multiset.mem_cons_of_mem hd)

lemma Covers.add {A B : Side} {S : Finset ℕ} (a : Covers A S) (b : Covers B S) :
    Covers (A+B) S := fun c hc => (Multiset.mem_add.mp hc).elim (a c) (b c)

lemma Covers.enlarge {W : Side} {S T : Finset ℕ} (h : Covers W S) (sub : S⊆T) : Covers W T :=
  fun c hc i hi => sub (h c hc i hi)

variable {R : Type} [CommRing R]

def mass (W : Side) (f : Row → R) := (W.map f).sum

lemma mass_cons (W : Side) (c : Row) (f : Row → R) :
    mass (c ::ₘ W) f=f c+mass W f := by simp [mass]

lemma mass_congr {W : Side} {f g : Row → R} (h : ∀ c∈W, f c=g c) :
    mass W f=mass W g := congrArg Multiset.sum (Multiset.map_congr rfl h)

lemma mass_sum {I : Type} (W : Side) (S : Finset I) (f : Row → I → R) :
    mass W (fun c => ∑ i∈S, f c i)=∑ i∈S, mass W (fun c => f c i) := by
  induction W using Multiset.induction_on with
  | empty => simp [mass]
  | cons c W ih =>
    simp only [mass_cons,ih,Finset.sum_add_distrib]

lemma mass_scale (W : Side) (a : R) (f : Row → R) :
    mass W (fun c => a*f c)=a*mass W f := Multiset.sum_map_mul_left

lemma mass_sub (W : Side) (f g : Row → R) :
    mass W (fun c => f c-g c)=mass W f-mass W g := Multiset.sum_map_sub

lemma mass_add (W : Side) (f g : Row → R) :
    mass W (fun c => f c+g c)=mass W f+mass W g := Multiset.sum_map_add

lemma form_sum_finite (c : Row) (S : Finset ℕ) (hs : ∀ i∈c, i∈S) (z : ℕ → R) :
    form z c=∑ i∈S, (c.count i:R)*z i := by
  induction c using Multiset.induction_on with
  | empty => simp [form]
  | cons a c ih =>
    have ha := hs a (Multiset.mem_cons_self ..)
    rw [form,Multiset.map_cons,Multiset.sum_cons,←form,
      ih (fun i hi => hs i (Multiset.mem_cons_of_mem hi))]
    simp only [Multiset.count_cons,Nat.cast_add,apply_ite Nat.cast,Nat.cast_one,
      Nat.cast_zero,add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',
      ite_eq_left ha,add_comm]

variable [Algebra ℚ R]

def mask (W : Side) (I : Row) (z : ℕ → R) (k : ℕ) :=
  mass W (fun c => algebraMap ℚ R (atom c I)*form z c^k)

lemma mask_zero (W : Side) (I : Row) (z : ℕ → R) :
    mask W I z 0=algebraMap ℚ R (table W I) := by
  simp [mask,mass,table,map_multiset_sum,Multiset.map_map]

lemma atom_next (i : ℕ) (c I : Row) :
    algebraMap ℚ R (atom c (i ::ₘ I))=(c.count i:R)*algebraMap ℚ R (atom c I) := by
  rw [atom_cons,col,map_mul,map_natCast]

lemma mask_step {W : Side} {S : Finset ℕ} (hw : Covers W S) (I : Row) (z : ℕ → R) (k : ℕ) :
    mask W I z (k+1)=∑ i∈S, z i*mask W (i ::ₘ I) z k := by
  unfold mask
  simp only [←mass_scale]
  rw [←mass_sum]
  apply mass_congr
  intro c hc
  rw [pow_succ,form_sum_finite c S (hw c hc) z,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [atom_next]
  ring

theorem Agree.mask_eq {W U : Side} {m : ℕ} {S : Finset ℕ} (h : Agree W U m)
    (hw : Covers W S) (hu : Covers U S) (I : Row) (z : ℕ → R) (k : ℕ) (lt : I.card+k<m) :
    mask W I z k=mask U I z k := by
  induction k generalizing I with
  | zero => rw [mask_zero,mask_zero,h _ (by omega)]
  | succ k ih =>
    rw [mask_step hw,mask_step hu]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih _ (by rw [Multiset.card_cons]; omega)]

end D7.RowRec
end

-- Original module D7.RowRecMatrix
/-! # Double selections and ordered pairs -/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R : Type} [CommRing R]

lemma double_pick (q : ℕ → R) (c : Row) :
    2*twoPick q c=(form q c)^2-form (fun i => q i^2) c := by
  induction c using Multiset.induction_on with
  | empty => simp [pick_empty,form]
  | cons a c ih =>
    rw [pick_cons]
    simp only [form,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    linear_combination ih

def matrix (F : Frame R) (i j : ℕ) := Hub.psi F.w (term F i*term F j)

lemma close_double (F : Frame R) (c : Row) :
    2*pairWeight F c =
      form (fun i => form (matrix F i) c) c-form (fun i => matrix F i i) c := by
  have he := congrArg (Hub.psi F.w) (double_pick (term F) c)
  rw [two_mul,map_add,←two_mul,map_sub,sq] at he
  rw [pairWeight,he]
  have hmul (x : R[X]) : Hub.psi F.w (x*form (term F) c) =
      form (fun j => Hub.psi F.w (x*term F j)) c := by
    rw [form,←Multiset.sum_map_mul_left,map_multiset_sum,Multiset.map_map]; rfl
  have hfirst : Hub.psi F.w (form (term F) c * form (term F) c)=
      form (fun i => form (matrix F i) c) c := by
    rw [form,←Multiset.sum_map_mul_right,map_multiset_sum,Multiset.map_map]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro i _
    exact hmul _
  rw [hfirst]
  congr 1
  simp [form,matrix,sq,map_multiset_sum,Multiset.map_map]

def response (F : Frame R) (W : Side) (z : ℕ → R) (k : ℕ) :=
  mass W (fun c => pairWeight F c*form z c^k)

variable [Algebra ℚ R]

def contraction (M : ℕ → ℕ → R) (W : Side) (S : Finset ℕ) (z : ℕ → R) (k : ℕ) :=
  ∑ i∈S, ∑ j∈S, M i j * mask W (i ::ₘ j ::ₘ 0) z k

def diagonalTerm (M : ℕ → ℕ → R) (W : Side) (S : Finset ℕ) (z : ℕ → R) (k : ℕ) :=
  ∑ i∈S, M i i * mask W (i ::ₘ 0) z k

lemma response_eq (F : Frame R) {W : Side} {S : Finset ℕ} (hw : Covers W S) (z : ℕ → R) (k : ℕ) :
    2*response F W z k = contraction (matrix F) W S z k-diagonalTerm (matrix F) W S z k := by
  rw [response,←mass_scale,contraction,diagonalTerm]
  simp only [mask,←mass_scale]
  simp only [←mass_sum]
  rw [←mass_sub]
  apply mass_congr
  intro c hc
  rw [←mul_assoc,close_double,sub_mul,form_sum_finite c S (hw c hc),
    form_sum_finite c S (hw c hc) (fun i => matrix F i i),Finset.sum_mul,Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [form_sum_finite c S (hw c hc),Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [atom_next,show atom c 0=1 by simp [atom],map_one]
    ring
  · apply Finset.sum_congr rfl
    intro i _
    simp only [atom_next,show atom c 0=1 by simp [atom],map_one]
    ring

variable {W U : Side} {S : Finset ℕ} {m : ℕ}

lemma Agree.diagonal_eq (h : Agree W U m) (hw : Covers W S) (hu : Covers U S)
    (M : ℕ → ℕ → R) (z : ℕ → R) (k : ℕ) (lt : k+1<m) :
    diagonalTerm M W S z k=diagonalTerm M U S z k := by
  apply Finset.sum_congr rfl
  intro i _
  rw [h.mask_eq hw hu _ _ _ (by simp; omega)]

lemma Agree.contraction_eq (h : Agree W U m) (hw : Covers W S) (hu : Covers U S)
    (M : ℕ → ℕ → R) (z : ℕ → R) (k : ℕ) (lt : k+2<m) :
    contraction M W S z k=contraction M U S z k := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [h.mask_eq hw hu _ _ _ (by simp; omega)]

lemma Agree.response_eq [IsDomain R] [CharZero R] (h : Agree W U m)
    (hw : Covers W S) (hu : Covers U S) (F : Frame R) (z : ℕ → R) (k : ℕ) (lt : k+2<m) :
    response F W z k=response F U z k := by
  apply mul_left_cancel₀ (show (2:R)≠0 from two_ne_zero)
  rw [RowRec.response_eq F hw,RowRec.response_eq F hu,h.contraction_eq hw hu _ _ _ lt,
    h.diagonal_eq hw hu _ _ _ (by omega)]

end D7.RowRec
end

-- Original module D7.RowRecSwing
/-!
# Dividing the product at its marked row

For the k-th weighted replacement S_k we have
X S_k + S_(k+1) = full * sum_c Q(c)L(c)^k.
At positive coefficients the right sides agree for k<m-2. The
coefficient of X is therefore read at the monic end of S_(m-2).
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R : Type} [CommRing R] (F : Frame R) (z : ℕ → R)

def markedPoly (W : Side) (k : ℕ) :=
  swing z (fun c => pairWeight F c*form z c^k) W

lemma marked_cons (c : Row) (W : Side) (k : ℕ) :
    markedPoly F z (c ::ₘ W) k =
      C (pairWeight F c*form z c^k)*full z W + headFactor z c*markedPoly F z W k := by
  rw [markedPoly,swing,replace_cons,head_prod]; rfl

lemma marked_step (W : Side) (k : ℕ) :
    X*markedPoly F z W k+markedPoly F z W (k+1)=
      C (response F W z k)*full z W := by
  induction W using Multiset.induction_on with
  | empty => simp [markedPoly,swing,replace_empty,response,mass]
  | cons c W ih =>
    have hr : response F (c ::ₘ W) z k=pairWeight F c*form z c^k+response F W z k := by
      rw [response,mass_cons]; rfl
    rw [marked_cons,marked_cons,hr,
      show full z (c ::ₘ W)=(X+C (form z c))*full z W by rw [full,Multiset.map_cons,product_cons]; rfl,
      headFactor,pow_succ,map_add]
    simp only [map_mul]
    linear_combination (X+C (form z c))*ih

lemma marked_top [Nontrivial R] (W : Side) (k n : ℕ) (card : W.card=n+1) :
    (markedPoly F z W k).coeff n=response F W z k := by
  rw [markedPoly,swing,replaceOne]
  change (lcoeff R n) (W.map (fun c => C (pairWeight F c*form z c^k) *
      ((W.erase c).map (headFactor z)).prod)).sum = _
  rw [map_multiset_sum,Multiset.map_map,response,mass]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro c hc
  change (C (pairWeight F c*form z c^k)*((W.erase c).map (headFactor z)).prod).coeff n=_
  have top := (product_monic ((W.erase c).map (form z))).coeff_natDegree
  change (full z (W.erase c)).coeff (full z (W.erase c)).natDegree = 1 at top
  rw [full_degree,Multiset.card_erase_of_mem hc,card,Nat.pred_succ] at top
  rw [head_prod,coeff_C_mul,top,mul_one]

lemma equal_div [Nontrivial R] [Algebra ℚ R] {W U : Side} (eq : G labels W=G labels U) :
    (full z W).divX=(full z U).divX := by
  let φ := MvPolynomial.eval₂Hom (algebraMap ℚ R) z
  have e : φ ∘ labels=z := funext (fun _ => MvPolynomial.eval₂Hom_X' _ _ _)
  have he := congrArg (Polynomial.map φ) eq
  rwa [specialize_G,specialize_G,e,G,G,(transform_injective z 1).eq_iff] at he

variable [IsDomain R] [CharZero R] [Algebra ℚ R] {W U : Side} {S : Finset ℕ} {n : ℕ}

lemma descend (hw : Covers W S) (hu : Covers U S) (cw : W.card=n+2) (cu : U.card=n+2)
    (eq : G labels W=G labels U) (k j : ℕ) (sum : k+j=n) :
    (markedPoly F z W k).coeff (k+1)-(markedPoly F z U k).coeff (k+1)=
      (-1:R)^j*(response F W z n-response F U z n) := by
  induction j generalizing k with
  | zero =>
    rw [Nat.add_zero] at sum
    rw [sum,marked_top _ _ _ _ _ cw,marked_top _ _ _ _ _ cu,pow_zero,one_mul]
  | succ j ih =>
    have h := congrArg (fun P : R[X] => P.coeff (k+1+1)) (marked_step F z W k)
    have g := congrArg (fun P : R[X] => P.coeff (k+1+1)) (marked_step F z U k)
    rw [coeff_add,coeff_X_mul,coeff_C_mul] at h g
    rw [←coeff_divX (p:=full z W),equal_div z eq,coeff_divX] at h
    rw [(G_entries cw cu eq).response_eq hw hu F z k (by omega)] at h
    rw [pow_succ]
    linear_combination h-g-ih (k+1) (by omega)

theorem correction_change (P : UnitsAt R) (r : R) (hw : Covers W S) (hu : Covers U S)
    (cw : W.card=n+2) (cu : U.card=n+2) (eq : G labels W=G labels U) :
    correctionTerm P r W-correctionTerm P r U =
      (-1:R)^n*(response (dial P 0 r) W (shiftedRatios P r) n-
        response (dial P 0 r) U (shiftedRatios P r) n) := by
  have e := descend (dial P 0 r) (shiftedRatios P r) hw hu cw cu eq 0 n (by omega)
  simpa only [markedPoly,pow_zero,mul_one,correctionTerm] using e

end D7.RowRec
end

-- Original module D7.RowRecShift
/-!
# Removing the common translation

All rows in this calculation have exactly p entries. The term of order
m-2 carries two independent labels. Lower powers and the diagonal
(single-occurrence) correction cancel before any division is used.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R : Type} [CommRing R] {W U : Side} {p n : ℕ} {S : Finset ℕ}

lemma form_shift (z : ℕ → R) (r : R) (c : Row) :
    form (fun i => z i-r) c = form z c - c.card*r := by
  rw [form,Multiset.sum_map_sub,←form,←form,form_const]

lemma response_shift (F : Frame R) (z : ℕ → R) (r : R) (sw : rowsOf p W) (n : ℕ) :
    response F W (fun i => z i-r) n = response F W z n +
      ∑ k∈Finset.range n, ((-(p*r))^(n-k)*(n.choose k : R))*response F W z k := by
  unfold response
  simp only [←mass_scale]
  rw [←mass_sum,←mass_add]
  apply mass_congr
  intro c hc
  rw [form_shift,sw c hc,sub_eq_add_neg,add_pow,Finset.sum_range_succ,Nat.sub_self,
    pow_zero,mul_one,Nat.choose_self,Nat.cast_one,mul_one,mul_add,add_comm,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [IsDomain R] [CharZero R] [Algebra ℚ R]

lemma response_diff (F : Frame R) (z : ℕ → R) (r : R)
    (sw : rowsOf p W) (su : rowsOf p U) (hw : Covers W S) (hu : Covers U S)
    (agree : Agree W U (n+2)) :
    response F W (fun i => z i-r) n-response F U (fun i => z i-r) n =
      response F W z n-response F U z n := by
  rw [response_shift _ _ _ sw,response_shift _ _ _ su,add_sub_add_comm,
    ←Finset.sum_sub_distrib,Finset.sum_eq_zero,add_zero]
  intro k hk
  rw [agree.response_eq hw hu _ _ _ (by have := Finset.mem_range.mp hk; omega),sub_self]

def diffMatrix (P : UnitsAt R) (r : R) (S : Finset ℕ) (W U : Side) (n : ℕ) :=
  contraction (matrix (dial P 0 r)) W S (ratios P) n -
    contraction (matrix (dial P 0 r)) U S (ratios P) n

theorem matrix_difference (P : UnitsAt R) (r : R)
    (sw : rowsOf p W) (su : rowsOf p U) (hw : Covers W S) (hu : Covers U S)
    (cw : W.card=n+2) (cu : U.card=n+2) (eq : G labels W=G labels U) :
    2*(correctionTerm P r W-correctionTerm P r U)=(-1:R)^n*diffMatrix P r S W U n := by
  have h := G_entries cw cu eq
  rw [correction_change P r hw hu cw cu eq,
    show shiftedRatios P r=(fun i => ratios P i-r) from rfl,response_diff _ _ _ sw su hw hu h,mul_left_comm,mul_sub,response_eq _ hw,response_eq _ hu,
    h.diagonal_eq hw hu _ _ _ (by omega),sub_sub_sub_cancel_right]
  rfl

omit [IsDomain R] in
lemma divisor_eq (P : UnitsAt R) (r : R) (eq : G labels W=G labels U) :
    divisor P r W=divisor P r U := by
  have he := congrArg (fun Q : R[X] => Q.coeff 0) (equal_div (shiftedRatios P r) eq)
  rwa [coeff_divX,coeff_divX] at he

end D7.RowRec
end

-- Original module D7.RowRecTopMatrix
/-! # The quadratic coefficient of the residue matrix -/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R : Type} [CommRing R] (P : UnitsAt R)

def metric (i j : ℕ) := denom P i*denom P j*P.w (i+j)

lemma matrix_value (r : R) (i j : ℕ) :
    matrix (dial P 0 r) i j =
      denom P i*denom P j*(P.w (i+j+2) - 2*r*P.w (i+j+1) +r^2*P.w (i+j)) := by
  rw [matrix,term,term,dial_b]
  by_cases hi : i=0
  · subst i; simp [denom]
  by_cases hj : j=0
  · subst j; simp [denom]
  have e : Hub.edgeVar r*(C (denom P i)*X^i) * (Hub.edgeVar r*(C (denom P j)*X^j)) =
      C (denom P i*denom P j) *
        (X^(i+j+2)-C (2*r)*X^(i+j+1)+C (r^2)*X^(i+j)) := by
    simp [Hub.edgeVar,pow_add,map_ofNat]
    ring
  rw [show (dial P 0 r).u=r from rfl,show (dial P 0 r).w=P.w from rfl,e,
    Hub.scalar,map_add,map_sub,Hub.scalar,Hub.scalar,Hub.psi,
    Hub.phi_power _ _ _ (by omega),Hub.phi_power _ _ _ (by omega),
    Hub.phi_power _ _ _ (by omega)]

lemma ratios_up : ratios P.up=C ∘ ratios P := by
  funext i
  by_cases hi : 2 ≤ i <;> simp [ratios,hi,UnitsAt.up]

lemma denom_up (i : ℕ) : denom P.up i=C (denom P i) := by
  by_cases hi : 2 ≤ i <;> simp [denom,hi,UnitsAt.up]

lemma matrix_polynomial (i j : ℕ) :
    matrix (dial P.up 0 X) i j =
      C (denom P i*denom P j*P.w (i+j+2)) +
      X*C (-2*(denom P i*denom P j*P.w (i+j+1))) + X^2*C (metric P i j) := by
  rw [matrix_value,denom_up,denom_up,metric]
  simp [UnitsAt.up,map_ofNat]
  ring

lemma matrix_coeff (i j : ℕ) : (matrix (dial P.up 0 X) i j).coeff 2=metric P i j := by
  rw [matrix_polynomial]
  simp

lemma matrix_bound (i j : ℕ) : (matrix (dial P.up 0 X) i j).natDegree≤2 := by
  rw [matrix_polynomial]
  compute_degree!

variable [Algebra ℚ R]

lemma mask_C (W : Side) (I : Row) (z : ℕ → R) (n : ℕ) :
    mask W I (C ∘ z) n = C (mask W I z n) := by
  rw [mask,mask,mass,mass,map_multiset_sum,Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro c _
  rw [Function.comp_apply,map_mul,map_pow,specialize_form]
  rfl

lemma contraction_lead (W : Side) (S : Finset ℕ) (n : ℕ) :
    (contraction (matrix (dial P.up 0 X)) W S (ratios P.up) n).coeff 2 =
      contraction (metric P) W S (ratios P) n := by
  simp only [contraction,finsetSum_coeff,ratios_up,mask_C,coeff_mul_C,matrix_coeff]

lemma contraction_low (W : Side) (S : Finset ℕ) (n : ℕ) :
    (contraction (matrix (dial P.up 0 X)) W S (ratios P.up) n).natDegree≤2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [contraction,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [ratios_up,mask_C,coeff_mul_C,coeff_eq_zero_of_natDegree_lt
    ((matrix_bound P i j).trans_lt hk),zero_mul]

lemma diff_low (W U : Side) (S : Finset ℕ) (n : ℕ) :
    (diffMatrix P.up X S W U n).natDegree≤2 :=
  (natDegree_sub_le _ _).trans (max_le (contraction_low P W S n) (contraction_low P U S n))

lemma diff_lead (W U : Side) (S : Finset ℕ) (n : ℕ) :
    (diffMatrix P.up X S W U n).coeff 2 =
      contraction (metric P) W S (ratios P) n - contraction (metric P) U S (ratios P) n := by
  rw [diffMatrix,coeff_sub,contraction_lead,contraction_lead]

end D7.RowRec
end

-- Original module D7.RowRecDivisor
/-!
# The value of the bare head at the residue

For rows of size p, translating all coordinates by -r translates every
linear factor by -pr. The remaining coefficient at X is the derivative
of the unshifted monic product at -pr.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R : Type} [CommRing R] {W U : Side} {p n : ℕ}

lemma full_shift (sw : rowsOf p W) (x : ℕ → R) (r : R) :
    full (fun i => x i-r) W=taylor (-(p*r)) (full x W) := by
  induction W using Multiset.induction_on with
  | empty => simp [full,product]
  | cons c W ih =>
    have cons (z : ℕ → R) : full z (c ::ₘ W)=(X+C (form z c))*full z W := by
      rw [full,Multiset.map_cons,product_cons]; rfl
    rw [cons,cons,ih sw.tail,taylor_mul,map_add,taylor_X,taylor_C,form_shift,
      sw c (Multiset.mem_cons_self ..),map_sub,map_neg]
    ring

lemma coeff_comp_linear (Q : R[X]) (a : R) (i : ℕ) :
    (Q.comp (C a*X)).coeff i = Q.coeff i*a^i := by
  induction Q using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp,coeff_add,coeff_add,hf,hg,add_mul]
  | monomial n c =>
    rw [←C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,←map_pow,
      ←mul_assoc,←map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> simp_all

lemma divisor_poly (P : UnitsAt R) (sw : rowsOf p W) :
    divisor P.up X W=(derivative (full (ratios P) W)).comp (C (-(p:R))*X) := by
  rw [divisor,show shiftedRatios P.up X=(fun i => ratios P.up i-X) from rfl,
    full_shift sw,ratios_up,←specialize_full,taylor_coeff_one,derivative_map,
    show -((p:R[X])*X)=C (-(p:R))*X by simp,eval_map]
  rfl

lemma divisor_coeff (P : UnitsAt R) (sw : rowsOf p W) (i : ℕ) :
    (divisor P.up X W).coeff i =
      (full (ratios P) W).coeff (i+1)*((i:R)+1)*(-(p:R))^i := by
  rw [divisor_poly P sw,coeff_comp_linear,coeff_derivative]

lemma divisor_bound [Nontrivial R] (P : UnitsAt R) (sw : rowsOf p W) (cw : W.card=n+2) :
    (divisor P.up X W).natDegree≤n+1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [divisor_coeff P sw,coeff_eq_zero_of_natDegree_lt (by rw [full_degree,cw]; omega),
    zero_mul,zero_mul]

lemma divisor_top [Nontrivial R] (P : UnitsAt R) (sw : rowsOf p W) (cw : W.card=n+2) :
    (divisor P.up X W).coeff (n+1) = ((n: R)+2)*(-(p:R))^(n+1) := by
  have he := (product_monic (W.map (form (ratios P)))).coeff_natDegree
  change (full (ratios P) W).coeff (full (ratios P) W).natDegree=1 at he
  rw [full_degree,cw] at he
  rw [divisor_coeff P sw,he,one_mul,Nat.cast_succ]
  ring

lemma divisor_top_ne [IsDomain R] [CharZero R] (p n : ℕ) (hp : 0<p) :
    ((n:R)+2)*(-(p:R))^(n+1)≠0 := by
  have h : (n:R)+2≠0 := by
    exact_mod_cast (show n+2≠0 by omega)
  exact mul_ne_zero h (pow_ne_zero _ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne')))

lemma divisor_div [IsDomain R] [CharZero R] (P : UnitsAt R) (sw : rowsOf p W)
    (su : rowsOf p U) (hp : 0<p) (eq : divisor P.up X W=divisor P.up X U) :
    (full (ratios P) W).divX=(full (ratios P) U).divX := by
  ext i
  have he := congrArg (fun Q : R[X] => Q.coeff i) eq
  rw [divisor_coeff P sw,divisor_coeff P su] at he
  rw [coeff_divX,coeff_divX]
  have hn : (i:R)+1≠0 := by exact_mod_cast (Nat.succ_ne_zero i)
  exact mul_right_cancel₀ hn (mul_right_cancel₀ (pow_ne_zero _
    (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne'))) he)

end D7.RowRec
end

-- Original module D7.RowRecWords
/-!
# Expanding a contraction as a sum over ordered selections

We index the two marked choices separately, followed by n more choices
with repetition. The input coefficient depends only on the multiset of
all n+2 labels.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

def large (S : Finset ℕ) := S.filter fun i => 2 ≤ i

abbrev Selection (S : Finset ℕ) (n : ℕ) := S × S × (Fin n → S)

def tailBag {S : Finset ℕ} {n : ℕ} (t : Fin n → S) : Row :=
  ↑(List.ofFn fun i => (t i).val)

def word {S : Finset ℕ} {n : ℕ} (a : Selection S n) :=
  a.1.val ::ₘ a.2.1.val ::ₘ tailBag a.2.2

lemma word_card {S : Finset ℕ} {n : ℕ} (a : Selection S n) :
    (word a).card=n+2 := by simp [word,tailBag]

lemma word_mem {S : Finset ℕ} {n : ℕ} (a : Selection S n) :
    ∀ i∈word a, i∈S := by
  intro i hi
  simp only [word,tailBag,Multiset.mem_cons,Multiset.mem_coe,List.mem_ofFn] at hi
  rcases hi with rfl|rfl|⟨j,rfl⟩
  · exact a.1.property
  · exact a.2.1.property
  · exact (a.2.2 j).property

variable {R : Type} [CommRing R] [Algebra ℚ R] {S : Finset ℕ} {n : ℕ}

lemma atom_tail (c I : Row) (t : Fin n → S) :
    atom c (I+tailBag t)=atom c I*∏ i, col c (t i).val := by
  rw [atom,Multiset.map_add,Multiset.prod_add,tailBag,Multiset.map_coe,List.map_ofFn,
    Multiset.prod_coe,List.prod_ofFn]; rfl

omit [Algebra ℚ R] in
lemma form_large (z : ℕ → R) (low : ∀ i, i<2 → z i=0) (c : Row) (hs : ∀ i∈c, i∈S) :
    form z c=∑ i : large S, (c.count i.val:R)*z i.val := by
  rw [form_sum_finite c S hs,Finset.univ_eq_attach,Finset.sum_attach (large S) (fun i => (c.count i:R)*z i)]
  symm
  apply Finset.sum_filter_of_ne
  intro i _ hn
  exact le_of_not_gt (fun lt => hn (by rw [low i lt,mul_zero]))

lemma mask_words {W : Side} (hw : Covers W S) (z : ℕ → R) (low : ∀ i, i<2 → z i=0)
    (I : Row) (n : ℕ) :
    mask W I z n = ∑ t : Fin n → large S, (∏ i, z (t i).val) *
       algebraMap ℚ R (table W (I+tailBag t)) := by
  unfold mask table
  simp only [map_multiset_sum,Multiset.map_map,Function.comp_def]
  change _=∑ t : Fin n → large S, (∏ i, z (t i).val) *
    mass W (fun c => algebraMap ℚ R (atom c (I+tailBag t)))
  simp only [←mass_scale]
  rw [←mass_sum]
  apply mass_congr
  intro c hc
  rw [form_large z low c (hw _ hc)]
  have hp : (∑ i : large S, (c.count i.val:R)*z i.val)^n =
      ∑ t : Fin n → large S, ∏ i, (c.count (t i).val:R)*z (t i).val := by
    rw [←Fintype.prod_sum (κ:=fun _ : Fin n => ↥(large S))
      (fun _ i => (c.count i.val:R)*z i.val)]
    simp
  rw [hp,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [atom_tail,map_mul,map_prod,Finset.prod_mul_distrib]
  simp only [col,map_natCast]
  ring

def sample (D : ℕ → ℕ → R) (z : ℕ → R) (a : Selection S n) :=
  D a.1.val a.2.1.val*(∏ i, z (a.2.2 i).val)

lemma contraction_words (D : ℕ → ℕ → R) (z : ℕ → R) (low : ∀ i, i<2 → z i=0)
    (left : ∀ i j, i<2 → D i j=0) (right : ∀ i j, j<2 → D i j=0)
    {W : Side} (hw : Covers W S) (n : ℕ) :
    contraction D W S z n = ∑ a : Selection (large S) n,
      sample D z a * algebraMap ℚ R (table W (word a)) := by
  let f := fun i j => D i j * mask W (i ::ₘ j ::ₘ 0) z n
  have eq : contraction D W S z n=∑ i∈large S, ∑ j∈large S, f i j := by
    rw [contraction]
    symm
    apply Eq.trans (b:=∑ i∈large S, ∑ j∈S, f i j)
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_filter_of_ne
      exact fun j _ hn => le_of_not_gt (fun lt => hn (by unfold f; rw [right i j lt,zero_mul]))
    · apply Finset.sum_filter_of_ne
      intro i _ hn
      apply le_of_not_gt
      intro lt
      apply hn
      exact Finset.sum_eq_zero (fun j _ => by unfold f; rw [left i j lt,zero_mul])
  rw [eq,←Finset.sum_attach (large S) (fun i => ∑ j∈large S, f i j),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_attach (large S) (f i.val),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  unfold f
  rw [mask_words hw z low,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [sample,word,Multiset.cons_add,zero_add,mul_assoc]

end D7.RowRec
end
