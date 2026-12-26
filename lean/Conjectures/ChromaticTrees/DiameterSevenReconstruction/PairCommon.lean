import Conjectures.ChromaticTrees.DiameterSevenReconstruction.MarkedShift
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecWords

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.ScaleOrder
/-! # Bookkeeping for the first possible scale coefficient -/
noncomputable section
open PowerSeries
namespace D7.Ordered
open Trunk Deck Symbol

variable {R : Type} [CommRing R]

structure At (j : ℕ) (p : R⟦X⟧) (r : R) : Prop where
  low : X^j ∣ p
  leading : coeff j p=r

variable {p q : R⟦X⟧} {m n : ℕ} {r s : R}

lemma zero_order (p : R⟦X⟧) : At 0 p (constantCoeff p) :=
  ⟨by simp,by rw [coeff_zero_eq_constantCoeff]⟩

lemma zero_at (n : ℕ) : At n (0:R⟦X⟧) 0 := ⟨dvd_zero _,map_zero _⟩

lemma At.add (a : At m p r) (b : At m q s) : At m (p+q) (r+s) :=
  ⟨dvd_add a.low b.low,by rw [map_add,a.leading,b.leading]⟩

lemma At.sub (a : At m p r) (b : At m q s) : At m (p-q) (r-s) :=
  ⟨dvd_sub a.low b.low,by rw [map_sub,a.leading,b.leading]⟩

lemma At.mul (a : At m p r) (b : At n q s) : At (m+n) (p*q) (r*s) :=
  ⟨by rw [pow_add]; exact mul_dvd_mul a.low b.low,
    by rw [FD.start a.low b.low,a.leading,b.leading]⟩

lemma At.left (a : At m p r) (q : R⟦X⟧) : At m (q*p) (constantCoeff q*r) := by
  simpa only [zero_add] using (zero_order q).mul a

lemma At.right (a : At m p r) (q : R⟦X⟧) : At m (p*q) (r*constantCoeff q) :=
  a.mul (zero_order q)

lemma At.lower (a : At m p r) (lt : n<m) : At n p 0 :=
  ⟨(pow_dvd_pow X lt.le).trans a.low,X_pow_dvd_iff.mp a.low _ lt⟩

lemma At.shift (a : At m p r) : At (m+1) (X*p) r := by
  refine ⟨?_,?_⟩
  · rw [pow_succ']
    exact mul_dvd_mul (dvd_refl _) a.low
  rw [mul_comm,←pow_one X,coeff_mul_X_pow,a.leading]

lemma raise (a : At m p 0) : X^(m+1) ∣ p := by
  rw [X_pow_dvd_iff]
  intro i hi
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
  · exact X_pow_dvd_iff.mp a.low i h
  exact a.leading

lemma At.shut {p : PowerSeries (Polynomial R)} {r : Polynomial R}
    (a : At m p r) (u : R) (y : ℕ → R) :
    At m (Machine.shut u y p) (Hub.psi y r) := by
  have b : At m (Machine.read y p) (Hub.psi y r) := by
    refine ⟨FD.low_lift _ a.low,?_⟩
    rw [Machine.read,FD.lift_coeff,a.leading]
    rfl
  have h : At m (PowerSeries.map Polynomial.constantCoeff p) (Polynomial.constantCoeff r) := by
    refine ⟨?_,by rw [coeff_map,a.leading]⟩
    simpa only [map_pow,PowerSeries.map_X] using map_dvd
      (PowerSeries.map Polynomial.constantCoeff) a.low
  have t := ((h.left (X*C u))).add b
  simpa only [Machine.shut_eq,map_mul,constantCoeff_X,zero_mul,zero_add,add_comm] using t

lemma paired {a b c d : R⟦X⟧}
    (p : At m (a-c) r) (q : At m (b-d) s) :
    At m (a*b-c*d) (r*constantCoeff b+constantCoeff c*s) := by
  have z := (p.right b).add (q.left c)
  rwa [show (a-c)*b+c*(b-d)=a*b-c*d by ring] at z

lemma At.vanish (a : At m p r) (e : p=0) : r=0 := a.leading.symm.trans (by rw [e,map_zero])

lemma At.weaken (a : At m p r) : At m (X*p) 0 := a.shift.lower (Nat.lt_succ_self m)

end D7.Ordered
end

-- Original module D7.CoreLeading
/-! # The unperturbed core and its two closure orders -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Pole Machine

def form (c : Row) := RowRec.form (RowRec.coord model) c
def H (A : RowRec.Side) := RowRec.full (RowRec.coord model) A
def weight (A : RowRec.Side) := (RowRec.profile A).prod
def start (s : Side) := PowerSeries.constantCoeff (core model s)
def G (s : Side) := Hub.psi model.y (start s)
def E (s : Side) := ask 1 (start s)
def Ready (s : Side) := leaves s≠0 ∨ zeroRows s≠0
def Isolated (s : Side) := leaves s=0 ∧ zeroRows s=0

lemma start_eq (s : Side) : start s=C (Hub.rate model.b (leaves s))*X^(leaves s)*H (zeroRows s) := by
  change PowerSeries.constantCoeff (Machine.scalar (PowerSeries.C (Hub.rate model.b (leaves s))) *
    PowerSeries.C X^(leaves s) * RowRec.armProduct model (zeroRows s))=_
  rw [map_mul,map_mul,constant_scalar,map_pow,PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_C,
    RowRec.arm_start _ _ (RowRec.valid_rows s)]
  rfl

lemma start_zero {s : Side} (h : leaves s=0) : start s=H (zeroRows s) := by
  simp [start_eq,h,Hub.rate]

lemma start_isolated {s : Side} (h : Isolated s) : start s=1 := by
  rw [start_zero h.1,h.2];simp [H,RowRec.full,RowRec.product]

lemma H_empty : H 0=1 := by simp [H,RowRec.full,RowRec.product]
lemma H_add (c : Row) (A : RowRec.Side) : H (c ::ₘ A)=(X+C (form c))*H A := by
  rw [H,H,RowRec.full,RowRec.full,Multiset.map_cons,RowRec.product_cons]
  rfl

lemma weight_add (c : Row) (A : RowRec.Side) : weight (c ::ₘ A)=c.card*weight A := by
  simp [weight,RowRec.profile]

def Positive (A : RowRec.Side) := ∀ c∈A, 0<c.card

lemma weight_pos {A : RowRec.Side} (h : Positive A) : 0<weight A := by
  induction A using Multiset.induction_on with
  | empty => simp [weight,RowRec.profile]
  | cons c A ih =>
    rw [weight_add]
    exact Nat.mul_pos (h c (Multiset.mem_cons_self ..)) (ih (fun _ a => h _ (Multiset.mem_cons_of_mem a)))

lemma positive (s : Side) : Positive (zeroRows s) := by
  intro c hc
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hc
  exact Multiset.card_pos.mpr (Multiset.mem_filter.mp (Multiset.mem_filter.mp hb).1).2

lemma coord_head (i : ℕ) : Head (RowRec.coord model i) 1 1 := by
  have k : RowRec.coord model i=X+C (y (i+1)*b i) := by
    simp [RowRec.coord,model,add_comm]
  rw [k]
  exact ⟨(natDegree_X_add_C _).le,by simp⟩

lemma form_head (c : Row) : Head (form c) 1 c.card := by
  induction c using Multiset.induction_on with
  | empty => simp [form,RowRec.form,Head]
  | cons i c ih =>
    have z := (coord_head i).add ih
    simpa [form,RowRec.form,add_comm] using z

lemma ask_empty (d : ℕ) (hd : 0<d) : ask d (H 0)=C (y d) := by
  rw [ask,H_empty,mul_one,Hub.psi,Hub.phi_power _ _ _ hd.ne'];rfl

lemma ask_step (d : ℕ) (c : Row) (A : RowRec.Side) :
    ask d (H (c ::ₘ A))=ask (d+1) (H A)+form c*ask d (H A) := by
  rw [ask,H_add,ask,ask,←Hub.scalar,←map_add,pow_succ]
  apply congrArg (Hub.psi model.y)
  ring

lemma ask_head (A : RowRec.Side) (d : ℕ) (hd : 0<d) :
    Head (ask d (H A)) A.card (weight A*y d) := by
  induction A using Multiset.induction_on generalizing d with
  | empty =>
    rw [ask_empty d hd]
    simpa [weight,RowRec.profile] using head_C (y d)
  | cons c A ih =>
    have e := (form_head c).mul (ih d hd)
    rw [add_comm 1] at e
    rw [ask_step,Multiset.card_cons,weight_add,Nat.cast_mul,mul_assoc]
    simpa only [zero_add] using (ih (d+1) (by omega)).next.add e

lemma zero_head {A : RowRec.Side} (h : Positive A) (ne : A≠0) :
    ∃ a : ℕ, 0<a ∧ Head (ask 0 (H A)) (A.card-1) (a*y 1) := by
  induction A using Multiset.induction_on with
  | empty => exact (ne rfl).elim
  | cons c A ih =>
    have pos : Positive A := fun _ e => h _ (Multiset.mem_cons_of_mem e)
    have w := weight_pos pos
    rw [ask_step,Multiset.card_cons,Nat.add_sub_cancel]
    by_cases a : A=0
    · subst A
      have z : ask 0 (H 0)=0 := by simp [ask,H_empty,Hub.psi,Hub.phi_one]
      rw [z,mul_zero,add_zero]
      exact ⟨_,w,ask_head _ 1 (by decide)⟩
    obtain ⟨n,hp,k⟩ := ih pos a
    have b := (form_head c).mul k
    rw [show 1+(A.card-1)=A.card by have := Multiset.card_pos.mpr a;omega] at b
    refine ⟨weight A+c.card*n,by omega,?_⟩
    rw [Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc]
    exact (ask_head A 1 (by decide)).add b

end D7.Seat
end

-- Original module D7.CoreGain
/-! # Nonzero leading terms for a nonisolated side and its neighbour -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Pole Machine Deck

lemma y_ne (i : ℕ) : y i≠0 := left_ne_zero_of_mul_eq_one (yb i)

lemma ask_zero (p : Dual) : ask 0 p=Hub.psi model.y p := by simp [ask]

lemma lit_ask {t : Side} (h : leaves t≠0) (d : ℕ) :
    ask d (start t)= C (b (leaves t)) * ask (leaves t+d) (H (zeroRows t)) := by
  rw [start_eq,Hub.rate,ite_eq_right h,ask,ask,←Hub.scalar,pow_add]
  apply congrArg (Hub.psi model.y)
  change X^d * (C (C (b (leaves t))) * X ^ leaves t * H (zeroRows t))=_
  ring

lemma lit_head {t : Side} (h : leaves t≠0) :
    Head (G t) (zeroRows t).card (weight (zeroRows t)) := by
  rw [G,←ask_zero,lit_ask h,add_zero]
  have q := (ask_head (zeroRows t) (leaves t) (Nat.pos_of_ne_zero h)).scale (b (leaves t))
  rwa [mul_left_comm,mul_comm (b (leaves t)),yb,mul_one] at q

lemma bare_head {t : Side} (h : leaves t=0) (n : zeroRows t≠0) :
    ∃ a : ℕ, 0<a ∧ Head (G t) ((zeroRows t).card-1) (a*y 1) := by
  rw [G,start_zero h,←ask_zero]
  exact zero_head (positive t) n

lemma G_ne {s : Side} (h : Ready s) : G s≠0 := by
  let _ := Pole.char0
  intro z
  by_cases b : leaves s=0
  · obtain ⟨a,p,_,c⟩ := bare_head b (h.resolve_left (not_not.mpr b))
    rw [z,coeff_zero] at c
    exact mul_ne_zero (Nat.cast_ne_zero.mpr p.ne') (y_ne _) c.symm
  have y := (lit_head b).2
  rw [z,coeff_zero] at y
  exact Nat.cast_ne_zero.mpr (weight_pos (positive s)).ne' y.symm

def gain (s t : Side) := form (RowRec.buds s)*G t+E t

lemma isolated_many {s : Side} (h : Isolated s) (hs : Alive s) :
    0<(RowRec.buds s).card := by
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero hs
  have u : label a≠0 := by
    intro e
    have k : row a∈zeroRows s :=
      Multiset.mem_map.mpr ⟨a,Multiset.mem_filter.mpr ⟨ha,e⟩,rfl⟩
    rw [h.2] at k
    exact Multiset.notMem_zero _ k
  rw [RowRec.buds,Multiset.card_map]
  apply Multiset.card_pos.mpr
  intro e
  have k : tag a∈bright s :=
    Multiset.mem_map.mpr ⟨a,Multiset.mem_filter.mpr ⟨(Multiset.mem_filter.mp ha).1,u⟩,rfl⟩
  rw [e] at k
  exact Multiset.notMem_zero _ k

lemma gain_head {s t : Side} (m : 0<(RowRec.buds s).card) (h : Ready t) :
    ∃ d a, a≠0 ∧ Head (gain s t) (d+1) a ∧ (G t).natDegree≤d := by
  let _ := Pole.char0
  have f := form_head (RowRec.buds s)
  have p := weight_pos (positive t)
  by_cases b0 : leaves t=0
  · have ne := h.resolve_left (not_not.mpr b0)
    obtain ⟨a,u,g⟩ := bare_head b0 ne
    have e := ask_head (zeroRows t) 1 (by decide)
    have n := Multiset.card_pos.mpr ne
    have step : (zeroRows t).card-1+1=(zeroRows t).card := by omega
    refine ⟨(zeroRows t).card-1,↑(RowRec.buds s).card*(a*y 1)+weight (zeroRows t)*y 1,?_,?_,g.1⟩
    · rw [←mul_assoc,←add_mul,←Nat.cast_mul,←Nat.cast_add]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (y_ne _)
    rw [gain,E,start_zero b0,step]
    have v := f.mul g
    rw [add_comm 1,step] at v
    exact v.add e
  have g := lit_head b0
  have e := ((ask_head (zeroRows t) (leaves t+1) (by omega)).scale (b (leaves t))).next
  refine ⟨(zeroRows t).card,↑(RowRec.buds s).card*weight (zeroRows t),
    mul_ne_zero (Nat.cast_ne_zero.mpr m.ne') (Nat.cast_ne_zero.mpr p.ne'),?_,g.1⟩
  rw [gain,E,lit_ask b0]
  have z := f.mul g
  rw [add_comm 1] at z
  simpa only [add_zero] using z.add e

end D7.Seat
end

-- Original module D7.CoreFirst
/-! # A single isolated zero centre and either kind of opposite centre -/
noncomputable section
open PowerSeries
namespace D7.Seat
open Trunk Deck Machine Symbol Ordered

def opening (s : Side) := half model s
def shutSide (s : Side) := shut model.u model.y (opening s)
def cross (s t : Side) := both model (opening s) (opening t)
def all (s t : Side) := bright s+bright t
def freePart (s t : Side) := free model (all s t)

lemma opening_const (s : Side) : constantCoeff (opening s)=start s := by
  rw [opening,half,map_mul,bound_unit,mul_one]; rfl

lemma shut_const (s : Side) : constantCoeff (shutSide s)=G s := by
  rw [shutSide,constant_shut,opening_const]; rfl

lemma cross_const (s t : Side) : constantCoeff (cross s t)=G s*G t := by
  rw [cross,both,map_add,map_mul,map_mul,constantCoeff_X,zero_mul,add_zero]
  exact congrArg₂ (· * ·) (shut_const s) (shut_const t)

lemma open_iso {s : Side} (h : Isolated s) : opening s=bound model (bright s) := by
  rw [opening,RowRec.bare_half model s h.1,h.2]
  simp [RowRec.armProduct]

lemma shut_iso {s : Side} (h : Isolated s) : G s=0 := by
  rw [G,start_isolated h,Hub.psi,Hub.phi_one,mul_zero]

lemma linear_iso {s : Side} (h : Isolated s) :
    coeff 1 (shutSide s)=form (RowRec.buds s)+model.u := by
  rw [shutSide,open_iso h,shut_eq,map_add,Machine.read,FD.lift_coeff,
    RowRec.bound_linear model _ (fun a ha => (bright_valid _ a ha).1),
    mul_assoc,RowRec.first_X,map_mul,constantCoeff_C,
    ←coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,bound_unit,map_one,
    mul_one,LinearMap.toAddMonoidHom_coe,←RowRec.buds,RowRec.read_form model _ (RowRec.buds_pos s)]
  rfl

lemma through_edge {s : Side} (t : Side) (h : Isolated s) :
    constantCoeff (shut model.u model.y (edge model*opening s*opening t))=
      E t-model.u*G t := by
  rw [constant_shut,map_mul constantCoeff,map_mul constantCoeff,opening_const,opening_const,start_isolated h,mul_one,
    edge,constantCoeff_C,Hub.edgeVar,sub_mul,map_sub,Hub.scalar,E,G,ask,pow_one]

lemma first_cross {s : Side} (t : Side) (h : Isolated s) :
    At 1 (cross s t) (gain s t) := by
  constructor
  · rw [X_pow_dvd_iff]
    intro n hn
    rw [show n=0 by omega,coeff_zero_eq_constantCoeff,cross_const,shut_iso h,zero_mul]
  change coeff 1 (shutSide s*shutSide t+
    X*shut model.u model.y (edge model*opening s*opening t))=_
  rw [map_add,RowRec.first_mul,shut_const,shut_const,shut_iso h,zero_mul,zero_add,
    linear_iso h,RowRec.first_X,through_edge _ h,gain]
  ring

lemma free_const (s t : Side) : constantCoeff (freePart s t)=1 := free_unit model _

theorem exact_value {s t u v : Side} (m : Match s t u v) :
    freePart s t*cross s t=freePart u v*cross u v := Machine.identical model m

end D7.Seat
end

-- Original module D7.CoreDelta
/-! # First-order comparison at fixed core rows -/
noncomputable section
open PowerSeries
namespace D7.Seat
open Trunk Deck Machine Symbol Ordered

def Fixed (s u : Side) := leaves s=leaves u ∧ zeroRows s=zeroRows u
def change (j : ℕ) (s u : Side) :=
  FD.delta (slice j (bright s)) (slice j (bright u)) (marked model)
def impact (j : ℕ) (s u : Side) := Hub.psi model.y (start s*change j s u)

variable {s t u v : Side} {j : ℕ}

lemma Fixed.core (e : Fixed s u) : Machine.core model s=Machine.core model u := by
  rw [Machine.core,Machine.core,e.1,e.2]

lemma Fixed.initial (e : Fixed s u) : start s=start u := congrArg constantCoeff e.core
lemma Fixed.known (e : Fixed s u) : G s=G u := congrArg (Hub.psi model.y) e.initial

lemma opened (a : Fixed s u) (e : Below j (bright s) (bright u)) :
    At (j+1) (opening s-opening u) (start s*change j s u) := by
  let _ := Pole.char0
  have k := bound_first model e
  have b : At (j+1) (bound model (bright s)-bound model (bright u)) (change j s u) := ⟨k.1,k.2⟩
  rw [opening,opening,half,half,←a.core,←mul_sub]
  exact b.left _

lemma closed (a : Fixed s u) (e : Below j (bright s) (bright u)) :
    At (j+1) (shutSide s-shutSide u) (impact j s u) := by
  rw [shutSide,shutSide,←map_sub]
  exact (opened a e).shut _ _

lemma compared (a : Fixed s u) (b : Fixed t v)
    (e : Below j (bright s) (bright u)) (f : Below j (bright t) (bright v)) :
    At (j+1) (cross s t-cross u v) (impact j s u*G t+G s*impact j t v) := by
  have cut := paired (closed a e) (closed b f)
  rw [shut_const,shut_const,←a.known] at cut
  have edgeStep := ((paired (opened a e) (opened b f)).left (edge model)).shut model.u model.y
  have k := cut.add edgeStep.weaken
  rw [add_zero,mul_sub (edge model),map_sub,mul_sub X,sub_add_sub_comm,
    ←mul_assoc (edge model),←mul_assoc (edge model)] at k
  exact k

lemma below_add (e : Below j (bright s) (bright u)) (f : Below j (bright t) (bright v)) :
    Below j (all s t) (all u v) := by
  intro i hi
  rw [all,all,Deck.plus,Deck.plus,e _ hi,f _ hi]

lemma free_change (e : Below j (all s t) (all u v)) :
    At j (freePart s t-freePart u v) (coeff j (freePart s t-freePart u v)) := by
  let _ := Pole.char0
  exact ⟨(free_first model e).1,rfl⟩

lemma value_zero (m : Match s t u v) :
    (freePart s t-freePart u v)*cross s t+freePart u v*(cross s t-cross u v)=0 := by
  linear_combination exact_value m

lemma first_isolated (m : Match s t u v) (a : Fixed s u) (b : Fixed t v)
    (h : Isolated s) (e : Below j (bright s) (bright u)) (f : Below j (bright t) (bright v)) :
    coeff j (freePart s t-freePart u v)*gain s t+
      Hub.psi model.y (change j s u)*G t=0 := by
  have x := ((free_change (below_add e f)).mul (first_cross t h)).add
    ((compared a b e f).left (freePart u v))
  rw [free_const,one_mul,shut_iso h,zero_mul,add_zero,impact,start_isolated h,one_mul] at x
  exact x.vanish (value_zero m)

lemma first_regular (m : Match s t u v) (a : Fixed s u) (b : Fixed t v)
    (r : Ready s) (q : Ready t) (data : Good (all s t) (all u v))
    (e : Below j (bright s) (bright u)) (f : Below j (bright t) (bright v)) :
    slice j (all s t)=slice j (all u v) := by
    by_contra ne
    have x := ((free_change (below_add e f)).right (cross s t)).add
      (((compared a b e f).lower (Nat.lt_succ_self _)).left (freePart u v))
    rw [mul_zero,add_zero,cross_const] at x
    have z := (mul_eq_zero.mp (x.vanish (value_zero m))).resolve_right
      (mul_ne_zero (G_ne r) (G_ne q))
    have u1 := (first_nonzero (allowed_add (allowed s) (allowed t))
      (allowed_add (allowed u) (allowed v)) data ⟨below_add e f,ne⟩).2
    exact u1 (by
      change (coeff j (freePart s t-freePart u v)).coeff j=0
      rw [z,Polynomial.coeff_zero])

end D7.Seat
end

-- Original module D7.IsolatedRecover
/-!
# Isolated-centre reconstruction

The scalar branch product tests the whole selection table. At a fixed
positive order the response of the isolated side has one fewer power
of w. After the total table is fixed this response must vanish. One
fixed appended label detects any nonzero remaining side difference.
-/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Deck Symbol Machine

lemma total_mark {j : ℕ} (hj : 0<j) {U : Bag} (h : Pole.Layer j U) :
    Head (Hub.psi model.y (FD.total U (marked model))) j (FD.total U (R 1)) := by
  rw [FD.total,map_multiset_sum,Multiset.map_map]
  apply head_sum
  intro a ha
  obtain ⟨hp,_,e⟩ := h a ha
  have k := Symbol.zero_head a.1 hp
    (Multiset.card_pos.mp (show 0<a.2.card by omega))
  rw [e] at k
  exact k

lemma change_head (s u : Side) {j : ℕ} (hj : 0<j) :
    Head (Hub.psi model.y (change j s u)) j
      (FD.delta (slice j (bright s)) (slice j (bright u)) (R 1)) := by
  rw [change,FD.delta,map_sub]
  exact (total_mark hj (Pole.slice_layer (allowed s) j)).sub
    (total_mark hj (Pole.slice_layer (allowed u) j))

variable {s t u v : Side} {j : ℕ}

lemma degree_gap {a p q r : Poly} (i : ℕ)
    (low : q.natDegree ≤ i) (close : a*p+q*r=0) {d : ℕ} {b : Pole.Laurent}
    (ne : b≠0) (h : Head p (d+1) b) (le : r.natDegree≤d) : a.coeff i=0 := by
  by_contra bad
  have m : i≤a.natDegree := le_natDegree_of_ne_zero bad
  have n : p.natDegree=d+1 := le_antisymm h.1
    (le_natDegree_of_ne_zero (h.2.trans_ne ne))
  have z := congrArg natDegree (eq_neg_of_add_eq_zero_left close)
  have x : a≠0 := by intro he;rw [he,coeff_zero] at bad;exact bad rfl
  have y : p≠0 := by intro he;rw [he,natDegree_zero] at n;omega
  rw [natDegree_mul x y,natDegree_neg,n] at z
  have bound := (natDegree_mul_le (p:=q) (q:=r)).trans (Nat.add_le_add low le)
  omega

lemma below_more {A B : Bag} (h : Deck.Below j A B) (e : slice j A=slice j B) :
    Deck.Below (j+1) A B := by
  intro k hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with l|rfl
  · exact h k l
  exact e

lemma isolated_step (m : Match s t u v) (a : Fixed s u) (b : Fixed t v)
    (h : Isolated s) (r : Ready t) (data : Good (all s t) (all u v)) (hj : 0<j)
    (e : Below j (bright s) (bright u)) (f : Below j (bright t) (bright v)) :
    slice j (bright s)=slice j (bright u) ∧ slice j (bright t)=slice j (bright v) := by
  have rel := first_isolated m a b h e f
  have p := change_head s u hj
  obtain ⟨d,z,ne,left,right⟩ := gain_head (isolated_many h m.left) r
  have disappear := degree_gap j p.1 rel ne left right
  have total : slice j (all s t)=slice j (all u v) := by
    by_contra bad
    exact (first_nonzero (allowed_add (allowed s) (allowed t))
      (allowed_add (allowed u) (allowed v)) data ⟨below_add e f,bad⟩).2 disappear
  have zero : PowerSeries.coeff j (freePart s t-freePart u v)=0 :=
    PowerSeries.X_pow_dvd_iff.mp (free_change (below_more (below_add e f) total)).low j (by omega)
  rw [zero,zero_mul,zero_add] at rel
  have q := (mul_eq_zero.mp rel).resolve_right (G_ne r)
  have g : slice j (bright s)=slice j (bright u) := by
    by_contra bad
    have ht := p.2
    rw [q,coeff_zero] at ht
    exact selected_ne (allowed s) (allowed u) ⟨e,bad⟩ hj (by decide : 0<1) ht.symm
  rw [all,all,Deck.plus,Deck.plus,g] at total
  exact ⟨g,add_left_cancel total⟩

theorem isolated (m : Match s t u v) (a : Fixed s u) (b : Fixed t v)
    (h : Isolated s) (r : Ready t) (data : Good (all s t) (all u v))
    (es : (bright s).map childType=(bright u).map childType)
    (et : (bright t).map childType=(bright v).map childType) :
    bright s=bright u ∧ bright t=bright v := by
  have start {A B : Bag} (q : A.map childType=B.map childType) : slice 0 A=slice 0 B := by
    have e := congrArg (Multiset.map (fun t : Kind => (t.2,(0:Row)))) q
    rw [Multiset.map_map,Multiset.map_map] at e
    rw [slice_zero,slice_zero]
    exact e
  have every (k : ℕ) :
      slice k (bright s)=slice k (bright u) ∧ slice k (bright t)=slice k (bright v) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases z : k=0
      · subst k
        exact ⟨start es,start et⟩
      exact isolated_step m a b h r data (Nat.pos_of_ne_zero z)
        (fun j hj => (ih j hj).1) (fun j hj => (ih j hj).2)
  exact ⟨Deck.injective (fun k => (every k).1),Deck.injective (fun k => (every k).2)⟩

end D7.Seat
end

-- Original module D7.RecoveredChildren
/-! # Returning the first-difference argument to the child pool -/
noncomputable section
namespace D7.Seat
open Trunk Deck

lemma take_positive (s : Side) :
    (bright s).filter (fun a => a.2≠0)=Trunk.positive s := by
  rw [bright,Multiset.filter_map,Multiset.filter_filter,Trunk.positive,children,Multiset.filter_filter]
  apply congrArg (Multiset.map tag)
  apply Multiset.filter_congr
  intro b _
  exact and_comm

variable {s t u v : Side}

theorem child_eq (a : Fixed s u) (b : Fixed t v) (e : all s t=all u v) :
    allChildren s t=allChildren u v := by
  apply Trunk.combine (by rw [a.2,b.2])
  have z := congrArg (Multiset.filter (fun p : Tag => p.2≠0)) e
  rw [all,all,Multiset.filter_add,Multiset.filter_add,take_positive,take_positive,
    take_positive,take_positive] at z
  exact z

theorem isolated_children (m : Match s t u v) (a : Fixed s u) (b : Fixed t v)
    (h : Isolated s) (r : Ready t) (data : Good (all s t) (all u v))
    (es : Zero.neighbours s=Zero.neighbours u) (et : Zero.neighbours t=Zero.neighbours v) :
    allChildren s t=allChildren u v := by
  rw [←bright_types,←bright_types] at es et
  obtain ⟨x,y⟩ := isolated m a b h r data es et
  exact child_eq a b (by rw [all,all,x,y])

theorem sparse_children (a : Fixed s u) (b : Fixed t v)
    (data : Good (all s t) (all u v)) (few : Sparse (all s t)) :
    allChildren s t=allChildren u v := child_eq a b (sparse_equal data few)

def byRoot (A : Bag) (h : ℕ) := A.filter fun a => a.1=h

lemma slice_root (A : Bag) (i h : ℕ) : byRoot (slice i A) h=slice i (byRoot A h) := by
  induction A using Multiset.induction_on with
  | empty => simp [slice,byRoot]
  | cons a A ih =>
    by_cases k : a.1=h <;>
      simp [byRoot,slice,pick,Multiset.filter_map,k] at ih ⊢ <;> exact ih

lemma roots_equal {A B : Bag} (e : ∀ h, byRoot A h=byRoot B h) : A=B := by
  apply Multiset.ext.mpr
  intro a
  have t := congrArg (Multiset.count a) (e a.1)
  simpa [byRoot] using t

lemma byRoot_add (A B : Bag) (h : ℕ) :
    byRoot (A+B) h=byRoot A h+byRoot B h := Multiset.filter_add ..

def Resolved (s t u v : Side) := ∀ h,
  byRoot (bright s) h=byRoot (bright u) h ∨ byRoot (bright t) h=byRoot (bright v) h

theorem separate_children (m : Match s t u v) (a : Fixed s u) (b : Fixed t v)
    (r : Ready s) (q : Ready t) (data : Good (all s t) (all u v)) (ok : Resolved s t u v) :
    allChildren s t=allChildren u v := by
  have every (k : ℕ) :
      slice k (bright s)=slice k (bright u) ∧ slice k (bright t)=slice k (bright v) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have z := first_regular (j:=k) m a b r q data
        (fun j hj => (ih j hj).1) (fun j hj => (ih j hj).2)
      rw [all,all,Deck.plus,Deck.plus] at z
      have e : slice k (bright s)=slice k (bright u) := by
        apply roots_equal
        intro h
        have w := congrArg (fun W => byRoot W h) z
        change byRoot _ h=byRoot _ h at w
        rw [byRoot_add,byRoot_add,slice_root,slice_root,slice_root,slice_root] at w
        rw [slice_root,slice_root]
        rcases ok h with l|l
        · rw [l]
        rw [l] at w
        exact add_right_cancel w
      rw [e] at z
      exact ⟨e,add_left_cancel z⟩
  apply child_eq a b
  rw [all,all,Deck.injective (fun k => (every k).1),Deck.injective (fun k => (every k).2)]

end D7.Seat
end

-- Original module D7.PairIdentity
/-!
# A quadratic comparison without exponential or logarithmic series

For normalized open sides P, Q, U, V the exact relation
P (P + Q − U − V) = PQ − UV + (P − U)(P − V)
controls both the total and allocation terms, including order zero.
-/
noncomputable section
open PowerSeries
namespace D7.Seat
open Trunk Deck Machine Symbol Ordered

def joined (s : Side) := bound model (bright s)
def together (s t : Side) := joined s*joined t
def compare (s t u v : Side) := joined s+joined t-joined u-joined v
def splitChange (s u v : Side) := (joined s-joined u)*(joined s-joined v)
def splitImpact (s u v : Side) := (shutSide s-shutSide u)*(shutSide s-shutSide v)

variable {s t u v : Side} {j k n : ℕ} {a c : Dual}

lemma together_eq (s t : Side) : together s t=bound model (all s t) := by
  simp [together,joined,bound,FD.openPool,FD.pool,all]

lemma together_at (d : Below k (all s t) (all u v)) :
    At (k+1) (together s t-together u v)
      (FD.delta (slice k (all s t)) (slice k (all u v)) (marked model)) := by
  let _ := Pole.char0
  rw [together_eq,together_eq]
  exact ⟨(bound_first model d).1,(bound_first model d).2⟩

lemma joined_at (d : Below j (bright s) (bright u)) :
    At (j+1) (joined s-joined u) (change j s u) := by
  let _ := Pole.char0
  exact ⟨(bound_first model d).1,(bound_first model d).2⟩

lemma compare_eq (s t u v : Side) :
    joined s*compare s t u v=together s t-together u v+splitChange s u v := by
  rw [compare,together,together,splitChange]
  ring

lemma compare_at (d : At n (together s t-together u v) c) (m : At n (splitChange s u v) a) :
    At n (compare s t u v) (c+a) := by
  have x := d.add m
  rw [←compare_eq] at x
  have e : constantCoeff (joined s)=1 := bound_unit _ _
  have z := FD.inv_mul e
  have u := congrArg constantCoeff z
  rw [map_mul,e,mul_one,map_one] at u
  have y := x.left (FD.inv1 (joined s))
  rwa [←mul_assoc,z,one_mul,u,one_mul] at y

structure Common (s t u v : Side) : Prop where
  right : Fixed s t
  left' : Fixed s u
  right' : Fixed s v

lemma Common.open_sum (q : Common s t u v) :
    opening s+opening t-opening u-opening v=core model s*compare s t u v := by
  simp only [opening,half,←q.right.core,←q.left'.core,←q.right'.core,
    compare,joined,mul_add,mul_sub]

lemma Common.open_pair (q : Common s t u v) :
    opening s*opening t-opening u*opening v=
      core model s^2*(together s t-together u v) := by
  simp only [opening,half,←q.right.core,←q.left'.core,←q.right'.core,together,joined]
  ring

lemma Common.closed_sum (q : Common s t u v) (d : At n (together s t-together u v) c)
    (m : At n (splitChange s u v) a) :
    At n (shutSide s+shutSide t-shutSide u-shutSide v)
      (Hub.psi model.y (start s*(c+a))) := by
  have x := (compare_at d m).left (core model s)
  rw [←q.open_sum] at x
  simpa only [map_add,map_sub,shutSide,start] using x.shut model.u model.y

end D7.Seat
end

-- Original module D7.PairCommon
/-! # Allocation and total-table contributions under one common core -/
noncomputable section
open PowerSeries
namespace D7.Seat
open Trunk Deck Machine Symbol Ordered

variable {s t u v : Side} {j l k n : ℕ} {a c : Dual} {r : Poly}

lemma Common.cross_at (q : Common s t u v) (d : At n (together s t-together u v) c)
    (m : At n (splitChange s u v) a) (b : At n (splitImpact s u v) r) :
    At n (cross s t-cross u v) (G s*Hub.psi model.y (start s*(c+a))-r) := by
  have x := ((q.closed_sum d m).left (shutSide s)).sub b
  rw [shut_const,splitImpact,show
    shutSide s*(shutSide s+shutSide t-shutSide u-shutSide v)-
      (shutSide s-shutSide u)*(shutSide s-shutSide v)=
      shutSide s*shutSide t-shutSide u*shutSide v by ring] at x
  have g := d.left ((core model s)^2)
  rw [←q.open_pair] at g
  have e := ((g.left (edge model)).shut model.u model.y).weaken
  rw [mul_sub,←mul_assoc,←mul_assoc,map_sub,mul_sub] at e
  have z := x.add e
  rw [add_zero,sub_add_sub_comm] at z
  exact z

lemma split_at (e : Below j (bright s) (bright u)) (f : Below l (bright s) (bright v)) :
    At (j+1+(l+1)) (splitChange s u v) (change j s u*change l s v) :=
  (joined_at e).mul (joined_at f)

lemma Common.impact_at (q : Common s t u v) (e : Below j (bright s) (bright u))
    (f : Below l (bright s) (bright v)) :
    At (j+1+(l+1)) (splitImpact s u v) (impact j s u*impact l s v) :=
  (closed q.left' e).mul (closed q.right' f)

lemma At_to_le {R : Type} [CommRing R] {p : R⟦X⟧} {a : R} (e : At k p a) (h : n≤k) :
    ∃ b, At n p b := by
  rcases lt_or_eq_of_le h with d|rfl
  · exact ⟨_,e.lower d⟩
  exact ⟨_,e⟩

lemma Common.empty_cross (q : Common s t u v) (h : Isolated s)
    (e : Below j (bright s) (bright u)) (f : Below l (bright s) (bright v))
    (d : Below k (all s t) (all u v)) (u1 : n≤k+1) (u2 : n≤j+1+(l+1)) :
    At n (cross s t-cross u v)
      (if n=j+1+(l+1) then -(impact j s u*impact l s v) else 0) := by
  obtain ⟨c,w⟩ := At_to_le (together_at d) u1
  rcases lt_or_eq_of_le u2 with m|rfl
  · simpa only [shut_iso h,zero_mul,sub_zero,ite_eq_right m.ne] using
      q.cross_at w ((split_at e f).lower m) ((q.impact_at e f).lower m)
  simpa only [shut_iso h,zero_mul,zero_sub,ite_true] using
    q.cross_at w (split_at e f) (q.impact_at e f)

lemma gain_empty {t : Side} (s : Side) (h : Isolated t) :
    gain s t=Polynomial.C (Pole.y 1) := by
  rw [gain,shut_iso h,mul_zero,zero_add,E,start_zero h.1,h.2,ask_empty _ (by decide)]

lemma Common.isolated_right (q : Common s t u v) (h : Isolated s) : Isolated t :=
  ⟨q.right.1.symm.trans h.1,q.right.2.symm.trans h.2⟩

end D7.Seat
end
