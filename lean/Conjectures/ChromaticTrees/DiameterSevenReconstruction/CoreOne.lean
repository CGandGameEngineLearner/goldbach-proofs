import Conjectures.ChromaticTrees.DiameterSevenReconstruction.PairRecover

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.CoreStats
/-! # First two coefficients from a multiset of positive row sizes -/
noncomputable section
namespace D7.Seat
open Trunk Symbol Pole

structure Stats where
  P : ℕ
  A : ℕ
  D : ℕ
  B : Laurent
  F : Laurent

def step (c : Row) (u : Stats) : Stats where
  P := c.card*u.P
  A := u.P+c.card*u.A
  D := u.A+c.card*u.D
  B := c.card*u.B+display c*u.P
  F := u.B+c.card*u.F+display c*u.A

inductive Data : RowRec.Side → Stats → Prop where
  | nil : Data 0 ⟨1,0,0,0,0⟩
  | cons {W : RowRec.Side} {u : Stats} (c : Row) (d : Data W u) : Data (c ::ₘ W) (step c u)

lemma data_exists (W : RowRec.Side) : ∃ u, Data W u := by
  induction W using Multiset.induction_on with
  | empty => exact ⟨_,Data.nil⟩
  | cons c W ih =>
    obtain ⟨u,h⟩ := ih
    exact ⟨_,h.cons c⟩

variable {W : RowRec.Side} {u : Stats}

lemma Data.prod (d : Data W u) : u.P=weight W := by
  induction d with
  | nil => simp [weight,RowRec.profile]
  | cons c _ ih => rw [step,weight_add];exact congrArg (c.card*·) ih

lemma Data.p_pos (d : Data W u) (v : Positive W) : 0<u.P := by rw [d.prod];exact weight_pos v

lemma Data.a_pos (d : Data W u) (v : Positive W) (ne : W≠0) : 0<u.A := by
  cases d with
  | nil => contradiction
  | cons c g =>
    exact Nat.add_pos_left (g.p_pos (fun _ m => v _ (Multiset.mem_cons_of_mem m))) _

lemma Data.ratio (d : Data W u) (v : Positive W) :
    (u.A:ℚ)=u.P*RowRec.weight (RowRec.profile W) := by
  induction d with
  | nil => simp [RowRec.profile,RowRec.weight]
  | @cons W u c d ih =>
    have n : (c.card:ℚ)≠0 := Nat.cast_ne_zero.mpr (v c (Multiset.mem_cons_self ..)).ne'
    have q := ih (fun _ m => v _ (Multiset.mem_cons_of_mem m))
    simp only [step,Nat.cast_add,Nat.cast_mul,q,RowRec.profile,RowRec.weight,Multiset.map_cons,
      Multiset.sum_cons,RowRec.reciprocal]
    field_simp

def atOne := observe (fun _ => 1)
lemma at_z (i : ℕ) : atOne (z i)=1 := see _ _

lemma at_display (c : Row) : atOne (display c)=c.card := by
  induction c using Multiset.induction_on with
  | empty => simp [display]
  | cons i c ih =>
    rw [display,Multiset.map_cons,Multiset.sum_cons,map_add,at_z,←display,ih,Multiset.card_cons,
      Nat.cast_succ,add_comm]

lemma at_nat (n : ℕ) (w : Laurent) : atOne (n*w)=(n:ℚ)*atOne w := by
  rw [←nsmul_eq_mul,map_nsmul,nsmul_eq_mul]

lemma Data.eval (d : Data W u) : atOne u.B=W.card*(u.P:ℚ) ∧ atOne u.F=(W.card-1:ℚ)*u.A := by
  induction d with
  | nil => simp
  | @cons W u c _ ih =>
    simp only [step,map_add,at_nat,mul_comm (display c),at_display,ih.1,ih.2,
      Multiset.card_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_succ]
    constructor <;> ring

lemma nat_linear {w : Laurent} (h : Linear w) (n : ℕ) : Linear (n*w) := by
  have e := h.scale (n:ℚ)
  rwa [Nat.cast_smul_eq_nsmul,nsmul_eq_mul] at e

lemma Data.linear (d : Data W u) : Linear u.B ∧ Linear u.F := by
  induction d with
  | nil => exact ⟨Linear.zero,Linear.zero⟩
  | @cons W u c _ ih =>
    simp only [step,mul_comm (display c)]
    exact ⟨(nat_linear ih.1 _).add (nat_linear (display_linear c) _),
      (ih.1.add (nat_linear ih.2 _)).add (nat_linear (display_linear c) _)⟩

end D7.Seat
end

-- Original module D7.CoreStream
/-! # A common row recursion for a closure and a marked closure -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Pole

abbrev Readout := ℕ → RowRec.Side → Poly

structure Stream (T : Readout) (j : ℕ) (r : ℕ → Laurent) : Prop where
  next : ∀ i c W, T i (c ::ₘ W)=T (i+1) W+form c*T i W
  seed : ∀ i, 0 < i → Head (T i 0) (j+1) (r i)

def remainder (T : Readout) (i : ℕ) (W : RowRec.Side) (u : Stats) :=
  T i W-X^W.card*((u.P:Poly)*T i 0)

lemma simple_degree (n : ℕ) (p : Poly) (a : Laurent) (e : Head p n a) (k : ℕ) :
    Head (X^k*p) (k+n) a := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ',mul_assoc,Nat.succ_add]
    exact ih.shift

variable {W : RowRec.Side} {u : Stats} {j i : ℕ} {r : ℕ → Laurent} {T : Readout}

lemma Stream.leading (g : Stream T j r) (d : Data W u) (hi : 0 < i) :
    Head (T i W) (W.card+j+1) (u.P*r i) := by
  induction d generalizing i with
  | nil => simpa using g.seed i hi
  | @cons W u c d ih =>
    rw [g.next,Multiset.card_cons,step,Nat.cast_mul,mul_assoc]
    have f := (form_head c).mul (ih hi)
    rw [show 1+(W.card+j+1)=W.card+1+j+1 by omega] at f
    have e := (ih (i:=i+1) (by omega)).next
    rw [show W.card+j+1+1=W.card+1+j+1 by omega] at e
    simpa only [zero_add] using e.add f

lemma Stream.remainder_eq (g : Stream T j r) (u : Stats) (W : RowRec.Side) (i : ℕ) (c : Row) :
    remainder T i (c ::ₘ W) (step c u) = T (i+1) W +
      (c.card:Poly)*(X*remainder T i W u)+C (display c)*T i W := by
  rw [remainder,g.next,form_eq,step,Multiset.card_cons,Nat.cast_mul,pow_succ,remainder]
  ring

lemma Stream.second (g : Stream T j r) (d : Data W u) (hi : 0 < i) :
    Head (remainder T i W u) (W.card+j) (u.B*r i+u.A*r (i+1)) := by
  induction d with
  | nil => simp [remainder,Head]
  | @cons W u c d ih =>
    have z := ((g.leading d (i:=i+1) (by omega)).add (nat_head ih.shift c.card)).add
      ((g.leading d hi).scale (display c))
    rw [g.remainder_eq,Multiset.card_cons,show W.card+1+j=W.card+j+1 by omega,
      step,Nat.cast_add,Nat.cast_mul]
    convert z using 1
    ring

structure Low (T : Readout) (j : ℕ) (r : ℕ → Laurent) (t v : Laurent) (a g : Poly)
    extends Stream T j r where
  initial : Head (T 0 0) j t
  reduced : T 1 0=X*a+g
  top : Head a j (r 1)
  lower : Head g j v

variable {t v : Laurent} {a g : Poly}

lemma Low.leading0 (f : Low T j r t v a g) (d : Data W u) :
    Head (T 0 W) (W.card+j) (u.P*t+u.A*r 1) := by
  induction d with
  | nil => simpa using f.initial
  | @cons W u c d ih =>
    rw [f.next,Multiset.card_cons,step,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    have q := (form_head c).mul ih
    rw [show 1+(W.card+j)=W.card+j+1 by omega] at q
    rw [show W.card+1+j=W.card+j+1 by omega]
    convert (f.toStream.leading d (i:=1) (by decide)).add q using 1
    ring

end D7.Seat
end

-- Original module D7.CoreStreamLow
/-! # The second coefficient when the unshifted term has a degree drop -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Pole

def correction (T : Readout) (a : Poly) (W : RowRec.Side) (u : Stats) :=
  X*(T 0 W-X^W.card*((u.P:Poly)*T 0 0+(u.A:Poly)*a))

variable {W : RowRec.Side} {u : Stats} {j : ℕ} {r : ℕ → Laurent} {T : Readout}
  {t v : Laurent} {a g : Poly}

lemma Low.correction_eq (f : Low T j r t v a g) (u : Stats) (W : RowRec.Side) (c : Row) :
    correction T a (c ::ₘ W) (step c u) =
      X*(remainder T 1 W u+X^W.card*((u.P:Poly)*g)+C (display c)*T 0 W+
        (c.card:Poly)*correction T a W u) := by
  rw [correction,f.next,form_eq,step,Multiset.card_cons,Nat.cast_mul,Nat.cast_add,
    Nat.cast_mul,pow_succ,remainder,correction,f.reduced]
  ring

lemma Low.second0 (f : Low T j r t v a g) (d : Data W u) :
    Head (correction T a W u) (W.card+j) (u.B*t+u.F*r 1+u.A*v+u.D*r 2) := by
  induction d with
  | nil => simp [correction,Head]
  | @cons W u c d ih =>
    have m := simple_degree _ _ _ (nat_head f.lower u.P) W.card
    have z := ((((f.toStream.second d (i:=1) (by decide)).add m).add
      ((f.leading0 d).scale (display c))).add (nat_head ih c.card)).shift
    rw [f.correction_eq,Multiset.card_cons,show W.card+1+j=W.card+j+1 by omega,step]
    push_cast
    convert z using 1
    ring

lemma head_drop {p : Poly} {n : ℕ} {u : Laurent} (h : Head (X*p) (n+1) u) :
    Head p n u := by
  refine ⟨?_,by simpa [coeff_X_mul] using h.2⟩
  by_cases hp : p=0
  · simp [hp]
  have g := h.1
  rw [natDegree_mul X_ne_zero hp,natDegree_X] at g
  omega

lemma head_zero (k : ℕ) : Head 0 k 0 := by simp [Head]

lemma Head_vanish {p : Poly} {n : ℕ} {u : Laurent} (h : Head p n u) (z : p=0) :
    u=0 := h.2.symm.trans (by rw [z,coeff_zero])

end D7.Seat
end

-- Original module D7.CoreStreams
/-! # Specializing the common recursion to the two genuine centre readings -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Pole Deck

def plain : Readout := fun i W => X*ask i (H W)
def signal (A B : Bag) := FD.delta A B (Machine.marked model)
def hit (A B : Bag) : Readout := fun i W => ask i (H W*signal A B)
def responseAt (A B : Bag) (i : ℕ) := FD.delta A B (R i)

lemma plain_low : Low plain 0 y 0 0 (C (y 1)) 0 := by
  constructor
  · constructor
    · intro i c W
      simp only [plain,ask_step]
      ring
    intro i hi
    rw [plain,ask_empty _ hi]
    exact (head_C _).shift
  · simp [plain,H_empty,ask,Hub.psi,Hub.phi_one,Head]
  · rw [plain,ask_empty _ (by decide),add_zero]
  · exact head_C _
  · exact head_zero _

variable {A B : Bag} {j : ℕ} {W : RowRec.Side} {u : Stats}

lemma hit_empty (i : ℕ) (A B : Bag) : hit A B i 0=markShift i A B := by
  rw [hit,H_empty,one_mul,signal,FD.delta,ask_sub,ask_total,ask_total];rfl

lemma hit_step (A B : Bag) (i : ℕ) (c : Row) (W : RowRec.Side) :
    hit A B i (c ::ₘ W)=hit A B (i+1) W+form c*hit A B i W := by
  rw [hit,H_add,hit,hit,ask,ask,ask,←Hub.scalar,←map_add,pow_succ]
  apply congrArg (Hub.psi model.y)
  ring

structure Moment (j : ℕ) (A B : Bag) : Prop where
  left : Layer j A
  right : Layer j B
  pos : 0<j

lemma Moment.head (e : Moment j A B) (i : ℕ) :
    Head (shifted i A B) j (responseAt A B i) := shifted_head e.left e.right i

lemma Moment.mark (e : Moment j A B) (i : ℕ) :
    Head (markShift i A B) (j+1) (responseAt A B i) := by
  rw [shift_response]
  simpa only [zero_add] using (e.head (i+1)).next.add (e.head i).shift

lemma Moment.low (e : Moment j A B) :
    Low (hit A B) j (responseAt A B) (responseAt A B 1) (responseAt A B 2)
      (shifted 1 A B) (shifted 2 A B) := by
  refine ⟨⟨hit_step A B,fun i _ => by rw [hit_empty];exact e.mark i⟩,?_,?_,e.head 1,e.head 2⟩
  · rw [hit_empty,no_zero_shift e.pos e.left e.right];exact e.head 1
  rw [hit_empty,shift_response,add_comm]

lemma plain_zero : plain 0 0=0 := by simp [plain,H_empty,ask,Hub.psi,Hub.phi_one]

lemma Data.bare (d : Data W u) :
    Head (plain 0 W) W.card (u.A*y 1) := by
  simpa only [mul_zero,zero_add,Nat.add_zero] using plain_low.leading0 d

lemma Data.high (d : Data W u) {i : ℕ} (hi : 0 < i) :
    Head (ask i (H W)) W.card (u.P*y i) := by rw [d.prod];exact ask_head _ _ hi

lemma Data.bare_second (d : Data W u) :
    Head (X*(plain 0 W-X^W.card*((u.A:Poly)*C (y 1)))) W.card (u.F*y 1+u.D*y 2) := by
  simpa only [correction,plain_zero,mul_zero,zero_add,add_zero] using plain_low.second0 d

end D7.Seat
end

-- Original module D7.CoreBare
/-! # The next surviving term at a nonempty zero centre -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Pole Deck

def Stats.linear (u : Stats) :=
  (u.A:Laurent)*u.B-u.P*u.F-((u.P+u.A:ℕ):Laurent)*(u.D:Laurent)*z 1
def Stats.beta (u : Stats) := (u.A:ℚ)*(u.D-u.P:ℚ)
def Stats.sum (u : Stats) := u.P+u.A

def bareRest (W : RowRec.Side) (u : Stats) (A B : Bag) :=
  (u.A:Poly)*hit A B 0 W-(u.sum:Poly)*ask 0 (H W)*normShift 1 A B

variable {A B : Bag} {j : ℕ} {W : RowRec.Side} {u : Stats}

lemma Data.linear_form (d : Data W u) : Linear u.linear := by
  rw [Stats.linear,mul_assoc]
  exact ((nat_linear d.linear.1 _).sub (nat_linear d.linear.2 _)).sub
    (nat_linear (nat_linear (linear_z 1) _) _)

lemma Data.evaluate (d : Data W u) :
    atOne u.linear=(u.A:ℚ)*u.P-((u.P:ℚ)+u.A)*u.D := by
  rw [Stats.linear,mul_assoc,map_sub,map_sub,at_nat,at_nat,at_nat,at_nat,
    at_z,d.eval.1,d.eval.2,Nat.cast_add]
  ring

lemma Data.linear_correction (d : Data W u) :
    Head (C (b 1)*correction plain (C (y 1)) W u) W.card (u.F+u.D*z 1) := by
  have h := d.bare_second.scale (b 1)
  rw [mul_add,mul_left_comm (b 1),mul_comm (b 1),yb,mul_one,mul_left_comm (b 1),
    mul_comm (b 1),←z_eq] at h
  simpa only [correction,plain_zero,mul_zero,zero_add] using h

lemma Data.plain_norm (d : Data W u) :
    Head (C (b 1)*plain 0 W) W.card (u.A:Laurent) := by
  have h := d.bare.scale (b 1)
  rwa [mul_left_comm,mul_comm (b 1),yb,mul_one] at h

lemma Moment.bare_identity (e : Moment j A B) (W : RowRec.Side) (u : Stats) :
    X*bareRest W u A B =
      (u.A:Poly)*correction (hit A B) (shifted 1 A B) W u -
      (u.sum:Poly)*(C (b 1)*correction plain (C (y 1)) W u*shifted 1 A B) -
      (u.sum:Poly)*(C (b 1)*plain 0 W*shifted 2 A B) := by
  have b : C (b 1)*C (y 1)=(1:Poly) := by rw [←map_mul,mul_comm,yb,map_one]
  rw [bareRest,normShift,shift_response,correction,correction,plain_zero,
    hit_empty,no_zero_shift e.pos e.left e.right,plain,Stats.sum,Nat.cast_add]
  linear_combination -(u.P+u.A:Poly)*u.A*X*X^W.card*shifted 1 A B*b

lemma Moment.bare (e : Moment j A B) (d : Data W u) :
    Head (X*bareRest W u A B) (W.card+j)
      (u.linear*responseAt A B 1+u.beta • responseAt A B 2) := by
  have h := ((nat_head (e.low.second0 d) u.A).sub
    (nat_head (d.linear_correction.mul (e.head 1)) u.sum)).sub
    (nat_head (d.plain_norm.mul (e.head 2)) u.sum)
  rw [e.bare_identity]
  convert h using 1
  rw [Stats.linear,Stats.beta,Stats.sum,mul_smul,sub_smul]
  simp only [Nat.cast_smul_eq_nsmul,nsmul_eq_mul,Nat.cast_add]
  ring

end D7.Seat
end

-- Original module D7.CoreLit
/-! # The next surviving term at a positive centre, including no zero children -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Pole Deck

def litRest (i : ℕ) (W : RowRec.Side) (A B : Bag) :=
  C (b i)*(hit A B i W-ask i (H W)*normShift i A B)

variable {A B : Bag} {j i : ℕ} {W : RowRec.Side} {u : Stats}

lemma Data.lit_correction (d : Data W u) (hi : 0 < i) :
    Head (C (b i)*remainder plain i W u) W.card (u.B+u.A*z i) := by
  have h := (plain_low.toStream.second d hi).scale (b i)
  rwa [mul_add,mul_left_comm (b i),mul_comm (b i),yb,mul_one,mul_left_comm (b i),
    mul_comm (b i),←z_eq,Nat.add_zero] at h

lemma lit_identity (A B : Bag) (hi : 0 < i) (W : RowRec.Side) (u : Stats) :
    X*litRest i W A B = C (b i)*(X*remainder (hit A B) i W u-
      C (b i)*remainder plain i W u*markShift i A B) := by
  have h : C (b i)*C (y i)=(1:Poly) := by rw [←map_mul,mul_comm,yb,map_one]
  rw [litRest,remainder,remainder,hit_empty,plain,plain,ask_empty i hi,normShift]
  linear_combination -C (b i)*X*X^W.card*u.P*markShift i A B*h

lemma Moment.lit (e : Moment j A B) (d : Data W u) (hi : 0 < i) :
    Head (litRest i W A B) (W.card+j)
      (u.A*(b i*(responseAt A B (i+1)-z i*responseAt A B i))) := by
  apply head_drop
  have h := (d.lit_correction hi).mul (e.mark i)
  rw [←Nat.add_assoc] at h
  rw [lit_identity _ _ hi _ u]
  convert (((e.low.toStream.second d hi).shift.sub h).scale (b i)) using 1
  ring

end D7.Seat
end

-- Original module D7.CoreCompare
/-! # The first possible mixed difference, with both sides retained -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Deck Pole Symbol Ordered

def act (s : Side) (A B : Bag) := Hub.psi model.y (start s*signal A B)
def mixedEq (s t : Side) (p : Poly) (A B : Bag) :=
  G s*G t*p+G t*act s A B-G s*act t A B=0

variable {s t u v : Side} {A B : Bag} {j : ℕ}

lemma balanced {U V : Bag} (eq : A+U=B+V) : signal U V= -signal A B := by
  have k := congrArg (fun S => FD.total S (Machine.marked model)) eq
  simp only [FD.total_add] at k
  rw [signal,signal,FD.delta,FD.delta]
  linear_combination k

lemma bare_act (a : leaves s=0) (A B : Bag) : act s A B=hit A B 0 (zeroRows s) := by
  rw [act,start_zero a,hit,ask_zero]

lemma lit_act (a : leaves t≠0) (A B : Bag) :
    act t A B=C (b (leaves t))*hit A B (leaves t) (zeroRows t) := by
  rw [act,start_eq,Hub.rate,ite_eq_right a,hit,ask,←Hub.scalar]
  apply congrArg (Hub.psi model.y)
  change C (C (b (leaves t))) * _ * _ * _=_
  ring

lemma bare_G (a : leaves s=0) : G s=ask 0 (H (zeroRows s)) := by rw [G,start_zero a,ask_zero]

lemma lit_G (a : leaves t≠0) :
    G t=C (b (leaves t))*ask (leaves t) (H (zeroRows t)) := by
  rw [G,←ask_zero,lit_ask a,add_zero]

lemma bare_rest (a : leaves s=0) (u : Stats) (A B : Bag) :
    bareRest (zeroRows s) u A B=u.A*act s A B-u.sum*G s*normShift 1 A B := by
  rw [bareRest,bare_act a,bare_G a]

lemma lit_rest (a : leaves t≠0) (A B : Bag) :
    litRest (leaves t) (zeroRows t) A B=act t A B-G t*normShift (leaves t) A B := by
  rw [litRest,lit_act a,lit_G a,mul_sub,mul_assoc]

lemma first_mixed (m : Match s t u v) (a : Seat.Fixed s u) (b : Seat.Fixed t v)
    (r : Ready s) (q : Ready t) (data : Good (all s t) (all u v))
    (e : Below j (bright s) (bright u)) (f : Below j (bright t) (bright v)) :
    Line (j+1) (coeffFree (j+1) s t u v) ∧
    mixedEq s t (coeffFree (j+1) s t u v) (slice j (bright s)) (slice j (bright u)) := by
  have h := first_regular m a b r q data e f
  have d := below_more (below_add e f) h
  refine ⟨free_line d (by omega) data,?_⟩
  rw [all,all,Deck.plus,Deck.plus] at h
  have z := (((free_change d).right (cross s t)).add
    ((compared a b e f).left (freePart u v))).vanish (value_zero m)
  have g : impact j t v= -act t (slice j (bright s)) (slice j (bright u)) := by
    change Hub.psi model.y (start t*signal _ _)=_
    rw [balanced h,mul_neg,map_neg];rfl
  rw [cross_const,free_const,one_mul,g] at z
  rw [mixedEq,coeffFree]
  change _+G t*impact j s u-_=_
  linear_combination z

end D7.Seat
end

-- Original module D7.CoreProfile
/-!
# Unified leading and next coefficients

A zero centre contributes one extra factor of X to both readings.
This convention avoids negative degrees at one zero child.
-/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Deck Pole

structure Profile where
  den : ℕ
  num : ℕ
  label : ℕ
  factor : Poly
  mass : Laurent
  result : Laurent

def station (x : Profile) (s : Side) := x.factor*G s
def rest (x : Profile) (s : Side) (A B : Bag) :=
  x.factor*((x.den:Poly)*act s A B-(x.num:Poly)*G s*normShift x.label A B)
def offset (x : Profile) (A B : Bag) := (x.num:Poly)*normShift x.label A B

structure Fits (j : ℕ) (s : Side) (A B : Bag) (x : Profile) : Prop where
  pos : 0<x.label
  nz : x.mass≠0
  top : Head (station x s) (zeroRows s).card x.mass
  low : Head (rest x s A B) ((zeroRows s).card+j) x.result

def bareProfile (u : Stats) (A B : Bag) : Profile :=
  ⟨u.A,u.sum,1,X,u.A*y 1,u.linear*responseAt A B 1+u.beta • responseAt A B 2⟩

def litProfile (i : ℕ) (u : Stats) (A B : Bag) : Profile :=
  ⟨1,1,i,1,u.P,u.A*(b i*(responseAt A B (i+1)-z i*responseAt A B i))⟩

variable {s : Side} {j : ℕ} {A B : Bag} {u : Stats}

lemma bare_fits (m : Moment j A B) (d : Data (zeroRows s) u)
    (a : leaves s=0) (ne : zeroRows s≠0) : Fits j s A B (bareProfile u A B) := by
  let _ := Pole.char0
  refine ⟨Nat.one_pos,mul_ne_zero (Nat.cast_ne_zero.mpr (d.a_pos (positive s) ne).ne') (y_ne _),?_,?_⟩
  · rw [station,bare_G a];exact d.bare
  have e := m.bare d
  rw [bare_rest a] at e
  exact e

lemma lit_fits (m : Moment j A B) (d : Data (zeroRows s) u)
    (a : leaves s≠0) : Fits j s A B (litProfile (leaves s) u A B) := by
  let _ := Pole.char0
  refine ⟨Nat.pos_of_ne_zero a,Nat.cast_ne_zero.mpr (d.p_pos (positive s)).ne',?_,?_⟩
  · simp only [station,litProfile,one_mul,d.prod]
    exact lit_head a
  have e := m.lit d (Nat.pos_of_ne_zero a)
  rw [lit_rest a] at e
  simpa only [rest,litProfile,Nat.cast_one,one_mul] using e

end D7.Seat
end

-- Original module D7.CoreEliminate
/-! # Removing the free term by the incidence-kernel theorem -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Deck Pole

def combination (x y : Profile) (p : Poly) (A B : Bag) :=
  (x.den:Poly)*((y.den:Poly)*p)+(y.den:Poly)*offset x A B-(x.den:Poly)*offset y A B

def difference (x y : Profile) (s t : Side) (A B : Bag) :=
  (y.den:Poly)*(rest x s A B*station y t)-(x.den:Poly)*(station x s*rest y t A B)

variable {j n : ℕ} {s t : Side} {x y : Profile} {A B : Bag} {p q r : Poly}

lemma equation_split (e : mixedEq s t p A B) (x y : Profile) :
    station x s*station y t*combination x y p A B+difference x y s t A B=0 := by
  rw [combination,difference,rest,rest,station,station,offset,offset]
  rw [mixedEq] at e
  linear_combination x.factor*y.factor*x.den*y.den*e

lemma Fits.leading_diff (l : Fits j s A B x) (b : Fits j t A B y) :
    Head (difference x y s t A B) ((zeroRows s).card+(zeroRows t).card+j)
      (y.den*(x.result*y.mass)-x.den*(x.mass*y.result)) := by
  have f := nat_head (l.low.mul b.top) y.den
  have g := nat_head (l.top.mul b.low) x.den
  rw [add_right_comm (zeroRows s).card] at f
  rw [←Nat.add_assoc] at g
  exact f.sub g

lemma reduce_free (k : Line (j+1) p) (hj : 0<j) {v : Laurent} (nz : v≠0)
    (h : Head q n v) (lo : r.natDegree ≤ n+j) (e : q*p+r=0) : r=0 := by
  have zero : p.coeff (j+1)=0 := by
    by_contra bad
    have a := le_natDegree_of_ne_zero bad
    have b := le_natDegree_of_ne_zero (h.2.trans_ne nz)
    have nq : q≠0 := by intro he; exact nz (h.2.symm.trans (by rw [he,coeff_zero]))
    have np : p≠0 := by intro he;exact bad (by rw [he,coeff_zero])
    have w := congrArg natDegree (eq_neg_of_add_eq_zero_left e)
    rw [natDegree_mul nq np,natDegree_neg] at w
    omega
  rw [k.unique (by omega) zero,mul_zero,zero_add] at e
  exact e

structure Relation (j : ℕ) (s t : Side) (p : Poly) (A B : Bag) extends Moment j A B where
  nonzero : A≠B
  mixed : mixedEq s t p A B
  free : Line (j+1) p
  shifts : ∀ i, 0 < i → Line (j+1) (normShift i A B)

theorem Relation.eliminate (e : Relation j s t p A B)
    (l : Fits j s A B x) (b : Fits j t A B y) :
    (y.den:Laurent)*(x.result*y.mass)=(x.den:Laurent)*(x.mass*y.result) := by
  have d := l.leading_diff b
  have k : Line (j+1) (combination x y p A B) :=
    (((e.free.nat y.den).nat x.den).add (((e.shifts _ l.pos).nat x.num).nat y.den)).sub
      (((e.shifts _ b.pos).nat y.num).nat x.den)
  exact sub_eq_zero.mp (Head_vanish d
    (reduce_free k e.pos (mul_ne_zero l.nz b.nz) (l.top.mul b.top) d.1 (equation_split e.mixed x y)))

lemma make_relation {u v : Side} (m : Match s t u v) (a : Seat.Fixed s u) (b : Seat.Fixed t v)
    (r : Ready s) (q : Ready t) (data : Good (all s t) (all u v))
    (e : First j (bright s) (bright u)) (f : Below j (bright t) (bright v))
    (g : Good (bright s) (bright u)) :
    Relation j s t (coeffFree (j+1) s t u v) (slice j (bright s)) (slice j (bright u)) := by
  have hj : 0<j := by
    by_contra! h
    exact e.2 (g.low _ (by omega))
  obtain ⟨x,y⟩ := first_mixed m a b r q data e.1 f
  exact ⟨⟨slice_layer (allowed s) j,slice_layer (allowed u) j,hj⟩,
    e.2,y,x,fun _ hi => norm_line (allowed s) (allowed u) g hj hi⟩

end D7.Seat
end

-- Original module D7.CoreCross
/-! # Nonnegative centre compensation and the two possible small shifts -/
noncomputable section
namespace D7.Seat
open Trunk Symbol Deck Pole

variable {j i : ℕ} {A B : Bag} {w : Laurent} {γ η : ℚ}

lemma Moment.double (m : Moment j A B) (n : A≠B) (x : Linear w)
    (e : w*responseAt A B 1+γ • responseAt A B 2=0) :
    γ=0 ∧ w=0 := two_shifts m.left m.right m.pos n x e

lemma Moment.compensate (m : Moment j A B) (n : A≠B) (hi : 0 < i) (x : Linear w)
    (pos : 0≤η) (e : w*responseAt A B 1+γ • responseAt A B 2=
      η • (y 1*b i*(responseAt A B (i+1)-z i*responseAt A B i))) :
    0≤γ ∧ atOne w+γ=0 := by
  by_cases z0 : η=0
  · rw [z0,zero_smul] at e
    obtain ⟨rfl,rfl⟩ := m.double n x e
    simp
  by_cases one : i=1
  · subst i
    rw [yb,one_mul,smul_sub] at e
    have a : (w+η • z 1)*responseAt A B 1+(γ-η) • responseAt A B 2=0 := by
      rw [add_mul,smul_mul_assoc,sub_smul]
      linear_combination e
    obtain ⟨t,q⟩ := m.double n (x.add ((linear_z 1).scale η)) a
    have r := congrArg atOne q
    rw [map_add,map_rat_smul,at_z,smul_eq_mul,mul_one,map_zero] at r
    rw [sub_eq_zero.mp t]
    exact ⟨pos,r⟩
  exact (cross_shifts m.left m.right m.pos n (by omega : 2 ≤ i) z0 x e).elim

lemma Data.excludes {W : RowRec.Side} {u : Stats} (d : Data W u) (h : Positive W) (ne : W≠0)
    {p : ℕ} (hp : 0<p) (e : 0 ≤ (p:ℚ)*u.beta)
    (f : atOne ((p:Laurent)*u.linear)+(p:ℚ)*u.beta=0) : False := by
  have a : (0:ℚ)<u.A := Nat.cast_pos.mpr (d.a_pos h ne)
  have b : (0:ℚ)<u.P := Nat.cast_pos.mpr (d.p_pos h)
  have m : (0:ℚ)<p := Nat.cast_pos.mpr hp
  rw [at_nat,d.evaluate,Stats.beta] at f
  have r : (p:ℚ)*u.P*u.D=0 := by linear_combination -f
  have k := (mul_eq_zero.mp r).resolve_left (mul_pos m b).ne'
  rw [Stats.beta,k,zero_sub,mul_neg,mul_neg] at e
  exact (neg_neg_of_pos (mul_pos m (mul_pos a b))).not_ge e

end D7.Seat
end

-- Original module D7.CoreOne
/-! # Positive pairing when one centre is bare and the other is lit -/
noncomputable section
namespace D7.Seat
open Trunk Symbol Deck Pole

variable {s t u v : Side} {A B : Bag} {j : ℕ} {p : Poly}

theorem Relation.one (e : Relation j s t p A B) (a : leaves s=0)
    (ne : zeroRows s≠0) (h : leaves t≠0) : False := by
  obtain ⟨x,d⟩ := data_exists (zeroRows s)
  obtain ⟨y,f⟩ := data_exists (zeroRows t)
  have r := e.eliminate (bare_fits e.toMoment d a ne) (lit_fits e.toMoment f h)
  simp only [bareProfile,litProfile,Nat.cast_one,one_mul] at r
  let n := x.A*x.A*y.A
  have g : (y.P*x.linear)*responseAt A B 1+((y.P:ℚ)*x.beta) • responseAt A B 2=
      (n:ℚ) • (Pole.y 1*b (leaves t)*
        (responseAt A B (leaves t+1)-z (leaves t)*responseAt A B (leaves t))) := by
    rw [mul_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,nsmul_eq_mul,nsmul_eq_mul]
    simp only [n,Nat.cast_mul]
    linear_combination r
  obtain ⟨m,b⟩ := e.toMoment.compensate e.nonzero (Nat.pos_of_ne_zero h)
    (nat_linear d.linear_form _) (Nat.cast_nonneg _) g
  exact d.excludes (positive s) ne (f.p_pos (positive t)) m b

lemma solve_regular (m : Match s t u v) (a : Seat.Fixed s u) (b : Seat.Fixed t v)
    (r : Ready s) (q : Ready t) (data : Good (all s t) (all u v))
    (close : ∀ j, First j (bright s) (bright u) → Below j (bright t) (bright v) → False) :
    bright s=bright u ∧ bright t=bright v := by
  have every (k : ℕ) :
      slice k (bright s)=slice k (bright u) ∧ slice k (bright t)=slice k (bright v) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have e : Below k (bright s) (bright u) := fun j hj => (ih j hj).1
      have f : Below k (bright t) (bright v) := fun j hj => (ih j hj).2
      have z := first_regular m a b r q data e f
      have u1 : slice k (bright s)=slice k (bright u) :=
        not_ne_iff.mp (fun bad => close _ ⟨e,bad⟩ f)
      rw [all,all,Deck.plus,Deck.plus,u1] at z
      exact ⟨u1,add_left_cancel z⟩
  exact ⟨Deck.injective (fun k => (every k).1),Deck.injective (fun k => (every k).2)⟩

theorem one_centre (m : Match s t u v) (a : Seat.Fixed s u) (b : Seat.Fixed t v)
    (hs : leaves s=0) (ht : leaves t≠0) (data : Good (all s t) (all u v))
    (left : Good (bright s) (bright u)) : bright s=bright u ∧ bright t=bright v := by
  have q : Ready t := .inl ht
  by_cases ne : zeroRows s=0
  · have t' := data.1
    rw [all,all,Multiset.map_add,Multiset.map_add,left.1] at t'
    exact isolated m a b ⟨hs,ne⟩ q data left.1 (add_left_cancel t')
  have r : Ready s := .inr ne
  exact solve_regular m a b r q data
    (fun _ e f => (make_relation m a b r q data e f left).one hs ne ht)

theorem one_children (m : Match s t u v) (a : Seat.Fixed s u) (b : Seat.Fixed t v)
    (hs : leaves s=0) (ht : leaves t≠0) (data : Good (all s t) (all u v))
    (left : Good (bright s) (bright u)) : allChildren s t=allChildren u v := by
  obtain ⟨l,r⟩ := one_centre m a b hs ht data left
  exact child_eq a b (by rw [all,all,l,r])

end D7.Seat
end
