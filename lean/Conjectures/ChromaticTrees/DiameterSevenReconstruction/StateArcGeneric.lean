import Conjectures.ChromaticTrees.DiameterSevenReconstruction.StateUnmixed

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.StateHeadPole
/-!
# Switching off the ordinary factor of the quiet side

At x=0 choose y=2 and g=-2^(-p) for the greatest zero-child size p.
The ordinary message of this side vanishes and its selected message
is strictly positive. Its neighbour can therefore be identified by
the coefficient linear in x.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

lemma terminal_null {K : Type} [CommRing K] (z : K) (c : Row) :
    terminalProd 0 z c = 1 := by simp [terminalProd,Multiset.map_const']

lemma star_null {K : Type} [CommRing K] (y z : K) (c : Row) :
    starProd 0 y z c = y^c.card := by simp [starProd,Multiset.map_const']

lemma left_null (v y z g : ℚ) (s : Side) :
    leftState 0 v y z g s = ((widths s).map fun p => 1+g*y^p).prod := by
  unfold leftState ordinaryTerm litTerm darkTerm
  simp [terminal_null,star_null,widths,Multiset.map_map,Multiset.map_const']

lemma right_quiet (v y z g : ℚ) {s : Side} (hs : positive s=0) :
    rightState 0 v y z g s =
      y^effective s*z^Trunk.leaves s * (terminalProd v z (direct s) *
        ((zeroRows s).map fun c => y*(1+v*y^c.card*terminalProd v z c)+g*y^c.card).prod) := by
  unfold rightState ordinaryTerm darkTerm
  simp [hs,terminal_null,star_null]

lemma head_zero_witness {s : Side} (hs : zeroRows s ≠ 0) (hq : positive s=0) :
    ∃ g : ℚ, 0 < 1+g ∧ ∀ v z : ℚ, 0 < v → 0 < z →
      leftState 0 v 2 z g s = 0 ∧ rightState 0 v 2 z g s ≠ 0 := by
  have hn : widths s ≠ 0 := by simp [widths,hs]
  obtain ⟨p,hp,hmax⟩ := Multiset.exists_max_image id hn
  have hl : 1 < (2:ℚ)^p := one_lt_pow₀ (by norm_num) (widths_positive s p hp).ne'
  have hh : 0 < (2:ℚ)^p := zero_lt_one.trans hl
  refine ⟨-((2:ℚ)^p)⁻¹,?_,fun v z hv hz => ?_⟩
  · linarith [(inv_lt_one₀ hh).mpr hl]
  rw [left_null,right_quiet _ _ _ _ hq]
  constructor
  · apply Multiset.prod_eq_zero_iff.mpr
    exact Multiset.mem_map.mpr ⟨p,hp,by rw [neg_mul,inv_mul_cancel₀ hh.ne',add_neg_cancel]⟩
  have ht : 0 < terminalProd v z (direct s) := rational_prod_pos _ _ (by intros; positivity)
  refine (mul_pos (by positivity) (mul_pos ht (rational_prod_pos _ _ ?_))).ne'
  intro c hc
  have hi : c.card ∈ widths s := Multiset.mem_map.mpr ⟨c,hc,rfl⟩
  have he : (2:ℚ)^c.card ≤ 2^p := pow_le_pow_right₀ (by norm_num) (hmax _ hi)
  have hv' : 0 < terminalProd v z c := rational_prod_pos _ _ (by intros; positivity)
  have hp' : 0 < v*2^c.card*terminalProd v z c := by positivity
  rw [neg_mul,←div_eq_inv_mul]
  linarith [(div_le_one hh).mpr he]

def xG (z g : ℚ) := C g - C (z/(z-1))*X

lemma transverse_rule {z g v : ℚ} (hz : 1 < z) (h : 2*(1+v)+g = z*(1+g)) :
    C 2*(1+C v) + xG z g = C z * (1+X+xG z g) := by
  have e := congrArg (C : ℚ →+* Uni) h
  have f := congrArg (C : ℚ →+* Uni) (div_mul_cancel₀ z (sub_ne_zero.mpr hz.ne'))
  simp only [D7.HomRules.map_add,D7.HomRules.map_mul,D7.HomRules.map_sub,D7.HomRules.map_one] at e f
  rw [xG]
  linear_combination e + X*f

lemma left_special (v z g : ℚ) (s : Side) :
    eval 0 (leftState X (C v) (C 2) (C z) (xG z g) s) = leftState 0 v 2 z g s := by
  unfold leftState ordinaryTerm litTerm darkTerm terminalProd starProd xG
  simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map]

lemma right_special (v z g : ℚ) (s : Side) :
    eval 0 (rightState X (C v) (C 2) (C z) (xG z g) s) = rightState 0 v 2 z g s := by
  unfold rightState ordinaryTerm litTerm darkTerm terminalProd starProd xG
  simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map]

end D7.State
end

-- Original module D7.StateIdentify
/-!
# Identifying the unaffected centre among the other positive vertices

The first surviving term at a root of the quiet ordinary message
selects the opposite centre. Vary v on the resulting line and then
put v=0. The surviving power of z recovers the centre label.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

lemma select_opposite {p q a b c d : Uni} {v : ℚ} (hv : 0 < v)
    (hp : eval 0 p = 0) (hq : eval 0 q ≠ 0) (he : eval 0 a = eval 0 c)
    (h : p*(a+X*b)+X*q*(a+C v*b) = p*(c+X*d)+X*q*(c+C v*d)) :
    eval 0 b = eval 0 d := by
  have e : p * ((a-c)+X*(b-d)) + X*(q*((a-c)+C v*(b-d))) = 0 := by linear_combination h
  have g := congrArg (fun f : Uni => f.coeff 1) e
  change (_ + _ : Uni).coeff 1 = (0:Uni).coeff 1 at g
  rw [coeff_add,linear_product,coeff_X_mul _ 0,coeff_zero_eq_eval_zero
    (q*((a-c)+C v*(b-d))),coeff_zero] at g
  simp only [eval_add,eval_mul,eval_C,eval_X,eval_sub,hp,he,sub_self,mul_zero,
    zero_mul,zero_add,add_zero] at g
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp g).resolve_left hq)).resolve_left hv.ne')

variable {s t u w : Side}

lemma quiet_equal (m : Unmixed s t u w) (x v y z g : Uni) :
    leftState x v y z g s = leftState x v y z g u ∧
    rightState x v y z g s = rightState x v y z g u := by
  simp only [leftState,rightState,ordinaryTerm,m.fixed.directEq,m.fixed.head,m.fixed.rate,
    m.fixed.dark,m.quiet,m.silent,and_self]

lemma selected_equal (m : Unmixed s t u w) {v z g : ℚ} (hv : 0 < v)
    (hz : 1 < z) (he : 2*(1+v)+g=z*(1+g))
    (hp : leftState 0 v 2 z g s=0) (hq : rightState 0 v 2 z g s≠0) :
    rightState 0 v 2 z g t = rightState 0 v 2 z g w := by
  have h := m.compare.core _ _ _ _ _ (transverse_rule hz he)
  obtain ⟨l,r⟩ := quiet_equal m X (C v) (C 2) (C z) (xG z g)
  have hl := (recognize m.compare).mp m.lit
  rw [positive_centres _ _ _ _ _ m.lit.1 m.lit.2,positive_centres _ _ _ _ _ hl.1 hl.2,
    ←l,←r,twoJoin,twoJoin] at h
  have e := mul_left_cancel₀ (C_ne_zero.mpr (show (2:ℚ) ≠ 0 by norm_num)) h
  have ha : leftState 0 v 2 z g t=leftState 0 v 2 z g w := by
    rw [left_null,left_null]
    simp [widths,m.leftFree,m.rightFree]
  rw [←left_special] at hp
  rw [←right_special] at hq
  rw [←left_special,←left_special] at ha
  simpa only [right_special] using select_opposite hv hp hq ha e

def onLine (g : ℚ) : Uni := (C 2*(1+X)+C g)*C (1+g)⁻¹
def targetLine (g : ℚ) (s : Side) :=
  rightState 0 X (C 2) (onLine g) (C g) s

lemma line_at (v g : ℚ) (s : Side) :
    eval v (targetLine g s) = rightState 0 v 2 (eval v (onLine g)) g s := by
  unfold targetLine rightState ordinaryTerm litTerm darkTerm terminalProd starProd
  simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map]

lemma line_point {g : ℚ} (hg : 0 < 1+g) {v : ℚ} (hv : 0 ≤ v) :
    1 < eval v (onLine g) ∧ 2*(1+v)+g = eval v (onLine g)*(1+g) := by
  have e : eval v (onLine g) = (2*(1+v)+g)/(1+g) := by
    simp [onLine,eval_mul,div_eq_mul_inv]
  rw [e,one_lt_div hg,div_mul_cancel₀ _ hg.ne']
  exact ⟨by linarith,rfl⟩

lemma free_origin {s : Side} (hs : zeroRows s=0) (z g : ℚ) :
    rightState 0 0 2 z g s = 2^effective s * z^Trunk.leaves s := by
  unfold rightState ordinaryTerm litTerm
  simp [hs,terminal_null,Multiset.map_const']

theorem Unmixed.other_label (m : Unmixed s t u w) : Trunk.leaves t = Trunk.leaves w := by
  obtain ⟨g,hg,hw⟩ := head_zero_witness m.dark m.quiet
  have e : targetLine g t = targetLine g w := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro v hv
    change 0 < v at hv
    change eval v _ = eval v _
    rw [line_at,line_at]
    obtain ⟨a,b⟩ := line_point hg hv.le
    obtain ⟨c,d⟩ := hw v _ hv (zero_lt_one.trans a)
    exact selected_equal m hv a b c d
  have h := congrArg (eval 0) e
  rw [line_at,line_at,free_origin m.leftFree,free_origin m.rightFree,m.rate] at h
  exact (pow_right_strictMono₀ (line_point hg (le_refl 0)).1).injective
    (mul_left_cancel₀ (by positivity) h)

end D7.State
end

-- Original module D7.StateOpposite
/-!
# Full recovery when zero and positive children occupy opposite sides

The assumptions in opposite_children refer only to the first tree.
Either centre may have arbitrarily many direct terminals. Neither
centre degree nor any matching of the child rows is assumed.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {s t u w : Side}

theorem Unmixed.recover (m : Unmixed s t u w) : allChildren s t = allChildren u w :=
  one_positive_pool m.compare m.lit m.fixed
    ⟨⟨m.other_label,m.rate,m.leftFree.trans m.rightFree.symm⟩,m.direct⟩ m.quiet

theorem opposite_children (m : Match s t u w) (h : bothLit s t)
    (hs : positive s = 0) (ht : zeroRows t = 0) :
    allChildren s t = allChildren u w := by
  have ds : zeroRows s ≠ 0 := by
    intro e
    exact active_free m.left e hs
  rcases single_match m h ds ht with ⟨a,b⟩|⟨a,b⟩
  · exact (single_fixed m h a hs ds ht b).recover
  exact (single_fixed (Zero.exchange_right m) h a hs ds ht b).recover.trans (add_comm _ _)

end D7.State
end

-- Original module D7.StateArcInitial
/-!
# Initial coefficients along the positive-child curve

All expansions are exact divisibility statements in K[T]. In particular
the initial coefficient is allowed to vanish. Only terms of orders
zero, two and three occur in the intermediate terminal expressions.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

variable {K : Type} [Field K]

def Starts (n : ℕ) (a : K) (f : K[X]) : Prop := ∃ q, f = X^n * q ∧ eval 0 q = a

def Slot (f : K[X]) (a b c : K) : Prop :=
  ∃ q, f = C a + X^2*C b + X^3*q ∧ eval 0 q = c

variable {a b c u v w : K} {f g : K[X]} {m n : ℕ}

lemma starts_zero (h : eval 0 f = a) : Starts 0 a f := ⟨f,by simp,h⟩

lemma Starts.add (h : Starts n a f) (k : Starts n b g) : Starts n (a+b) (f+g) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := k
  exact ⟨p+q,(mul_add _ _ _).symm,eval_add⟩

lemma Starts.mul (h : Starts n a f) (k : Starts m b g) : Starts (n+m) (a*b) (f*g) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := k
  exact ⟨p*q,by rw [pow_add]; ring,eval_mul⟩

lemma Starts.scale (h : Starts n a f) (k : eval 0 g = b) : Starts n (b*a) (g*f) := by
  simpa only [zero_add] using (starts_zero k).mul h

lemma Starts.eq (h : Starts n a f) (k : Starts n b f) : a=b := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,e,rfl⟩ := k
  exact congrArg (eval 0) (mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) e)

lemma Starts.of_eq (h : Starts n a f) (k : Starts n b g) (e : f=g) : a=b :=
  h.eq (e.symm ▸ k)

lemma starts_prod {ι : Type} (s : Multiset ι)
    (n : ι → ℕ) (a : ι → K) (f : ι → K[X]) (h : ∀ i ∈ s, Starts (n i) (a i) (f i)) :
    Starts (s.map n).sum (s.map a).prod (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero,Multiset.sum_zero,Multiset.prod_zero]
             exact starts_zero eval_one
  | cons i s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons]
    exact (h i (Multiset.mem_cons_self _ _)).mul
      (ih fun j hj => h j (Multiset.mem_cons_of_mem hj))

lemma Slot.eval (h : Slot f a b c) : Polynomial.eval 0 f = a := by
  obtain ⟨q,rfl,_⟩ := h
  simp

lemma Slot.add (h : Slot f a b c) (k : Slot g u v w) :
    Slot (f+g) (a+u) (b+v) (c+w) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := k
  exact ⟨p+q,by rw [map_add,map_add]; ring,eval_add⟩

lemma Slot.mul (h : Slot f a b c) (k : Slot g u v w) :
    Slot (f*g) (a*u) (a*v+b*u) (a*w+c*u) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := k
  refine ⟨C a*q + p*C u + X*(C b+X*p)*(C v+X*q),?_,?_⟩
  · simp only [map_mul,map_add]
    ring
  simp

lemma Slot.cube (h : Slot f 0 0 c) : Starts 3 c f := by
  obtain ⟨p,rfl,k⟩ := h
  exact ⟨p,by simp,k⟩

lemma Slot.vanish (h : Slot f 0 b c) : Starts 1 0 f := by
  obtain ⟨p,rfl,_⟩ := h
  exact ⟨X*C b+X^2*p,by simp; ring,by simp⟩

lemma slot_const (a : K) : Slot (C a) a 0 0 := ⟨0,by simp,eval_zero⟩

lemma slot_one : Slot (1 : K[X]) 1 0 0 := by simpa using slot_const (1:K)

lemma slot_z : Slot (1 + (X:K[X])^3) 1 0 1 := ⟨1,by simp,eval_one⟩

lemma slot_z_pow (i : ℕ) : Slot ((1+(X:K[X])^3)^i) 1 0 (i:K) := by
  induction i with
  | zero => simpa using (slot_one (K:=K))
  | succ i ih => simpa [pow_succ,add_comm] using ih.mul slot_z

end D7.State
end

-- Original module D7.StateArcTerminal
/-!
# A polynomial curve for a moving positive-child root

Take Z = 1 + T³, X = a T³ - 1, V = T - 1 and Y = T² B.
The normalized factors at a terminal are Uᵢ and Wᵢ, respectively.
Including Y in Wᵢ puts the common power T³ on both sides.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

structure Arc (K : Type) where
  a : K
  b : K
  n : K
  z : K

variable {K : Type} [Field K] (r : Arc K)

def Arc.x := C r.a * X^3 - 1
def arcV : K[X] := X-1
def arcZ : K[X] := 1+X^3
def Arc.base := C r.b + X^2*C (r.b*r.n) + X^3*C (r.b*r.z)
def Arc.y := X^2 * r.base
def Arc.g := r.base - C r.a * arcZ

lemma Arc.rule : r.y * (1+arcV) + r.g = arcZ * (1+r.x+r.g) := by
  unfold Arc.y arcV Arc.g arcZ Arc.x
  ring

def Arc.U : ℕ → K[X]
  | 0 => C r.a
  | i+1 => U i * arcZ - 1

def Arc.W : ℕ → K[X]
  | 0 => r.base
  | i+1 => W i * arcZ - X^2 * r.base

def Arc.bias : ℕ → K
  | 0 => 0
  | i+1 => (r.a - (i:K)) + bias i

lemma Arc.U_rule (i : ℕ) : 1+r.x*arcZ^i = X^3 * r.U i := by
  induction i with
  | zero => simp [Arc.x,Arc.U]
  | succ i ih =>
    rw [pow_succ,Arc.U]
    unfold arcZ at *
    linear_combination (1+X^3)*ih

lemma Arc.W_rule (i : ℕ) : r.y * (1 + arcV * arcZ^i) = X^3 * r.W i := by
  induction i with
  | zero => simp [Arc.y,arcV,Arc.W]; ring
  | succ i ih =>
    rw [pow_succ,Arc.W]
    unfold arcZ Arc.y at *
    linear_combination (1+X^3)*ih

lemma Arc.base_slot : Slot r.base r.b (r.b*r.n) (r.b*r.z) := ⟨_,rfl,eval_C⟩

lemma Arc.x_slot : Slot r.x (-1) 0 r.a := ⟨C r.a,by simp [Arc.x]; ring,eval_C⟩

lemma Arc.U_slot (i : ℕ) : Slot (r.U i) (r.a-i) 0 (r.bias i) := by
  induction i with
  | zero => simpa [Arc.U,Arc.bias] using slot_const r.a
  | succ i ih =>
    have h := (ih.mul slot_z).add (slot_const (-1))
    simpa [Arc.U,Arc.bias,arcZ,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using h

lemma Arc.shift_slot : Slot (-(X^2*r.base)) 0 (-r.b) 0 := by
  refine ⟨-X*(C (r.b*r.n)+X*C (r.b*r.z)),?_,by simp⟩
  simp only [Arc.base,map_zero,map_neg]
  ring

lemma Arc.W_slot (i : ℕ) :
    Slot (r.W i) r.b (r.b*(r.n-i)) (r.b*(r.z+i)) := by
  induction i with
  | zero => simpa [Arc.W] using r.base_slot
  | succ i ih =>
    have h := (ih.mul slot_z).add r.shift_slot
    rw [Arc.W,sub_eq_add_neg,Nat.cast_succ,arcZ]
    convert h using 1 <;> ring

def Arc.Urow (c : Row) := (c.map r.U).prod
def Arc.Wrow (c : Row) := (c.map r.W).prod
def Arc.A (c : Row) := (c.map fun i : ℕ => r.a-i).prod
def Arc.E (c : Row) := (c.map fun i : ℕ => r.bias i / (r.a-i)).sum

lemma Arc.Urow_rule (c : Row) :
    terminalProd r.x arcZ c = X^(3*c.card) * r.Urow c := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd,Arc.Urow]
  | cons i c ih =>
    rw [terminalProd,Multiset.map_cons,Multiset.prod_cons,←terminalProd,r.U_rule,ih,
      Multiset.card_cons,Nat.mul_succ,pow_add,Arc.Urow,Arc.Urow,Multiset.map_cons,
      Multiset.prod_cons,←Arc.Urow]
    ring

lemma Arc.Wrow_rule (c : Row) :
    r.y^c.card * terminalProd arcV arcZ c = X^(3*c.card) * r.Wrow c := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd,Arc.Wrow]
  | cons i c ih =>
    rw [terminalProd,Multiset.map_cons,Multiset.prod_cons,←terminalProd,
      Multiset.card_cons,pow_succ,Nat.mul_succ,pow_add,Arc.Wrow,Multiset.map_cons,
      Multiset.prod_cons,←Arc.Wrow]
    rw [mul_comm (1 + arcV * arcZ^i),mul_mul_mul_comm,ih,r.W_rule]
    ring

lemma Arc.Urow_slot (h : ∀ i : ℕ, r.a ≠ i) (c : Row) :
    Slot (r.Urow c) (r.A c) 0 (r.A c*r.E c) := by
  induction c using Multiset.induction_on with
  | empty => simpa [Arc.Urow,Arc.A,Arc.E] using (slot_one (K:=K))
  | cons i c ih =>
    have k := (r.U_slot i).mul ih
    simp only [Arc.Urow,Arc.A,Arc.E,Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons]
    unfold Arc.Urow Arc.A Arc.E at k
    have hn := sub_ne_zero.mpr (h i)
    convert k using 1
    · ring
    field_simp
    ring

lemma Arc.Wrow_slot (c : Row) :
    Slot (r.Wrow c) (r.b^c.card)
      (r.b^c.card * (c.card*r.n - c.sum)) (r.b^c.card * (c.card*r.z + c.sum)) := by
  induction c using Multiset.induction_on with
  | empty => simpa [Arc.Wrow] using (slot_one (K:=K))
  | cons i c ih =>
    have k := (r.W_slot i).mul ih
    simp only [Arc.Wrow,Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,
      Multiset.sum_cons,Nat.cast_add,Nat.cast_succ,pow_succ]
    unfold Arc.Wrow at k
    convert k using 1 <;> ring

end D7.State
end

-- Original module D7.StateArcChild
/-!
# Initial terms of a positive branch

On a row hit by the moving root the left state acquires the factor
a − p z − h. Its right state acquires b instead. On every other row
the right state vanishes at the degree used for the left state.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

variable {K : Type} [Field K] (r : Arc K)

def Arc.hit (c : Row) := r.A c = r.b^c.card
def Arc.depth (c : Row) := if r.hit c then 3 else 0
def Arc.weight (c : Row) := if r.hit c then r.A c else r.A c - r.b^c.card
def Arc.lin (z : K) (p : Tag) := if r.hit p.2 then r.a - p.2.card*z - p.1 else 1
def Arc.flag (p : Tag) := if r.hit p.2 then r.b else 0

def Arc.Tuned (z : K) (c : Row) : Prop :=
  r.hit c → (c.card:K)*r.n = c.sum ∧ (c.card:K)*r.z + c.sum = r.E c + c.card*z

def Arc.factor (w : K[X]) (p : Tag) :=
  r.Urow p.2 + w * arcZ^p.1 * r.Wrow p.2

lemma Arc.lit_rule (w : K[X]) (p : Tag) :
    litTerm r.x arcV r.y arcZ w p = X^(3*p.2.card) * r.factor w p := by
  rw [litTerm,r.Urow_rule,Arc.factor]
  linear_combination w * arcZ^p.1 * r.Wrow_rule p.2

lemma Arc.left_slot {z : K} {p : Tag} (h : ∀ i : ℕ, r.a ≠ i) (k : r.Tuned z p.2)
    (e : r.hit p.2) :
    Slot (r.factor r.x p) 0 0 (r.A p.2*(r.a - p.2.card*z - p.1)) := by
  have m := (r.Urow_slot h p.2).add ((r.x_slot.mul (slot_z_pow p.1)).mul (r.Wrow_slot p.2))
  obtain ⟨k₁,k₂⟩ := k e
  unfold Arc.hit at e
  rw [k₁,k₂,←e] at m
  unfold Arc.factor arcZ
  convert m using 1 <;> ring

lemma Arc.factor_zero (w : K[X]) (hw : eval 0 w = -1) (p : Tag)
    (h : ∀ i : ℕ, r.a ≠ i) :
    eval 0 (r.factor w p) = r.A p.2 - r.b^p.2.card := by
  simp only [Arc.factor,eval_add,eval_mul,eval_pow,hw,
    (r.Urow_slot h _).eval,(r.Wrow_slot _).eval]
  simp [arcZ,sub_eq_add_neg]

lemma Arc.left_start {z : K} (p : Tag) (h : ∀ i : ℕ, r.a ≠ i) (k : r.Tuned z p.2) :
    Starts (r.depth p.2) (r.weight p.2*r.lin z p) (r.factor r.x p) := by
  by_cases e : r.hit p.2
  · simp only [Arc.depth,Arc.weight,Arc.lin,ite_eq_left e]
    exact (r.left_slot h k e).cube
  simp only [Arc.depth,Arc.weight,Arc.lin,ite_eq_right e,mul_one]
  exact starts_zero (r.factor_zero _ r.x_slot.eval _ h)

lemma Arc.right_direct (p : Tag) (h : ∀ i : ℕ, r.a ≠ i) (e : r.hit p.2) :
    Starts 1 (r.A p.2) (r.factor arcV p) := by
  have m := (r.Urow_slot h p.2).add
    (((slot_const (-1:K)).mul (slot_z_pow p.1)).mul (r.Wrow_slot p.2))
  unfold Arc.hit at e
  rw [←e] at m
  simp only [neg_mul,one_mul,add_neg_cancel,map_neg,map_one] at m
  have hv := m.vanish
  have right : Starts 1 (r.A p.2) (X * (arcZ^p.1 * r.Wrow p.2)) := by
    refine ⟨_,by rw [pow_one],?_⟩
    rw [eval_mul,(r.Wrow_slot _).eval,←e]
    simp [arcZ]
  have g := hv.add right
  rw [zero_add] at g
  convert g using 1
  unfold Arc.factor arcV arcZ
  ring

lemma Arc.right_start (p : Tag) (h : ∀ i : ℕ, r.a ≠ i) :
    Starts (r.depth p.2) (r.weight p.2*r.flag p) (r.y*r.factor arcV p) := by
  by_cases e : r.hit p.2
  · simp only [Arc.depth,Arc.weight,Arc.flag,ite_eq_left e]
    have k : Starts 2 r.b r.y := ⟨_,rfl,r.base_slot.eval⟩
    have ht := k.mul (r.right_direct p h e)
    rw [show 2+1=3 from rfl,mul_comm r.b] at ht
    exact ht
  simp only [Arc.depth,Arc.flag,ite_eq_right e,mul_zero]
  exact starts_zero (by simp [Arc.y])

end D7.State
end

-- Original module D7.StateArcSide
/-!
# The two initial coefficients of one side

Absorb one power of Y into each positive child of the selected
centre. This puts the two side contributions at the same order,
with a zero coefficient for a partially filled selected side.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

variable {K : Type} [Field K] (r : Arc K)

def Arc.level (c : Row) := 3*c.card + r.depth c
def Arc.height (s : Side) := 3*(direct s).card + ((unpadded s).map r.level).sum
def Arc.shadow (c : Row) := (r.b-r.a)*(-1)^c.card
def Arc.scale (s : Side) :=
  ((unpadded s).map r.weight).prod * ((zeroRows s).map r.shadow).prod
def Arc.lines (z : K) (s : Side) := ((positive s).map (r.lin z)).prod
def Arc.flags (s : Side) := ((positive s).map r.flag).prod
def Arc.front (z : K) (s : Side) := r.A (direct s) * r.lines z s
def Arc.back (s : Side) := r.b^(direct s).card * r.flags s

lemma Arc.dark_at (k w : K[X]) {c : Row} (hc : 0 < c.card) :
    eval 0 (darkTerm r.x arcV r.y arcZ r.g k w c) = r.shadow c := by
  have hx := r.x_slot.eval
  have hy : eval 0 r.y = 0 := by simp [Arc.y]
  have hz : eval 0 (arcZ : K[X]) = 1 := by simp [arcZ]
  have hs : eval 0 (starProd r.x r.y arcZ c) = (-1)^c.card := by
    simp [starProd,eval_multiset_prod,Multiset.map_map,hx,hy,hz,Multiset.map_const']
  have hn : 3*c.card ≠ 0 := by omega
  rw [darkTerm,r.Urow_rule]
  simp [Arc.shadow,hs,hy,hc.ne',hn,Arc.g,r.base_slot.eval,hz]

lemma Arc.dark_prod (k w : K[X]) (s : Side) :
    eval 0 ((zeroRows s).map (darkTerm r.x arcV r.y arcZ r.g k w)).prod =
      ((zeroRows s).map r.shadow).prod := by
  rw [eval_multiset_prod,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun _ hc =>
    r.dark_at k w (zero_size hc))

lemma Arc.child_front (z : K) (p : Tag) (h : ∀ i : ℕ, r.a ≠ i) (k : r.Tuned z p.2) :
    Starts (r.level p.2) (r.weight p.2 * r.lin z p) (litTerm r.x arcV r.y arcZ r.x p) := by
  rw [r.lit_rule]
  have f : Starts (3*p.2.card) (1:K) (X^(3*p.2.card)) := ⟨1,by simp,eval_one⟩
  simpa only [one_mul,Arc.level] using f.mul (r.left_start p h k)

lemma Arc.child_back (p : Tag) (h : ∀ i : ℕ, r.a ≠ i) :
    Starts (r.level p.2) (r.weight p.2 * r.flag p) (r.y*litTerm r.x arcV r.y arcZ arcV p) := by
  rw [r.lit_rule,mul_left_comm]
  have f : Starts (3*p.2.card) (1:K) (X^(3*p.2.card)) := ⟨1,by simp,eval_one⟩
  simpa only [one_mul,Arc.level] using f.mul (r.right_start p h)

lemma Arc.front_start (z : K) (s : Side) (h : ∀ i : ℕ, r.a ≠ i)
    (k : ∀ p ∈ positive s, r.Tuned z p.2) :
    Starts (r.height s) (r.scale s*r.front z s) (leftState r.x arcV r.y arcZ r.g s) := by
  have d : Starts (3*(direct s).card) (r.A (direct s)) (terminalProd r.x arcZ (direct s)) :=
    ⟨_,r.Urow_rule _,(r.Urow_slot h _).eval⟩
  have a := starts_prod (positive s) (fun p => r.level p.2)
    (fun p => r.weight p.2 * r.lin z p) (litTerm r.x arcV r.y arcZ r.x)
    (fun p hp => r.child_front z p h (k p hp))
  rw [Multiset.prod_map_mul] at a
  have e := (d.mul a).mul (starts_zero (r.dark_prod 1 r.x s))
  rw [add_zero] at e
  simp only [Arc.height,Arc.scale,Arc.front,Arc.lines,unpadded,Multiset.map_map,
    Function.comp_def,leftState,ordinaryTerm]
  convert e using 1
  ring

lemma Arc.back_start (s : Side) (h : ∀ i : ℕ, r.a ≠ i) :
    Starts (r.height s) (r.scale s*r.back s) (rightState r.x arcV r.y arcZ r.g s) := by
  have d : Starts (3*(direct s).card) (r.b^(direct s).card)
      (r.y^(direct s).card*terminalProd arcV arcZ (direct s)) :=
    ⟨_,r.Wrow_rule _,(r.Wrow_slot _).eval⟩
  have a := starts_prod (positive s) (fun p => r.level p.2)
    (fun p => r.weight p.2 * r.flag p) (fun p => r.y*litTerm r.x arcV r.y arcZ arcV p)
    (fun p _ => r.child_back p h)
  rw [Multiset.prod_map_mul,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate] at a
  have e := ((d.mul a).mul (starts_zero (r.dark_prod r.y arcV s))).scale
    (show eval 0 (arcZ^Trunk.leaves s : K[X]) = 1 by simp [arcZ])
  rw [add_zero,one_mul] at e
  simp only [Arc.height,Arc.scale,Arc.back,Arc.flags,unpadded,Multiset.map_map,
    Function.comp_def,rightState,ordinaryTerm,effective,pow_add]
  convert e using 1 <;> ring

end D7.State
end

-- Original module D7.StateArcJoin
/-!
# Extracting the moving-root product from the cut table

The zero rows and the positive rows outside the moving root contribute
only common nonzero factors. The ordinary cut table therefore determines
the product of the two normalized linear-factor expressions.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {K : Type} [Field K] (r : Arc K)

def Arc.test (z : K) (s : Side) := r.lines z s - r.back s / r.A (direct s)
def Arc.common (s : Side) := r.scale s * r.A (direct s)
def Arc.total (s t : Side) :=
  scaledCore (n:=2) r.x arcV r.y arcZ r.g s t

structure Arc.Ready (z : K) : Prop where
  away : ∀ i : ℕ, r.a ≠ i
  distinct : r.b ≠ r.a
  root : r.b ≠ 0
  tune : ∀ c : Row, r.Tuned z c

variable {s t u w : Side} {z : K}

lemma Arc.A_nonzero (h : ∀ i : ℕ, r.a ≠ i) (c : Row) : r.A c ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro e
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp e
  exact sub_ne_zero.mpr (h i) hi

lemma Arc.common_nonzero (h : r.Ready z) (s : Side) : r.common s ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (r.A_nonzero h.away _)
  · apply Multiset.prod_ne_zero
    intro e
    obtain ⟨c,_,hc⟩ := Multiset.mem_map.mp e
    unfold Arc.weight at hc
    split at hc
    · exact r.A_nonzero h.away c hc
    next he => exact he (sub_eq_zero.mp hc)
  apply Multiset.prod_ne_zero
  intro e
  obtain ⟨c,_,hc⟩ := Multiset.mem_map.mp e
  exact mul_ne_zero (sub_ne_zero.mpr h.distinct) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc

lemma Arc.side_start (h : r.Ready z) (s : Side) (w : K[X]) (hw : eval 0 w = -1) :
    Starts (r.height s) (r.common s * r.test z s)
      (leftState r.x arcV r.y arcZ r.g s + w*rightState r.x arcV r.y arcZ r.g s) := by
  have f := (r.front_start z s h.away (fun p _ => h.tune p.2)).add
    ((r.back_start s h.away).scale hw)
  unfold Arc.common Arc.test
  unfold Arc.front at f
  have hn := r.A_nonzero h.away (direct s)
  convert f using 1
  field_simp
  ring

lemma Arc.total_start (h : r.Ready z) (e : bothLit s t) :
    Starts (2+(r.height s+r.height t)) (r.b*(r.common s*r.common t)*(r.test z s*r.test z t))
      (r.total s t) := by
  rw [Arc.total,positive_centres _ _ _ _ _ e.1 e.2,twoJoin]
  have l := r.front_start z s h.away (fun p _ => h.tune p.2)
  have k := (r.back_start s h.away).scale r.x_slot.eval
  have m := (l.mul (r.side_start h t r.x r.x_slot.eval)).add
    (k.mul (r.side_start h t arcV (by simp [arcV])))
  have a : Starts 2 r.b r.y := ⟨_,rfl,r.base_slot.eval⟩
  have eq : r.scale s * r.front z s + -1*(r.scale s*r.back s) =
      r.common s * r.test z s :=
    (l.add k).eq (r.side_start h s r.x r.x_slot.eval)
  have g := a.mul m
  rw [←add_mul,eq] at g
  convert g using 1
  ring

lemma Arc.common_pair (d : directPair s t = directPair u w)
    (p : unpadded s + unpadded t = unpadded u + unpadded w)
    (q : zeroRows s + zeroRows t = zeroRows u + zeroRows w) :
    r.height s+r.height t = r.height u+r.height w ∧
      r.common s*r.common t = r.common u*r.common w := by
  have e := congrArg (fun l => (l.map Multiset.card).sum) d
  have f := congrArg (fun l => (l.map r.A).prod) d
  have g := congrArg (fun l => (l.map r.level).sum) p
  have k := congrArg (fun l => (l.map r.weight).prod) p
  have a := congrArg (fun l => (l.map r.shadow).prod) q
  simp only [directPair,Multiset.map_add,Multiset.map_singleton,Multiset.sum_add,
    Multiset.sum_singleton,Multiset.prod_add,Multiset.prod_singleton] at e f g k a
  constructor
  · unfold Arc.height
    omega
  unfold Arc.common
  rw [mul_mul_mul_comm (r.scale s),mul_mul_mul_comm (r.scale u),f]
  unfold Arc.scale
  rw [mul_mul_mul_comm ((unpadded s).map r.weight).prod,
    mul_mul_mul_comm ((unpadded u).map r.weight).prod,k,a]

theorem Arc.compare (h : r.Ready z) (m : Match s t u w) (e : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t) :
    r.test z s*r.test z t = r.test z u*r.test z w := by
  obtain ⟨a,b⟩ := regular_lists m e hs ht
  obtain ⟨i,j⟩ := r.common_pair a b (regular_zero_rows m e hs ht)
  have g := r.total_start h e
  rw [i,j] at g
  have k := g.of_eq (r.total_start h ((recognize m).mp e)) (m.core _ _ _ _ _ r.rule)
  exact mul_left_cancel₀ (mul_ne_zero h.root (mul_ne_zero
    (r.common_nonzero h _) (r.common_nonzero h _))) k

end D7.State
end

-- Original module D7.StateArcGeneric
/-!
# Choosing a generic root

Use an algebraic closure of the rational function field in a. An
arbitrary root of b^p = ∏(a−ℓ) suffices. Any row hit by this root
must be proportional to the target, by unique recovery of the monic
terminal polynomial. This also calibrates the two correction terms.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

variable {K : Type} [Field K] {r : Arc K} {c d : Row}

def Arc.Generic (r : Arc K) : Prop :=
  ∃ f : Uni →+* K, Function.Injective f ∧ f X = r.a

lemma Arc.lift_row {f : Uni →+* K} (hf : f X = r.a) (c : Row) :
    f (terminalPolynomial c) = r.A c := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalPolynomial,Arc.A]
  | cons i c ih =>
    rw [terminalPolynomial,Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,
      ←terminalPolynomial,D7.HomRules.map_mul,ih,D7.HomRules.map_sub,hf,
      show (C (i:ℚ) : Uni) = i from map_natCast C _,map_natCast,
      Arc.A,Arc.A,Multiset.map_cons,Multiset.prod_cons]

lemma Arc.Generic.away (h : r.Generic) (i : ℕ) : r.a ≠ i := by
  obtain ⟨f,hf,he⟩ := h
  rw [←he,←map_natCast f i]
  intro e
  apply X_ne_C (i:ℚ)
  rw [map_natCast]
  exact hf e

lemma Arc.Generic.inj (h : r.Generic) : Function.Injective r.A := by
  obtain ⟨f,hf,he⟩ := h
  intro c d h
  rw [←Arc.lift_row he,←Arc.lift_row he] at h
  exact terminal_injective (hf h)

lemma Arc.row_pow (r : Arc K) (c : Row) (n : ℕ) : r.A (n • c) = r.A c ^ n := by
  rw [Arc.A,Multiset.map_nsmul,Multiset.prod_nsmul]
  rfl

lemma Arc.Generic.ratio (h : r.Generic) (hc : r.hit c) (hd : r.hit d) :
    d.card • c = c.card • d := by
  apply h.inj
  unfold Arc.hit at *
  rw [r.row_pow,r.row_pow,hc,hd,←pow_mul,←pow_mul,mul_comm]

lemma Arc.Generic.distinct (h : r.Generic) (hc : validRow c) (e : r.hit c) : r.b ≠ r.a := by
  intro eq
  have hz : r.hit {0} := by simp [Arc.hit,Arc.A,eq]
  have hh := h.ratio hz e
  rw [Multiset.card_singleton,one_smul] at hh
  have k : 0 ∈ c := by
    rw [←hh]
    apply Multiset.count_pos.mp
    rw [Multiset.count_nsmul]
    simpa using hc.1
  exact lt_irrefl _ (hc.2 _ k)

def Arc.cal (r : Arc K) (c : Row) (z : K) : Arc K :=
  ⟨r.a, r.b, c.sum / (c.card:K), (r.E c - c.sum) / (c.card:K) + z⟩

lemma Arc.cal_bias (r : Arc K) (c : Row) (z : K) : (r.cal c z).bias = r.bias := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => simp only [Arc.bias,ih]; rfl

lemma Arc.cal_E (r : Arc K) (c : Row) (z : K) (d : Row) :
    (r.cal c z).E d = r.E d := by
  rw [Arc.E,r.cal_bias]
  rfl

lemma Arc.Generic.ready [CharZero K] (h : r.Generic) (hc : validRow c)
    (e : r.hit c) (z : K) : (r.cal c z).Ready z := by
  have hn : (c.card:K) ≠ 0 := Nat.cast_ne_zero.mpr hc.1.ne'
  have hb : r.b ≠ 0 := by
    intro hb
    apply r.A_nonzero h.away c
    rw [show r.A c = _ from e,hb,zero_pow hc.1.ne']
  refine ⟨h.away,h.distinct hc e,hb,fun d hd => ?_⟩
  have p := h.ratio e hd
  have a := congrArg Multiset.sum p
  rw [Multiset.sum_nsmul,Multiset.sum_nsmul,smul_eq_mul,smul_eq_mul] at a
  have b := congrArg r.E p
  simp only [Arc.E,Multiset.map_nsmul,Multiset.sum_nsmul,nsmul_eq_mul] at b
  have ha : (d.card:K)*c.sum = c.card*(d.sum:K) := by exact_mod_cast a
  have hb' : (d.card:K)*r.E c = c.card*r.E d := b
  rw [r.cal_E]
  simp only [Arc.cal]
  constructor
  · field_simp
    linear_combination ha
  field_simp
  linear_combination hb' - ha

abbrev MovingField := AlgebraicClosure (FractionRing Uni)

theorem moving_root (hc : validRow c) :
    ∃ r : Arc MovingField, r.Generic ∧ r.hit c := by
  let f := (algebraMap (FractionRing Uni) MovingField).comp
    (algebraMap Uni (FractionRing Uni))
  have hf : Function.Injective f :=
    (algebraMap (FractionRing Uni) MovingField).injective.comp
      (IsFractionRing.injective Uni (FractionRing Uni))
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (f (terminalPolynomial c)) hc.1
  refine ⟨⟨f X,b,0,0⟩,⟨f,hf,rfl⟩,?_⟩
  unfold Arc.hit
  rw [←Arc.lift_row (f:=f) rfl]
  exact hb.symm

end D7.State
end
