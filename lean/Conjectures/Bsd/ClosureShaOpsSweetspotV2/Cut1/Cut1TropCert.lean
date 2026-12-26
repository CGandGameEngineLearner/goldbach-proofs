import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Cut1.Cut1TropBasic

/- Adapted from openai/math, OAI.NumberTheory.RankCircuits.Trop.{Basic,Pack,LinearCert,MagCert,Steps,Operations,Expand}
   at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section

namespace Conjectures.Bsd.ShaAvArenaV2.Growth
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x y z w g g' : K}
namespace Grow

/-- The scale is moderate relative to itself. -/
theorem scale_self (g : K) : Grow g (scale g) 1 :=
  ⟨1, by rw [abs_of_pos (scale_pos g), pow_one, abs_one, mul_one]; exact le_refl _⟩

theorem mono_scale (h : Grow g x y) (hs : Grow g' (scale g) 1) : Grow g' x y := by
  obtain ⟨n, hn⟩ := h
  have : |x| ≤ |scale g ^ n * y| := by
    rwa [abs_mul, abs_of_pos (pow_pos (scale_pos g) n)]
  exact (of_abs_le this).trans (by simpa using (hs.pow n).mul (refl y))

theorem weaken (h : Grow 2 x y) : Grow g x y :=
  h.mono_scale (by
    have : |scale 2| ≤ |scale g| := by
      rw [abs_of_pos (scale_pos _), abs_of_pos (scale_pos _)]
      simp [scale]
    exact (of_abs_le this).trans (scale_self g))

theorem add_of_abs_le (h : |x| ≤ |y|) : Grow g (x+y) y := by
  refine ⟨1, ?_⟩; rw [pow_one]
  apply (abs_add_le x y).trans
  apply (add_le_add_left h _).trans
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (two_le_scale g) (abs_nonneg y)

theorem add (h : Grow g x z) (h' : Grow g y z) : Grow g (x+y) z := by
  rcases le_total |x| |y| with e | e
  · exact (add_of_abs_le e).trans h'
  · rw [add_comm]; exact (add_of_abs_le e).trans h

theorem nsmul (x : K) (n : ℕ) : Grow g (n • x) x := by
  induction n with
  | zero => simpa using (zero (g := g) x)
  | succ n ih => simpa only [succ_nsmul] using ih.add rfl

end Grow

omit [IsStrictOrderedRing K] in
theorem Much.abs_lt (h : Much g x y) : |x| < |y| := lt_of_not_ge fun e => h (.of_abs_le e)

omit [IsStrictOrderedRing K] in
theorem Much.grow (h : Much g x y) : Grow g x y := .of_abs_le h.abs_lt.le

theorem Much.nonzero (h : Much g x y) : y ≠ 0 := fun e => h (e ▸ Grow.zero x)

theorem Grow.trans_much (h : Grow g x y) (h' : Much g y z) : Much g x z :=
  fun e => h' (e.trans h)

theorem Much.trans_grow (h : Much g x y) (h' : Grow g y z) : Much g x z :=
  fun e => h (h'.trans e)

theorem Much.trans (h : Much g x y) (h' : Much g y z) : Much g x z := h.trans_grow h'.grow

theorem Much.add (h : Much g x z) (h' : Much g y z) : Much g (x+y) z := by
  rcases le_total |x| |y| with e | e
  · exact (Grow.add_of_abs_le e).trans_much h'
  · rw [add_comm]; exact (Grow.add_of_abs_le e).trans_much h

end Conjectures.Bsd.ShaAvArenaV2.Growth

namespace Conjectures.Bsd.ShaAvArenaV2.Tropic

open Conjectures.Bsd.ShaAvArenaV2.Growth

structure Pack where
  mass : Nat
  pos : Nat
  neg : Nat

namespace Pack

-- Use primitives directly: certificate evaluations occur frequently.
def plus (x y : Pack) : Pack :=
  ⟨Nat.add x.mass y.mass, Nat.add x.pos y.pos, Nat.add x.neg y.neg⟩

def swap (x : Pack) : Pack := ⟨x.mass, x.neg, x.pos⟩

def times (x : Pack) (n : Nat) : Pack :=
  ⟨Nat.mul n x.mass, Nat.mul n x.pos, Nat.mul n x.neg⟩

def zero : Pack := ⟨0,0,0⟩

def spot (w : Nat) : Pack := ⟨1,w,0⟩

def check (base : Nat) (x : Pack) : Bool :=
  Nat.beq x.pos x.neg && !(Nat.ble base x.mass)

end Pack

section
variable {A : Type*} [AddCommGroup A]

inductive Decode (b : Nat) : (Nat → A) → Pack → A → Prop
  | nil (env) : Decode b env Pack.zero 0
  | cons (env : Nat → A) (p n : Nat) {t x}
      (next : Decode b (fun i => env (i+1)) t x) :
      Decode b env ⟨p+n+t.mass, p+b*t.pos, n+b*t.neg⟩
        (p • env 0 - n • env 0 + x)

variable {b : Nat} {f : Nat → A} {c d : Pack} {x y : A}

theorem Decode.plus (hx : Decode b f c x) (hy : Decode b f d y) :
    Decode b f (c.plus d) (x+y) := by
  change Decode b f ⟨c.mass+d.mass, c.pos+d.pos, c.neg+d.neg⟩ (x+y)
  induction hx generalizing d y with
  | nil =>
    rw [zero_add]
    simpa only [Pack.zero, zero_add] using hy
  | cons env p n next ih =>
    cases hy with
    | nil => rw [add_zero]; exact .cons env p n next
    | cons _ q m next' =>
      simpa only [mul_add, add_nsmul, sub_eq_add_neg, neg_add_rev, add_assoc, add_comm, add_left_comm]
        using Decode.cons env (p+q) (n+m) (ih next')

theorem Decode.swap (hx : Decode b f c x) : Decode b f c.swap (-x) := by
  change Decode b f ⟨c.mass, c.neg, c.pos⟩ (-x)
  induction hx with
  | nil => rw [neg_zero]; exact .nil _
  | cons env p n _ ih =>
    simpa only [neg_add_rev, neg_sub, add_comm] using Decode.cons env n p ih

theorem Decode.times (hx : Decode b f c x) (n : Nat) :
    Decode b f (c.times n) (n • x) := by
  change Decode b f ⟨n*c.mass, n*c.pos, n*c.neg⟩ (n • x)
  induction n with
  | zero =>
    rw [zero_mul, zero_mul, zero_mul, zero_nsmul]
    exact .nil _
  | succ n ih =>
    rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, succ_nsmul]
    exact ih.plus hx

theorem Decode.spot (i : Nat) : Decode b f (.spot (b^i)) (f i) := by
  induction i generalizing f with
  | zero =>
    simpa [one_nsmul, Pack.spot, Pack.zero] using Decode.cons f 1 0 (.nil (b := b) _)
  | succ i ih =>
    simpa [Pack.spot, pow_succ'] using Decode.cons f 0 0 ih

theorem Decode.eq_zero (hx : Decode b f c x) (h : c.check b = true) : x = 0 := by
  have hp : c.pos = c.neg := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp h).1
  have hm : c.mass < b := by
    apply Nat.lt_of_not_ge
    rw [ge_iff_le, ← Nat.ble_eq]
    intro e
    have := (Bool.and_eq_true _ _ |>.mp h).2
    rw [e] at this; contradiction
  clear h
  induction hx with
  | nil => rfl
  | @cons env p n t z _ ih =>
    change p+n+t.mass < b at hm
    change p + b*t.pos = n + b*t.neg at hp
    have e := congrArg (· % b) hp
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show p < b by omega), Nat.mod_eq_of_lt (show n < b by omega)] at e
    subst n
    rw [sub_self, zero_add]
    exact ih (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel hp)) (by omega)

end

/-- Bundle algebraic assumptions since certificates are instanced many times. -/
structure Kit where
  K : Type*
  [field : Field K]
  [order : LinearOrder K]
  [strict : IsStrictOrderedRing K]

scoped instance (k : Kit) : Field k.K := k.field
scoped instance (k : Kit) : LinearOrder k.K := k.order
scoped instance (k : Kit) : IsStrictOrderedRing k.K := k.strict

structure Basis (k : Kit) where
  base : Nat
  env : Nat → k.K

variable (k : Kit) (b : Basis k)

/-- Branch used to build envs cheaply evaluable by definitional reduction. -/
def fork (cut : Nat) (l r : Nat → k.K) (i : Nat) : k.K :=
  cond (Nat.ble i cut) (l i) (r i)

def Spot (c : Pack) (x : k.K) : Prop :=
  ∃ i, c = Pack.spot (b.base^i) ∧ b.env i = x

-- Reconstruction supplies proof `b.env i = x` by reflexivity.
theorem spot_intro (i : Nat) (x : k.K) (q : Nat)
    (hx : b.env i = x) (hq : q = b.base) : Spot k b (.spot (Nat.pow q i)) x :=
  ⟨i, by rw [hq]; rfl, hx⟩

def Checked (c : Pack) : Prop := c.check b.base = true

theorem checked (c : Pack) (q : Nat) (hq : q = b.base) (hc : c.check q = true) :
    Checked k b c := by subst q; exact hc

end Conjectures.Bsd.ShaAvArenaV2.Tropic

namespace Conjectures.Bsd.ShaAvArenaV2.Tropic

open Conjectures.Bsd.ShaAvArenaV2.Growth

variable (k : Kit)

/-- In signed mode: x has indicated sign (false = nonnegative). Else x vanishes. -/
def Good (signed minus : Bool) (x : k.K) : Prop :=
  cond signed (cond minus (x ≤ 0) (0 ≤ x)) (x = 0)

def Cmp (g x y : k.K) : Prop := Grow g x y

/-- Atom used in linear case splits (signed case). -/
def Promo (minus : Bool) (t x : k.K) : Prop := (Grow 2 t x) ∧ ¬ Good k true minus x

namespace Lin

variable (b : Basis k)

/-- Certifies an exact linear relation. -/
def Zero (c : Pack) : Prop := Decode b.base b.env c 0

private theorem atSpot {c : Pack} {x : k.K} (h : Spot k b c x) :
    Decode b.base b.env c x := by
  rcases h with ⟨i,rfl,rfl⟩
  exact Decode.spot _

theorem rz (x : k.K) (c : Pack) (h : Spot k b c x) (hx : x = 0) : Zero k b c := by
  subst x; exact atSpot k b h

theorem req (x : k.K) (c : Pack) (hx : Spot k b c x) (y : k.K) (d : Pack)
    (hy : Spot k b d y) (e : x = y) : Zero k b (c.plus d.swap) := by
  simpa only [Zero, e, add_neg_cancel] using (atSpot k b hx).plus (atSpot k b hy).swap

theorem radd (x : k.K) (c : Pack) (hx : Spot k b c x) (y : k.K) (d : Pack)
    (hy : Spot k b d y) (z : k.K) (f : Pack) (hz : Spot k b f z) (e : x+y = z) :
    Zero k b ((c.plus d).plus f.swap) := by
  simpa only [Zero, e, add_neg_cancel]
    using ((atSpot k b hx).plus (atSpot k b hy)).plus (atSpot k b hz).swap

theorem rscale (x : k.K) (c : Pack) (hx : Spot k b c x) (y : k.K) (d : Pack)
    (hy : Spot k b d y) (n m : Nat) (e : n • x = m • y) :
    Zero k b ((c.times n).plus (d.times m).swap) := by
  simpa only [Zero, e, add_neg_cancel]
    using ((atSpot k b hx).times n).plus ((atSpot k b hy).times m).swap

theorem rzNeg (c : Pack) (h : Zero k b c) : Zero k b c.swap := by
  simpa only [Zero, neg_zero] using Decode.swap h

theorem rzTimes (c : Pack) (h : Zero k b c) (n : Nat) : Zero k b (c.times n) := by
  simpa [Zero] using Decode.times h n

theorem rzPlus (c : Pack) (h : Zero k b c) (d : Pack) (g : Zero k b d) :
    Zero k b (c.plus d) := by
  simpa only [Zero, add_zero] using Decode.plus h g

variable (signed : Bool) (t : k.K)

/-- Nonnegative (resp zero), modulo o(t). -/
def Ok (x : k.K) : Prop := Good k signed false x ∨ Much 2 x t

def NN (c : Pack) : Prop := ∃ x : k.K, Decode b.base b.env c x ∧ Ok k signed t x

theorem ofZero (c : Pack) (h : Zero k b c) : NN k b signed t c :=
  ⟨0,h,Or.inl (by cases signed <;> simp [Good])⟩

private theorem mixed {x y : k.K} (hx : Good k signed false x) (hy : Much 2 y t) :
    Ok k signed t (x+y) := by
  cases signed with
  | false =>
    change x = 0 at hx
    rw [hx, zero_add]
    exact Or.inr hy
  | true =>
    change 0 ≤ x at hx
    rcases le_total 0 (x+y) with h | h
    · exact Or.inl h
    · have : |x+y| ≤ |y| := by
        rw [abs_of_nonpos h]
        exact (neg_le_neg (le_add_of_nonneg_left hx)).trans (neg_le_abs _)
      exact Or.inr ((Grow.of_abs_le this).trans_much hy)

theorem plus (c : Pack) (h : NN k b signed t c) (d : Pack) (g : NN k b signed t d) :
    NN k b signed t (c.plus d) := by
  obtain ⟨x,ex,hx⟩ := h
  obtain ⟨y,ey,hy⟩ := g
  refine ⟨x+y,ex.plus ey,?_⟩
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · left
    cases signed with
    | false =>
      change x = 0 at hx; change y = 0 at hy
      show x+y = 0; rw [hx, hy, add_zero]
    | true => exact add_nonneg hx hy
  · exact mixed k signed t hx hy
  · rw [add_comm]
    exact mixed k signed t hy hx
  · exact Or.inr (hx.add hy)

theorem times (c : Pack) (h : NN k b signed t c) (n : Nat) :
    NN k b signed t (c.times n) := by
  obtain ⟨x,e,hx⟩ := h
  refine ⟨n • x,e.times n,?_⟩
  rcases hx with hx | hx
  · left
    cases signed with
    | false =>
      change x = 0 at hx
      show n • x = 0; simp [hx]
    | true =>
      show 0 ≤ n • x; rw [nsmul_eq_mul]
      exact mul_nonneg (Nat.cast_nonneg _) hx
  · exact Or.inr ((Grow.nsmul x n).trans_much hx)

variable (minus : Bool)

private theorem good_iff (x : k.K) :
    Good k signed minus x ↔ Good k signed false (cond minus (-x) x) := by
  cases signed <;> cases minus <;> simp [Good]

private theorem ofSpot (x : k.K) (c : Pack) (h : Spot k b c x) :
    Decode b.base b.env (cond minus c.swap c) (cond minus (-x) x) := by
  cases minus with
  | false => exact atSpot k b h
  | true => exact (atSpot k b h).swap

theorem ofGood (x : k.K) (c : Pack) (h : Spot k b c x) (hx : Good k signed minus x) :
    NN k b signed t (cond minus c.swap c) :=
  ⟨_,ofSpot k b minus x c h,Or.inl ((good_iff k signed minus x).mp hx)⟩

theorem ofSmall (x : k.K) (c : Pack) (h : Spot k b c x) (hx : ¬ Cmp k 2 t x) :
    NN k b signed t (cond minus c.swap c) := by
  have g : Grow 2 (cond minus (-x) x) x := Grow.of_abs_le (by cases minus <;> simp)
  exact ⟨_,ofSpot k b minus x c h,Or.inr (g.trans_much hx)⟩

theorem ofNotPromo (x : k.K) (c : Pack) (h : Spot k b c x) (hx : ¬ Promo k minus t x) :
    NN k b true t (cond minus c.swap c) := by
  by_cases g : Good k true minus x
  · exact ofGood k b true t minus x c h g
  · exact ofSmall k b true t minus x c h (fun e => hx ⟨e,g⟩)

private theorem ok_elim (n : Nat) (hx : ¬ Good k signed minus t) :
    ¬ Ok k signed t ((n+1) • cond minus (-t) t) := by
  let x := cond minus (-t) t
  have h : ¬ Good k signed false x := (good_iff k signed minus t).not.mp hx
  have c : (1 : k.K) ≤ ((n+1 : Nat) : k.K) := by simp
  have p := zero_lt_one.trans_le c
  show ¬ Ok k signed t ((n+1) • x)
  rw [nsmul_eq_mul]
  intro g
  rcases g with g | g
  · apply h
    cases signed with
    | false => exact (mul_eq_zero.mp g).resolve_left p.ne'
    | true => exact nonneg_of_mul_nonneg_right g p
  · apply g
    apply Grow.of_abs_le
    have : |t| = |x| := by cases minus <;> simp [x]
    rw [this, abs_mul, abs_of_pos p]
    exact le_mul_of_one_le_left (abs_nonneg x) c

-- Here minus labels the term certified NN (opposite of the target
-- coefficient sign in the conflict equation).
theorem finish (c : Pack) (h : Spot k b c t)
    (d : Pack) (g : NN k b signed t d) (n : Nat)
    (check : Checked k b (d.plus (((cond minus c.swap c).times (n+1)).swap)))
    (hx : ¬ Good k signed minus t) : False := by
  obtain ⟨x,e,good⟩ := g
  have z := (e.plus (((ofSpot k b minus t c h).times (n+1)).swap)).eq_zero check
  rw [← sub_eq_add_neg, sub_eq_zero] at z
  exact ok_elim k signed t minus n hx (z ▸ good)

end Lin
end Conjectures.Bsd.ShaAvArenaV2.Tropic

namespace Conjectures.Bsd.ShaAvArenaV2.Tropic.Mag

open Conjectures.Bsd.ShaAvArenaV2.Growth

variable {K : Type*} [Field K]

-- To share coordinates with linear certificates, assign a default unit to zero.
def unitOf (x : K) : Kˣ := by
  classical
  exact if h : x = 0 then 1 else Units.mk0 x h

private theorem unitOf_val {x : K} (h : x ≠ 0) : (unitOf x : K) = x := by
  rw [unitOf, dite_eq_right h]
  rfl

variable (k : Kit)

/-- g is a scale modulo G. -/
def Mark (G g : k.K) : Prop := Grow G (scale g) 1

def join (g h : k.K) : k.K := if scale g ≤ scale h then h else g

theorem rootMark (G : k.K) : Mark k G G := Grow.scale_self _

theorem twoMark (G : k.K) : Mark k G 2 := (Grow.scale_self 2).weaken

private theorem viaLe {G g h : k.K} (m : Mark k G h) (l : scale g ≤ scale h) :
    Mark k G g :=
  (Grow.of_abs_le (by simpa only [abs_of_pos (scale_pos (K := k.K) _)] using l)).trans m

theorem leftMark (G g h : k.K) (m : Mark k G (join k g h)) : Mark k G g := by
  apply viaLe k m
  unfold join; split
  · assumption
  · exact le_rfl

theorem rightMark (G g h : k.K) (m : Mark k G (join k g h)) : Mark k G h := by
  apply viaLe k m
  unfold join; split
  · exact le_rfl
  · exact le_of_not_ge ‹_›

/-- g cannot be the maximal contender G. -/
def Out (G g : k.K) : Prop := g ≠ G

theorem joinOut (G g h : k.K) (l : Out k G g) (r : Out k G h) : Out k G (join k g h) := by
  unfold join; split <;> assumption

theorem finish (G : k.K) (p : Out k G G) : False := p rfl

variable (b : Basis k)

def Val (c : Pack) (x : k.K) : Prop :=
  ∃ u : k.Kˣ, (u : k.K) = x ∧
    Decode b.base (fun i => Additive.ofMul (unitOf (b.env i))) c (Additive.ofMul u)

section
variable {c d : Pack} {x y : k.K}

private theorem spotVal (h : Spot k b c x) (nz : x ≠ 0) : Val k b c x := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact ⟨_,unitOf_val nz,Decode.spot _⟩

variable {k b}

private theorem Val.one : Val k b Pack.zero 1 := ⟨1,rfl,.nil _⟩

private theorem Val.mul (p : Val k b c x) (q : Val k b d y) :
    Val k b (c.plus d) (x*y) := by
  obtain ⟨u,rfl,h⟩ := p; obtain ⟨v,rfl,g⟩ := q
  exact ⟨u*v,rfl,h.plus g⟩

private theorem Val.inv (p : Val k b c x) : Val k b c.swap x⁻¹ := by
  obtain ⟨u,rfl,h⟩ := p
  exact ⟨u⁻¹,Units.val_inv_eq_inv_val _,h.swap⟩

private theorem Val.pow (p : Val k b c x) (n : Nat) : Val k b (c.times n) (x^n) := by
  obtain ⟨u,rfl,h⟩ := p
  exact ⟨u^n,Units.val_pow_eq_pow_val _ _,h.times n⟩

private theorem Val.eq_one (p : Val k b c x) (check : Checked k b c) : x = 1 := by
  obtain ⟨u,rfl,h⟩ := p
  have : u = 1 := Additive.ofMul.injective (h.eq_zero check)
  rw [this]; rfl

end

-- Exact monomial equalities.
def UnitEq (c : Pack) : Prop := Val k b c 1

theorem ofOne (c : Pack) (h : Spot k b c 1) : UnitEq k b c :=
  spotVal k b h one_ne_zero

theorem ofMul (x : k.K) (c : Pack) (hx : Spot k b c x)
    (y : k.K) (d : Pack) (hy : Spot k b d y)
    (z : k.K) (e : Pack) (hz : Spot k b e z) (h : x*y = z) (nz : z ≠ 0) :
    UnitEq k b ((c.plus d).plus e.swap) := by
  subst z
  obtain ⟨xn,yn⟩ := mul_ne_zero_iff.mp nz
  simpa only [UnitEq, mul_inv_cancel₀ nz]
    using ((spotVal k b hx xn).mul (spotVal k b hy yn)).mul (spotVal k b hz nz).inv

theorem ofInv (x : k.K) (c : Pack) (hx : Spot k b c x)
    (y : k.K) (d : Pack) (hy : Spot k b d y) (h : x⁻¹ = y) (nz : x ≠ 0) :
    UnitEq k b (c.plus d) := by
  subst y
  simpa only [UnitEq, mul_inv_cancel₀ nz]
    using (spotVal k b hx nz).mul (spotVal k b hy (inv_ne_zero nz))

theorem ofPow (x : k.K) (c : Pack) (hx : Spot k b c x)
    (y : k.K) (d : Pack) (hy : Spot k b d y) (n : Nat) (h : x^n = y) (nz : x ≠ 0) :
    UnitEq k b ((c.times n).plus d.swap) := by
  subst y
  have ny := pow_ne_zero n nz
  simpa only [UnitEq, mul_inv_cancel₀ ny]
    using ((spotVal k b hx nz).pow n).mul (spotVal k b hy ny).inv

theorem negUnit (c : Pack) (h : UnitEq k b c) : UnitEq k b c.swap := by
  simpa only [UnitEq, inv_one] using Val.inv h

variable (G : k.K)

/-- Lower bounded valuation mod G (logs, sign convention large positive). -/
def LB (c : Pack) : Prop := ∃ x : k.K, Val k b c x ∧ Grow G 1 x

theorem ofUnit (c : Pack) (h : UnitEq k b c) : LB k b G c :=
  ⟨_,h,.rfl⟩

theorem zero : LB k b G Pack.zero := ofUnit k b G _ Val.one

theorem plus (c : Pack) (p : LB k b G c) (d : Pack) (q : LB k b G d) :
    LB k b G (c.plus d) := by
  obtain ⟨x,hx,h⟩ := p; obtain ⟨y,hy,g⟩ := q
  exact ⟨_,hx.mul hy,by simpa using h.mul g⟩

theorem times (c : Pack) (p : LB k b G c) (n : Nat) : LB k b G (c.times n) := by
  obtain ⟨x,hx,h⟩ := p
  exact ⟨_,hx.pow n,by simpa using h.pow n⟩

theorem scaleLB (g : k.K) (c : Pack) (hc : Spot k b c (scale g)) : LB k b G c := by
  refine ⟨_,spotVal k b hc (scale_pos g).ne',.of_abs_le ?_⟩
  rw [abs_one, abs_of_pos (scale_pos _)]
  exact one_le_two.trans (two_le_scale g)

theorem marked (g : k.K) (c : Pack) (hc : Spot k b c (scale g)) (m : Mark k G g) :
    LB k b G c.swap := by
  have nz := (scale_pos g).ne'
  refine ⟨_,(spotVal k b hc nz).inv,?_⟩
  simpa [mul_inv_cancel₀ nz] using Grow.mul m (Grow.refl (scale g)⁻¹)

private theorem ofGrow {x y : k.K} {c d : Pack} (hx : Spot k b c x)
    (hy : Spot k b d y) (h : Grow G x y) (nz : x ≠ 0) : LB k b G (d.plus c.swap) :=
  ⟨_,(spotVal k b hy (h.nonzero nz)).mul (spotVal k b hx nz).inv,
    by simpa [mul_inv_cancel₀ nz] using h.mul (Grow.refl x⁻¹)⟩

theorem weak (g : k.K) (x : k.K) (c : Pack) (hx : Spot k b c x)
    (y : k.K) (d : Pack) (hy : Spot k b d y) (h : Cmp k g x y) (nz : x ≠ 0)
    (m : Mark k G g) : LB k b G (d.plus c.swap) :=
  ofGrow k b G hx hy (Grow.mono_scale h m) nz

theorem strong (g : k.K) (x : k.K) (c : Pack) (hx : Spot k b c x)
    (y : k.K) (d : Pack) (hy : Spot k b d y) (h : ¬ Cmp k g y x) (nz : x ≠ 0) :
    LB k b G (d.plus c.swap) :=
  ofGrow k b G hx hy (.of_abs_le (Much.abs_lt h).le) nz

-- Closure: if a monomial times a lower-bound monomial is 1, it is upper bounded.
private theorem upper {c d : Pack} {x : k.K} (hx : Val k b c x)
    (l : LB k b G d) (check : Checked k b (c.plus d)) : Grow G x 1 := by
  obtain ⟨_,hy,h⟩ := l
  simpa only [mul_one, (hx.mul hy).eq_one check] using (Grow.refl x).mul h

theorem forceMark (g : k.K) (c : Pack) (hc : Spot k b c (scale g))
    (d : Pack) (l : LB k b G d) (check : Checked k b (c.plus d)) : Mark k G g :=
  upper k b G (spotVal k b hc (scale_pos _).ne') l check

theorem forceOut (g : k.K) (x : k.K) (c : Pack) (hx : Spot k b c x)
    (y : k.K) (d : Pack) (hy : Spot k b d y) (h : ¬ Cmp k g y x) (nz : x ≠ 0)
    (e : Pack) (l : LB k b G e) (check : Checked k b ((d.plus c.swap).plus e)) :
    Out k G g := by
  intro he; subst g
  apply h
  have v := (spotVal k b hy (Much.nonzero h)).mul (spotVal k b hx nz).inv
  unfold Cmp
  simpa [mul_assoc, inv_mul_cancel₀ nz] using (upper k b G v l check).mul (Grow.refl x)

end Conjectures.Bsd.ShaAvArenaV2.Tropic.Mag

namespace Conjectures.Bsd.ShaAvArenaV2.Tropic.Step

open Conjectures.Bsd.ShaAvArenaV2.Growth

variable (k : Kit)

-- Wrappers to facilitate creation of numerical variables.
def zero : k.K := 0
def one : k.K := 1
def two : k.K := 2
def cost (g : k.K) := scale g

variable (x y z : k.K)

theorem sign_cover : ¬ 0 ≤ x → x ≤ 0 := le_of_not_ge

theorem sign_zero : 0 ≤ x → x ≤ 0 → x = 0 := fun h g => le_antisymm g h

theorem of_zero (m : Bool) : x = 0 → Good k true m x := by
  intro h; rw [h]; cases m <;> exact le_rfl

theorem pos_one : ¬ (1:k.K) ≤ 0 := not_le.mpr zero_lt_one

theorem prod_links (h : x*y = z) : z = 0 ↔ x = 0 ∨ y = 0 :=
  h ▸ mul_eq_zero

theorem prod_left (h : x*y = z) : x = 0 → z = 0 :=
  fun e => (prod_links k x y z h).mpr (.inl e)

theorem prod_right (h : x*y = z) : y = 0 → z = 0 :=
  fun e => (prod_links k x y z h).mpr (.inr e)

theorem prod_nz (h : x*y = z) : ¬ x = 0 → ¬ y = 0 → ¬ z = 0 := by
  rw [← h]; exact mul_ne_zero

theorem prod_sign (h : x*y = z) (m n : Bool) :
    Good k true m x → Good k true n y → Good k true (m ^^ n) z := by
  rw [← h]; cases m <;> cases n
  · exact mul_nonneg
  · exact mul_nonpos_of_nonneg_of_nonpos
  · exact mul_nonpos_of_nonpos_of_nonneg
  · exact mul_nonneg_of_nonpos_of_nonpos

theorem square (h : x*x = y) : 0 ≤ y := h ▸ mul_self_nonneg _

theorem inv_good (h : x⁻¹ = y) (s m : Bool) : Good k s m y ↔ Good k s m x := by
  rw [← h]
  cases s with
  | false => exact inv_eq_zero
  | true =>
    cases m
    · exact inv_nonneg
    · exact inv_nonpos

theorem pow_zero_link (n : Nat) (h : x^(n+1) = y) : y = 0 ↔ x = 0 := by
  rw [← h]; exact pow_eq_zero_iff (Nat.succ_ne_zero _)

theorem pow_even (n : Nat) (h : x^(n+n) = y) : 0 ≤ y :=
  h ▸ Even.pow_nonneg ⟨n,rfl⟩ _

theorem pow_odd (n : Nat) (h : x^(2*n+1) = y) (m : Bool) :
    Good k true m y ↔ Good k true m x := by
  rw [← h]
  have o : Odd (2*n+1) := ⟨n,rfl⟩
  cases m
  · exact o.pow_nonneg_iff
  · exact o.pow_nonpos_iff

theorem cmp_z (g x y : k.K) (h : ¬ Cmp k g x y) : ¬ x = 0 := Much.nonzero h

theorem cmp_link (g x y : k.K) (h : Cmp k g x y) : ¬ x = 0 → ¬ y = 0 := Grow.nonzero h

theorem promo_cmp (m : Bool) (p : Promo k m x y) : Cmp k 2 x y := p.1

theorem promo_sign (m : Bool) (p : Promo k m x y) : ¬ Good k true m y := p.2

theorem promo_intro (m : Bool) : Cmp k 2 x y → ¬ Good k true m y → Promo k m x y :=
  fun p q => ⟨p,q⟩

theorem cost_pos : ¬ cost k x ≤ 0 := not_le.mpr (scale_pos _)

theorem cost_lb : Cmp k 2 x (cost k x) :=
  Grow.of_abs_le (by rw [cost, abs_of_pos (scale_pos x)]; exact le_max_right _ _)

theorem cost_ub : ¬ Cmp k 2 (cost k x) 1 → Cmp k 2 (cost k x) x := by
  intro h
  rcases le_total |x| 2 with h' | h'
  · have : cost k x = scale 2 := by simp [cost, scale, max_eq_left h']
    rw [this] at h
    exact (h (Grow.scale_self _)).elim
  · exact Grow.of_abs_le (by simp [cost, scale, max_eq_right h'])

end Conjectures.Bsd.ShaAvArenaV2.Tropic.Step

namespace Conjectures.Bsd.ShaAvArenaV2.Tropic.Op

open Conjectures.Bsd.ShaAvArenaV2.Growth

abbrev Strict (K : Type*) [Field K] [LinearOrder K] := IsStrictOrderedRing K

variable (k : Kit)

-- Reference operations for recognizing terms and building subexpressions.
abbrev add : k.K → k.K → k.K := HAdd.hAdd
abbrev sub : k.K → k.K → k.K := HSub.hSub
abbrev neg : k.K → k.K := Neg.neg
abbrev mul : k.K → k.K → k.K := HMul.hMul
abbrev inv : k.K → k.K := Inv.inv
abbrev div : k.K → k.K → k.K := HDiv.hDiv
abbrev pow : k.K → Nat → k.K := HPow.hPow
abbrev zpow : k.K → Int → k.K := HPow.hPow
abbrev sup : k.K → k.K → k.K := max
abbrev inf : k.K → k.K → k.K := min
abbrev absolute : k.K → k.K := abs
abbrev natCast : Nat → k.K := Nat.cast
abbrev natural (p : Nat) : k.K := OfNat.ofNat (p+2)
abbrev zero : k.K := 0
abbrev one : k.K := 1
abbrev nsmul : Nat → k.K → k.K := HSMul.hSMul

abbrev le : k.K → k.K → Prop := LE.le
abbrev lt : k.K → k.K → Prop := LT.lt
abbrev ge : k.K → k.K → Prop := GE.ge
abbrev gt : k.K → k.K → Prop := GT.gt
abbrev cmp : k.K → k.K → k.K → Prop := Grow

variable (x y : k.K)

theorem subRow : (x-y) + y = x := sub_add_cancel _ _
theorem negRow : -x + x = 0 := neg_add_cancel _
theorem divRow : x * y⁻¹ = x/y := (div_eq_mul_inv _ _).symm
theorem absRow : |x| = max x (-x) := rfl

theorem powZero : x^(0:Nat) = 1 := pow_zero _
theorem powOne : x^(1:Nat) = x := pow_one _
theorem powSplit (m n : Nat) : x^m * x^n = x^(m+n) := (pow_add _ _ _).symm

theorem zpowNat (n : Nat) : x^(Int.ofNat n) = x^n := zpow_natCast _ _
theorem zpowNeg (n : Nat) : x^(Int.negSucc n) = (x^(n+1))⁻¹ := zpow_negSucc _ _

theorem powTwo : x*x = x^(2:Nat) := (pow_two _).symm

-- Exact rational scaling.
theorem castRow (n : Nat) : (1:Nat) • (n:k.K) = n • (1:k.K) := by
  simp [nsmul_eq_mul]

theorem oneRow : (1:Nat) • (1:k.K) = (1:Nat) • (1:k.K) := rfl

theorem zeroRow : (1:Nat) • (0:k.K) = (0:Nat) • (1:k.K) := by simp

theorem nsmulRow (n : Nat) : (1:Nat) • (n • x) = n • x := one_nsmul _

theorem scalePos (n m : Nat) (h : (n+1) • x = (m+1) • (1:k.K)) : ¬ x ≤ 0 := by
  intro hx
  simp only [nsmul_eq_mul, mul_one] at h
  have : (((m+1:Nat):k.K)) ≤ 0 :=
    h ▸ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hx
  exact not_le.mpr (Nat.cast_pos.mpr (Nat.succ_pos _)) this

theorem scaleZero (n : Nat) (h : (n+1) • x = (0:Nat) • (1:k.K)) : x = 0 := by
  rw [zero_nsmul, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

theorem aliasEq (h : x = y) : (1:Nat) • x = (1:Nat) • y := by rw [h]

theorem scaleMul (z : k.K) (n m : Nat) (e : x*y = z)
    (h : n • x = m • (1:k.K)) : n • z = m • y := by
  rw [nsmul_eq_mul, nsmul_eq_mul, mul_one] at h
  rw [nsmul_eq_mul, nsmul_eq_mul, ← e, ← mul_assoc, h]

theorem flipMul (z : k.K) (e : x*y = z) : y*x = z := (mul_comm ..).trans e

theorem chain (n m p q : Nat) (e : n • x = m • y)
    (h : p • y = q • (1:k.K)) : (n*p) • x = (m*q) • (1:k.K) := by
  simp only [nsmul_eq_mul, Nat.cast_mul, mul_one] at *
  rw [mul_comm (n:k.K), mul_assoc, e, mul_left_comm (p:k.K), h]

theorem scaleInv (n m : Nat) (h : (n+1) • x = (m+1) • (1:k.K)) :
    (m+1) • x⁻¹ = (n+1) • (1:k.K) := by
  have p := lt_of_not_ge (scalePos k x n m h)
  rw [nsmul_eq_mul, nsmul_eq_mul, mul_one] at h
  rw [nsmul_eq_mul, nsmul_eq_mul, ← h, mul_assoc, mul_inv_cancel₀ p.ne']

theorem invZero (h : x = 0) : (1:Nat) • x⁻¹ = (0:Nat) • (1:k.K) := by
  simp [h]

-- Comparisons via differences.
theorem eqSub : (x = y) ↔ x-y = 0 := sub_eq_zero.symm
theorem eqZero : ((0:k.K) = x) ↔ x = 0 := eq_comm

theorem leSub : x ≤ y ↔ x-y ≤ 0 := sub_nonpos.symm

theorem ltNot : x < y ↔ ¬ y ≤ x := not_le.symm

-- Max/min via nonnegative, mutually exclusive slacks.
theorem maxX : 0 ≤ max x y - x := sub_nonneg.mpr (le_max_left ..)
theorem maxY : 0 ≤ max x y - y := sub_nonneg.mpr (le_max_right ..)
theorem minX : 0 ≤ x - min x y := sub_nonneg.mpr (min_le_left ..)
theorem minY : 0 ≤ y - min x y := sub_nonneg.mpr (min_le_right ..)
theorem maxComp (h : max x y - x ≠ 0) : max x y - y = 0 := by
  rcases le_total x y with g | g
  · rw [max_eq_right g, sub_self]
  · rw [max_eq_left g, sub_self] at h; exact (h rfl).elim
theorem minComp (h : x - min x y ≠ 0) : y - min x y = 0 := by
  rcases le_total y x with g | g
  · rw [min_eq_right g, sub_self]
  · rw [min_eq_left g, sub_self] at h; exact (h rfl).elim

variable (p q : Prop)
theorem orElim (h : p ∨ q) (n : ¬p) : q := h.resolve_left n

theorem impLeft (h : ¬p) : p → q := fun x => (h x).elim
theorem impRight (h : q) : p → q := fun _ => h
theorem impApp (h : p → q) (x : p) : q := h x

theorem iffPos (h : p) (g : q) : p ↔ q := ⟨fun _ => g,fun _ => h⟩
theorem iffNeg (h : ¬p) (g : ¬q) : p ↔ q := ⟨impLeft p q h,impLeft q p g⟩

end Conjectures.Bsd.ShaAvArenaV2.Tropic.Op

namespace Conjectures.Bsd.ShaAvArenaV2.Tropic.Expand

section

variable (k : Kit) (x y z t r v : k.K)

theorem insOne : 1*x = x := one_mul _
theorem insNil : x*1 = x := mul_one _
theorem insSwap (h : x*t = v) : x*(y*t) = y*v := by rw [← h, mul_left_comm]
theorem insComm : x*y = y*x := mul_comm _ _

theorem root (h : x*y = z) (g : x*y = v) : z = v := h.symm.trans g

theorem add (h : x+y = z) (hx : x*t = r) (hy : y*t = v) :
    r+v = z*t := by rw [← hx, ← hy, ← h, add_mul]

theorem sub (h : z+y = x) (hx : x*t = r) (hy : y*t = v) :
    z*t+v = r := by rw [← hx, ← hy, ← h, add_mul]

theorem mul (h : x*y = z) (hy : y*t = r) (hx : x*r = v) :
    z*t = v := by rw [← h, mul_assoc, hy, hx]

theorem scale (n m : Nat) (h : n • z = m • x) (hx : x*t = v) :
    n • (z*t) = m • v := by
  simp only [nsmul_eq_mul] at *
  rw [← mul_assoc, h, mul_assoc, hx]

end

end Conjectures.Bsd.ShaAvArenaV2.Tropic.Expand
