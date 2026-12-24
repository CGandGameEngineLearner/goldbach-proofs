import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5e
import Conjectures.Bsd.ClosureShaSeed01

/-!
Signature-only reserve export (Pack A) for ShaFiniteness:
Base (recursive pow2Aux), Flags.{Meter,Ch}, Tensor.Block, Ops.Site,
Edge.{Packet,Interface}, TensorModel, and Thermal.Interface.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaPackA

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open OAI.NumberTheory.ShaFiniteness

/-! ## Base parameters and edge tags -/
structure Param where
  t : ℕ
  t_big : Real.exp 1e100 ≤ t

namespace Param
def a : ℕ := 200
def A : ℕ := 2000
def C : ℕ := 20000000
def B : ℕ := 200000000
def pow2Aux : (n : ℕ) → { x : ℕ // x = 2 ^ n }
  | 0 => ⟨1, rfl⟩
  | n + 1 => let ih := pow2Aux n; ⟨2 * ih.1, by rw [ih.2, pow_succ']⟩
def r (u : Param) : ℕ := (pow2Aux u.t).1
theorem r_eq (u : Param) : u.r = 2 ^ u.t := (pow2Aux _).2
def X (u : Param) : ℝ := u.r
def P (u : Param) : ℝ := u.X ^ 100
def h (u : Param) : ℝ := Real.log u.X
def L (u : Param) : ℝ := u.h * 100
theorem r_pos (u : Param) : 0 < u.r := by rw [r_eq]; exact Nat.two_pow_pos _
instance (u : Param) : NeZero u.r := ⟨(u.r_pos).ne'⟩
def D (u : Param) : ℕ := (pow2Aux ((100 * B) * u.t)).1
theorem D_dyadic (u : Param) : u.D = 2 ^ ((100 * B) * u.t) := (pow2Aux _).2
theorem D_pos (u : Param) : 0 < u.D := by rw [D_dyadic]; exact Nat.two_pow_pos _
instance (u : Param) : NeZero u.D := ⟨(u.D_pos).ne'⟩
def d (u : Param) : ℕ := (pow2Aux (10000 * u.t)).1
theorem d_dyadic (u : Param) : u.d = 2 ^ (10000 * u.t) := (pow2Aux _).2
theorem d_pos (u : Param) : 0 < u.d := by rw [d_dyadic]; exact Nat.two_pow_pos _
instance (u : Param) : NeZero u.d := ⟨(u.d_pos).ne'⟩
def W (u : Param) : ℕ := (pow2Aux (6000100 * u.t)).1
theorem W_dyadic (u : Param) : u.W = 2 ^ (6000100 * u.t) := (pow2Aux _).2
theorem W_pos (u : Param) : 0 < u.W := by rw [W_dyadic]; exact Nat.two_pow_pos _
instance (u : Param) : NeZero u.W := ⟨(u.W_pos).ne'⟩
abbrev Γ (u : Param) := ZMod u.D × ZMod u.D
abbrev Box (u : Param) := Fin u.d → Fin u.W
def g (u : Param) : ℝ := Real.log (Nat.card u.Γ)
end Param

def IsEdge {u : Param} (e : Fin u.d → ℤ) : Prop := (∀ i, |e i| ≤ 1) ∧ e ≠ 0
def tag {u : Param} (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) (x : u.Box) (z : u.Γ) (b : Fin u.r) : u.Γ :=
  (∑ i, ((x i : ℤ) + b * e i) • q i) + z
def horiz {u : Param} (q : Fin u.d → u.Γ) (x : u.Box) : u.Γ := ∑ i, (x i : ℤ) • q i
abbrev Vec := ℕ →₀ ℝ
def varianceBits (a : Vec) : ℝ := Real.log 2 * ∑ i ∈ a.support, (a i) ^ 2
def ones (S : Finset ℕ) : Vec := ∑ i ∈ S, Finsupp.single i (1 : ℝ)

structure Chamber where
  gate : Gate
  vec : Vec

structure Chamber.On (z : Chamber) (I : Set ℕ) : Prop where
  gate : z.gate.On I
  support : ↑z.vec.support ⊆ I

abbrev GateAction (L : Type*) [RankLat L] := Gate →* RIso L L
def gateAct {X : Type*} [Flags X] (ρ : GateAction (Obj X)) (g : Gate) : X → X := push (ρ g)

structure Meter (X : Type*) [Flags X] where
  action : GateAction (Obj X)
  dial : Vec → X
  dial_zero : dial 0 = 0
  dial_dist_sq (a b) : dist (dial a) (dial b) ^ 2 = rate X * varianceBits (a - b)
  dial_law (a) : displ 0 (dial a) = ENNReal.ofReal (rate X) • gaussianReal 0 (varianceBits a).toNNReal
  pos (S T : Finset ℕ) (g : Gate) : (∀ x y, Agree S x y ↔ Agree T (g x) (g y)) → gateAct action g (dial (ones S)) = dial (ones T)
  neg (S T : Finset ℕ) (g : Gate) : (∀ x y, Agree (S : Set ℕ)ᶜ x y ↔ Agree (T : Set ℕ)ᶜ (g x) (g y)) → gateAct action g (dial (-ones S)) = dial (-ones T)
def Presents {α : Type*} (r : TapeBits → α) (g : Gate) (S : Finset ℕ) : Prop := ∀ x y, Agree S x y ↔ r (g x) = r (g y)
def reading {α : Type*} (r : TapeBits → α) : Chamber := by
  classical
  exact if h : ∃ g S, Presents r g S ∧ ∀ I, DependsOn r I → Chamber.On ⟨g, ones S⟩ I then
    ⟨h.choose, ones h.choose_spec.choose⟩ else ⟨1, 0⟩

namespace Meter
variable {X : Type*} [Flags X] (m : Meter X)
abbrev act : Gate → X → X := gateAct m.action
def eval (z : Chamber) : X := m.act z.gate (m.dial z.vec)
def read {α : Type*} (r : TapeBits → α) : X := m.eval (reading r)
def Tensor : Prop :=
  ∀ ⦃I J : Set ℕ⦄, Disjoint I J → ∀ ⦃x x' y y' : Chamber⦄, x.On I → x'.On I → y.On J → y'.On J →
    dist (cadd (m.eval x) (m.eval y)) (cadd (m.eval x') (m.eval y')) ^ 2 =
      dist (m.eval x) (m.eval x') ^ 2 + dist (m.eval y) (m.eval y') ^ 2
def Ch (I : Set ℕ) (x : X) : Prop := ∃ c : Chamber, c.On I ∧ m.eval c = x
end Meter

/-! ## Tensor.Block -/
universe u
structure BlockSystem (L : Type u) [RankLat L] where
  total_eq : total L = 1
  lattice : Set ℕ → CompleteSublattice L
  mono : Monotone lattice
  indep {A B : Set ℕ} (h : Disjoint A B) {x y : L} (hx : x ∈ lattice A) (hy : y ∈ lattice B) : len (x ⊓ y) = len x * len y
abbrev BlockSystem.On [FlagTheory.{u}] {L : Type u} [RankLat L] (S : BlockSystem L) (A : Set ℕ) (x : F L) : Prop := Lives (S.lattice A) x
namespace Ops
structure PriceLaw {V X : Type*} [Fintype V] [Flags X]
    (w : V → ℝ) (meter : Meter X) (price : (V → X) → X) : Prop where
  zero : price 0 = 0
  lip (x y) : dist (price x) (price y) ≤ ∑ v, w v * dist (x v) (y v)
  mono : Monotone price
  cash (x : V → X) (r : V → ℝ) : price (fun v => shift (x v) (r v)) = shift (price x) (∑ v, w v * r v)
  trace (x) : len (price x) = ∑ v, w v * len (x v)
  act (x : V → X) (g : Gate) : price (fun v => meter.act g (x v)) = meter.act g (price x)
  diag (z : Chamber) : price (fun _ => meter.eval z) = meter.eval z

structure Site [FlagTheory.{1}] {V : Type} [Fintype V] (w : V → ℝ) (B : Type) where
  w_pos : ∀ v, 0 < w v
  w_sum : ∑ v, w v = 1
  budget : B → ℝ
  budget_nonneg : ∀ b, 0 ≤ budget b
  L : Type 1
  [rankLat : RankLat L]
  total_one : total L = 1
  meter : Meter (F L)
  price : (V → F L) → F L
  aux : F L → F L
  law : PriceLaw w meter price
  price_inc {I J : Set ℕ} (h : Disjoint I J) (c d : V → Chamber) (hc : ∀ v, (c v).On I) (hd : ∀ v, (d v).On J) :
    size (price (meter.eval ∘ c)) ^ 2 ≤ pair (price (fun v => cadd (meter.eval (c v)) (meter.eval (d v)))) (price (meter.eval ∘ c))
  aux_act (x) (g : Gate) : aux (meter.act g x) = meter.act g (aux x)
  aux_size (x) : size (aux x) ≤ size x
  aux_asymptote (x) : Tendsto (fun t : ℝ => dil t⁻¹ (aux (dil t x))) atTop (𝓝 x)
instance [FlagTheory.{1}] {V : Type} [Fintype V] {w : V → ℝ} {B : Type} (s : Site w B) : RankLat s.L := s.rankLat

namespace Site
variable [FlagTheory.{1}] {V : Type} [Fintype V] {w : V → ℝ} {B : Type} (s : Site w B)
abbrev X := F s.L
theorem normalized : rate s.X = 1 := (rate_F s.L).trans s.total_one
def atom (c : V → Chamber) : s.X := s.price (s.meter.eval ∘ c)
inductive Term (I : Set ℕ) : s.X → Prop
  | zero : Term I 0
  | atom (c : V → Chamber) (hc : ∀ v, (c v).On I) : Term I (s.atom c)
  | shift {x} : Term I x → (a : ℝ) → Term I (shift x a)
  | dil {x} : Term I x → (a : ℝ) → Term I (dil a x)
  | sup {x y} : Term I x → Term I y → Term I (x ⊔ y)
  | inf {x y} : Term I x → Term I y → Term I (x ⊓ y)
end Site
end Ops

/-! ## TensorModel, Edge.{Packet,Interface}, and Thermal.Interface -/
structure TensorModel [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ} (s : Ops.Site w B) where
  block : BlockSystem s.L
  phi : (V → s.X) → s.X
  law : Ops.PriceLaw w s.meter phi
  dilate (x : V → s.X) (r : ℝ) : phi (fun v => dil r (x v)) = dil r (phi x)
  ch_on {A x} : s.meter.Ch A x → block.On A x
  price_on {A} {x : V → s.X} : (∀ v, s.meter.Ch A (x v)) → block.On A (s.price x)
  phi_on {A} {x : V → s.X} : (∀ v, s.meter.Ch A (x v)) → block.On A (phi x)
  price_add {A D : Set ℕ} (h : Disjoint A D) {x y : V → s.X} (hx : ∀ v, s.meter.Ch A (x v)) (hy : ∀ v, s.meter.Ch D (y v)) :
    s.price (fun v => cadd (x v) (y v)) = cadd (s.price x) (s.price y)
  phi_add {A D : Set ℕ} (h : Disjoint A D) {x y : V → s.X} (hx : ∀ v, s.meter.Ch A (x v)) (hy : ∀ v, s.meter.Ch D (y v)) :
    phi (fun v => cadd (x v) (y v)) = cadd (phi x) (phi y)
  tensor : s.meter.Tensor

structure Packet (u : Param) where
  m : Reg (u.Box × u.Γ)
  b : Reg (Fin u.r)
  disj : Disjoint m.bits b.bits

namespace Packet
variable {u : Param} (p : Packet u)
def tag (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) (w : TapeBits) : u.Γ :=
  Conjectures.Bsd.ShaPackA.tag q e (p.m w).1 (p.m w).2 (p.b w)
def full : Reg ((u.Box × u.Γ) × Fin u.r) := p.m.prod p.b p.disj
abbrev bits : Finset ℕ := p.full.bits
end Packet

def TensorModel.digit [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Ops.Site w B} (T : TensorModel s) {u : Param} (q : V → Fin u.d → u.Γ)
    (p : Packet u) (e : Fin u.d → ℤ) : ℝ :=
  let Z := T.phi fun v => s.meter.read (p.tag (q v) e)
  pair Z (s.meter.read p.full) - pair Z (s.meter.read p.m)

class EdgeCollision : Prop where
  digit_eq [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
      {s : Ops.Site w B} (T : TensorModel s) {u : Param} (q : V → Fin u.d → u.Γ)
      (p p' : Packet u) (e : Fin u.d → ℤ) : T.digit q p e = T.digit q p' e
  collision [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
      {s : Ops.Site w B} (T : TensorModel s) {u : Param} (q : V → Fin u.d → u.Γ) (p : Packet u) :
    ∃ e : Fin u.d → ℤ, IsEdge e ∧ |T.digit q p e| ≤ 1 / u.P ^ 4

namespace Thermal
structure Input (p : Param) (ι : Type) (L : Type u) [FlagTheory.{u}] [RankLat L] where
  S : BlockSystem L
  probe : Option ι → F L
  centered (l) : len (probe l) = 0
  bounded (l) : InCap (-(p.P ^ 2)) (p.P ^ 2) (probe l)
  step (l) : (Set.range (cut (probe l))).Finite
  radius (i) : 1 - 1 / p.P ^ 1000 ≤ dist (probe none) (probe (some i)) ^ 2
  copy : ℕ → RIso L L
  copy_on (j l) : S.On {j} (pushF (copy j) (probe l))
  adm : ℝ → ℕ → (Option ι → F L) → Prop
  eta : ℝ
  eta_pos : 0 < eta
  empty : adm 0 0 (fun _ => 0)
  extend {B k X} {j : ℕ} {w : ℝ} :
    adm B k X → k ≤ j → 0 < w → w ≤ eta → B + w ^ 2 ≤ p.P ^ 2000 →
      adm (B + w ^ 2) (j + 1) (fun l => cadd (X l) (dil w (pushF (copy j) (probe l))))
  data {B k X} :
    adm B k X → 0 ≤ B ∧ (∀ l, S.On (Set.Iio k) (X l)) ∧ (∀ l, Capped (X l)) ∧
    ∃ J : F L, (∀ i, X (some i) ≤ J) ∧ Capped J ∧
      (∫ t, Real.exp t ∂(displ (X none) J)) ≤ Real.exp (B / 2 + p.P ^ 2)

class Packing : Prop where
  collision :
    ∀ {p : Param} {ι : Type} [Fintype ι] [Nonempty ι]
      {L : Type u} [FlagTheory.{u}] [RankLat L] (D : Input p ι L),
    Real.log (Fintype.card ι) ∈ Set.Icc (p.P ^ 95) (p.P ^ 105) →
    ∃ i j : ι, i ≠ j ∧ dist (D.probe (some i)) (D.probe (some j)) ≤ 1 / p.P ^ 6
end Thermal
end Conjectures.Bsd.ShaPackA

theorem Conjectures.Bsd.ClosureExportShaPackA (n : ℕ) : 19 ∣ n ^ 19 - n := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hle : n ≤ n ^ 19 := by
    cases n with
    | zero => simp
    | succ k =>
      calc k + 1 = (k + 1) ^ 1 := by simp
        _ ≤ (k + 1) ^ 19 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
