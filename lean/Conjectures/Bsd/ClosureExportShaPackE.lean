import Mathlib
import Conjectures.Bsd.ClosureExportShaPackA

/-!
Signature-only reserve export (Pack E) for ShaFiniteness:
Activation.{scope,band,leak,Leakage,deficit,GoodCost,tally,LeakageTheory,MarkerReplicaTheory},
Chi.{Normal,Opp}, and Ops.Site.Marker over ClosureExportShaPackA.
Zero RankCircuits, zero NSA, and completely disjoint from ShaPackD Bundle.StagePortal.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaPackE

open Filter Set Topology MeasureTheory ProbabilityTheory
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open OAI.NumberTheory.ShaFiniteness Conjectures.Bsd.ShaPackA

universe u

namespace Activation

/-! ## Activation.Criterion (leakage cutoff and shield structure) -/

def scope (p : Param) : ℝ := p.L ^ (0.1 : ℝ)

abbrev band (p : Param) : Set ℝ := Icc (-scope p) (scope p)

def leak (p : Param) (δ : ℝ → ℝ) : ℝ := ∫ t in band p, δ t

structure Leakage {X : Type u} [Flags X] (p : Param) (m : ℝ) (f n : X)
    (e : Obj X → Obj X) (δ : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ m
  auto : Embed 1 e
  tail_f : dist f (clip f (-scope p) (scope p)) ^ 2 ≤ m / p.L ^ (0.5 : ℝ)
  tail_n : dist n (clip n (-scope p) (scope p)) ^ 2 ≤ m / p.L ^ (0.5 : ℝ)
  center : len (clip f (-scope p) (scope p)) + len (clip n (-scope p) (scope p)) = 0
  integrable : IntegrableOn δ (band p)
  shield (t : ℝ) (ht : t ∈ band p) :
    let A := cut f t
    let B := cut n (-t)
    len A + len B = rate X ∧
      ∃ H : Obj X, e H = H ∧ gap B H ≤ δ t ∧ len (A ⊓ H) ≤ m / p.L ^ (0.9 : ℝ)

/-! ## Activation.Tally (deficit, GoodCost, and cut-level tally) -/

def deficit {L : Type u} [RankLat L] (f : L → ℝ) (U : L) : ℝ := f U - f ⊤

structure GoodCost {L : Type u} [RankLat L] (D : Set L) (f : L → ℝ) : Prop where
  base : IsBasisLattice D
  bot : f ⊥ = 0
  submod : ∀ U ∈ D, ∀ V ∈ D, f (U ⊓ V) + f (U ⊔ V) ≤ f U + f V
  nonneg : ∀ U ∈ D, 0 ≤ deficit f U

def tally {L : Type u} [RankLat L] [FlagTheory.{u}]
    (f : L → ℝ) (x : F L) (a b : ℝ) : ℝ :=
  ∫ t in Ioc a b, f (cut x t)

end Activation

/-! ## Chi.Opp (Normal and oppositely marked pairs) -/

namespace Chi

def Normal {X : Type u} [Flags X] (p : Param) (x : X) : Prop :=
  ∃ v : NNReal, 1 ≤ (v : ℝ) ∧ (v : ℝ) ≤ p.L ^ (0.001 : ℝ) ∧
    displ 0 x = ENNReal.ofReal (rate X) • gaussianReal 0 v

structure Opp {X : Type u} [Flags X] (p : Param) (x y : X) : Prop where
  forward : Normal p x
  back : Normal p y
  eq : cadd x y = 0
  small : size x ^ 2 ≤ rate X * p.L ^ (0.001 : ℝ)

end Chi

/-! ## Activation.Replica (chamber-price markers at a tensor site) -/

namespace Ops.Site

def Marker [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    (s : ShaPackA.Ops.Site w B) (A : Finset ℕ) (x : s.X) : Prop :=
  ∃ y : V → s.X, (∀ v, s.meter.Ch A (y v)) ∧ s.price y = x

end Ops.Site

/-! ## Core theorem classes (zero RankCircuits, zero Bundle.StagePortal) -/

namespace Activation

class LeakageTheory : Prop where
  overlap {X : Type u} [Flags X] {p : Param} {m : ℝ} {f n : X}
      {e : Obj X → Obj X} {δ : ℝ → ℝ} (k : Leakage p m f n e δ) :
    ∫ t in band p, len (cut f t ⊓ cut n (-t)) ≤ 2 * leak p δ + m / p.L ^ (0.79 : ℝ)
  displacement {X : Type u} [Flags X] {p : Param} {m : ℝ} {f n : X}
      {e : Obj X → Obj X} {δ : ℝ → ℝ} (k : Leakage p m f n e δ) :
    ∫ t in band p, gap (cut (push e n : X) t) (cut n t) ≤ 2 * leak p δ + m / p.L ^ (0.79 : ℝ)
  opposite_sq {X : Type u} [Flags X] {p : Param} {m : ℝ} {f n : X}
      {e : Obj X → Obj X} {δ : ℝ → ℝ} (k : Leakage p m f n e δ) :
    size (cadd f n) ^ 2 ≤ m / p.L ^ (0.49 : ℝ) + p.L ^ (0.2 : ℝ) * leak p δ
  shift_sq {X : Type u} [Flags X] {p : Param} {m : ℝ} {f n : X}
      {e : Obj X → Obj X} {δ : ℝ → ℝ} (k : Leakage p m f n e δ) :
    dist (push e n : X) n ^ 2 ≤ m / p.L ^ (0.49 : ℝ) + p.L ^ (0.2 : ℝ) * leak p δ
  transport {X : Type u} [Flags X] {p : Param} {m : ℝ} {f n : X}
      {e : Obj X → Obj X} {δ : ℝ → ℝ} (k : Leakage p m f n e δ) (y h : X)
      (s : size n ^ 2 = size f ^ 2) (d : dist y h ^ 2 ≤ size f ^ 2)
      (o : 0 ≤ pair n y) (q : size f ^ 2 ≤ pair f h)
      (small : size h ^ 2 ≤ m * p.L ^ (0.02 : ℝ))
      (absorb : dist (push e h : X) h ^ 2 ≤ m / p.L ^ (0.15 : ℝ)) :
    dist (push e y : X) y ^ 2 ≤ m / p.L ^ (0.14 : ℝ) + p.L * leak p δ
  transport_push {X Y : Type u} [Flags X] [Flags Y] {p : Param} {c m : ℝ}
      {r : Obj Y → Obj X} {e : Obj X → Obj X} {δ : ℝ → ℝ} {y f n : Y}
      (k : Leakage p m (push r f : X) (push r n) e δ) (hr : Grade c r)
      (hop : cadd f n = 0) (o : pair n y = 0) (q : pair y f = 0)
      (small : c * size (cadd y f) ^ 2 ≤ m * p.L ^ (0.02 : ℝ))
      (absorb : dist (push e (push r (cadd y f) : X) : X) (push r (cadd y f)) ^ 2 ≤
        m / p.L ^ (0.15 : ℝ)) :
    dist (push e (push r y : X) : X) (push r y) ^ 2 ≤ m / p.L ^ (0.14 : ℝ) + p.L * leak p δ
  normal_tail [FlagTheory.{u}] {X : Type u} [Flags X] {p : Param} {x : X}
      (hx : Chi.Normal p x) :
    dist x (clip x (-scope p) (scope p)) ^ 2 ≤ rate X / p.L ^ (0.5 : ℝ)
  normal_bounds {X : Type u} [Flags X] {p : Param} {x : X} (hx : Chi.Normal p x)
      {a b : ℝ} (h : a ≤ b) :
    len (cut x a) - len (cut x b) ≤ rate X * (b - a)
  opp_transport {X Y : Type u} [Flags X] [Flags Y] {p : Param} {x y : X}
      (hx : Chi.Opp p x y) {c : ℝ} {r : Obj X → Obj Y} (hr : Embed c r) :
    Chi.Opp p (push r x : Y) (push r y)
  opp_compl {X : Type u} [Flags X] {p : Param} {x y : X} (hx : Chi.Opp p x y) (t : ℝ) :
    IsCompl (cut x t) (cut y (-t))
  opp_center {X Y : Type u} [Flags X] [Flags Y] {p : Param} {x y : X}
      (hx : Chi.Opp p x y) {c : ℝ} {r : Obj X → Obj Y} (hr : Grade c r) :
    len (clip (push r x : Y) (-scope p) (scope p)) +
      len (clip (push r y : Y) (-scope p) (scope p)) = 0

class MarkerReplicaTheory : Prop where
  replica [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
      {s : ShaPackA.Ops.Site w B} {A I : Finset ℕ} {x : s.X}
      (h : Ops.Site.Marker s A x) (T : TensorModel s) (d : Disjoint I A)
      (f : s.X → ℝ) (h0 : f 0 = 0) (hs : ∀ y z : s.X, f y + f z ≤ f (cadd y z))
      (hi : ∀ g : Gate, g.On (I : Set ℕ)ᶜ → f (s.meter.act g x) = f x)
      (C : ℝ) (hb : ∀ y : s.X, f y ≤ C * size y) :
    f x ≤ 0
  tally_eq {L : Type u} [RankLat L] [FlagTheory.{u}] {D : Set L} {f : L → ℝ}
      (hf : GoodCost D f) {x : F L} {a b : ℝ}
      (hx : Simple x) (h : InCap a b x) (hab : a ≤ b) :
    tally (deficit f) x a b = spread f x - b * f ⊤
  tally_sup {L : Type u} [RankLat L] [FlagTheory.{u}] {D : Set L} {f : L → ℝ}
      (hf : GoodCost D f) {x y : F L} (hx : SimpleOn D x) (hy : SimpleOn D y) (a b : ℝ) :
    tally (deficit f) (x ⊔ y) a b ≤ tally (deficit f) x a b + tally (deficit f) y a b
  tally_cadd {L : Type u} [RankLat L] [FlagTheory.{u}] {D : Set L} {f : L → ℝ}
      (hf : GoodCost D f) {x y : F L} {a b c d : ℝ}
      (hx : SimpleOn D x) (hy : SimpleOn D y)
      (h : InCap a b x) (h' : InCap c d y) (hab : a ≤ b) (hcd : c ≤ d) :
    tally (deficit f) (cadd x y) (a + c) (b + d) ≤
      tally (deficit f) x a b + tally (deficit f) y c d
  tally_cadd_tail {L : Type u} [RankLat L] [FlagTheory.{u}] {D : Set L} {f : L → ℝ}
      (hf : GoodCost D f) {x y : F L} {a b c d : ℝ}
      (hx : SimpleOn D x) (hy : SimpleOn D y)
      (h : InCap a b x) (h' : y ≤ anchor d) (hab : a ≤ b) (hcd : c ≤ d) :
    tally (deficit f) (cadd x y) (b + c) (b + d) ≤
      tally (deficit f) x a b + tally (deficit f) y c d
  tally_cadd_tax {L : Type u} [RankLat L] [FlagTheory.{u}] {D : Set L} {f : L → ℝ}
      (hf : GoodCost D f) {x y : F L} {a b c d : ℝ}
      (hx : SimpleOn D x) (hy : SimpleOn D y)
      (h : InCap a b x) (h' : y ≤ anchor d) (hab : a ≤ b) (hcd : c ≤ d)
      {tax : L → ℝ} (htax : MonotoneOn tax D) :
    tally (fun U => deficit f U + tax U) (cadd x y) (b + c) (b + d) ≤
      tally (deficit f) x a b + tally (fun U => deficit f U + tax U) y c d

end Activation

end Conjectures.Bsd.ShaPackE

theorem Conjectures.Bsd.ClosureExportShaPackE (n : ℕ) : 71 ∣ n ^ 71 - n := by
  have : Fact (Nat.Prime 71) := ⟨by decide⟩
  have hle : n ≤ n ^ 71 := by
    cases n with
    | zero => simp
    | succ k =>
      calc k + 1 = (k + 1) ^ 1 := by simp
        _ ≤ (k + 1) ^ 71 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, ZMod.pow_card, sub_self]
