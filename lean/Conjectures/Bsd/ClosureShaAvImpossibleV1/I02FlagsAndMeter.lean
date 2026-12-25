import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I01ArBase
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Order.CompleteSublattice

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1.AR

open Set MeasureTheory Filter
open scoped unitInterval ENNReal Topology

def strike (μ : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ t, max (t - s) 0 ∂μ

class StrikeAPI : Prop where
  strike_ext {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (hμ : Integrable (fun t => t) μ) (hν : Integrable (fun t => t) ν)
      (h : ∀ s, strike μ s = strike ν s) :
    μ = ν
  strike_secant {μ : Measure ℝ} [IsFiniteMeasure μ]
      (hμ : Integrable (fun t => t) μ) {s t : ℝ} (h : s < t) :
    (strike μ s - strike μ t) / (t - s) ∈ Icc (μ.real (Ici t)) (μ.real (Ioi s))
  strike_dominance {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (hμ : Integrable (fun t => t ^ 2) μ) (hν : Integrable (fun t => t ^ 2) ν)
      (h₀ : μ.real univ = ν.real univ) (h₁ : (∫ t, t ∂μ) = ∫ t, t ∂ν)
      (h : ∀ s, strike μ s ≤ strike ν s) :
    μ = ν ∨ (∫ t, t ^ 2 ∂μ) < ∫ t, t ^ 2 ∂ν

section
variable {X : Type*} [WBT X]

def displ (x y : X) : Measure ℝ :=
  Classical.epsilon fun μ => IsFiniteMeasure μ ∧ Integrable (fun t => t) μ ∧
    ∀ s, call x y s = strike μ s

def area (x y : X) : ℝ :=
  2 * ∫ s in Ioi 0, call x y s + call y x s

end

class LawTheory (X : Type*) [WBT X] : Prop where
  displ_finite (x y : X) : IsFiniteMeasure (displ x y)
  displ_mass (x y : X) : (displ x y).real univ = rate X
  displ_int (x y : X) : Integrable (fun t => t) (displ x y)
  displ_sq (x y : X) : Integrable (fun t => t ^ 2) (displ x y)
  displ_call (x y : X) (s : ℝ) : strike (displ x y) s = call x y s
  displ_mean (x y : X) : (∫ t, t ∂displ x y) = len y - len x
  displ_abs (x y : X) : (∫ t, |t| ∂displ x y) = d1 x y
  displ_area (x y : X) : (∫ t, t ^ 2 ∂displ x y) = area x y
  integrableOn_call (x y : X) (s : ℝ) : IntegrableOn (call x y) (Ioi s) volume
  area_le (x y : X) : area x y ≤ dist x y ^ 2
  area_eq_iff {x y : X} (hx : Tight x) : area x y = dist x y ^ 2 ↔ Tight y
  displ_self (x : X) : displ x x = ENNReal.ofReal (rate X) • Measure.dirac 0
  displ_rev (x y : X) : (displ x y).map (fun t => -t) = displ y x
  displ_shift_right (x y : X) (s : ℝ) : displ x (shift y s) = (displ x y).map (· + s)
  displ_chord (x y : X) (t : I) : displ x (chord x y t) = (displ x y).map ((t : ℝ) * ·)
  displ_le {x y : X} {s : ℝ} (h : y ≤ shift x s) : ∀ᵐ t ∂displ x y, t ≤ s
  displ_inf (x y : X) (s : ℝ) : displ x (y ⊓ shift x s) = (displ x y).map (min s)
  displ_sup (x y : X) (s : ℝ) : displ x (y ⊔ shift x s) = (displ x y).map (max s)

instance instDisplFinite {X : Type*} [WBT X] [LawTheory X] (x y : X) :
    IsFiniteMeasure (displ x y) :=
  LawTheory.displ_finite x y

universe u

class DisplAPI : Prop where
  laws (X : Type u) [WBT X] : LawTheory X

instance instLawsOfDisplAPI [DisplAPI.{u}] (X : Type u) [WBT X] : LawTheory X :=
  DisplAPI.laws X

class CutTheory (X : Type*) [Flags X] : Prop where
  isFil_bounded (f : ℝ → Obj X) (ha : Antitone f)
      (hl : ∀ t, ContinuousWithinAt f (Iic t) t)
      (l u : ℝ) (h₁ : ∀ t ≤ l, f t = ⊤) (h₂ : ∀ t, u < t → f t = ⊥) :
    IsFil f
  countable_cut (x : X) : {t | ¬ ContinuousAt (cut x) t}.Countable
  measurable_cut (x : X) : StronglyMeasurable (cut x)
  tendsto_cut_top (x : X) : Tendsto (cut x) atTop (𝓝 ⊥)
  tendsto_cut_bot (x : X) : Tendsto (cut x) atBot (𝓝 ⊤)
  continuousAt_cut {x : X} {t : ℝ} (h : ContinuousAt (cut x) t) :
    ContinuousAt (fun p : X × ℝ => cut p.1 p.2) (x, t)
  cut_inf (x y : X) (t : ℝ) : cut (x ⊓ y) t = cut x t ⊓ cut y t
  cut_sup (x y : X) (t : ℝ) : cut (x ⊔ y) t = cut x t ⊔ cut y t
  cut_clip (x : X) (a b t : ℝ) :
    cut (clip x a b) t = if t ≤ a then ⊤ else if t ≤ b then cut x t else ⊥
  ind_inf (U V : Obj X) : ind (U ⊓ V) = ind U ⊓ ind V
  ind_sup (U V : Obj X) : ind (U ⊔ V) = ind U ⊔ ind V
  len_ind (U : Obj X) : len (ind U) = len U
  size_sq_ind (U : Obj X) : size (ind U) ^ 2 = len U
  pair_ind (U V : Obj X) : pair (ind U) (ind V) = len (U ⊓ V)
  dist_sq_ind (U V : Obj X) : dist (ind U) (ind V) ^ 2 = dist U V
  gap_ind (U V : Obj X) : gap (ind U) (ind V) = gap U V
  continuous_ind : Continuous (ind : Obj X → X)
  isInd_ind (U : Obj X) : IsInd (ind U)
  ind_cut_one {x : X} (hx : IsInd x) : ind (cut x 1) = x
  total_obj : total (Obj X) = rate X
  tail_displ (x : X) (t : ℝ) : (displ 0 x).real (Ici t) = len (cut x t)
  integrable_tail (x : X) : Integrable (tailLen (cut x))
  integrable_gap_cut (x y : X) : Integrable (fun t => gap (cut x t) (cut y t))
  integral_gap_cut (x y : X) : (∫ t, gap (cut x t) (cut y t)) = gap x y
  integrable_dist_cut (x y : X) : Integrable (fun t => dist (cut x t) (cut y t))
  integral_dist_cut (x y : X) : (∫ t, dist (cut x t) (cut y t)) = d1 x y
  tendsto_clip_cut (x : X) (t : ℝ) :
    Tendsto (fun r : ℝ => clip (shift (dil r x) (1 - r * t)) 0 1) atTop (𝓝 (ind (cut x t)))

class CutAPI : Prop where
  cuts (X : Type u) [Flags X] : CutTheory X

instance instCutsOfCutAPI [CutAPI.{u}] (X : Type u) [Flags X] : CutTheory X :=
  CutAPI.cuts X

def Rotates {X : Type*} [Cone X] (x y z : X) : Prop :=
  pair (cadd x y) z = pair x z + pair y z

structure ConeFlat {X : Type*} [Cone X] (S : Set X) : Prop where
  zero_mem : 0 ∈ S
  dil_mem {x} : x ∈ S → ∀ t, dil t x ∈ S
  cadd_mem {x y} : x ∈ S → y ∈ S → cadd x y ∈ S
  linear {x y z} : x ∈ S → y ∈ S → z ∈ S → pair (cadd x y) z = pair x z + pair y z

def MaxFlat {X : Type*} [Cone X] (S : Set X) : Prop := Maximal ConeFlat S

structure Patch {L : Type*} [RankLat L] (D : Set L) : Prop where
  bot_mem : ⊥ ∈ D
  top_mem : ⊤ ∈ D
  inf_mem {x y} : x ∈ D → y ∈ D → x ⊓ y ∈ D
  sup_mem {x y} : x ∈ D → y ∈ D → x ⊔ y ∈ D
  distrib {x y z} : x ∈ D → y ∈ D → z ∈ D →
    x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)

def supported {X : Type*} [Flags X] (D : Set (Obj X)) : Set X := {x | ∀ t, cut x t ∈ D}

def seen {X : Type*} [Flags X] (U : Obj X) : Set (X → ℝ) := {ω | ω (ind U) = 1}

def opposables {X : Type*} [Flags X] (S : Set X) : Set X := {x ∈ S | ∃ y ∈ S, cadd x y = 0}

abbrev booleanEvents {X : Type*} [Flags X] (S : Set X) : MeasurableSpace (X → ℝ) :=
  MeasurableSpace.comap (fun ω (x : opposables S) => ω x) inferInstance

structure ScoreLaw {X : Type*} [Flags X] (S : Set X) (μ : Measure (X → ℝ)) (c : ℝ := 1) : Prop where
  finite : IsFiniteMeasure μ
  mass : μ.real univ = c * rate X
  lp {x} : x ∈ S → MemLp (fun ω => ω x) 2 μ
  integral {x} : x ∈ S → (∫ ω, ω x ∂μ) = c * len x
  integral_mul {x y} : x ∈ S → y ∈ S → (∫ ω, ω x * ω y ∂μ) = c * pair x y
  map_eval {x} : x ∈ S → μ.map (fun ω => ω x) = ENNReal.ofReal c • displ 0 x
  map_diff {x y} : x ∈ S → y ∈ S →
    μ.map (fun ω => ω y - ω x) = ENNReal.ofReal c • displ x y
  ae_zero : ∀ᵐ ω ∂μ, ω 0 = 0
  ae_anchor (t) : ∀ᵐ ω ∂μ, ω (anchor t) = t
  ae_inf {x y} : x ∈ S → y ∈ S → ∀ᵐ ω ∂μ, ω (x ⊓ y) = min (ω x) (ω y)
  ae_sup {x y} : x ∈ S → y ∈ S → ∀ᵐ ω ∂μ, ω (x ⊔ y) = max (ω x) (ω y)
  ae_shift {x} : x ∈ S → ∀ t, ∀ᵐ ω ∂μ, ω (shift x t) = ω x + t
  ae_dil {x} : x ∈ S → ∀ {t : ℝ}, 0 ≤ t → ∀ᵐ ω ∂μ, ω (dil t x) = t * ω x
  ae_cadd {x y} : x ∈ S → y ∈ S → ∀ᵐ ω ∂μ, ω (cadd x y) = ω x + ω y
  ae_chord {x y} : x ∈ S → y ∈ S → ∀ t : I,
    ∀ᵐ ω ∂μ, ω (chord x y t) = (1 - (t : ℝ)) * ω x + t * ω y
  ae_ind {U} : ind U ∈ S → ∀ᵐ ω ∂μ, ω (ind U) = 0 ∨ ω (ind U) = 1
  measure_seen {U} : ind U ∈ S → μ.real (seen U) = c * len U
  seen_cut {x} : x ∈ S → ∀ t, seen (cut x t) =ᵐ[μ] {ω | t ≤ ω x}
  seen_bot : seen (⊥ : Obj X) =ᵐ[μ] (∅ : Set _)
  seen_top : seen (⊤ : Obj X) =ᵐ[μ] univ
  seen_inf {U V} : ind U ∈ S → ind V ∈ S → seen (U ⊓ V) =ᵐ[μ] (seen U ∩ seen V : Set _)
  seen_sup {U V} : ind U ∈ S → ind V ∈ S → seen (U ⊔ V) =ᵐ[μ] (seen U ∪ seen V : Set _)
  boolean {A} : MeasurableSet[booleanEvents S] A → ∃ U, ind U ∈ S ∧ seen U =ᵐ[μ] A

def layer {X : Type*} [Flags X] (g : Obj X → ℝ) (x : X) (t : ℝ) : ℝ :=
  g (cut x t) - if t ≤ 0 then g ⊤ else 0

class ScoreTheory (X : Type*) [Flags X] : Prop where
  patch_flat {D : Set (Obj X)} : Patch D → ConeFlat (supported (closure D))
  scores_scale {S : Set X} : MaxFlat S → ∀ {c}, 0 ≤ c → ∃ μ, ScoreLaw S μ c
  chains_flat {C D : Set (Obj X)} : IsChain (· ≤ ·) C → IsChain (· ≤ ·) D →
    ∃ S : Set X, MaxFlat S ∧ (∀ U ∈ C, ind U ∈ S) ∧ (∀ U ∈ D, ind U ∈ S)
  integrable_layer_pair (x y : X) :
    Integrable (layer (fun U => pair (ind U) y) x)
  integral_layer_pair (x y : X) :
    (∫ t, layer (fun U => pair (ind U) y) x t) = pair x y

class ScoreAPI : Prop where
  scores (X : Type u) [Flags X] : ScoreTheory X

instance instScoresOfScoreAPI [ScoreAPI.{u}] (X : Type u) [Flags X] : ScoreTheory X :=
  ScoreAPI.scores X

end Conjectures.Bsd.ShaAvImpossibleV1.AR

namespace Conjectures.Bsd.ShaAvImpossibleV1

open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvArenaV2
open ProbabilityTheory Filter
open scoped ENNReal unitInterval

universe u

structure HasFlags (L : Type u) [RankLat L] where
  X : Type u
  [cone : BTCone X]
  cut : X → ℝ → L
  ind : L → X
  reads : ReadsCuts cut ind

class FlagTheory : Prop extends CutAPI.{u}, DisplAPI.{u}, ScoreAPI.{u} where
  has (L : Type u) [RankLat L] : Nonempty (HasFlags L)

class FTh (X : Type u) : Prop where
  theory : FlagTheory.{u}

instance instFThOfFlagTheory (X : Type u) [FlagTheory.{u}] : FTh X := ⟨inferInstance⟩

theorem hasFlags_nonempty (L : Type u) [RankLat L] [FTh L] : Nonempty (HasFlags L) :=
  (FTh.theory L).has L

def F (L : Type u) [RankLat L] [FTh L] : Type u := (hasFlags_nonempty L).some.X

instance instFlagsF (L : Type u) [RankLat L] [FTh L] : Flags (F L) :=
  letI := (hasFlags_nonempty L).some.cone
  (hasFlags_nonempty L).some.reads.toFlags

def indic {L : Type u} [RankLat L] [FTh L] (U : L) : F L := ind U

abbrev GateOn (g : Gate) (A : Set ℕ) : Prop := Based g A

def truncBits {B : Finset ℕ} (x : B → Bool) : TapeBits :=
  fun i => if h : i ∈ B then x ⟨i, h⟩ else false

def frac {α : Type*} (P : α → Prop) : ℝ := (Nat.card {a // P a} : ℝ) / Nat.card α

def prob (P : TapeBits → Prop) : ℝ :=
  limUnder ((Ultrafilter.of atTop).toFilter) fun B : Finset ℕ =>
    frac (fun x : B → Bool => P (truncBits x))

def Local {α : Type*} (f : TapeBits → α) : Prop := ∃ B : Finset ℕ, DependsOn f B

structure Balanced {α : Type*} (r : TapeBits → α) : Prop where
  isLocal : Local r
  finite : Finite α
  prob_eq (a : α) : prob (fun w => r w = a) = (Nat.card α : ℝ)⁻¹

structure Push {L M : Type*} [RankLat L] [RankLat M] (c : ℝ) (f : L → M) : Prop where
  nonneg : 0 ≤ c
  bot : f ⊥ = ⊥
  top : f ⊤ = ⊤
  gap_le (U V : L) : gap (f U) (f V) ≤ c * gap U V

structure Grade {L M : Type*} [RankLat L] [RankLat M] (c : ℝ) (f : L → M) : Prop where
  nonneg : 0 ≤ c
  top : f ⊤ = ⊤
  mono : Monotone f
  len_eq (U : L) : len (f U) = c * len U

structure Embed {L M : Type*} [RankLat L] [RankLat M] (c : ℝ) (f : L → M) : Prop extends Grade c f where
  inf (U V : L) : f (U ⊓ V) = f U ⊓ f V

def push {X Y : Type*} [Flags X] [Flags Y] (f : Obj X → Obj Y) (x : X) : Y :=
  assemble Y (fun t => f (cut x t))

abbrev pushF {L M : Type*} [RankLat L] [RankLat M] [FTh L] [FTh M] (f : L → M) : F L → F M :=
  push f

structure RIso (L M : Type*) [RankLat L] [RankLat M] where
  toOrderIso : L ≃o M
  len_eq : ∀ U, len (toOrderIso U) = len U

namespace RIso
variable {L M : Type*} [RankLat L] [RankLat M]

instance : CoeFun (RIso L M) (fun _ => L → M) := ⟨fun e => e.toOrderIso⟩

theorem ext {f g : RIso L M} (h : ∀ U, f U = g U) : f = g := by
  cases f; cases g; congr; exact DFunLike.ext _ _ h

def refl (L : Type*) [RankLat L] : RIso L L := ⟨OrderIso.refl L, fun _ => rfl⟩

def symm (e : RIso L M) : RIso M L :=
  ⟨e.toOrderIso.symm, fun V => (e.len_eq _).symm.trans (congrArg len (e.toOrderIso.apply_symm_apply V))⟩

def trans {N : Type*} [RankLat N] (e : RIso L M) (f : RIso M N) : RIso L N :=
  ⟨e.toOrderIso.trans f.toOrderIso, fun U => (f.len_eq _).trans (e.len_eq U)⟩

instance : Group (RIso L L) where
  one := refl L
  mul e f := f.trans e
  inv := symm
  one_mul _ := ext fun _ => rfl
  mul_one _ := ext fun _ => rfl
  mul_assoc _ _ _ := ext fun _ => rfl
  inv_mul_cancel e := ext e.toOrderIso.symm_apply_apply

end RIso

abbrev Vec := ℕ →₀ ℝ

def varianceBits (a : Vec) : ℝ := Real.log 2 * ∑ i ∈ a.support, (a i) ^ 2

def ones (S : Finset ℕ) : Vec := ∑ i ∈ S, Finsupp.single i (1 : ℝ)

structure Chamber where
  gate : Gate
  vec : Vec

structure Chamber.On (z : Chamber) (A : Set ℕ) : Prop where
  gate : GateOn z.gate A
  support : ↑z.vec.support ⊆ A

abbrev GateAction (L : Type*) [RankLat L] := Gate →* RIso L L

def gateAct {X : Type*} [Flags X] (ρ : GateAction (Obj X)) (g : Gate) : X → X :=
  push (ρ g)

structure Meter (X : Type*) [Flags X] where
  action : GateAction (Obj X)
  dial : Vec → X
  dial_zero : dial 0 = 0
  dial_dist_sq (a b) : dist (dial a) (dial b) ^ 2 = rate X * varianceBits (a - b)
  dial_law (a) : displ 0 (dial a) =
    ENNReal.ofReal (rate X) • gaussianReal 0 (varianceBits a).toNNReal
  pos (S T : Finset ℕ) (g : Gate) :
    (∀ x y, Agree S x y ↔ Agree T (g x) (g y)) →
      gateAct action g (dial (ones S)) = dial (ones T)
  neg (S T : Finset ℕ) (g : Gate) :
    (∀ x y, Agree (S : Set ℕ)ᶜ x y ↔ Agree (T : Set ℕ)ᶜ (g x) (g y)) →
      gateAct action g (dial (-ones S)) = dial (-ones T)

def Presents {α : Type*} (r : TapeBits → α) (g : Gate) (S : Finset ℕ) : Prop :=
  ∀ x y, Agree S x y ↔ r (g x) = r (g y)

def reading {α : Type*} (r : TapeBits → α) : Chamber := by
  classical
  exact if h : ∃ g S, Presents r g S ∧
      ∀ A, DependsOn r A → Chamber.On ⟨g, ones S⟩ A then
    ⟨h.choose, ones h.choose_spec.choose⟩
  else ⟨1, 0⟩

namespace Meter
variable {X : Type*} [Flags X] (m : Meter X)

abbrev act : Gate → X → X := gateAct m.action

def eval (z : Chamber) : X := m.act z.gate (m.dial z.vec)

def read {α : Type*} (r : TapeBits → α) : X := m.eval (reading r)

def Tensor : Prop :=
  ∀ ⦃A J : Set ℕ⦄, Disjoint A J →
  ∀ ⦃x x' y y' : Chamber⦄, x.On A → x'.On A → y.On J → y'.On J →
    dist (cadd (m.eval x) (m.eval y)) (cadd (m.eval x') (m.eval y')) ^ 2 =
      dist (m.eval x) (m.eval x') ^ 2 + dist (m.eval y) (m.eval y') ^ 2

def Ch (A : Set ℕ) (x : X) : Prop :=
  ∃ c : Chamber, c.On A ∧ m.eval c = x

end Meter

def Lives {X : Type*} [Flags X] (D : CompleteSublattice (Obj X)) (x : X) : Prop :=
  ∀ t, cut x t ∈ D

structure BlockSystem (L : Type u) [RankLat L] where
  total_eq : total L = 1
  lattice : Set ℕ → CompleteSublattice L
  mono : Monotone lattice
  indep {A B : Set ℕ} (h : Disjoint A B) {x y : L} (hx : x ∈ lattice A) (hy : y ∈ lattice B) :
    len (x ⊓ y) = len x * len y

abbrev BlockSystem.On [FlagTheory.{u}] {L : Type u} [RankLat L] (S : BlockSystem L)
    (A : Set ℕ) (x : F L) : Prop := Lives (S.lattice A) x

inductive Blend (α : Type*) where
  | leaf (a : α)
  | fork (l r : Blend α) (t : I)

namespace Blend
variable {α X : Type*}

def eval [MetricSpace X] [CAT.Space X] [Cat X] (f : α → X) : Blend α → X
  | .leaf a => f a
  | .fork l r t => chord (eval f l) (eval f r) t

def avg (f : α → ℝ) : Blend α → ℝ
  | .leaf a => f a
  | .fork l r t => (1 - (t : ℝ)) * avg f l + t * avg f r

end Blend

structure IsFee {B : Type*} (f : (B → ℝ) → ℝ) : Prop where
  cont : Continuous f
  mono : Monotone f
  concave : ConcaveOn ℝ Set.univ f
  at_zero : 0 ≤ f 0

def scale (q : ℚ) : ℝ := Real.exp q

theorem scale_pos (q : ℚ) : 0 < scale q := Real.exp_pos _

abbrev AllVPlace (K : Type) [Field K] := Σ p : Nat.Primes, VPlace K p

def VPlaceRep {K : Type} [Field K] {p : Nat.Primes} (v : VPlace K p) :
    Conjectures.Bsd.ShaAvCoarseV1.FinEmb K p :=
  Quotient.out v

def VPlaceWeight {K : Type} [Field K] {p : Nat.Primes} (v : VPlace K p) : ℝ :=
  Nat.card {w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K p // VPlace.mk w = v} /
    (Nat.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K p) : ℝ)

theorem VPlaceWeight_pos {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : VPlace K p) : 0 < VPlaceWeight v := by
  have : Nonempty {w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K p // VPlace.mk w = v} :=
    ⟨⟨_, Quotient.out_eq v⟩⟩
  unfold VPlaceWeight
  exact div_pos (by exact_mod_cast Nat.card_pos) (by exact_mod_cast Nat.card_pos)

noncomputable instance instFintypeVPlace {K : Type} [Field K] [NumberField K] {p : Nat.Primes} :
    Fintype (VPlace K p) := by
  classical
  haveI : Nonempty (VPlace K p) := Nonempty.map VPlace.mk inferInstance
  exact Fintype.ofInjective VPlaceRep (Function.LeftInverse.injective Quotient.out_eq)

theorem sum_VPlaceWeight {K : Type} [Field K] [NumberField K] {p : Nat.Primes} :
    ∑ v : VPlace K p, VPlaceWeight v = 1 := by
  classical
  have hmul : ∑ v : VPlace K p, VPlaceWeight v * (1 : ℝ) =
      (∑ _w : Conjectures.Bsd.ShaAvCoarseV1.FinEmb K p, (1 : ℝ)) /
        Fintype.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K p) := by
    rw [← Fintype.sum_fiberwise VPlace.mk, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      VPlaceWeight, Nat.card_eq_fintype_card]
    ring
  have hne : (Fintype.card (Conjectures.Bsd.ShaAvCoarseV1.FinEmb K p) : ℝ) ≠ 0 := by positivity
  simpa [hne] using hmul

end Conjectures.Bsd.ShaAvImpossibleV1
