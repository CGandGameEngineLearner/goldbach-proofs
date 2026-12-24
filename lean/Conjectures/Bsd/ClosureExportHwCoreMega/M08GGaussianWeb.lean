import Conjectures.Bsd.ClosureExportHwCoreMega.M05ArCoreLattice

/-!
Faithful zero-sugar signature export for HeckeWeil G Gaussian web stack:
frames, webs, copy slots, GLQ shears, blocks, bare stages, tests,
feasibility, height reset, robustness, flips, Gaussian cores, upgrade,
and clock tangency API.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/HeckeWeil/G/{Copies,Reset,Gaussian,Clock,Stage,Web,Recode}
-/

noncomputable section

namespace Conjectures.Bsd.HwCoreMega.G

open Conjectures.Bsd.HwCoreMega.AR Filter
open scoped Topology

/-- Copy slots for equal-width blocks (G.Copies). -/
structure Slots where
  idx : Type
  fin : Fintype idx
  ne : Nonempty idx

abbrev Slots.two : Slots := ⟨Bool, inferInstance, inferInstance⟩

abbrev Slots.GLQ (I : Slots) := (I.idx → ℚ) ≃ₗ[ℚ] (I.idx → ℚ)

/-- Monoidal frame of registers and gates (G.Frame / G.Web). -/
structure Frame where
  Obj : Type
  unit : Obj
  prod : Obj → Obj → Obj
  copy : Slots → Obj
  Hom : Obj → Obj → Type
  id : ∀ A : Obj, Hom A A
  comp : ∀ {A B C : Obj}, Hom A B → Hom B C → Hom A C
  tensorHom : ∀ {A B C D : Obj}, Hom A B → Hom C D → Hom (prod A C) (prod B D)
  pow : Obj → ℕ → Obj

/-- Web assigning pointed metric spaces to frame registers. -/
structure Web (F : Frame) where
  carrier : F.Obj → Type
  wbt : ∀ A : F.Obj, WBTCone (carrier A)
  act : ∀ {A B : F.Obj}, F.Hom A B → carrier A → carrier B
  ten : ∀ {A B : F.Obj}, carrier A → carrier B → carrier (F.prod A B)
  stack : ∀ (I : Slots) {A : F.Obj}, (I.idx → carrier A) → carrier (F.prod (F.copy I) A)
  mix : ∀ (I : Slots) {A : F.Obj}, I.GLQ → carrier (F.prod (F.copy I) A) → carrier (F.prod (F.copy I) A)
  powPt : ∀ {A : F.Obj}, carrier A → ∀ n : ℕ, carrier (F.pow A n)

/-- Centering predicate on a web coordinate (len = 0). -/
def Center {F : Frame} {W : Web F} {A : F.Obj} (x : W.carrier A) : Prop :=
  letI := W.wbt A
  AR.len x = 0

/-- Recoding morphism between frames (G.Recode). -/
structure Recode (F H : Frame) where
  mapObj : F.Obj → H.Obj
  mapHom : ∀ {A B : F.Obj}, F.Hom A B → H.Hom (mapObj A) (mapObj B)
  zip : ∀ A B : F.Obj, H.Hom (H.prod (mapObj A) (mapObj B)) (mapObj (F.prod A B))
  zipInv : ∀ A B : F.Obj, H.Hom (mapObj (F.prod A B)) (H.prod (mapObj A) (mapObj B))

/-- Bare stage: generic web, local webs, and solar maps (G.Stage). -/
structure Bare {P : Type} (ν : P → ℝ) where
  ν_nonneg : ∀ v : P, 0 ≤ ν v
  F : Frame
  X : Web F
  Y : P → Web F
  R : ∀ (v : P) {A : F.Obj}, X.carrier A → (Y v).carrier A
  solar : ∀ (v : P) {A : F.Obj},
    letI : WBTCone (X.carrier A) := X.wbt A
    letI : WBTCone ((Y v).carrier A) := (Y v).wbt A
    AxialSolar (fun x : X.carrier A => R v x)

abbrev HeightFn {P : Type} {ν : P → ℝ} (S : Bare ν) :=
  ∀ {A : S.F.Obj}, S.X.carrier A → WithTop ℝ

/-- Stage equipped with a geometric height function. -/
structure Stage {P : Type} (ν : P → ℝ) extends Bare ν where
  h : HeightFn toBare
  h_nonneg : ∀ {A : F.Obj} (x : X.carrier A), 0 ≤ h x
  h_anchor : ∀ {A : F.Obj} (t : ℝ),
    letI : WBTCone (X.carrier A) := X.wbt A
    h (AR.anchor (X := X.carrier A) t) = 0

/-- Test family of generic/local point pairs (G.Reset.Tests). -/
structure Tests {P : Type} {ν : P → ℝ} (S : Bare ν) where
  must : Finset P
  test : ∀ {A : S.F.Obj}, S.X.carrier A → (∀ v : P, (S.Y v).carrier A) → Prop
  aligned : ∀ {A : S.F.Obj} {m : S.X.carrier A} {z}, test m z →
    ∀ v : P, v ∉ must → z v = S.R v m
  centered : ∀ {A : S.F.Obj} {m : S.X.carrier A} {z}, test m z →
    ∀ v : P,
      letI : WBTCone (S.X.carrier A) := S.X.wbt A
      letI : WBTCone ((S.Y v).carrier A) := (S.Y v).wbt A
      Center (W := S.Y v) (A := A) (AR.shift (X := (S.Y v).carrier A) (z v) (-AR.len (L := S.X.carrier A) m))
  anchor : ∀ (A : S.F.Obj) (t : ℝ),
    letI : WBTCone (S.X.carrier A) := S.X.wbt A
    test (AR.anchor (X := S.X.carrier A) t) (fun v =>
      letI : WBTCone ((S.Y v).carrier A) := (S.Y v).wbt A
      AR.anchor (X := (S.Y v).carrier A) t)
  act : ∀ {A B : S.F.Obj} {m : S.X.carrier A} {z} (g : S.F.Hom A B),
    test m z → test (S.X.act g m) (fun v => (S.Y v).act g (z v))
  ten : ∀ {A B : S.F.Obj} {m : S.X.carrier A} {m' : S.X.carrier B} {z z'},
    test m z → test m' z' →
    test (S.X.ten m m') (fun v => (S.Y v).ten (z v) (z' v))

/-- Charge lower bound for a bare stage (G.Reset.Bare.fee). -/
def Bare.fee {P : Type} {ν : P → ℝ} (S : Bare ν) (s : Finset P)
    {A : S.F.Obj} (x m : S.X.carrier A) (z : ∀ v : P, (S.Y v).carrier A) : ℝ :=
  letI : WBTCone (S.X.carrier A) := S.X.wbt A
  ∑ v ∈ s, ν v * (
    letI : WBTCone ((S.Y v).carrier A) := (S.Y v).wbt A
    AR.charge (fun a : S.X.carrier A => S.R v a) x (z v) - AR.pair x m)

abbrev Quotes {P : Type} {ν : P → ℝ} (S : Bare ν) :=
  ∀ {A : S.F.Obj}, S.X.carrier A → ℝ → Prop

/-- Product-closed feasibility predicate (G.Reset.Feasible). -/
structure Feasible {P : Type} {ν : P → ℝ} {S : Bare ν} (T : Tests S) (q : Quotes S) : Prop where
  zero : ∀ A : S.F.Obj,
    letI : WBTCone (S.X.carrier A) := S.X.wbt A
    q (0 : S.X.carrier A) 0
  ticks : ∀ (A : S.F.Obj) (I : Slots) (f : I.idx → ℝ),
    letI : WBTCone (S.X.carrier A) := S.X.wbt A
    q (S.X.stack I (fun i => AR.anchor (X := S.X.carrier A) (f i))) 0
  ten : ∀ {A B : S.F.Obj} {x : S.X.carrier A} {y : S.X.carrier B} {a b : ℝ},
    q x a → q y b → q (S.X.ten x y) (a + b)
  fee_le : ∀ {A : S.F.Obj} {x : S.X.carrier A} {a : ℝ},
    q x a → ∀ {s : Finset P}, T.must ⊆ s →
    ∀ {m z}, T.test m z → S.fee s x m z ≤ a

/-- Height-witness lower bounds after reset (G.Reset.Witnessed). -/
structure Witnessed {P : Type} {ν : P → ℝ} {S : Bare ν} (T : Tests S) (h : HeightFn S) : Prop where
  lower : ∀ {A : S.F.Obj} (x : S.X.carrier A) {s : Finset P}, T.must ⊆ s →
    ∀ {m z}, T.test m z → (S.fee s x m z : WithTop ℝ) ≤ h x
  witness : ∀ {A : S.F.Obj} (x : S.X.carrier A) (a : ℝ), (a : WithTop ℝ) < h x →
    ∃ (n : ℕ) (_ : 0 < n) (B : S.F.Obj) (y : S.X.carrier B)
      (s : Finset P) (_ : T.must ⊆ s) (m : S.X.carrier (S.F.prod (S.F.pow A n) B))
      (z : ∀ v : P, (S.Y v).carrier (S.F.prod (S.F.pow A n) B)),
      T.test m z ∧
      ((n * a : ℝ) : WithTop ℝ) + h y < (S.fee s (S.X.ten (S.X.powPt x n) y) m z : WithTop ℝ)

/-- Robustness of height lower bounds under tensor-power perturbations. -/
def Robust {P : Type} {ν : P → ℝ} (R : Stage ν) : Prop :=
  ∀ {A : R.F.Obj} (x : R.X.carrier A) (a : ℝ), (a : WithTop ℝ) < R.h x →
    ∃ C : ℝ, ∀ (n : ℕ) (y : R.X.carrier (R.F.pow A n)),
      letI := R.X.wbt (R.F.pow A n)
      ((n * a - C * Real.sqrt n * dist y (R.X.powPt x n) : ℝ) : WithTop ℝ) ≤ R.h y

/-- Height reset API (G.Reset.ResetAPI). -/
class ResetAPI : Prop where
  exists_height : ∀ {P : Type} {ν : P → ℝ} {S : Bare ν} {T : Tests S} {q : Quotes S},
    Feasible T q →
    ∃ h : HeightFn S, (∀ {A} (x : S.X.carrier A), 0 ≤ h x) ∧ Witnessed T h ∧
      ∀ {A} {x : S.X.carrier A} {a : ℝ}, q x a → h x ≤ (a : WithTop ℝ)
  robust : ∀ {P : Type} {ν : P → ℝ} (R : Stage ν) (T : Tests R.toBare),
    Witnessed T R.h → Robust R

/-- Centered Gaussian score predicate (G.Gaussian.Normal). -/
def Normal {X : Type*} [WBT X] (x : X) : Prop :=
  ∀ t : ℝ, call 0 x t =
    ∫ a, max (a - t) 0 ∂(ProbabilityTheory.gaussianReal 0 (size x ^ 2).toNNReal)

/-- Embedding on centered points (G.Gaussian.CEmb). -/
structure CEmb {F H : Frame} (W : Web F) (V : Web H) (r : Recode F H) where
  pt : ∀ {A : F.Obj}, W.carrier A → V.carrier (r.mapObj A)
  center : ∀ {A : F.Obj} {x : W.carrier A}, Center x → Center (pt x)
  dist_eq : ∀ {A : F.Obj} {x y : W.carrier A}, Center x → Center y →
    letI := W.wbt A
    letI := V.wbt (r.mapObj A)
    dist (pt x) (pt y) = dist x y

/-- Tail flips over a frame recoding (G.Gaussian.Flips). -/
structure Flips {F H : Frame} (r : Recode F H) where
  gate : ℕ → ∀ A : F.Obj, H.Hom (r.mapObj A) (r.mapObj A)
  sq : ∀ (n : ℕ) (A : F.Obj), H.comp (gate n A) (gate n A) = H.id (r.mapObj A)

/-- Extension step between stages (G.Gaussian.Step). -/
structure Step {P : Type} {ν : P → ℝ} (S T : Stage ν) where
  r : Recode S.F T.F
  gen : CEmb S.X T.X r
  loc : ∀ v : P, CEmb (S.Y v) (T.Y v) r
  height_le : ∀ {A : S.F.Obj} {x : S.X.carrier A}, Center x → T.h (gen.pt x) ≤ S.h x

/-- Entropy core subspace over a recoding (G.Gaussian.Core). -/
structure Core {F H : Frame} {W : Web F} {V : Web H} {r : Recode F H}
    (e : CEmb W V r) (f : Flips r) where
  set : ∀ A : F.Obj, Set (V.carrier (r.mapObj A))
  center : ∀ {A : F.Obj} {x}, x ∈ set A → Center x
  closed : ∀ A : F.Obj,
    letI := V.wbt (r.mapObj A)
    IsClosed (set A)
  incl : ∀ {A : F.Obj} {x : W.carrier A}, Center x → e.pt x ∈ set A
  flip_set : ∀ (n : ℕ) {A : F.Obj} {x}, x ∈ set A → V.act (f.gate n A) x ∈ set A

/-- Gaussian upgrade witness for an arbitrary stage (G.Gaussian.Upgrade). -/
structure Upgrade {P : Type} {ν : P → ℝ} (S : Stage ν) where
  T : Stage ν
  robust : Robust T
  step : Step S T
  flips : Flips step.r
  X : Core step.gen flips
  Y : ∀ v : P, Core (step.loc v) flips
  normal : ∀ {A : S.F.Obj} {x : T.X.carrier (step.r.mapObj A)}, x ∈ X.set A →
    letI : WBTCone (T.X.carrier (step.r.mapObj A)) := T.X.wbt (step.r.mapObj A)
    Normal x

/-- Gaussian extension API (G.Gaussian.GaussianAPI). -/
class GaussianAPI : Prop where
  upgrade : ∀ {P : Type} {ν : P → ℝ} (S : Stage ν), Nonempty (Upgrade S)

/-- Clock hypothesis in mark form (G.Clock.Clocked). -/
def Clocked {F : Frame} {W : Web F} {A : F.Obj} (D y : W.carrier A) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ ε : ℝ, 0 < ε →
    letI := W.wbt A
    ∃ (M : Type) (_ : Fintype M) (p : (M → ℝ) → W.carrier A) (d : M → ℝ),
      (∀ f s, p (fun m => f m + s) = shift (p f) s) ∧
      dist (p d) (dil t D) < ε ∧
      ∀ (I : Slots) (e : M → Equiv.Perm I.idx) (f : I.idx → ℝ),
        ∃ g : F.Hom (F.prod (F.copy I) A) (F.prod (F.copy I) A),
          W.act g (W.ten (letI := W.wbt (F.copy I); (0 : W.carrier (F.copy I))) y) =
            W.ten (letI := W.wbt (F.copy I); (0 : W.carrier (F.copy I))) y ∧
          W.act g (W.stack I (fun i => AR.anchor (X := W.carrier A) (f i))) =
            W.stack I (fun i => p (fun m => f (e m i)))

def FeeBound {P : Type} {ν : P → ℝ} {S : Bare ν} (T : Tests S) (s : Finset P)
    {A : S.F.Obj} (x : S.X.carrier A) (a : ℝ) : Prop :=
  ∀ ⦃m z⦄, T.test m z → S.fee s x m z ≤ a

def ChargeBound {P : Type} {ν : P → ℝ} {S : Bare ν} (T : Tests S) (s : Finset P)
    {A : S.F.Obj} (x : S.X.carrier A) (a : ℝ) : Prop :=
  ∀ I : Slots,
    letI : WBTCone (S.X.carrier (S.F.copy I)) := S.X.wbt (S.F.copy I)
    FeeBound T s (S.X.ten (0 : S.X.carrier (S.F.copy I)) x) a

def Touch {X : Type*} [Cone X] (D x y : X) : Prop :=
  Tendsto (fun t => dist (cadd (dil t D) x) (cadd (dil t D) y)) atTop (𝓝 0)

/-- Clock degeneracy API (G.Clock.ClockAPI). -/
class ClockAPI : Prop where
  degen : ∀ {P : Type} {ν : P → ℝ} {S : Bare ν} {T : Tests S}
    {s : Finset P} {A B : S.F.Obj} {D x y : S.X.carrier A},
    letI := S.X.wbt A
    Clocked D y → Touch D x y → ∀ (z : S.X.carrier B) (a : ℝ),
    ChargeBound T s (S.X.ten z x) a → ChargeBound T s (S.X.ten z y) a

end Conjectures.Bsd.HwCoreMega.G
