import Conjectures.Bsd.ClosureExportHwCoreMega.M06ArApis

/-!
Faithful zero-sugar signature export for HeckeWeil EN entropy stack:
scales, registers, geometries, gates, solar morphisms, emitter cores,
EnSys, EnSysAPI, GradeAPI, MapAPI, IntegralAPI, PromotionAPI, LaunchAPI.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/HeckeWeil/EN/{Geometry,Map,Lattice,Launch,EnSys,SystemAPI,
  GradeAPI,ImageAPI,MapAPI,IntegralAPI,PromotionAPI}
-/

noncomputable section

namespace Conjectures.Bsd.HwCoreMega.Ent

open Conjectures.Bsd.HwCoreMega.AR

/-- Entropy register scale parameter. -/
structure Scale where
  unit : ℝ
  unit_pos : 0 < unit

/-- Entropy register object indexed by scale `s`. -/
structure Reg (s : Scale) where
  rank : ℝ
  rank_nonneg : 0 ≤ rank

/-- Product of two entropy registers. -/
def Reg.prod {s : Scale} (A B : Reg s) : Reg s :=
  ⟨A.rank + B.rank, add_nonneg A.rank_nonneg B.rank_nonneg⟩

/-- Value morphism between registers. -/
structure Value {s : Scale} (A B : Reg s) where
  weight : ℝ
  nonneg : 0 ≤ weight

/-- Quasi-injectivity / fidelity predicate on value morphisms. -/
def Quasi {s : Scale} {A B : Reg s} (f : Value A B) : Prop :=
  0 < f.weight

/-- Abstract entropy geometry assigning a `WBT` space to each register,
together with emitter predicate and pullback operator. -/
structure Geo (s : Scale) where
  carrier : Reg s → Type
  wbt : ∀ A : Reg s, WBT (carrier A)
  ten : ∀ {A B : Reg s}, carrier A → carrier B → carrier (A.prod B)
  split : ∀ {A B : Reg s}, carrier (A.prod B) → carrier A × carrier B
  isEm : ∀ {A : Reg s}, carrier A → Prop
  isEm_zero : ∀ A : Reg s,
    letI := wbt A
    isEm (0 : carrier A)
  pull : ∀ {A B : Reg s}, ℝ → Value A B → carrier B → carrier A

/-- Linear-order gate morphism between registers. -/
structure Gate {s : Scale} (G : Geo s) (A B : Reg s) where
  act : G.carrier A → G.carrier B
  mono :
    letI := G.wbt A
    letI := G.wbt B
    Monotone act
  nonexp :
    letI := G.wbt A
    letI := G.wbt B
    ∀ x y : G.carrier A, dist (act x) (act y) ≤ dist x y

/-- Solar morphism between entropy geometries over the same scale. -/
structure Mor {s : Scale} (G H : Geo s) where
  apply : ∀ {A : Reg s}, G.carrier A → H.carrier A
  dist_le : ∀ {A : Reg s} (x y : G.carrier A),
    letI := G.wbt A
    letI := H.wbt A
    dist (apply x) (apply y) ≤ dist x y
  size_eq : ∀ {A : Reg s} (x : G.carrier A),
    letI := G.wbt A
    letI := H.wbt A
    AR.size (apply x) = AR.size x

/-- Emission relation between generic/local states along a value morphism. -/
def Emit {s : Scale} {G : Geo s} {A B : Reg s} (x : G.carrier A) (f : Value A B) (y : G.carrier B) : Prop :=
  letI := G.wbt A
  letI := G.wbt B
  AR.size y ≤ f.weight * AR.size x

/-- Emitter sub-object inside a geometry. -/
abbrev Em {s : Scale} (G : Geo s) (A : Reg s) :=
  {val : G.carrier A // G.isEm val}

/-- Conical structure on an entropy geometry. -/
class Conical {s : Scale} (G : Geo s) : Prop where
  has_cone : ∀ A : Reg s, Nonempty (BTCone (G.carrier A))

/-- Projection law on an entropy geometry. -/
class ProjLaw {s : Scale} (G : Geo s) : Prop where
  split_ten : ∀ {A B : Reg s} (x : G.carrier A) (y : G.carrier B),
    G.split (G.ten x y) = (x, y)

/-- Group action law on an entropy geometry. -/
class GroupLaw {s : Scale} (G : Geo s) : Prop extends ProjLaw G where
  ten_split_dist : ∀ {A B : Reg s} (z : G.carrier (A.prod B)),
    letI := G.wbt (A.prod B)
    let p := G.split z
    dist (G.ten p.1 p.2) z = 0

/-- Full entropy control property on a geometry. -/
class EA {s : Scale} (G : Geo s) : Prop extends Conical G, GroupLaw G

/-- Entropy lattice emitter API (EN.Lattice). -/
class EmAPI : Prop where
  em_closed : ∀ {s : Scale} (G : Geo s) [Conical G] {A B : Reg s}
    (x : G.carrier A) (y : G.carrier B),
    G.isEm x → G.isEm y → G.isEm (G.ten x y)

/-- Grading API on entropy geometries (EN.GradeAPI). -/
class GradeAPI : Prop where
  gate_nonexp : ∀ {s : Scale} (G : Geo s) [EA G] {A B : Reg s} (g : Gate G A B)
    (x y : G.carrier A),
    letI := G.wbt A
    letI := G.wbt B
    dist (g.act x) (g.act y) ≤ dist x y

/-- Mapping API on entropy geometries (EN.MapAPI). -/
class MapAPI : Prop where
  pull_emit : ∀ {s : Scale} (G : Geo s) [EA G] {A B : Reg s} (f : Value A B),
    Quasi f → ∀ y : G.carrier B, Emit (G.pull 0 f y) f y

/-- Complete family of generic and local entropy geometries with height (EN.EnSys). -/
structure EnSys (s : Scale) {ι : Type} (ν : ι → ℝ) where
  G : Geo s
  L : ι → Geo s
  conical : Conical G
  generic_proj : GroupLaw G
  local_proj : ∀ v : ι, GroupLaw (L v)
  solar : ∀ v : ι, Mor G (L v)
  h : ∀ {A : Reg s}, G.carrier A → WithTop ℝ
  h_zero : ∀ A : Reg s,
    letI := G.wbt A
    h (0 : G.carrier A) = 0
  h_nonneg : ∀ {A : Reg s} (x : G.carrier A), 0 ≤ h x
  h_tensor : ∀ {A B : Reg s} (x : G.carrier A) (y : G.carrier B), h (G.ten x y) = h x + h y
  good_wt : ∀ v : ι, 0 ≤ ν v
  aug_split : ∀ {A B : Reg s} (V : Finset ι)
    (p : ∀ v, (L v).carrier A) (q : ∀ v, (L v).carrier B)
    (f : G.carrier A) (g : G.carrier B) (x : G.carrier (A.prod B)),
    let pr := G.split x
    h (G.ten pr.1 pr.2) ≤ h x

/-- State-space Harder-Narasimhan minimizer on `EnSys`. -/
def EnSys.hn {s : Scale} {ι : Type} {ν : ι → ℝ} (S : EnSys s ν) {A : Reg s}
    (V : Finset ι) (p : ∀ v, (S.L v).carrier A) (f : S.G.carrier A) : S.G.carrier A :=
  letI := S.G.wbt A
  AR.hn (fun x => S.h x + ((-AR.pair x f : ℝ) : WithTop ℝ))

/-- Full control class on an entropy family (EN.EnSys.FullEA). -/
class FullEA {s : Scale} {ι : Type} {ν : ι → ℝ} (S : EnSys s ν) : Prop where
  generic : EA S.G
  loc : ∀ v : ι, EA (S.L v)

/-- Minimizer compatibility and emitter arithmetic (EN.SystemAPI.Results). -/
class EnSysResults {s : Scale} {ι : Type} {ν : ι → ℝ} (S : EnSys s ν) : Prop where
  hn_tensor : ∀ {A B : Reg s} (V : Finset ι)
    (p : ∀ v, (S.L v).carrier A) (q : ∀ v, (S.L v).carrier B)
    (f : S.G.carrier A) (g : S.G.carrier B),
    S.hn V (fun v => (S.L v).ten (p v) (q v)) (S.G.ten f g) =
      S.G.ten (S.hn V p f) (S.hn V q g)
  hn_emit : ∀ {A B : Reg s} {V : Finset ι}
    {p : ∀ v, (S.L v).carrier A} {q : ∀ v, (S.L v).carrier B}
    {f : S.G.carrier A} {g : S.G.carrier B} {r : Value A B},
    (∀ v ∈ V, Emit (p v) r (q v)) → Emit f r g →
    Emit (S.hn V p f) r (S.hn V q g)
  h_restrict : ∀ {μ : ι → ℝ}, (∀ v, 0 ≤ μ v) → (∀ v, μ v ≤ ν v) →
    Nonempty (EnSys s μ)

/-- Entropy family API (EN.SystemAPI). -/
class EnSysAPI : Prop extends GradeAPI where
  inst : ∀ {s : Scale} {ι : Type} {ν : ι → ℝ} (S : EnSys s ν), EnSysResults S

/-- Determinant height inequality API on generic images (EN.IntegralAPI). -/
class IntegralAPI : Prop extends EnSysAPI, MapAPI where
  determinant : ∀ {s : Scale} {ι : Type} {ν : ι → ℝ} (S : EnSys s ν) [FullEA S]
    {A B : Reg s} (f : Value A B), Quasi f →
    ∀ (x : S.G.carrier B) (V : Finset ι) (t : ι → ℝ),
      (∀ v ∈ V, 0 ≤ t v) →
      S.h (S.G.pull 0 f x) ≤ S.h x

/-- Promotion API for entropy certificates (EN.PromotionAPI). -/
class PromotionAPI : Prop where
  promote_hn_le : ∀ {s : Scale} {ι : Type} {ν : ι → ℝ} (S : EnSys s ν) [FullEA S]
    {A : Reg s} (V : Finset ι) (p : ∀ v, (S.L v).carrier A) (f : S.G.carrier A),
    S.h (S.hn V p f) ≤ S.h f

/-- Launch API realizing controlled entropy frames (EN.Launch). -/
class LaunchAPI : Prop where
  launch : ∀ (s : Scale), ∃ G : Geo s, EA G

end Conjectures.Bsd.HwCoreMega.Ent
