import Conjectures.Bsd.ClosureShaAvInitialBaseV1.M01InitBase

/-!
ClosureShaAvInitialBaseV1 part 2/7 (11 spec modules).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvInitialBaseV1

-- === BEGIN OAI.NumberTheory.Transcendence.Tensor.Layout ===
section
/-!
# Layouts for finite tensors

Our tensors are arrays `X → K` where `X` is typically built from products,
dependent function types, etc. The layout describes how to interpret `X` as
a product over sites, while retaining convenient indices.

For example the same matrix `T : A × B → K` can live at sites `s,t` with
layout `(Layout.atom s A).prod (Layout.atom t B)`, including when the
sites coincide. `L.rel s x y` says `x,y` agree at site `s`; these tests are
usually easy by simp. Thus we can move, regroup, tensor, etc., without
depending on heterogeneous equalities.

For nonempty `X` the conditions mean `X` is exactly a product over sites:
the map into the product of the site quotients is bijective. We permit empty
tensor formats even on the empty site set (where this description need not
hold). We permit infinite site sets; a finite tensor format then has finite
layout support.

This file gives the definitions including restrictions and some basic API.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

structure Layout (S X : Type) where
  rel : S → X → X → Prop
  equivalence (s : S) : Equivalence (rel s)
  separate : ∀ {x y}, (∀ s, rel s x y) → x = y
  glue : ∀ (_ : X) (f : S → X), ∃ x, ∀ s, rel s x (f s)

variable {S S' X Y Z I K : Type}

namespace Layout

theorem ext {L M : Layout S X} (h : ∀ s x y, L.rel s x y ↔ M.rel s x y) : L = M := by
  have : L.rel = M.rel := by funext s x y; exact propext (h s x y)
  cases L; cases M; cases this; rfl

@[simp]
theorem refl (L : Layout S X) (s : S) (x : X) : L.rel s x x :=
  (L.equivalence s).refl x

theorem symm (L : Layout S X) {s : S} {x y : X} (h : L.rel s x y) : L.rel s y x :=
  (L.equivalence s).symm h

theorem trans (L : Layout S X) {s : S} {x y z : X}
    (h : L.rel s x y) (k : L.rel s y z) : L.rel s x z :=
  (L.equivalence s).trans h k

/-- Everything at a single site. -/
def atom (s : S) (X : Type) : Layout S X where
  rel t x y := t = s → x = y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  separate h := h s rfl
  glue _ f := ⟨_, fun _ e => congrArg f e.symm⟩

@[simp]
theorem rel_atom (s t : S) (x y : X) :
    (atom s X).rel t x y ↔ (t = s → x = y) := Iff.rfl

/-- Canonical layout on trivial formats. -/
def subsingle (S X : Type) [Subsingleton X] : Layout S X where
  rel _ _ _ := True
  equivalence _ := ⟨fun _ => ⟨⟩, id, fun _ => id⟩
  separate _ := Subsingleton.elim ..
  glue x _ := ⟨x, fun _ => ⟨⟩⟩

def prod (L : Layout S X) (M : Layout S Y) : Layout S (X × Y) where
  rel s a b := L.rel s a.1 b.1 ∧ M.rel s a.2 b.2
  equivalence s :=
    ⟨fun a => ⟨L.refl s a.1, M.refl s a.2⟩,
      fun h => ⟨L.symm h.1, M.symm h.2⟩,
      fun h k => ⟨L.trans h.1 k.1, M.trans h.2 k.2⟩⟩
  separate h := Prod.ext (L.separate fun s => (h s).1) (M.separate fun s => (h s).2)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue a.1 fun s => (f s).1
    obtain ⟨y,hy⟩ := M.glue a.2 fun s => (f s).2
    exact ⟨(x,y), fun s => ⟨hx s, hy s⟩⟩

def pi {A : I → Type} (L : ∀ i, Layout S (A i)) : Layout S (∀ i, A i) where
  rel s a b := ∀ i, (L i).rel s (a i) (b i)
  equivalence s :=
    ⟨fun a i => (L i).refl s (a i),
      fun h i => (L i).symm (h i),
      fun h k i => (L i).trans (h i) (k i)⟩
  separate h := funext fun i => (L i).separate fun s => h s i
  glue a f := by
    obtain ⟨x,hx⟩ := Classical.axiomOfChoice fun i => (L i).glue (a i) fun s => f s i
    exact ⟨x, fun s i => hx i s⟩

/-- Change tensor index presentation. -/
def comap (L : Layout S X) (e : Y ≃ X) : Layout S Y where
  rel s a b := L.rel s (e a) (e b)
  equivalence s := ⟨fun a => L.refl s (e a), fun h => L.symm h, fun h k => L.trans h k⟩
  separate h := e.injective (L.separate h)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue (e a) fun s => e (f s)
    exact ⟨e.symm x, by simpa only [Equiv.apply_symm_apply]⟩

/-- Rename or merge sites. -/
def map (L : Layout S X) (f : S → S') : Layout S' X where
  rel t x y := ∀ s, f s = t → L.rel s x y
  equivalence t :=
    ⟨fun x s _ => L.refl s x,
      fun h s e => L.symm (h s e),
      fun h k s e => L.trans (h s e) (k s e)⟩
  separate h := L.separate fun s => h (f s) s rfl
  glue x g := by
    obtain ⟨y,hy⟩ := L.glue x fun s => g (f s)
    exact ⟨y, fun t s e => e ▸ hy s⟩

abbrev pow (L : Layout S X) (n : ℕ) : Layout S (Fin n → X) := pi (fun _ => L)

abbrev wire (s t : S) (X : Type) := (atom s X).prod (atom t X)

abbrev triple (s t u : S) (X : Type) := (atom s X).prod (wire t u X)

abbrev shared (f : I → S) (X : Type) := pi (fun i => atom (f i) X)

variable (L : Layout S X) (M : Layout S Y)

@[simp]
theorem rel_subsingle [Subsingleton X] (s : S) (x y : X) :
    (subsingle S X).rel s x y := trivial

@[simp]
theorem rel_prod (s : S) (a b : X × Y) :
    (L.prod M).rel s a b ↔ L.rel s a.1 b.1 ∧ M.rel s a.2 b.2 := Iff.rfl

@[simp]
theorem rel_pi {A : I → Type} (Ls : ∀ i, Layout S (A i)) (s : S) (a b : ∀ i, A i) :
    (pi Ls).rel s a b ↔ ∀ i, (Ls i).rel s (a i) (b i) := Iff.rfl

@[simp]
theorem rel_comap (e : Y ≃ X) (s : S) (a b : Y) :
    (L.comap e).rel s a b ↔ L.rel s (e a) (e b) := Iff.rfl

@[simp]
theorem rel_map (f : S → S') (t : S') (x y : X) :
    (L.map f).rel t x y ↔ ∀ s, f s = t → L.rel s x y := Iff.rfl

def supp : Set S := {s | ∃ x y, ¬ L.rel s x y}

theorem rel_of_notMem {s : S} (h : s ∉ L.supp) (x y : X) : L.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x,y,hn⟩

/-- A function depending only on the site `s`. -/
def At (s : S) (f : X → K) : Prop :=
  ∀ x y, L.rel s x y → f x = f y

/-- A reindexing function that acts independently at each site. -/
def Local (f : X → Y) : Prop :=
  ∀ s, ∀ ⦃x y⦄, L.rel s x y → M.rel s (f x) (f y)

/-- A pure (simple) tensor: a finite product of site-local functions
times a scalar. Includes the zero tensor. -/
def Pure [CommMonoid K] (T : X → K) : Prop :=
  ∃ (s : Finset S) (c : K) (f : S → X → K),
    (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x

/-- Restriction in the direction `T` → `U`: apply a product of site-local
linear maps to `T`. For finite formats (as intended) `∑ᶠ` is just `∑`.
Using `∑ᶠ` keeps this definition independent of choices of `Fintype`s. -/
def Res (L : Layout S X) [CommSemiring K] (T : X → K)
    (M : Layout S Y) (U : Y → K) : Prop :=
  ∃ f : X × Y → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x,y)

theorem res_iff [Fintype X] [CommSemiring K] (T : X → K) (U : Y → K) :
    L.Res T M U ↔ ∃ f : X × Y → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x,y) := by
  simp only [Res, finsum_eq_sum_of_fintype]

end Layout

/-! ## Tensor products -/

def tmul [Mul K] (T : X → K) (U : Y → K) : X × Y → K :=
  fun p => T p.1 * U p.2

def tpi [Fintype I] {A : I → Type} [CommMonoid K]
    (T : ∀ i, A i → K) : (∀ i, A i) → K :=
  fun x => ∏ i, T i (x i)

abbrev tpow [CommMonoid K] (T : X → K) (n : ℕ) : (Fin n → X) → K :=
  tpi (fun _ => T)

@[simp] theorem tmul_apply [Mul K] (T : X → K) (U : Y → K) (p : X × Y) :
    tmul T U p = T p.1 * U p.2 := rfl

@[simp] theorem tpi_apply [Fintype I] {A : I → Type} [CommMonoid K]
    (T : ∀ i, A i → K) (x : ∀ i, A i) :
    tpi T x = ∏ i, T i (x i) := rfl

theorem tpow_apply [CommMonoid K] (T : X → K) (n : ℕ) (x : Fin n → X) :
    tpow T n x = ∏ i, T (x i) := rfl

/-! ## Shared labels -/

open Classical

def wire (X K : Type) [Zero K] [One K] : X × X → K :=
  fun p => if p.1 = p.2 then 1 else 0

def triple (X K : Type) [Zero K] [One K] : X × X × X → K :=
  fun p => if p.1 = p.2.1 ∧ p.1 = p.2.2 then 1 else 0

/-- Diagonal across the indices `I`. For empty `I` we set this to 1
(even when the label set is empty). -/
def shared (I X K : Type) [Zero K] [One K] : (I → X) → K :=
  fun p => if ∀ i j, p i = p j then 1 else 0

end OAI.NumberTheory.Transcendence.Tensor
end
end
end
-- === END OAI.NumberTheory.Transcendence.Tensor.Layout ===

-- === BEGIN OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Defs ===
section
/-! # Geometry interface for finite wire metrics

Following the spectral geometry argument (shifted crossing and its
consequences) in *Euclidean geometry in the asymptotic spectrum of
tensors*. We use classes of finite distance matrices instead of spaces and
ultralimits. Two outputs:
* Kirszbraun for wire metrics. This also extends auxiliary constraints.
* A non-tree wire metric yields the Euclidean plane.

See §2 of *Robust Euclidean tensor costs...* for context about the
ordinary and modular spectra.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

/-- We work with closed sets of distance matrices and therefore state
conditions as predicates on arbitrary matrices of reals. -/
abbrev Distance (I : Type) := I → I → ℝ

variable {I J : Type}

/-- Pull a distance matrix back to an arbitrary list of sites. -/
def Distance.pull (d : Distance J) (f : I → J) : Distance I := fun x y => d (f x) (f y)

/-- The pseudometric condition, as a predicate on distance matrices. -/
structure IsPseudo (d : Distance I) : Prop where
  self : ∀ x, d x x = 0
  comm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

abbrev IsPseudo.space {d : Distance I} (h : IsPseudo d) : PseudoMetricSpace I where
  dist := d
  dist_self := h.self
  dist_comm := h.comm
  dist_triangle := h.triangle

theorem isPseudo_dist (I : Type) [PseudoMetricSpace I] : IsPseudo (dist : Distance I) :=
  ⟨dist_self, dist_comm, dist_triangle⟩

/-- Strict violation of the four-point condition. -/
def NonTree (d : Distance I) : Prop :=
  ∃ a b c e, max (d a c + d b e) (d a e + d b c) < d a b + d c e

/-- A point a fraction of the way from a to b. -/
def Between (d : Distance I) (a b z : I) (t : ℝ) : Prop :=
  d a z = t * d a b ∧ d z b = (1-t) * d a b

/-- Metric conditions obtained from wire prices. -/
structure WireLaws (d : Distance I) : Prop extends IsPseudo d where
  /-- Joint convexity of distance (Busemann convexity). -/
  convex : ∀ a b z a' b' z', ∀ t ∈ Set.Icc (0 : ℝ) 1,
    Between d a b z t → Between d a' b' z' t →
    d z z' ≤ (1-t) * d a a' + t * d b b'
  /-- The numerical inequality from the shifted crossing. A replacement
must pay the cost of two wires in at least one of its two layouts. -/
  crossing : ∀ x y z w, ∀ t u δ : ℝ,
    0 < t → 0 < u → -(t^2+u^2) < δ → δ < t^2+u^2 → ∀ p p' m m',
    t * d x y + u * d z w ≤
    max
      (t * (d x p + d y p') + u * (d z p + d w p') + Real.sqrt (t^2+u^2+δ) * d p p')
      (t * (d x m + d y m') + u * (d w m + d z m') + Real.sqrt (t^2+u^2-δ) * d m m')

/-- Abstract family of finite pseudometrics, with insertion of intermediate
points and the laws from wire prices. -/
structure Family where
  good : ∀ {I : Type} [Fintype I] [Nonempty I], Distance I → Prop
  closed : ∀ (I : Type) [Fintype I] [Nonempty I], IsClosed {d : Distance I | good d}
  pull : ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d : Distance J}, good d → ∀ f : I → J, good (d.pull f)
  smul : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I}, good d →
    ∀ s : ℝ, 0 < s → good (s • d)
  insert : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I}, good d →
    ∀ a b : I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∃ d' : Distance (Option I), good d' ∧ d'.pull some = d ∧
      Between d' (some a) (some b) none t
  laws : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I}, good d → WireLaws d

/-- An extra condition to be preserved while inserting new points.
The condition can depend on an arbitrary marking of sites parametrized by A. -/
structure Constraint (F : Family) (A : Type) where
  holds : ∀ {I : Type} [Fintype I] [Nonempty I], (A → I) → Distance I → Prop
  closed : ∀ {I : Type} [Fintype I] [Nonempty I] (i : A → I), IsClosed {d | holds i d}
  pull : ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d : Distance J} (f : I → J) (i : A → I), holds (f ∘ i) d → holds i (d.pull f)
  good : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I} {i : A → I},
    holds i d → F.good d
  insert : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I} {i : A → I},
    holds i d → ∀ a b : I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∃ d' : Distance (Option I), holds (some ∘ i) d' ∧ d'.pull some = d ∧
      Between d' (some a) (some b) none t

/-- Results in the purely metric part of the argument. -/
class MetricResults : Prop where
  /-- Kirszbraun-type theorem with extra constraints. If the allowed
  distances are majorized by planar distances (with a fixed factor),
  more points can be added preserving the majorization. -/
  extend (F : Family) {A : Type} (C : Constraint F A)
    {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d : Distance I} {i : A → I} (h : C.holds i d)
    (f : I → J) (hf : Function.Injective f)
    (p : J → EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 ≤ s)
    (hd : ∀ a b, d a b ≤ s * dist (p (f a)) (p (f b))) :
    ∃ d' : Distance J, C.holds (f ∘ i) d' ∧ d'.pull f = d ∧
      ∀ a b, d' a b ≤ s * dist (p a) (p b)
  /-- A non-tree metric gives rise to planar metrics. -/
  plane (F : Family) {I : Type} [Fintype I] [Nonempty I] {d : Distance I}
    (hd : F.good d) (hnt : NonTree d) {J : Type} [Fintype J] [Nonempty J]
    (p : J → EuclideanSpace ℝ (Fin 2)) :
    F.good (fun x y => dist (p x) (p y))

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end
-- === END OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Defs ===

-- === BEGIN OAI.NumberTheory.ExtendedRiemannHypothesis.Rational (SIG-ONLY) ===
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField
def CriticalLine : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)
end OAI.NumberTheory.ExtendedRiemannHypothesis
-- === END OAI.NumberTheory.ExtendedRiemannHypothesis.Rational ===

-- === BEGIN OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.Uniqueness ===
section
/-!
# Euler denominators and L-functions in Corollary 1.2 are uniquely specified
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K : Type} [Field K] [NumberField K]
variable {D D' : FinitePrime K → ℂ → ℂ}

theorem HasHeckeEulerFactors.unique {χ : HeckeCharacter K}
    (h : HasHeckeEulerFactors χ D) (h' : HasHeckeEulerFactors χ D') : D = D' := by
  funext v s
  obtain ⟨x, hx⟩ := h.exists_uniformizer v
  rw [h.formula v x hx, h'.formula v x hx]

theorem HasArtinEulerFactors.unique
    {F : Type} [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ Gal(F/K) V}
    (h : HasArtinEulerFactors ρ D) (h' : HasArtinEulerFactors ρ D') : D = D' := by
  funext v s
  obtain ⟨w, hw⟩ := h.exists_prime v
  obtain ⟨g, hg⟩ := h.exists_frobenius w
  obtain ⟨_, hD⟩ := h.formula v w hw g hg
  obtain ⟨_, hD'⟩ := h'.formula v w hw g hg
  rw [hD, hD']

open Filter
open scoped Topology


end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
-- === END OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.Uniqueness ===

-- === BEGIN OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale ===
section
/-!
# Regular scales

Data and asymptotic parameter in the finite comparison, following Definition a:regular
with some harmless adjustments:

* Use integer powers rather than repeatedly handling floors and real powers. Our `J`
  is large (`≥100000`), fixed. `b` is the *integer* quantity corresponding to `m^ξ` (not
  the variable for log-period in Theorem a:oneinterval). We take `m=b^J`, `X=m^2 b^100`.
  Thus we are tuning the exponents to `δ=25/(J+50)` and `ξ=1/J` rather than `ξ=δ/1000`.
  There is still plenty of slack: e.g. `m^(2+60ξ) / X = b^(-40)`.
* Drop some unused regularity conditions on the bands (such as lower bounds on lengths
  of gaps). Allow the intervals making up bands to touch. Fix the buffer and interval
  count exponents to 100.
* Use a filter for the asymptotics rather than passing everywhere to sequences.

This file also defines `BandExcess` for arbitrary prime weights; for the weights from
an inverse Frobenius, see `Scale.Excess`.
-/

section
noncomputable section

open Filter Real Set

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- Prime scale. -/
def Xval (b m : ℕ) : ℝ := (m : ℝ)^2 * (b : ℝ)^100

/-- The fundamental band `L` and its trimmed core. -/
structure RegularL (b m q : ℕ) (L core : Band) : Prop where
  subset : L.carrier ⊆ Icc (1 / (b : ℝ)) (b : ℝ)
  card_le : L.card ≤ m^100
  fundamental : L.Fundamental q
  core_subset : core.carrier ⊆ L.carrier
  buffer : ∀ x ∈ core.carrier, ∀ y : ℝ, |y - x| ≤ 1 / (m : ℝ)^100 → y ∈ interior L.carrier
  core_length : log q - 1 / (m : ℝ)^3 ≤ core.logLength

/-- The band of dilations `H`. The constant `c` is a fixed positive real. -/
structure RegularH (b m : ℕ) (c : ℝ) (H : Band) : Prop where
  subset : H.carrier ⊆ Icc (1 / (b : ℝ)) (b : ℝ)
  le_card : c * log m ≤ H.card
  card_le : (H.card : ℝ) ≤ c⁻¹ * log m
  length : ∀ i ∈ H.intervals, c ≤ log i.2 - log i.1

/-- Prime excess persists throughout `H` for the given weight. -/
def BandExcess (b m q : ℕ) (H core : Band) (d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ s ∈ H.carrier, log q / d + (b : ℝ) / m ≤ core.weight (s / Xval b m) w

/-- Parameters held fixed in asymptotics, apart from field data and `q`. -/
structure ScaleParams where
  J : ℕ
  J_large : 100000 ≤ J
  c : ℝ
  c_pos : 0 < c

/-- Regular data at one scale, without field data. -/
structure Scale (q : ℕ) (P : ScaleParams) where
  b : ℕ
  m : ℕ
  u : ℕ
  b_ge : 2 ≤ b
  m_eq : m = b ^ P.J
  m_pow : m = q ^ u
  L : Band
  core : Band
  H : Band
  regL : RegularL b m q L core
  regH : RegularH b m P.c H

namespace Scale

/-- Asymptotic filter: `b` hence `m` and `X` tending to infinity.
Nontriviality need not be assumed; the prime excess lemma produces frequent excess at its
chosen parameters. -/
def large (q : ℕ) (P : ScaleParams) : Filter (Scale q P) :=
  comap b atTop

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

/-- Prime scale. -/
def X : ℝ := Xval s.b s.m

lemma X_eq : s.X = (s.m : ℝ)^2 * (s.b : ℝ)^100 := rfl

lemma b_pos : 0 < s.b := lt_of_lt_of_le (by decide) s.b_ge

lemma b_le_m : s.b ≤ s.m := by
  rw [s.m_eq]
  simpa using Nat.pow_le_pow_right s.b_pos (show 1 ≤ P.J from le_trans (by decide) P.J_large)

lemma m_ge : 2 ≤ s.m := s.b_ge.trans s.b_le_m

lemma m_pos : 0 < s.m := s.b_pos.trans_le s.b_le_m

lemma u_pos : 0 < s.u := by
  by_contra! h
  exact absurd s.m_ge (by rw [s.m_pow, Nat.eq_zero_of_le_zero h]; simp)

lemma X_pos : 0 < s.X := by
  rw [s.X_eq]
  have := s.b_pos
  have := s.m_pos
  positivity

lemma tendsto_b : Tendsto b (large q P) atTop := tendsto_comap

lemma tendsto_m : Tendsto m (large q P) atTop :=
  tendsto_atTop_mono b_le_m tendsto_b

lemma tendsto_b_real : Tendsto (fun s ↦ (s.b : ℝ)) (large q P) atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_b

lemma tendsto_m_real : Tendsto (fun s ↦ (s.m : ℝ)) (large q P) atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_m

lemma tendsto_X : Tendsto X (large q P) atTop :=
  ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_m_real).atTop_mul_atTop₀
    ((tendsto_pow_atTop (by decide : 100 ≠ 0)).comp tendsto_b_real)

end Scale

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end
end
-- === END OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Over ===
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open scoped TensorProduct NumberField
open Module

abbrev Over (K R : Type*) [Field K] [CommRing R] := R ⊗[ℤ] 𝓞 K

namespace Over

variable {K R S T ι : Type*} [Field K] [CommRing R] [CommRing S] [CommRing T]


variable (K) in
def ofL : R →+* Over K R := algebraMap R (Over K R)

variable (R) in
def ofR : 𝓞 K →+* Over K R :=
  Algebra.TensorProduct.includeRight.toRingHom

def lift (f : R →+* S) (g : 𝓞 K →+* S) : Over K R →+* S :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom fun _ _ =>
    Commute.all _ _).toRingHom

lemma ofL_apply (x : R) : ofL K x = x ⊗ₜ 1 := by rfl
lemma ofR_apply (x : 𝓞 K) : ofR R x = 1 ⊗ₜ x := by rfl

@[simp] lemma lift_tmul (f : R →+* S) (g : 𝓞 K →+* S) (x y) :
    lift f g (x ⊗ₜ y) = f x * g y := by simp [lift]

@[simp] lemma lift_ofL (f : R →+* S) (g : 𝓞 K →+* S) (x) :
    lift f g (ofL K x) = f x := by simp [ofL_apply]

@[simp] lemma lift_ofR (f : R →+* S) (g : 𝓞 K →+* S) (y) :
    lift f g (ofR R y) = g y := by simp [ofR_apply]

lemma ofL_mul_ofR (x : R) (y : 𝓞 K) : ofL K x * ofR R y = x ⊗ₜ y := by
  simp [ofL_apply,ofR_apply]

def map (f : R →+* S) : Over K R →+* Over K S :=
  lift ((ofL K).comp f) (ofR S)


@[simp] lemma map_ofL (f : R →+* S) (x : R) : map f (ofL K x) = ofL K (f x) := by
  simp [map]

@[simp] lemma map_ofR (f : R →+* S) (y : 𝓞 K) : map f (ofR R y) = ofR S y := by
  simp [map]

@[simp] lemma map_tmul (f : R →+* S) (x : R) (y : 𝓞 K) :
    map f (x ⊗ₜ y) = f x ⊗ₜ y := by simp [map, ofL_mul_ofR]

lemma map_map (f : R →+* S) (g : S →+* T) (x : Over K R) :
    map g (map f x) = map (g.comp f) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp_all
  | tmul _ _ => simp_all
  | add _ _ _ _ => simp_all

@[simp] lemma map_id (x : Over K R) : map (RingHom.id _) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp_all
  | tmul _ _ => simp_all
  | add _ _ _ _ => simp_all

variable (b : Basis ι ℤ (𝓞 K))

def coord (i : ι) : Over K R →ₗ[R] R := (b.baseChange R).coord i

lemma coord_apply (i) (x : Over K R) :
    coord b i x = (b.baseChange R).repr x i := by rfl

lemma ext {x y : Over K R} (h : ∀ i, coord b i x = coord b i y) : x = y :=
  (b.baseChange R).repr.injective (Finsupp.ext h)

@[simp] lemma coord_tmul (i) (x : R) (y : 𝓞 K) :
    coord b i (x ⊗ₜ y) = x * (b.repr y i : R) := by
  rw [coord_apply,Basis.baseChange_repr_tmul,zsmul_eq_mul,mul_comm]


@[simp] lemma coord_ofR (i) (y : 𝓞 K) :
    coord b i (ofR R y) = (b.repr y i : R) := by simp [ofR_apply]

@[simp] lemma coord_ofL_mul (i) (r : R) (x : Over K R) :
    coord b i (ofL K r * x) = r * coord b i x := by
  rw [ofL, ← Algebra.smul_def,map_smul,smul_eq_mul]

@[simp] lemma coord_map (i) (f : R →+* S) (x : Over K R) :
    coord b i (map f x) = f (coord b i x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp_all
  | tmul _ _ => simp_all
  | add _ _ _ _ => simp_all

lemma surj [Finite ι] (c : ι → R) : ∃ x, ∀ i, coord b i x = c i := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨x,h⟩ := (b.baseChange R).equivFun.surjective c
  exact ⟨x,fun i => by simpa [coord_apply] using congrFun h i⟩

lemma expand [Fintype ι] (x : Over K R) :
    ∑ i, ofL K (coord b i x) * ofR R (b i) = x := by
  simpa only [Basis.baseChange_apply, coord_apply,ofR_apply,ofL, ← Algebra.smul_def]
    using (b.baseChange R).sum_repr x


lemma ofL_dvd [Finite ι] (r : R) (x : Over K R) :
    ofL K r ∣ x ↔ ∀ i, r ∣ coord b i x := by
  constructor
  · rintro ⟨x,rfl⟩
    simp
  · intro h
    choose c hc using h
    obtain ⟨y,hy⟩ := surj b c
    exact ⟨y,ext b (fun i => by rw [coord_ofL_mul,hy,hc])⟩

variable {α : Type*} [NumberField K]

private lemma pi_bijective : Function.Bijective
    (RingHom.pi (fun a : α => map (K := K) (Pi.evalRingHom (fun _ => R) a))) := by
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  constructor
  · intro x y h
    apply ext b
    intro i
    ext a
    have ha : map (Pi.evalRingHom _ a) x = map (Pi.evalRingHom _ a) y := congrFun h a
    replace ha := congrArg (coord b i) ha
    rw [coord_map,coord_map] at ha
    exact ha
  · intro x
    obtain ⟨y,hy⟩ := surj b (fun i a => coord b i (x a))
    refine ⟨y,funext fun a => ext b (fun i => ?_)⟩
    change coord b i (map _ y) = _
    rw [coord_map,hy]
    rfl

variable (K R α) in
def pi : Over K (α → R) ≃+* (α → Over K R) :=
  RingEquiv.ofBijective _ pi_bijective


lemma pi_apply (x : Over K (α → R)) (a : α) :
    (pi K R α) x a = map (Pi.evalRingHom _ a) x := by rfl

@[simp] lemma coord_pi_symm (x : α → Over K R) (i) :
    coord b i ((pi K R α).symm x) = fun a => coord b i (x a) := by
  obtain ⟨y,rfl⟩ := (pi K R α).surjective x
  ext a
  rw [RingEquiv.symm_apply_apply,pi_apply,coord_map]
  rfl

/-- ℤ-linear base change -/
def lmap (f : R →+ S) : Over K R →+ Over K S :=
  (TensorProduct.map f.toIntLinearMap (.id : 𝓞 K →ₗ[ℤ] 𝓞 K)).toAddMonoidHom

omit [NumberField K] in
@[simp] lemma lmap_tmul (f : R →+ S) (x : R) (y : 𝓞 K) :
    lmap f (x ⊗ₜ y) = f x ⊗ₜ y := by simp [lmap]

omit [NumberField K] in
@[simp] lemma coord_lmap (f : R →+ S) (x : Over K R) (i) :
    coord b i (lmap f x) = f (coord b i x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp_all
  | tmul r y =>
    rw [lmap_tmul,coord_tmul,coord_tmul,mul_comm,mul_comm r,
      ← zsmul_eq_mul, ← zsmul_eq_mul,map_zsmul]
  | add _ _ _ _ => simp_all

end Over

end OAI.NumberTheory.RankCircuits
end
end
end
-- === END OAI.NumberTheory.RankCircuits.Over ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Place.Frobenius ===
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

/-- Unramified at p. -/
def Unram (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : Prop :=
  ¬ (p.val : ℤ) ∣ discr K

def IsInertia (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  ∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x‖ < 1

def IsFrobenius (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  ∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x ^ p.val‖ < 1

/-- A lift of Frobenius in the Galois case. -/
def frobeniusAt (v : FinEmb K p) : Gal(K/ℚ) :=
  Classical.epsilon (IsFrobenius v)

/-- Local contribution to log-root discriminant. -/
def diffLog (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : ℝ :=
  -Real.log ‖(discr K : Cp p)‖ / finrank ℚ K

end OAI.NumberTheory.RankCircuits
end
end
end
-- === END OAI.NumberTheory.RankCircuits.Place.Frobenius ===

-- === BEGIN OAI.NumberTheory.RankCircuits.WBase ===
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

/-- uniform complete ultrametric -/
class WBase (A : Type*) [NormedCommRing A] : Prop
    extends CompleteSpace A, IsUltrametricDist A where
  one_le : ‖(1 : A)‖ ≤ 1
  norm_pow (x : A) (n : ℕ) (hn : n ≠ 0) : ‖x ^ n‖ = ‖x‖ ^ n

instance (p : Nat.Primes) : WBase (Cp p) where
  one_le := norm_one.le
  norm_pow _ _ _ := norm_pow _ _

namespace W

variable (p : Nat.Primes)
variable {A : Type*} [NormedCommRing A]

/-- shift on ghost sequences -/
def shift (i : ℤ) : (ℤ → A) →+* (ℤ → A) where
  toFun x j := x (j + i)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable [NormedAlgebra (Cp p) A]

/-- arithmetic differential on nonprojected ghost sequences -/
def delta (x : ℤ → A) : ℤ → A :=
  (p.val : Cp p)⁻¹ • (x - shift (-1) x ^ p.val)


lemma p_unit : IsUnit (p.val : Cp p) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero)

lemma p_unit_alg (R : Type*) [CommRing R] [Algebra (Cp p) R] :
    IsUnit (p.val : R) := by
  simpa using (p_unit p).map (algebraMap (Cp p) R)

lemma delta_spec (x : ℤ → A) :
    (p.val : ℤ → A) * delta p x = x - shift (-1) x ^ p.val := by
  rw [delta, ← map_natCast (algebraMap (Cp p) (ℤ → A)), ← Algebra.smul_def,
    smul_smul, mul_inv_cancel₀ (p_unit p).ne_zero, one_smul]

lemma delta_shift (i : ℤ) (x : ℤ → A) :
    delta p (shift i x) = shift i (delta p x) := by
  ext j
  simp [delta, shift, add_right_comm j i]

lemma delta_zero : delta p (0 : ℤ → A) = 0 := by
  simp [delta, p.property.ne_zero]

lemma delta_one : delta p (1 : ℤ → A) = 0 := by simp [delta]

lemma delta_add (x y : ℤ → A) :
    delta p (x + y) = delta p x + delta p y -
      shift (-1) (∑ i ∈ Finset.Ioo 0 p.val,
        x ^ i * y ^ (p.val - i) * ((p.val.choose i / p.val : ℕ) : ℤ → A)) := by
  apply (p_unit_alg p _).mul_right_inj.mp
  rw [delta_spec, mul_sub, mul_add, delta_spec, delta_spec,
    ← map_pow, add_pow_prime_eq' p.property]
  simp only [map_add, map_mul, map_pow, map_natCast]
  ring


lemma delta_mul (x y : ℤ → A) :
    delta p (x * y) = delta p x * y + shift (-1) x ^ p.val * delta p y := by
  apply (p_unit_alg p _).mul_right_inj.mp
  rw [delta_spec, mul_add, ← mul_assoc, delta_spec,
    mul_left_comm (p.val : ℤ → A) _ (delta p y), delta_spec, map_mul, mul_pow]
  ring

/-- compatible to depth n -/
def Valid (n : ℕ) (x : ℤ → A) : Prop :=
  ∀ i, i < n → ∀ j, ‖(delta p)^[i] x j‖ ≤ 1

lemma Valid.shift (i : ℤ) {n : ℕ} {x : ℤ → A} (h : Valid p n x) :
    Valid p n (shift i x) := by
  have comm : Function.Commute (delta p) (W.shift (A := A) i) := delta_shift p i
  intro k hk j
  rw [comm.iterate_left k]
  exact h k hk (j + i)


lemma valid_succ {n : ℕ} {x : ℤ → A} :
    Valid p (n + 1) x ↔ (∀ j, ‖x j‖ ≤ 1) ∧ Valid p n (delta p x) := by
  constructor
  · exact fun h => ⟨h 0 (Nat.zero_lt_succ _), fun i hi => h (i+1) (Nat.succ_lt_succ hi)⟩
  · rintro ⟨h,g⟩ (_|i) hi
    · exact h
    · exact g i (Nat.lt_of_succ_lt_succ hi)

variable [WBase A]

private lemma valid_ring (n : ℕ) :
    ∃ S : Subring (ℤ → A), ∀ {x}, x ∈ S ↔ Valid p n x := by
  induction n with
  | zero =>
    refine ⟨⊤, ?_⟩
    simp [Valid]
  | succ n ih =>
    obtain ⟨S, e⟩ := ih
    have g {x : ℤ → A} : Valid p (n+1) x ↔ (∀ j, ‖x j‖ ≤ 1) ∧ delta p x ∈ S := by
      rw [valid_succ, e]
    have old {x : ℤ → A} (h : Valid p (n+1) x) : x ∈ S :=
      e.mpr (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have sh {x : ℤ → A} (h : x ∈ S) : shift (-1) x ∈ S :=
      e.mpr ((e.mp h).shift p (-1))
    have add {x y : ℤ → A} (hx : x ∈ S) (hy : y ∈ S) :
        delta p (x+y) ∈ S ↔ delta p x + delta p y ∈ S := by
      rw [delta_add]
      have c {x y} (h : y ∈ S) : x - y ∈ S ↔ x ∈ S :=
        ⟨fun hx => by simpa using S.add_mem hx h, fun hx => S.sub_mem hx h⟩
      exact c <| sh <| S.sum_mem fun _ _ =>
        S.mul_mem (S.mul_mem (S.pow_mem hx _) (S.pow_mem hy _)) (natCast_mem S _)
    refine ⟨{
      carrier := {x | Valid p (n+1) x}
      zero_mem' := g.mpr (by simp [delta_zero])
      one_mem' := g.mpr ⟨fun _ => WBase.one_le, by simp [delta_one]⟩, add_mem' := fun {x y} hx hy => g.mpr
        ⟨fun j => (IsUltrametricDist.norm_add_le_max (x j) (y j)).trans
          (max_le ((g.mp hx).1 _) ((g.mp hy).1 _)),
        (add (old hx) (old hy)).mpr (S.add_mem (g.mp hx).2 (g.mp hy).2)⟩
      mul_mem' := fun {x y} hx hy => g.mpr
        ⟨fun j => (norm_mul_le (x j) (y j)).trans
          (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right ((g.mp hx).1 _) (norm_nonneg _) ((g.mp hy).1 _)), by
          rw [delta_mul]
          exact S.add_mem (S.mul_mem (g.mp hx).2 (old hy))
            (S.mul_mem (S.pow_mem (sh (old hx)) _) (g.mp hy).2)⟩
      neg_mem' := fun {x} hx => g.mpr
        ⟨fun j => by simpa using (g.mp hx).1 j, by
          have h := (add (old hx) (S.neg_mem (old hx))).mp (by simp [delta_zero])
          simpa using S.add_mem (S.neg_mem (g.mp hx).2) h⟩
    }, Iff.rfl⟩

def finiteRing (n : ℕ) : Subring (ℤ → A) :=
  (valid_ring p n).choose

lemma mem_finiteRing {n : ℕ} {x : ℤ → A} :
    x ∈ finiteRing p n ↔ Valid p n x :=
  (valid_ring p n).choose_spec

variable (A) in
private def sub : Subring (ℤ → A) := ⨅ n, finiteRing p n

private lemma mem_sub {x : ℤ → A} :
    x ∈ sub p A ↔ ∀ n, Valid p n x := by
  simp [sub, Subring.mem_iInf, mem_finiteRing]

end W

/-- Bilateral ghost ring -/
def W (p : Nat.Primes) (A : Type*) [NormedCommRing A] [WBase A]
    [NormedAlgebra (Cp p) A] := ↥(W.sub p A)

namespace W

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A]
    [NormedAlgebra (Cp p) A]

instance : CommRing (W p A) := inferInstanceAs (CommRing ↥(sub p A))

def seq : W p A →+* (ℤ → A) := (sub p A).subtype

def ghost (i : ℤ) : W p A →+* A := (Pi.evalRingHom _ i).comp seq

lemma ghost_eq (i : ℤ) (x : W p A) : ghost i x = seq x i := by rfl

lemma ext {x y : W p A} (h : ∀ i, ghost i x = ghost i y) : x = y :=
  Subtype.ext (funext h)

lemma valid (x : W p A) (n : ℕ) : Valid p n (seq x) :=
  (mem_sub p).mp x.property n


lemma norm_ghost_le (i : ℤ) (x : W p A) : ‖ghost i x‖ ≤ 1 :=
  valid x 1 0 Nat.zero_lt_one i

def mk (x : ℤ → A) (h : ∀ n, Valid p n x) : W p A :=
  ⟨x, (mem_sub p).mpr h⟩

@[simp] lemma seq_mk (x : ℤ → A) (h : ∀ n, Valid p n x) :
    seq (mk x h) = x := by rfl

@[simp] lemma ghost_mk (x : ℤ → A) (h : ∀ n, Valid p n x) (i : ℤ) :
    ghost i (mk x h) = x i := by rfl

def phi (i : ℤ) : W p A ≃+* W p A where
  toFun x := mk (shift i (seq x)) fun n => (valid x n).shift p i
  invFun x := mk (shift (-i) (seq x)) fun n => (valid x n).shift p _
  left_inv x := ext fun j => by
    change seq x (j + -i + i) = seq x j
    simp
  right_inv x := ext fun j => by
    change seq x (j + i + -i) = seq x j
    simp
  map_add' _ _ := ext fun _ => rfl
  map_mul' _ _ := ext fun _ => rfl

@[simp] lemma ghost_phi (i j : ℤ) (x : W p A) :
    ghost j (phi i x) = ghost (j + i) x := by rfl

def D (x : W p A) : W p A :=
  mk (delta p (seq x)) fun n =>
    ((valid_succ p).mp (valid x (n+1))).2

lemma seq_D (x : W p A) : seq (D x) = delta p (seq x) := by rfl


lemma seq_inj : Function.Injective (seq (p := p) (A := A)) :=
  Subtype.val_injective

lemma seq_phi (i : ℤ) (x : W p A) : seq (phi i x) = shift i (seq x) := by rfl

lemma D_spec (x : W p A) :
    (p.val : W p A) * D x = x - phi (-1) x ^ p.val := by
  apply seq_inj
  simpa only [map_mul, map_natCast, seq_D, map_sub, map_pow, seq_phi]
    using delta_spec p (seq x)

/-- A single Teichmüller digit. -/
def IsTeich (x : W p A) : Prop := D x = 0

/-- Through the first k digits, depth is at least h. -/
def Deep (k : ℕ) (h : ℝ) (x : W p A) : Prop :=
  ∀ m, m < k → ∀ j : ℤ, (p.val : ℝ)^j * h ≤ Real.log p.val →
    ‖ghost j (D^[m] x)‖ ≤ Real.exp (-((p.val : ℝ)^j * h))

end W

abbrev Ainf (p : Nat.Primes) := W p (Cp p)


namespace W

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A]
    [NormedAlgebra (Cp p) A]
variable {α : Type*} (f : (α → Cp p) →+* A)
    (hf : ∀ g : α → Cp p, (∀ a, ‖g a‖ ≤ 1) → ‖f g‖ ≤ 1)

omit [WBase A] in
include hf in
/-- Map indicators into A, hence into W. -/
private lemma eval_valid (x : α → Ainf p) (n : ℕ) :
    Valid p n (fun j => f (fun a => ghost j (x a))) := by
  induction n generalizing x with
  | zero => simp [Valid]
  | succ n ih =>
    rw [valid_succ]
    refine ⟨fun j => hf _ (fun a => norm_ghost_le _ _), ?_⟩
    have h : delta p (fun j => f (fun a => ghost j (x a))) =
        (fun j => f (fun a => ghost j (D (x a)))) := by
      apply (p_unit_alg p _).mul_right_inj.mp
      rw [delta_spec]
      ext j
      change f _ - f _ ^ p.val = ((p.val : ℤ → A) j) * f _
      rw [Pi.natCast_apply, ← map_natCast f, ← map_mul, ← map_pow, ← map_sub]
      congr 1
      ext a
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.natCast_apply, Pi.pow_apply]
      simpa using congrArg (ghost j) (D_spec (x a)).symm
    rw [h]
    exact ih _


def eval
    (hf : ∀ g : α → Cp p, (∀ a, ‖g a‖ ≤ 1) → ‖f g‖ ≤ 1) :
    (α → Ainf p) →+* W p A where
  toFun x := mk _ (eval_valid f hf x)
  map_zero' := by apply W.ext; intro j; simp; exact map_zero f
  map_one' := by apply W.ext; intro j; simp; exact map_one f
  map_add' := by intros; apply W.ext; intro j; simp; rw [← map_add]; rfl
  map_mul' := by intros; apply W.ext; intro j; simp; rw [← map_mul]; rfl

@[simp] lemma ghost_eval (x : α → Ainf p) (j : ℤ) :
    ghost j (eval f hf x) = f (fun a => ghost j (x a)) := by rfl

variable (A) in
def scalar : Ainf p →+* W p A :=
  (eval ((algebraMap (Cp p) A).comp (Pi.evalRingHom (fun _ : Unit => Cp p) ())) (by
    intro g h
    change ‖algebraMap (Cp p) A (g ())‖ ≤ _
    rw [Algebra.algebraMap_eq_smul_one]
    exact (norm_smul_le _ _).trans (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (h ()) (norm_nonneg _) WBase.one_le))).comp
      (RingHom.pi fun _ => RingHom.id _)

@[simp] lemma ghost_scalar (x : Ainf p) (j : ℤ) :
    ghost j (scalar A x) = algebraMap (Cp p) A (ghost j x) := by rfl

lemma scalar_self (x : Ainf p) : scalar (Cp p) x = x := by apply W.ext; intro j; simp

end W


namespace W

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A]
    [NormedAlgebra (Cp p) A]

lemma Teich_exists_of_seq (x : ℤ → A) (h : ∀ j, x (j+1) = x j ^ p.val)
    (h₀ : ‖x 0‖ ≤ 1) : ∃ y : W p A, IsTeich y ∧ seq y = x := by
  have d : delta p x = 0 := by
    apply (p_unit_alg p _).mul_right_inj.mp
    rw [delta_spec, mul_zero, sub_eq_zero]
    ext j
    simpa [shift] using h (j + -1)
  have v (n) : Valid p n x := by
    cases n
    · simp [Valid]
    rw [valid_succ, d]
    refine ⟨fun j => ?_, ?_⟩
    · induction j using Int.induction_on with
      | zero => exact h₀
      | succ i ih =>
        rw [h, WBase.norm_pow _ _ p.property.ne_zero]
        exact pow_le_one₀ (norm_nonneg _) ih
      | pred i ih =>
        by_contra! h'
        have := one_lt_pow₀ h' p.property.ne_zero
        rw [← WBase.norm_pow _ _ p.property.ne_zero, ← h, sub_add_cancel] at this
        exact ih.not_gt this
    · simpa using (valid (0 : W p A) _)
  exact ⟨mk x v, seq_inj (by simpa [seq_D] using d), seq_mk _ _⟩


lemma teich_exists (x : Cp p) (h : ‖x‖ ≤ 1) :
    ∃ y : Ainf p, IsTeich y ∧ ghost 0 y = x := by
  choose root hroot using (fun z : Cp p => IsAlgClosed.exists_pow_nat_eq z p.property.pos)
  let seq' (i : ℤ) : Cp p := i.inductionOn' 0 x (fun _ _ z => z ^ p.val) (fun _ _ z => root z)
  have h₀ : seq' 0 = x := Int.inductionOn'_self
  have s (i) : seq' (i+1) = seq' i ^ p.val := by
    rcases le_or_gt 0 i with hi | hi
    · exact Int.inductionOn'_add_one hi
    · have : seq' ((i+1)-1) = root (seq' (i+1)) :=
        Int.inductionOn'_sub_one (by omega)
      rw [add_sub_cancel_right] at this
      rw [this]
      exact (hroot _).symm
  obtain ⟨y,g₁,g₂⟩ := Teich_exists_of_seq seq' s (by rwa [h₀])
  exact ⟨y,g₁,by rw [ghost_eq,g₂,h₀]⟩

variable (p)

def pflat : Ainf p :=
  (teich_exists _ (IsUltrametricDist.norm_natCast_le_one (Cp p) p.val)).choose

lemma pflat_spec : IsTeich (pflat p) ∧ ghost 0 (pflat p) = (p.val : Cp p) :=
  (teich_exists _ (IsUltrametricDist.norm_natCast_le_one (Cp p) p.val)).choose_spec

/-- generator at station zero -/
def xi : Ainf p := (p.val : Ainf p) - pflat p

end W

end OAI.NumberTheory.RankCircuits
end
end
end
-- === END OAI.NumberTheory.RankCircuits.WBase ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Config.Syntax ===
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField

/-- Open positive band. -/
structure Band where
  a : ℝ
  b : ℝ
  pos : 0 < a
  lt : a < b

theorem Band.pos' (b : Band) : 0 < b.b := b.pos.trans b.lt

/-- Installation slope per sensor. -/
def Band.rate (b : Band) : ℝ := Real.log ((b.a+b.b)^2 / (4*b.a*b.b))

variable {S : Scene} {K α β γ : Type} [Field K]

/-- A reading placed at a site. We retain only its partition. -/
structure Record (S : Scene) (α : Type) where
  site : S.Site
  eqv : Setoid α

/-- An algebraic-integer sensor centered on the core.
Convention: endpoints center ± size, slopes a (right / plus), b (left / minus). -/
structure Sensor (K α : Type) [Field K] where
  band : Band
  read : α → 𝓞 K
  center : ℝ
  size : ℝ

def Sensor.plus (x : Sensor K α) := x.center + x.size
def Sensor.minus (x : Sensor K α) := x.center - x.size

/-- Configuration. -/
structure Config (S : Scene) (K α : Type) [Field K] where
  records : Multiset (Record S α)
  sensors : Multiset (Sensor K α)

namespace Config

instance : Zero (Config S K α) := ⟨⟨0,0⟩⟩
instance : Add (Config S K α) :=
  ⟨fun x y => ⟨x.records+y.records, x.sensors+y.sensors⟩⟩

@[simp] theorem records_zero : (0 : Config S K α).records = 0 := rfl
@[simp] theorem sensors_zero : (0 : Config S K α).sensors = 0 := rfl
@[simp] theorem records_add (x y : Config S K α) :
    (x+y).records = x.records + y.records := rfl
@[simp] theorem sensors_add (x y : Config S K α) :
    (x+y).sensors = x.sensors + y.sensors := rfl

lemma ext {x y : Config S K α} (h1 : x.records = y.records) (h2 : x.sensors = y.sensors) : x = y := by cases x; cases y; congr
instance : AddCommMonoid (Config S K α) := {
  zero_add := fun _ => Config.ext (by simp) (by simp), add_zero := fun _ => Config.ext (by simp) (by simp), add_assoc := fun _ _ _ => Config.ext (by simp [add_assoc]) (by simp [add_assoc]), add_comm := fun _ _ => Config.ext (by simp [add_comm]) (by simp [add_comm]),
  nsmul := nsmulRec }

/-- Records alone separate labels. -/
def Sep (x : Config S K α) : Prop :=
  ∀ ⦃a b : α⦄, (∀ r ∈ x.records, r.eqv.r a b) → a = b

def Good (x : Config S K α) : Prop :=
  ∀ z ∈ x.sensors, 0 ≤ z.size

structure Valid (x : Config S K α) : Prop where
  sep : x.Sep
  good : x.Good

/-- Records at the site determine this reading. -/
def Holds (x : Config S K α) (p : S.Site) {B : Type*} (f : α → B) : Prop :=
  ∀ ⦃a b : α⦄, (∀ r ∈ x.records, r.site = p → r.eqv.r a b) → f a = f b

def record (p : S.Site) {B : Type*} (f : α → B) : Config S K α :=
  ⟨{⟨p,Setoid.ker f⟩},0⟩

def sensor (z : Sensor K α) : Config S K α :=
  ⟨0,{z}⟩

/-- Same as sensor. -/
abbrev mask (b : Band) (f : α → 𝓞 K) (c s : ℝ) : Config S K α :=
  sensor ⟨b,f,c,s⟩

/-- Transform records and sensors. -/
def map (r : Record S α → Record S β) (z : Sensor K α → Sensor K β) :
    Config S K α →+ Config S K β where
  toFun x := ⟨x.records.map r, x.sensors.map z⟩
  map_zero' := by simp; rfl
  map_add' _ _ := Config.ext (by simp) (by simp)

/-- Pullback along label map. -/
def pull (f : α → β) : Config S K β →+ Config S K α :=
  map (fun r => ⟨r.site,r.eqv.comap f⟩)
    (fun z => ⟨z.band,z.read ∘ f,z.center,z.size⟩)

/-- Independent product. -/
def prod (x : Config S K α) (y : Config S K β) : Config S K (α × β) :=
  pull Prod.fst x + pull Prod.snd y

def shift (c : ℝ) : Config S K α →+ Config S K α :=
  map (fun r => {r with site := Scene.shift c r.site})
    (fun z => {z with center := z.center + c})

def scale (t : ℝ) : Config S K α →+ Config S K α :=
  map (fun r => {r with site := t • r.site})
    (fun z => {z with center := t * z.center, size := t * z.size})


/-- Interpolation of configurations. Same payload readings; record
locations nominal apartment interpolation; centers and sizes affine. -/
inductive Mix (t : ℝ) : Config S K α → Config S K α → Config S K α → Prop where
  | refl (x) : Mix t x x x
  | add {x y z x' y' z'} : Mix t x y z → Mix t x' y' z' →
      Mix t (x+x') (y+y') (z+z')
  | record {p q m} {B : Type} (f : α → B) : Scene.Mix t p q m →
      Mix t (Config.record p f) (Config.record q f) (Config.record m f)
  | mask {b f c s c' s'} :
      Mix t (Config.mask b f c s) (Config.mask b f c' s')
        (Config.mask b f ((1-t)*c+t*c') ((1-t)*s+t*s'))

end Config

end OAI.NumberTheory.RankCircuits
end
end
end
-- === END OAI.NumberTheory.RankCircuits.Config.Syntax ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Scene.Ballast ===
section
/-!
# Adding ballast
-/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Scene

abbrev WeightSpace (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- A product-compatible map after adding ballast dimensions. -/
structure Ballast (S T : Scene) (k : ℕ) where
  y : S.Y → WeightSpace k → T.Y
  isApt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : S.Apt E) : T.IsApt (fun v : WithLp 2 (E × WeightSpace k) => y (a.y v.fst) v.snd)

namespace Ballast

variable {S T : Scene} {k : ℕ} (b : Ballast S T k)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def apt (a : S.Apt E) : T.Apt (WithLp 2 (E × WeightSpace k)) := ⟨_, b.isApt a⟩

theorem apt_y (a : S.Apt E) (v) : (b.apt a).y v = b.y (a.y v.fst) v.snd := rfl

@[simp] theorem y_zero : b.y 0 0 = 0 := by
  let a : S.Apt ℝ := Classical.ofNonempty
  simpa [apt_y] using (b.apt a).y_zero

theorem y_smul {c : ℝ} (hc : 0 ≤ c) (x z) : b.y (c • x) (c • z) = c • b.y x z := by
  obtain ⟨a,v,rfl⟩ := exists_y x
  rw [← a.y_smul hc]
  exact (b.apt a).y_smul hc (WithLp.toLp 2 (v,z))

end OAI.NumberTheory.RankCircuits.Scene.Ballast
end
end
end
-- === END OAI.NumberTheory.RankCircuits.Scene.Ballast ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Spectrum.Action ===
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set Scene
open scoped RealInnerProductSpace Pointwise

structure Frame (S : Scene) where
  E : Type
  [nag : NormedAddCommGroup E]
  [ips : InnerProductSpace ℝ E]
  [fd : FiniteDimensional ℝ E]
  [ms : MeasurableSpace E]
  [bs : BorelSpace E]
  apt : S.Apt E

instance instFrameNag {S : Scene} (F : Frame S) : NormedAddCommGroup F.E := F.nag
instance instFrameIps {S : Scene} (F : Frame S) : InnerProductSpace ℝ F.E := F.ips
instance instFrameFd {S : Scene} (F : Frame S) : FiniteDimensional ℝ F.E := F.fd
instance instFrameMs {S : Scene} (F : Frame S) : MeasurableSpace F.E := F.ms
instance instFrameBs {S : Scene} (F : Frame S) : BorelSpace F.E := F.bs

variable {S : Scene}

def Frame.ofApt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (a : S.Apt E) : Frame S where
  E := E
  apt := a

instance : Nonempty (Frame S) := ⟨Frame.ofApt (Classical.ofNonempty : S.Apt ℝ)⟩

abbrev Frame.M (F : Frame S) := FloorSpace F.E
abbrev Frame.H (F : Frame S) : F.M := Scene.up F.E
abbrev Frame.site (F : Frame S) (x : F.M) := F.apt.site x

/-- Cut regularity witness. -/
structure IsCut {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Set E) (x : E) (b : ℝ) : Prop where
  cell : IsCell U
  dir : x ≠ 0
  allowed : 0 ∈ U → b ≠ 0

namespace IsCut

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} {x : E} {b : ℝ}

lemma left (h : IsCut U x b) : IsCell (U ∩ half x b) :=
  h.cell.cut _ _ h.dir h.allowed

lemma flip (h : IsCut U x b) : IsCut U (-x) (-b) :=
  ⟨h.cell, neg_ne_zero.mpr h.dir, fun h0 => neg_ne_zero.mpr (h.allowed h0)⟩

lemma smul (h : IsCut U x b) {t : ℝ} (ht : 0 < t) : IsCut (t • U) x (t * b) := by
  refine ⟨h.cell.smul ht, h.dir, fun h0 => mul_ne_zero ht.ne' (h.allowed ?_)⟩
  rw [← smul_mem_smul_set_iff₀ ht.ne', smul_zero]
  exact h0

end IsCut

/-- Cells obtained by cutting in tandem, matching one-sided rays,
or both directions when `both` is true. -/
inductive Tandem (both : Bool) (F G : Frame S) :
    Set F.M → Set G.M → Prop
| univ : Tandem both F G univ univ
| cut {U V} (h : Tandem both F G U V) {x y b}
    (lx : IsCut U x b) (ly : IsCut V y b)
    (e : F.site x = G.site y)
    (e' : both = true → F.site (-x) = G.site (-y)) :
    Tandem both F G (U ∩ half x b) (V ∩ half y b)

namespace Tandem

variable {both : Bool} {F G : Frame S} {U : Set F.M} {V : Set G.M}

lemma symm (h : Tandem both F G U V) : Tandem both G F V U := by
  induction h with
  | univ => exact .univ
  | cut _ hx hy e e' ih => exact ih.cut hy hx e.symm (fun b => (e' b).symm)

lemma cell (h : Tandem both F G U V) : IsCell U := by
  cases h with
  | univ => exact .univ
  | cut _ hx => exact hx.left

lemma oneSided (h : Tandem both F G U V) : Tandem false F G U V := by
  induction h with
  | univ => exact .univ
  | cut _ hx hy e _ ih => exact ih.cut hx hy e (by simp)

lemma smul (h : Tandem both F G U V) {t : ℝ} (ht : 0 < t) :
    Tandem both F G (t • U) (t • V) := by
  induction h with
  | univ => rw [smul_set_univ₀ ht.ne', smul_set_univ₀ ht.ne']; exact .univ
  | cut _ hx hy e e' ih =>
    rw [smul_set_inter₀ ht.ne', smul_set_inter₀ ht.ne',
        half_smul _ _ ht, half_smul _ _ ht]
    exact ih.cut (hx.smul ht) (hy.smul ht) e e'

end Tandem

/-- Algebraic projection laws on regular cells. -/
structure Action (S : Scene) (K : Type*) (A : Type*) [CommRing K] [CommRing A] [Algebra K A] where
  /-- Projection to irregular cells can be set to zero; not constrained. -/
  e (F : Frame S) (U : Set F.M) : A →ₗ[K] A
  univ (F : Frame S) (a) : e F univ a = a
  empty (F : Frame S) (a) : e F ∅ a = 0
  cut (F : Frame S) {U : Set F.M} {x b} (h : IsCut U x b) (a) :
    e F (U ∩ half x b) a + e F (U ∩ half (-x) (-b)) a = e F U a
  inter (F : Frame S) {U V : Set F.M} (hU : IsCell U) (hV : IsCell V) (a) :
    e F U (e F V a) = e F (U ∩ V) a
  one (F : Frame S) {U : Set F.M} (hU : IsCell U) (h0 : 0 ∈ U) : e F U 1 = 1
  one_zero (F : Frame S) {U : Set F.M} (hU : IsCell U) (h0 : 0 ∉ U) : e F U 1 = 0
  mul (F : Frame S) {U V W : Set F.M} (hU : IsCell U) (hV : IsCell V)
      (hW : IsCell W) (h : U + V ⊆ W)
      {a b} (ha : e F U a = a) (hb : e F V b = b) :
    e F W (a*b) = a*b
  cross {F G : Frame S} {U : Set F.M} {V : Set G.M} (h : Tandem false F G U V)
      {a} (ha : e F U a = a) : e G V a = a

namespace Action

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
  (p : Action S K A) (F : Frame S) {U V : Set F.M}

lemma idempotent (h : IsCell U) (a) : p.e F U (p.e F U a) = p.e F U a := by
  rw [p.inter F h h, inter_self]

lemma disjoint_range (hU : IsCell U) (hV : IsCell V)
    (h : Disjoint U V) {a : A} (ha : p.e F V a = a) :
    p.e F U a = 0 := by
  rw [← ha, p.inter F hU hV, disjoint_iff_inter_eq_empty.mp h, p.empty]

lemma cross_eq {F G : Frame S} {U : Set F.M} {V : Set G.M}
    (h : Tandem true F G U V) (a) : p.e F U a = p.e G V a := by
  induction h with
  | univ => rw [p.univ, p.univ]
  | @cut U V h x y b hx hy e e' ih =>
    have h1 := (h.cut hx hy e e').oneSided
    have h2 := h.oneSided.cut hx.flip hy.flip (e' rfl) (by simp)
    have aux : p.e F (U ∩ half x b) a = p.e F (U ∩ half x b) (p.e F U a) := by
      rw [p.inter F hx.left hx.cell, inter_eq_left.mpr inter_subset_left]
    rw [aux, ih, ← p.cut G hy, map_add, p.cross h1.symm (p.idempotent G hy.left a)]
    have hd : Disjoint (U ∩ half x b) (U ∩ half (-x) (-b)) :=
      disjoint_left.mpr (by simp; exact fun _ _ h _ => h.le)
    rw [p.disjoint_range F hx.left hx.flip.left hd (p.cross h2.symm (p.idempotent G hy.flip.left a)), add_zero]

end Action
end OAI.NumberTheory.RankCircuits.Spectrum
end
end
end
-- === END OAI.NumberTheory.RankCircuits.Spectrum.Action ===

end Conjectures.Bsd.ShaAvInitialBaseV1
