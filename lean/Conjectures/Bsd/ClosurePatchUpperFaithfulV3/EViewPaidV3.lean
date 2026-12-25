import Mathlib

/-!
Verbatim zero-command port of the OAI view, paid-circuit, nearness,
two-tail balance, and return-rail definitions fixing the decoupled-support
FreeViewV2 bug in ClosureExportHwCoreMega/M09FlatsComplexity.lean
(Conjectures.Cuts.Refute3cdf4399cd02ba2dee14926c).

Sources (openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0):
- OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Defs.lean
- OAI/NumberTheory/HeckeWeil/Flats/Paid.lean
- OAI/NumberTheory/HeckeWeil/Flats/Near.lean
- OAI/NumberTheory/HeckeWeil/Flats/Balance.lean
- OAI/NumberTheory/HeckeWeil/Flats/TripSpec.lean

No extra theorems, lemmas, or typeclass instances are declared in this module.
-/

noncomputable section

namespace Conjectures.Bsd.PatchUpperFaithfulV3.V3

open scoped Classical

/-- A system of site-local views, specified by the equivalence relation
of having the same local data. Support is derived from `rel` (never decoupled).
Verbatim port of OAI.NumberTheory.ExtendedRiemannHypothesis.View. -/
structure EViewV3 (S X : Type) where
  rel : S → X → X → Prop
  equivalence : ∀ s : S, Equivalence (rel s)
  fin : Set.Finite {s | ∃ x y, ¬ rel s x y}

namespace EViewV3

variable {S S' X Y : Type} {A : Type*}

/-- Sites carrying nontrivial information (derived directly from `rel`). -/
def supp (V : EViewV3 S X) : Set S :=
  {s | ∃ x y, ¬ V.rel s x y}

/-- The value is available at site `s`: a function of the local data. -/
def Has (V : EViewV3 S X) (s : S) (f : X → A) : Prop :=
  ∀ ⦃x y : X⦄, V.rel s x y → f x = f y

/-- Knowing the views at all sites recovers the original data. -/
def Separates (V : EViewV3 S X) : Prop :=
  ∀ ⦃x y : X⦄, (∀ s : S, V.rel s x y) → x = y

/-- Weak-to-strong information order over ALL sites (no support restriction). -/
def le (V W : EViewV3 S X) : Prop :=
  ∀ ⦃s : S⦄ ⦃x y : X⦄, W.rel s x y → V.rel s x y

/-- Bottom view: no information at any site. -/
def bot (S X : Type) : EViewV3 S X where
  rel := fun _ _ _ => True
  equivalence := fun _ => ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  fin := by simp

/-- Supremum view: combined information at each site. -/
def sup (V W : EViewV3 S X) : EViewV3 S X where
  rel := fun s x y => V.rel s x y ∧ W.rel s x y
  equivalence := fun s =>
    ⟨fun x => ⟨(V.equivalence s).refl x, (W.equivalence s).refl x⟩,
     fun h => ⟨(V.equivalence s).symm h.1, (W.equivalence s).symm h.2⟩,
     fun h k => ⟨(V.equivalence s).trans h.1 k.1, (W.equivalence s).trans h.2 k.2⟩⟩
  fin := (V.fin.union W.fin).subset (by
    rintro s ⟨x, y, h⟩
    rcases not_and_or.mp h with h | h
    · exact Or.inl ⟨x, y, h⟩
    · exact Or.inr ⟨x, y, h⟩)

/-- Supremum over a finite index type. -/
def join {I : Sort*} [Finite I] (V : I → EViewV3 S X) : EViewV3 S X where
  rel s x y := ∀ i : I, (V i).rel s x y
  equivalence s :=
    ⟨fun x i => ((V i).equivalence s).refl x,
     fun h i => ((V i).equivalence s).symm (h i),
     fun h k i => ((V i).equivalence s).trans (h i) (k i)⟩
  fin := (Set.finite_iUnion fun i => (V i).fin).subset (by
    rintro s ⟨x, y, h⟩
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Set.mem_iUnion.mpr ⟨i, x, y, hi⟩)

/-- A single site observes a signal `f`. -/
def copy (s : S) (f : X → A) : EViewV3 S X where
  rel t x y := t = s → f x = f y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  fin := (Set.finite_singleton s).subset (by
    rintro t ⟨x, y, h⟩
    exact (Classical.not_imp.mp h).1)

/-- A finite set of sites all observe a signal `f`. -/
def copies (s : Finset S) (f : X → A) : EViewV3 S X where
  rel t x y := t ∈ s → f x = f y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  fin := s.finite_toSet.subset (by
    rintro t ⟨x, y, h⟩
    exact (Classical.not_imp.mp h).1)

/-- A single site gets the whole label. -/
def atom (s : S) (Y : Type) : EViewV3 S Y :=
  copy s id

/-- Also give the whole label at zero. -/
def center [Zero S] (V : EViewV3 S X) : EViewV3 S X :=
  sup V (atom 0 X)

/-- Pull back a view along a map on data. -/
def comap (V : EViewV3 S X) (f : Y → X) : EViewV3 S Y where
  rel s x y := V.rel s (f x) (f y)
  equivalence s :=
    ⟨fun x => (V.equivalence s).refl (f x),
     fun h => (V.equivalence s).symm h,
     fun h k => (V.equivalence s).trans h k⟩
  fin := V.fin.subset (by
    rintro s ⟨x, y, h⟩
    exact ⟨f x, f y, h⟩)

/-- Rename/merge sites (testing ALL preimage sites, not restricted to support). -/
def map (V : EViewV3 S X) (f : S → S') : EViewV3 S' X where
  rel t x y := ∀ s : S, f s = t → V.rel s x y
  equivalence _ :=
    ⟨fun x s _ => (V.equivalence s).refl x,
     fun h s e => (V.equivalence s).symm (h s e),
     fun h k s e => (V.equivalence s).trans (h s e) (k s e)⟩
  fin := (V.fin.image f).subset (by
    rintro t ⟨x, y, h⟩
    obtain ⟨s, hs⟩ := not_forall.mp h
    obtain ⟨e, n⟩ := Classical.not_imp.mp hs
    exact ⟨s, ⟨x, y, n⟩, e⟩)

/-- Product labels. -/
def prod (V : EViewV3 S X) (W : EViewV3 S Y) : EViewV3 S (X × Y) :=
  sup (V.comap Prod.fst) (W.comap Prod.snd)

/-- Product labels indexed by a finite type. -/
def pi {I : Type} [Finite I] {B : I → Type} (V : ∀ i : I, EViewV3 S (B i)) :
    EViewV3 S (∀ i : I, B i) :=
  join fun i => (V i).comap (fun x => x i)

/-- Power labels. -/
def pow (V : EViewV3 S X) (n : ℕ) : EViewV3 S (Fin n → X) :=
  pi fun _ => V

/-- A factor computable as a product of local factors (OAI View.Pure). -/
def Pure (V : EViewV3 S X) {K : Type} [CommMonoid K] (T : X → K) : Prop :=
  ∃ (s : Finset S) (c : K) (f : S → X → K),
    (∀ i : S, V.Has i (f i)) ∧ ∀ x : X, T x = c * ∏ i ∈ s, f i x

end EViewV3

/-- Ambient Euclidean point in dimension `k` (Flats.Paid). -/
abbrev PointV3 (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Both ends can see a shared wire (Flats.Paid.joint). -/
def jointV3 {k : ℕ} (p q : PointV3 k) (Y : Type) : EViewV3 (PointV3 k) Y :=
  EViewV3.sup (EViewV3.atom p Y) (EViewV3.atom q Y)

/-- Inductive paid-circuit cost over faithful Euclidean views.
Verbatim port of OAI.NumberTheory.HeckeWeil.Flats.Paid. -/
inductive PaidV3 {k : ℕ} :
    {X : Type} → [Finite X] → EViewV3 (PointV3 k) X → (X → ℚ) → ℝ → Prop
  | mono {X : Type} [Finite X] {V : EViewV3 (PointV3 k) X}
      {f : X → ℚ} {a b : ℝ} (h : PaidV3 V f a)
      (le : a ≤ b) : PaidV3 V f b
  | zero {X : Type} [Finite X] {V : EViewV3 (PointV3 k) X}
      {a : ℝ} : PaidV3 V (fun _ => 0) a
  | here {X : Type} [Finite X] {V : EViewV3 (PointV3 k) X}
      {f : X → ℚ} (p : PointV3 k)
      (r : V.Has p f) : PaidV3 V f 0
  | mul {X : Type} [Finite X] {V : EViewV3 (PointV3 k) X}
      {f g : X → ℚ} {a b : ℝ} (h : PaidV3 V f a) (j : PaidV3 V g b) :
      PaidV3 V (fun x => f x * g x) (a + b)
  | pull {X : Type} [Finite X] {V : EViewV3 (PointV3 k) X}
      {Y : Type} [Finite Y] {W : EViewV3 (PointV3 k) Y} {f : X → ℚ} {a : ℝ}
      (h : PaidV3 V f a) (s : Y → X) (read : EViewV3.le (V.comap s) W) :
      PaidV3 W (fun y => f (s y)) a
  | wires {X : Type} [Finite X] {V : EViewV3 (PointV3 k) X}
      {I : Type} [Fintype I] {Y : I → Type} [∀ i, Fintype (Y i)]
      {f : X × (∀ i, Y i) → ℚ} {a : ℝ} (p q : I → PointV3 k)
      (h : PaidV3 (EViewV3.prod V (EViewV3.pi fun i => jointV3 (p i) (q i) (Y i))) f a) :
      PaidV3 V (fun x => ∑ y, f (x, y))
        (a + ∑ i, dist (p i) (q i) * Nat.clog 2 (Nat.card (Y i)))
  | mix {X : Type} [Finite X] {V : EViewV3 (PointV3 k) X}
      {I : Type} [Fintype I] {a : ℝ}
      (f : I → X → ℚ) (h : ∀ i, PaidV3 V (f i) a)
      (p : PointV3 k) (r : ℝ) (nn : 0 ≤ r)
      (rad : ∀ q ∈ V.supp, dist q p ≤ r) :
      PaidV3 V (fun x => ∑ i, f i x) (a + (8 * (k : ℝ) * r) * Nat.clog 2 (Nat.card I))
  | place {X : Type} [Finite X] {V : EViewV3 (PointV3 k) X}
      {f : X → ℚ} {a : ℝ} (h : PaidV3 V f a) (p : PointV3 k) (r : ℝ) (pos : 0 < r) :
      PaidV3 (V.map (fun x => r • x + p)) f (r * a)

/-- Simultaneous small and divisible error criterion.
Verbatim port of OAI.NumberTheory.HeckeWeil.Flats.Near. -/
def NearV3 (z : ℕ) (x y : ℚ) : Prop :=
  ∃ d : ℤ, |x - y - (2 : ℚ) ^ z * (d : ℚ)| ≤ (2 : ℚ) ^ (-(z : ℤ))

/-- Integer multiple of a (possibly negative) power of two.
Verbatim port of OAI.NumberTheory.HeckeWeil.Flats.Ent. -/
def EntV3 (e : ℤ) (x : ℚ) : Prop :=
  ∃ d : ℤ, x = (2 : ℚ) ^ e * (d : ℚ)

/-- Two-tail balance certificate for exact sums.
Verbatim port of OAI.NumberTheory.HeckeWeil.Flats.Balance. -/
structure BalanceV3 (L H m : ℕ) {ι : Type} [Fintype ι] (lo hi : ι → ℕ) (f : ι → ℚ) : Prop where
  low : ∀ (t : ℕ → ℚ) (c : ℤ),
    (∀ l : ℕ, |t l| ≤ (2 : ℚ) ^ (c + ((L * l : ℕ) : ℤ))) →
      |∑ i : ι, f i * t (lo i)| ≤ (2 : ℚ) ^ (c + (m : ℤ))
  high : ∀ (t : ℕ → ℕ → ℚ) (c : ℤ),
    (∀ l h : ℕ, EntV3 (c - ((H * h : ℕ) : ℤ)) (t l h)) →
      EntV3 (c - ((L * m : ℕ) : ℤ)) (∑ i : ι, f i * t (lo i) (hi i))

/-- Rail endpoint pair indexed by dimension `k` (Flats.TripSpec). -/
abbrev TipV3 (k : ℕ) := Bool × Fin k

/-- Pole locations in Euclidean space (Flats.TripSpec.pole). -/
def poleV3 {k : ℕ} (t : TipV3 k) : PointV3 k :=
  EuclideanSpace.single t.2 (if t.1 then (1 : ℝ) else -1)

/-- Each tip sees its rail assignment (Flats.TripSpec.railView). -/
def railViewV3 (k : ℕ) (A : Type) : EViewV3 (PointV3 k) (TipV3 k → A) :=
  EViewV3.pi fun t => EViewV3.atom (poleV3 t) A

/-- Return-rail equality predicate (Flats.TripSpec.returnRail). -/
def returnRailV3 {k : ℕ} {A : Type} (x : TipV3 k → A) : ℚ :=
  if ∀ i : Fin k, x (false, i) = x (true, i) then 1 else 0

end Conjectures.Bsd.PatchUpperFaithfulV3.V3
