import Conjectures.GeneralizedRamanujan.StandardQuotientMatching
import Conjectures.GeneralizedRamanujan.PureCompletionUniqueness
import Conjectures.GeneralizedRamanujan.SurjectiveMonodromyOrbit
import Conjectures.GeneralizedRamanujan.StandardDegreeRestoration
import Conjectures.GeneralizedRamanujan.FiniteMonodromyTest
import Conjectures.GeneralizedRamanujan.CentralWeilIntertwiner
import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.Adeles
import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.Diagonal
import Conjectures.GeneralizedRamanujan.AdjointBracketPositive
import Conjectures.GeneralizedRamanujan.ExcursionWordRealization
import Conjectures.GeneralizedRamanujan.FiniteTowerReduction
import Conjectures.GeneralizedRamanujan.FrobeniusUnipotentCentralizer
import Conjectures.GeneralizedRamanujan.FullBundleProjection.ExcursionWords
import Conjectures.GeneralizedRamanujan.FullBundleProjection.JointProjection
import Conjectures.GeneralizedRamanujan.HomCoefficientClosure
import Conjectures.GeneralizedRamanujan.IntegralPositiveHeight
import Conjectures.GeneralizedRamanujan.KummerInertiaNonzero
import Conjectures.GeneralizedRamanujan.LocalShtukaRigidity.LoopLattices
import Conjectures.GeneralizedRamanujan.LocalShtukaTower.AnalyticChain
import Conjectures.GeneralizedRamanujan.LoweredPrimitiveVanishing
import Conjectures.GeneralizedRamanujan.MatrixGroupWeilParameter.MatrixAdjoint
import Conjectures.GeneralizedRamanujan.MonodromyComparison.MonodromyLines
import Conjectures.GeneralizedRamanujan.MonodromyComparison.MonodromySpace
import Conjectures.GeneralizedRamanujan.NilpotentDoubleTrace
import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.LocalWD
import Conjectures.GeneralizedRamanujan.OppositeLineRigidity
import Conjectures.GeneralizedRamanujan.PairedRootIntegration
import Conjectures.GeneralizedRamanujan.PureZeroOrbitRank
import Conjectures.GeneralizedRamanujan.PureZeroTransport
import Conjectures.GeneralizedRamanujan.SolvableNilpotentProducts
import Conjectures.GeneralizedRamanujan.TangentCommutator
import Conjectures.GeneralizedRamanujan.TraceCasimirOperator
import Conjectures.GeneralizedRamanujan.UnipotentIrreducible
import Conjectures.GeneralizedRamanujan.UnitaryDiagonalGeneration
import Conjectures.GeneralizedRamanujan.WeightNormPrescription
import Conjectures.GeneralizedRamanujan.WeilRestrictionUniqueness.GlobalLabel
import Conjectures.GeneralizedRamanujan.WeilRestrictionUniqueness.PlaceWeil
import Conjectures.GeneralizedRamanujan.WeilRestrictionUniqueness.RestrictionUnique
import Conjectures.GeneralizedRamanujan.WeilRestrictionUniqueness.WDRestriction
import Mathlib

section SourceKummerFixed
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field ResearchSupport.Defs.Ramanujan.Integration
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}

variable (s : GlobalLabel F ℓ ι B) (p : PlaceLift v) (t : TameSystem p ℓ)
  (Q : LocalWD p.frame (localDual B p))


theorem TameSystem.roots_ne_zero (n : ℕ) : t.roots n ≠ 0 := by
  induction n with
  | zero =>
    rw [t.first]
    exact (map_ne_zero (algebraMap F (AlgebraicClosure F))).mpr (fun h => t.nonzero (Subtype.ext h))
  | succ n ih =>
    intro hz
    apply ih
    rw [← t.compatible n,hz,zero_pow (Fact.out : Nat.Prime ℓ).ne_zero]

theorem root_fixed_iff (a : p.frame.degree.ker) (n : ℕ) :
    a.val.val.2.val (t.roots n) = t.roots n ↔
      PadicInt.toZModPow n (t.tame a).toAdd = 0 := by
  rw [show a.val.val.2.val (t.roots n) = _ from t.kummer a n]
  constructor
  · intro he
    have hz := mul_right_cancel₀ (TameSystem.roots_ne_zero p t n) (he.trans (one_mul _).symm)
    have hd := ((t.primitive n).pow_eq_one_iff_dvd _).mp hz
    have hval := Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt _)
    exact ZMod.val_injective _ (hval.trans ZMod.val_zero.symm)
  · intro he
    simp [he]

theorem tame_zero_iff_fixed (a : p.frame.degree.ker) :
    (t.tame a).toAdd = 0 ↔ ∀ n, a.val.val.2.val (t.roots n) = t.roots n := by
  rw [← PadicInt.ext_of_toZModPow]
  simp only [root_fixed_iff,map_zero]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceKummerFixed


section SourceOrbitCoefficient
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace WordComparison
variable {X V : Type} [Group X] [AddCommGroup V] [Module ℂ V]
  (ρ : X →* Module.End ℂ V) (v : V) (l : Module.Dual ℂ V)

def orbitSpace := Submodule.span ℂ (Set.range fun x => ρ x v)

theorem orbit_stable (a : X) (w : V) (h : w ∈ orbitSpace ρ v) :
    ρ a w ∈ orbitSpace ρ v := by
  induction h using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨b,rfl⟩ := hw
    exact Submodule.subset_span ⟨a*b,DFunLike.congr_fun (map_mul ρ a b) v⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

def orbitAction : X →* Module.End ℂ (orbitSpace ρ v) where
  toFun a := (ρ a).restrict (orbit_stable ρ v a)
  map_one' := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change ρ 1 w.val = w.val
    rw [map_one]; rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change ρ (a*b) w.val = ρ a (ρ b w.val)
    rw [map_mul]; rfl

def origin : orbitSpace ρ v :=
  ⟨v,Submodule.subset_span ⟨1,DFunLike.congr_fun (map_one ρ) v⟩⟩

def coefficients : V →ₗ[ℂ] (X → ℂ) where
  toFun w x := l (ρ x w)
  map_add' u w := by ext x; simp
  map_smul' c w := by ext x; simp

variable {f : X → ℂ} (h : ∀ a, l (ρ a v) = f a)
include h in
theorem coefficient_mem (w : orbitSpace ρ v) :
    coefficients ρ l w.val ∈ translateSpan f := by
  obtain ⟨w,hw⟩ := w
  change coefficients ρ l w ∈ translateSpan f
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨b,rfl⟩ := hw
    apply Submodule.subset_span
    refine ⟨b,?_⟩
    funext x
    change f (x*b) = l (ρ x (ρ b v))
    rw [← h,map_mul];rfl
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

def toCanonical (h : ∀ a, l (ρ a v) = f a) : orbitSpace ρ v →ₗ[ℂ] translateSpan f :=
  ((coefficients ρ l).comp (orbitSpace ρ v).subtype).codRestrict _ (coefficient_mem ρ v l h)

theorem intertwines (a : X) (w : orbitSpace ρ v) :
    toCanonical ρ v l h (orbitAction ρ v a w) = cyclicAction f a (toCanonical ρ v l h w) := by
  apply Subtype.ext
  funext x
  change l (ρ x (ρ a w.val)) = l (ρ (x*a) w.val)
  rw [map_mul];rfl

theorem preserves_origin : toCanonical ρ v l h (origin ρ v) = cyclicVector f :=
  Subtype.ext (funext h)

theorem preserves_evaluation :
    (cyclicCovector f).comp (toCanonical ρ v l h) = l.comp (orbitSpace ρ v).subtype := by
  apply LinearMap.ext
  intro w
  change l (ρ 1 w.val) = l w.val
  rw [map_one];rfl

end WordComparison
end
end ResearchSupport.Defs.Ramanujan.C3
end SourceOrbitCoefficient


section SourceCoefficientIndependence
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace WordComparison
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

structure Coefficient (G J : Subgroup Aˣ) (n : ℕ) where
  V : Type
  [add : AddCommGroup V]
  [linear : Module ℂ V]
  [finite : FiniteDimensional ℂ V]
  ρ : (Fin n → G) →* Module.End ℂ V
  v : V
  l : Module.Dual ℂ V
  regular : ∀ w (u : Module.Dual ℂ V), ∃ q : TuplePolynomial A n, ∀ x, u (ρ x w) = evalLegs G q x
  fixed : ∀ a : G, a.val ∈ J →
    ρ (fun _ => a) v = v ∧ ∀ w, l (ρ (fun _ => a) w) = l w

local instance (C : Coefficient G J n) : AddCommGroup C.V := C.add
local instance (C : Coefficient G J n) : Module ℂ C.V := C.linear
local instance (C : Coefficient G J n) : FiniteDimensional ℂ C.V := C.finite

def Arrow (C D : Coefficient G J n) : Prop :=
  ∃ T : C.V →ₗ[ℂ] D.V, (∀ a w, T (C.ρ a w) = D.ρ a (T w)) ∧
    T C.v = D.v ∧ D.l.comp T = C.l

def restrictOrbit (C : Coefficient G J n) : Coefficient G J n where
  V := orbitSpace C.ρ C.v
  ρ := orbitAction C.ρ C.v
  v := origin C.ρ C.v
  l := C.l.comp (orbitSpace C.ρ C.v).subtype
  regular w u := by
    obtain ⟨l,hl⟩ := LinearMap.exists_extend u
    rw [← hl]
    exact C.regular w.val l
  fixed a ha := by
    obtain ⟨hv,hl⟩ := C.fixed a ha
    exact ⟨Subtype.ext hv,fun w => hl w.val⟩

theorem orbit_arrow (C : Coefficient G J n) : Arrow (restrictOrbit C) C :=
  ⟨(orbitSpace C.ρ C.v).subtype,fun _ _ => rfl,rfl,rfl⟩

variable [Module.Finite ℂ A] {Γ : Type} (i : ExcursionWord Γ G J)

def canonical : Coefficient G J i.arity where
  V := translateSpan (evalLegs G i.test)
  finite := (word_realization i).1
  ρ := cyclicAction (evalLegs G i.test)
  v := cyclicVector (evalLegs G i.test)
  l := cyclicCovector (evalLegs G i.test)
  regular := (word_realization i).2.1
  fixed := (word_realization i).2.2.1

theorem canonical_arrow (C : Coefficient G J i.arity)
    (h : ∀ a, C.l (C.ρ a C.v) = evalLegs G i.test a) :
    Arrow (restrictOrbit C) (canonical i) :=
  ⟨toCanonical C.ρ C.v C.l h,intertwines C.ρ C.v C.l h,
    preserves_origin C.ρ C.v C.l h,preserves_evaluation C.ρ C.v C.l h⟩

theorem independent {U : Type*} (T : Coefficient G J i.arity → U)
    (hT : ∀ C D, Arrow C D → T C = T D)
    (C : Coefficient G J i.arity)
    (h : ∀ a, C.l (C.ρ a C.v) = evalLegs G i.test a) :
    T C = T (canonical i) :=
  (hT _ _ (orbit_arrow C)).symm.trans (hT _ _ (canonical_arrow i C h))

end WordComparison
end
end ResearchSupport.Defs.Ramanujan.C3
end SourceCoefficientIndependence


section SourceLegTransport
/-! Naturality for creation, transport and annihilation separately.
This is a linear algebra comparison, with no geometric realization assumed canonical. -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace WordComparison
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}
  {U Γ : Type} [AddCommGroup U] [Module ℂ U] [Group Γ]

structure LegMaps (U Γ : Type) [AddCommGroup U] [Module ℂ U] [Group Γ]
    (G J : Subgroup Aˣ) (n : ℕ) where
  M : Coefficient G J n → Type
  [add : ∀ C, AddCommGroup (M C)]
  [linear : ∀ C, Module ℂ (M C)]
  create : ∀ C, U →ₗ[ℂ] M C
  act : ∀ C, (Fin n → Γ) →* Module.End ℂ (M C)
  annihilate : ∀ C, M C →ₗ[ℂ] U
  natural : ∀ C D, Arrow C D → ∃ t : M C →ₗ[ℂ] M D,
    (∀ x, t (create C x) = create D x) ∧
    (∀ g y, t (act C g y) = act D g (t y)) ∧
    ∀ y, annihilate D (t y) = annihilate C y

local instance (L : LegMaps U Γ G J n) (C : Coefficient G J n) : AddCommGroup (L.M C) := L.add C
local instance (L : LegMaps U Γ G J n) (C : Coefficient G J n) : Module ℂ (L.M C) := L.linear C

def threeSteps (L : LegMaps U Γ G J n) (g : Fin n → Γ) (C : Coefficient G J n) :
    Module.End ℂ U :=
  (L.annihilate C).comp ((L.act C g).comp (L.create C))

theorem threeSteps_arrow (L : LegMaps U Γ G J n) (g : Fin n → Γ)
    (C D : Coefficient G J n) (h : Arrow C D) :
    threeSteps L g C = threeSteps L g D := by
  obtain ⟨t,hc,ha,hd⟩ := L.natural C D h
  apply LinearMap.ext
  intro x
  change L.annihilate C (L.act C g (L.create C x)) = L.annihilate D (L.act D g (L.create D x))
  rw [← hd,ha,hc]

variable [Module.Finite ℂ A]
def wordOperator (L : ∀ n, LegMaps U Γ G J n) (i : ExcursionWord Γ G J) : Module.End ℂ U :=
  threeSteps (L i.arity) i.legs (canonical i)

local instance (C : Coefficient G J n) : AddCommGroup C.V := C.add
local instance (C : Coefficient G J n) : Module ℂ C.V := C.linear

theorem wordOperator_eq (L : ∀ n, LegMaps U Γ G J n) (i : ExcursionWord Γ G J)
    (C : Coefficient G J i.arity) (h : ∀ a, C.l (C.ρ a C.v) = evalLegs G i.test a) :
    threeSteps (L i.arity) i.legs C = wordOperator L i :=
  independent i _ (threeSteps_arrow (L i.arity) i.legs) C h

end WordComparison
end
end ResearchSupport.Defs.Ramanujan.C3
end SourceLegTransport


section SourceProjectionWords
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field
variable {F : Type} [Field F] {m : ℕ} {B : MatrixFrame F m}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  {v : Place F} (p : PlaceLift v)

def globalizeWord (i : ExcursionWord p.weil B.G B.J) :
    ExcursionWord (absoluteGaloisGroup F) B.G B.J where
  arity := i.arity
  legs := p.toGlobal ∘ i.legs
  test := i.test
  invariant := i.invariant

theorem restrictWord (s : GlobalLabel F ℓ ι B) (i : ExcursionWord p.weil B.G B.J) :
    jointValue s.σ (globalizeWord (B := B) p i) =
      jointValue (s.σ.comp p.toGlobal) i := rfl

variable {U M : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup M] [Module ℂ M]
  {T : ExcursionWord (absoluteGaloisGroup F) B.G B.J → Module.End ℂ U}
  {j : M →ₗ[ℂ] U} {s : GlobalLabel F ℓ ι B}
  {A : Type} [Group A] [TopologicalSpace A] (Y : SmoothModule A)
  (Z : ExcursionWord p.weil B.G B.J → BernsteinOperator A)
attribute [local instance] SmoothModule.add SmoothModule.linear

/-- Only use local action on the projected copy. The neutral summand need
not be stable under arbitrary excursion operators. -/
theorem projectionWordComparison (ho : CompatibleAtLevel T j s)
    (Q : LocalWD p.frame (localDual B p)) (ht : LocalWordTest Z Y Q)
    (f : M →ₗ[ℂ] Y.V)
    (bridge : ∀ P : Module.End ℂ U, JointProjection T (jointValue s.σ) P →
      ∃ L : Y.V →ₗ[ℂ] U, (∀ x, L (f x) = P (j x)) ∧
        ∀ i x, T (globalizeWord (B := B) p i) (P (j x)) = L ((Z i).op Y (f x))) :
    jointValue (J := B.J) Q.r = jointValue (s.σ.comp p.toGlobal) := by
  funext i
  rw [← restrictWord (B := B) p s i]
  apply readAtOccurrence ho
  intro P hp x
  obtain ⟨L,hL,hZ⟩ := bridge P hp
  refine (hZ i x).trans ?_
  rw [ht i (f x),map_smul,hL]
  rfl

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceProjectionWords


section SourceLegComparison
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open WordComparison Field
local instance {H : Type} [Group H] [TopologicalSpace H] (M : SmoothModule H) : AddCommGroup M.V := M.add
local instance {H : Type} [Group H] [TopologicalSpace H] (M : SmoothModule H) : Module ℂ M.V := M.linear
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}
  {U V Γ Δ : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [Group Γ] [Group Δ]
local instance (L : LegMaps U Γ G J n) (C : Coefficient G J n) : AddCommGroup (L.M C) := L.add C
local instance (L : LegMaps U Γ G J n) (C : Coefficient G J n) : Module ℂ (L.M C) := L.linear C

def LegComparison (φ : Γ →* Δ) (f : V →ₗ[ℂ] U) (S : LegMaps V Γ G J n)
    (T : LegMaps U Δ G J n) : Prop :=
  ∀ C, ∃ t : S.M C →ₗ[ℂ] T.M C,
    (∀ x, t (S.create C x) = T.create C (f x)) ∧
    (∀ g y, t (S.act C g y) = T.act C (φ ∘ g) (t y)) ∧
    ∀ y, T.annihilate C (t y) = f (S.annihilate C y)

theorem transport_three_steps {φ : Γ →* Δ} {f : V →ₗ[ℂ] U} {S : LegMaps V Γ G J n}
    {T : LegMaps U Δ G J n} (h : LegComparison φ f S T)
    (C : Coefficient G J n) (g : Fin n → Γ) (x : V) :
    threeSteps T (φ ∘ g) C (f x) = f (threeSteps S g C x) := by
  obtain ⟨t,hc,ha,hd⟩ := h C
  change T.annihilate C (T.act C (φ ∘ g) (T.create C (f x))) =
    f (S.annihilate C (S.act C g (S.create C x)))
  rw [← hc,← ha,hd]

variable {F : Type} [Field F] {m : ℕ} {B : MatrixFrame F m}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  {v : Place F} (p : PlaceLift v) {M : Type} [AddCommGroup M] [Module ℂ M]
  {j : M →ₗ[ℂ] U} {s : GlobalLabel F ℓ ι B}
  {H : Type} [Group H] [TopologicalSpace H] (Y : SmoothModule H)
  (Z : ExcursionWord p.weil B.G B.J → BernsteinOperator H)

theorem joint_from_legs
    (S : ∀ n, LegMaps Y.V p.weil B.G B.J n)
    (T : ∀ n, LegMaps U (absoluteGaloisGroup F) B.G B.J n)
    (hz : ∀ i, (Z i).op Y = wordOperator S i)
    (ho : CompatibleAtLevel (wordOperator T) j s)
    (Q : LocalWD p.frame (localDual B p)) (ht : LocalWordTest Z Y Q)
    (f : M →ₗ[ℂ] Y.V)
    (comparison : ∀ P : Module.End ℂ U, JointProjection (wordOperator T) (jointValue s.σ) P →
      ∃ L : Y.V →ₗ[ℂ] U, (∀ x, L (f x) = P (j x)) ∧
        ∀ n, LegComparison p.toGlobal L (S n) (T n)) :
    jointValue (J := B.J) Q.r = jointValue (s.σ.comp p.toGlobal) := by
  apply projectionWordComparison p Y Z ho Q ht f
  intro P hp
  obtain ⟨L,hl,h⟩ := comparison P hp
  refine ⟨L,hl,?_⟩
  intro i x
  rw [← hl,hz]
  exact transport_three_steps (h i.arity) (canonical i) i.legs (f x)

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceLegComparison


section SourceLegCenter
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open WordComparison
local instance {H : Type} [Group H] [TopologicalSpace H] (M : SmoothModule H) : AddCommGroup M.V := M.add
local instance {H : Type} [Group H] [TopologicalSpace H] (M : SmoothModule H) : Module ℂ M.V := M.linear
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {Γ : Type} [Group Γ]
  {H : Type} [Group H] [TopologicalSpace H]

/-- Linear data needed for the action on the category of smooth representations.
Its geometric source is a separate requirement. -/
structure SmoothLegs (H : Type) [Group H] [TopologicalSpace H] (Γ : Type) [Group Γ]
    (G J : Subgroup Aˣ) where
  legs : ∀ M : SmoothModule H, ∀ n, LegMaps M.V Γ G J n
  action : ∀ M a n, LegComparison (MonoidHom.id Γ) (M.π a) (legs M n) (legs M n)
  maps : ∀ (M N : SmoothModule H) (f : M.V →ₗ[ℂ] N.V),
    (∀ a x, f (M.π a x) = N.π a (f x)) →
    ∀ n, LegComparison (MonoidHom.id Γ) f (legs M n) (legs N n)

variable [Module.Finite ℂ A]
def SmoothLegs.center (S : SmoothLegs H Γ G J) (i : ExcursionWord Γ G J) :
    BernsteinOperator H where
  op M := wordOperator (S.legs M) i
  equivariant M a x := transport_three_steps (S.action M a i.arity) (canonical i) i.legs x
  naturality M N f hf x :=
    (transport_three_steps (S.maps M N f hf i.arity) (canonical i) i.legs x).symm

theorem SmoothLegs.commute (S : SmoothLegs H Γ G J) (M : SmoothModule H)
    (i j : ExcursionWord Γ G J) :
    Commute (wordOperator (S.legs M) i) (wordOperator (S.legs M) j) :=
  bernstein_commute (S.center i) (S.center j) M

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceLegCenter


section SourceLocalInductionGraph
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

/-- V1 relative to a fixed family of local leg functors.
Identifying this family with geometric local shtuka cohomology is separate. -/
abbrev LeviLegFamily :=
  ∀ (R : StandardLevi (G.group.localPoints v) r) (K : DualLeviAt C p R),
    SmoothLegs R.analytic.L p.weil K.frame.G K.frame.J

variable {C p} (legs : LeviLegFamily C p) (o : NormalizedOrders F)
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (π : G.group.localPoints v →* Module.End ℂ V)
  (Q : LocalWD p.frame (localDual B p))

def LocalInductionGraph : Prop :=
  ∃ (S R : StandardLevi (G.group.localPoints v) r)
    (L : DualLeviAt C p S) (K : DualLeviAt C p R)
    (N : NestedLevi L K) (e : RealExponent S)
    (W X : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
    (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X)
    (σ : S.analytic.L →* Module.End ℂ W) (τ : R.analytic.L →* Module.End ℂ X)
    (P : LocalWD p.frame K.frame),
    StandardDatum N π σ τ (legs R K).center P o e Q

theorem LocalInductionGraph.formula (h : LocalInductionGraph legs o π Q) :
    ∃ (S R : StandardLevi (G.group.localPoints v) r)
      (K : DualLeviAt C p R) (e : RealExponent S) (P : LocalWD p.frame K.frame),
      e.dominant ∧ PureZero P ∧ ∃ g : B.G, g.val ∈ B.J ∧
        (∀ w, g.val * (exponentElement e D p ^ (p.frame.degree w).toAdd * (P.r w).val) *
          g.val⁻¹ = (Q.r w).val) ∧ Integration.conjMap g.val P.N = Q.N := by
  obtain ⟨S,R,L,K,N,e,W,X,a,b,c,d,σ,τ,P,h⟩ := h
  obtain ⟨_,hp,_⟩ := h.1.2
  exact ⟨S,R,K,e,P,h.2.1.1,hp,standardDatum_formula N π σ τ _ P h⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceLocalInductionGraph


section SourceFiniteTransportTest
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Submodule Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}
    {Γ : Type} [Group Γ] (σ τ : Γ →* G)

def pairedImage (x : Γ) : A × A := ((σ x).val.val,(τ x).val.val)

theorem transport_span (a b : Aˣ) (S : Set (A × A))
    (h : ∀ z ∈ S, a.val * z.1 * b.val = z.2) (y : A × A) (hy : y ∈ span ℂ S) :
    a.val * y.1 * b.val = y.2 := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => simp only [Prod.fst_add,Prod.snd_add,mul_add,add_mul,hx,hy]
  | smul c x _ hx => simp only [Prod.smul_fst,Prod.smul_snd,mul_smul_comm,smul_mul_assoc,hx]

variable [Module.Finite ℂ A]
theorem finite_transport_test :
    ∃ (n : ℕ) (t : Fin n → Γ), n ≤ 2 * finrank ℂ A ∧
      (∀ x, (σ x).val.val ∈ span ℂ (Set.range fun i => (σ (t i)).val.val)) ∧
      (∀ x, (τ x).val.val ∈ span ℂ (Set.range fun i => (τ (t i)).val.val)) ∧
      ∀ a b : Aˣ, (∀ i, a * (σ (t i)).val * b = (τ (t i)).val) →
      b = a⁻¹ ∧ ∀ x, a * (σ x).val * a⁻¹ = (τ x).val := by
  obtain ⟨f,hf,hs,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range (pairedImage σ τ))
  choose t ht using hf
  refine ⟨_,t,?_,?_,?_,?_⟩
  · rw [two_mul,← Module.finrank_prod]
    exact Submodule.finrank_le _
  · intro x
    have hy : pairedImage σ τ x ∈ span ℂ (Set.range f) := by rw [hs]; exact subset_span ⟨x,rfl⟩
    have hz : (LinearMap.fst ℂ A A) (pairedImage σ τ x) ∈ Submodule.map (LinearMap.fst ℂ A A) (span ℂ (Set.range f)) :=
      ⟨_,hy,rfl⟩
    rw [Submodule.map_span,← Set.range_comp,← show pairedImage σ τ ∘ t = f from funext ht] at hz
    exact hz
  · intro x
    have hy : pairedImage σ τ x ∈ span ℂ (Set.range f) := by rw [hs]; exact subset_span ⟨x,rfl⟩
    have hz : (LinearMap.snd ℂ A A) (pairedImage σ τ x) ∈ Submodule.map (LinearMap.snd ℂ A A) (span ℂ (Set.range f)) :=
      ⟨_,hy,rfl⟩
    rw [Submodule.map_span,← Set.range_comp,← show pairedImage σ τ ∘ t = f from funext ht] at hz
    exact hz
  intro a b h
  have he (x : Γ) : a * (σ x).val * b = (τ x).val := by
    apply Units.ext
    apply transport_span a b (Set.range f) _ (pairedImage σ τ x)
    · rw [hs]
      exact subset_span ⟨x,rfl⟩
    · rintro _ ⟨i,rfl⟩
      rw [← ht i]
      exact congrArg Units.val (h i)
  have hu : a * b = 1 := by simpa using he 1
  have hb : b = a⁻¹ := (eq_inv_of_mul_eq_one_right hu)
  exact ⟨hb,by rw [← hb]; exact he⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceFiniteTransportTest


section SourceSpecializedWords
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Submodule Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}
    {Γ : Type} [Group Γ] (σ τ : Γ →* G)

open Filter Topology

def MatrixSpecialization (J : Subgroup Aˣ) : Prop :=
  ∃ g : ℂ → G, (∀ t, (g t).val ∈ J) ∧
    ∀ x (l : Module.Dual ℂ A), Tendsto
      (fun t => l ((g t * σ x * (g t)⁻¹).val.val)) (𝓝[≠] 0) (𝓝 (l (τ x).val.val))

theorem specialize_polynomial {Y : Type} (u : ℂ → Y → ℂ) (v : Y → ℂ)
    (h : ∀ y, Tendsto (fun t => u t y) (𝓝[≠] 0) (𝓝 (v y))) (q : MvPolynomial Y ℂ) :
    Tendsto (fun t => MvPolynomial.eval (u t) q) (𝓝[≠] 0) (𝓝 (MvPolynomial.eval v q)) := by
  induction q using MvPolynomial.induction_on with
  | C z => simp only [MvPolynomial.eval_C]; exact tendsto_const_nhds
  | add a b ha hb => simp only [map_add]; exact ha.add hb
  | mul_X q y hq => simp only [map_mul,MvPolynomial.eval_X]; exact hq.mul (h y)

theorem specialized_values (h : MatrixSpecialization σ τ J) :
    jointValue (J := J) σ = jointValue τ := by
  obtain ⟨g,hg,ht⟩ := h
  funext w
  let y (t : ℂ) (i : Fin w.arity) := (g t * σ (w.legs i) * (g t)⁻¹).val
  have e (t : ℂ) : tupleEval w.test (y t) = jointValue σ w :=
    w.invariant _ (hg t) _ (J.inv_mem (hg t)) _ (fun i => (σ (w.legs i)).property)
  have a : Tendsto (fun t => tupleEval w.test (y t)) (𝓝[≠] 0) (𝓝 (jointValue τ w)) := by
    unfold jointValue tupleEval
    apply specialize_polynomial
    rintro ⟨i,(_|_),l⟩
    · simpa [y,mul_assoc] using ht ((w.legs i)⁻¹) l
    · exact ht (w.legs i) l
  simp_rw [e] at a
  exact tendsto_nhds_unique tendsto_const_nhds a

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceSpecializedWords


section SourceDoubleOrbit
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

omit [Algebra ℂ A] in
section
def doubleOrbit (J : Subgroup Aˣ) (x : Fin n → G) : Set (Fin n → G) :=
  {y | ∃ a b : G, a.val ∈ J ∧ b.val ∈ J ∧ ∀ i, a * x i * b = y i}

theorem orbit_self (x : Fin n → G) : x ∈ doubleOrbit J x :=
  ⟨1,1,J.one_mem,J.one_mem,by simp⟩

theorem orbit_move {x y : Fin n → G} (h : y ∈ doubleOrbit J x)
    {a b : G} (ha : a.val ∈ J) (hb : b.val ∈ J) :
    (fun i => a * y i * b) ∈ doubleOrbit J x := by
  obtain ⟨c,d,hc,hd,e⟩ := h
  exact ⟨a*c,d*b,J.mul_mem ha hc,J.mul_mem hd hb,fun i => by simp [← e i,mul_assoc]⟩

theorem orbit_disjoint {x y : Fin n → G} (h : y ∉ doubleOrbit J x) :
    Disjoint (doubleOrbit J x) (doubleOrbit J y) := by
  apply Set.disjoint_left.mpr
  intro z hz hy
  obtain ⟨a,b,ha,hb,e⟩ := hy
  apply h
  have t := orbit_move hz (a := a⁻¹) (b := b⁻¹) (J.inv_mem ha) (J.inv_mem hb)
  have u : (fun i => a⁻¹ * z i * b⁻¹) = y := by
    funext i
    rw [← e i,← mul_assoc,inv_mul_cancel_left,mul_inv_cancel_right]
  rwa [u] at t

end

def doubleShift (a b : G) (f : regularTuples G n) : regularTuples G n := by
  refine ⟨fun x => f.val (fun i => a * x i * b),?_⟩
  obtain ⟨q,hq⟩ := f.property
  obtain ⟨r,hr⟩ := translate_regular G q (fun _ => a) (fun _ => b)
  exact ⟨r,funext fun x => by rw [← hq]; exact (hr x).symm⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceDoubleOrbit


section SourceRegularSeparation
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

def vanishesOn (s : Set (Fin n → G)) : Ideal (regularTuples G n) where
  carrier := {f | ∀ x ∈ s, f.val x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro f g hf hg x hx
    exact (congrArg₂ (· + ·) (hf x hx) (hg x hx)).trans (zero_add _)
  smul_mem' := by
    intro a f hf x hx
    exact (congrArg (a.val x * ·) (hf x hx)).trans (mul_zero _)

def RegularClosed (s : Set (Fin n → G)) : Prop :=
  ∀ x, (∀ f ∈ vanishesOn s, f.val x = 0) → x ∈ s

def HasTuplePoints (G : Subgroup Aˣ) (n : ℕ) : Prop :=
  ∀ M : Ideal (regularTuples G n), M.IsMaximal → ∃ x, ∀ f ∈ M, f.val x = 0

theorem separate_regular (hp : HasTuplePoints G n)
    {s t : Set (Fin n → G)} (hs : RegularClosed s) (ht : RegularClosed t)
    (h : Disjoint s t) :
    ∃ f : regularTuples G n, (∀ x ∈ s, f.val x = 0) ∧ ∀ y ∈ t, f.val y = 1 := by
  have he : vanishesOn s ⊔ vanishesOn t = ⊤ := by
    by_contra hn
    obtain ⟨M,hm,hl⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨x,hx⟩ := hp M hm
    obtain ⟨a,b⟩ := sup_le_iff.mp hl
    exact Set.disjoint_left.mp h (hs x (fun f hf => hx f (a hf))) (ht x (fun f hf => hx f (b hf)))
  obtain ⟨f,hf,g,hg,e⟩ := Submodule.mem_sup.mp
    (show (1 : regularTuples G n) ∈ vanishesOn s ⊔ vanishesOn t by rw [he]; trivial)
  refine ⟨f,hf,?_⟩
  intro y hy
  have u : f.val y + g.val y = 1 := congrArg (fun z => z.val y) e
  rwa [hg y hy,add_zero] at u

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceRegularSeparation


section SourceInvariantSeparation
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

def DoubleStable (J : Subgroup Aˣ) (U : Submodule ℂ (regularTuples G n)) : Prop :=
  ∀ (a b : G), a.val ∈ J → b.val ∈ J → ∀ f ∈ U, doubleShift a b f ∈ U

def DoubleSplit (G J : Subgroup Aˣ) (n : ℕ) : Prop :=
  ∀ U : Submodule ℂ (regularTuples G n), DoubleStable J U →
    ∃ V : Submodule ℂ (regularTuples G n), DoubleStable J V ∧ IsCompl U V

theorem invariant_separator (hp : HasTuplePoints G n) (hd : DoubleSplit G J n)
    {x y : Fin n → G} (hx : RegularClosed (doubleOrbit J x)) (hy : RegularClosed (doubleOrbit J y))
    (h : y ∉ doubleOrbit J x) :
    ∃ f : invariantTuples G J n, f.val x = 0 ∧ f.val y = 1 := by
  obtain ⟨f,hf,hg⟩ := separate_regular hp hx hy (orbit_disjoint h)
  let U := (vanishesOn (doubleOrbit J x ∪ doubleOrbit J y)).restrictScalars ℂ
  have hs : DoubleStable J U := by
    intro a b ha hb q hq z hz
    exact hq _ (hz.imp (fun e => orbit_move e ha hb) (fun e => orbit_move e ha hb))
  obtain ⟨V,hv,hc⟩ := hd U hs
  obtain ⟨u,hu,v,hv',e⟩ := Submodule.mem_sup.mp (show f ∈ U ⊔ V by rw [hc.sup_eq_top]; trivial)
  have eq {z} (hz : z ∈ doubleOrbit J x ∪ doubleOrbit J y) : v.val z = f.val z := by
    have a : u.val z + v.val z = f.val z := congrArg (fun q => q.val z) e
    rwa [hu z hz,zero_add] at a
  have fixed (a b : G) (ha : a.val ∈ J) (hb : b.val ∈ J) : doubleShift a b v = v := by
    apply sub_eq_zero.mp
    apply (Submodule.disjoint_def.mp hc.disjoint) _ _ (V.sub_mem (hv a b ha hb v hv') hv')
    intro z hz
    change v.val (fun i => a * z i * b) - v.val z = 0
    rw [eq hz]
    rcases hz with hz|hz
    · rw [eq (Or.inl (orbit_move hz ha hb)),hf _ (orbit_move hz ha hb),hf _ hz,sub_self]
    · rw [eq (Or.inr (orbit_move hz ha hb)),hg _ (orbit_move hz ha hb),hg _ hz,sub_self]
  exact ⟨⟨v.val,v.property,fun a b ha hb z => congrArg (fun q => q.val z) (fixed a b ha hb)⟩,
    (eq (Or.inl (orbit_self x))).trans (hf x (orbit_self x)),
    (eq (Or.inr (orbit_self y))).trans (hg y (orbit_self y))⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceInvariantSeparation


section SourceSimultaneousConjugacy
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Submodule Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}
    {Γ : Type} [Group Γ] (σ τ : Γ →* G)

variable [Module.Finite ℂ A]

def ClosedSpanningTuples (J : Subgroup Aˣ) : Prop :=
  ∀ n ≤ 2 * finrank ℂ A, ∀ t : Fin n → Γ,
    (∀ x, (σ x).val.val ∈ span ℂ (Set.range fun i => (σ (t i)).val.val)) →
    RegularClosed (doubleOrbit J (σ ∘ t))

theorem simultaneous_conjugacy (h : J ≤ G)
    (hp : ∀ n ≤ 2 * finrank ℂ A, HasTuplePoints G n)
    (hd : ∀ n ≤ 2 * finrank ℂ A, DoubleSplit G J n)
    (hs : ClosedSpanningTuples σ J) (ht : ClosedSpanningTuples τ J) :
    jointValue (J := J) σ = jointValue τ ↔
      ∃ a : G, a.val ∈ J ∧ ∀ w, a * σ w * a⁻¹ = τ w := by
  constructor
  · intro he
    obtain ⟨n,t,hn,hσ,hτ,hf⟩ := finite_transport_test σ τ
    have hy : τ ∘ t ∈ doubleOrbit J (σ ∘ t) := by
      by_contra hc
      obtain ⟨f,hx,hy⟩ := invariant_separator (hp n hn) (hd n hn) (hs n hn t hσ) (ht n hn t hτ) hc
      have e := congrFun he (wordOfTest h f t)
      rw [wordOfTest_value,wordOfTest_value] at e
      exact zero_ne_one (hx.symm.trans (e.trans hy))
    obtain ⟨a,b,ha,_,hab⟩ := hy
    exact ⟨a,ha,fun w => Subtype.ext ((hf a.val b.val (fun i => congrArg Subtype.val (hab i))).2 w)⟩
  · rintro ⟨a,ha,e⟩
    exact jointValue_conj _ _ a ha e

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceSimultaneousConjugacy


section SourceOrbitWeight
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Function
variable {E F : Type} [Field F] [Field E] [Algebra F E] (g : E ≃ₐ[F] E) (x c : E)

def weightSum (n j : ℕ) := ∑ i ∈ Finset.range n, c^i * (g^[i] x)^j

theorem weight_exists (hn : 0 < minimalPeriod g x) :
    ∃ j, weightSum g x c (minimalPeriod g x) j ≠ 0 := by
  let n := minimalPeriod g x
  let v (i : Fin n) := c ^ (i : ℕ)
  let f (i : Fin n) := g^[(i : ℕ)] x
  have hf : Injective f := fun a b h =>
    Fin.ext (iterate_injOn_Iio_minimalPeriod (f := g) (x := x) a.isLt b.isLt h)
  by_contra! hz
  have h : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro j
    simpa only [weightSum,← Fin.sum_univ_eq_sum_range] using hz j.val
  have e := congrFun h ⟨0,hn⟩
  simp [v] at e

theorem weight_shift (n j : ℕ) (hx : g^[n] x = x) (hc : c^n = 1) (hg : g c = c) :
    c * g (weightSum g x c n j) = weightSum g x c n j := by
  let f (i : ℕ) := c^i * (g^[i] x)^j
  have he : f n = f 0 := by simp [f,hc,hx]
  have hsum : ∑ i ∈ Finset.range n, f (i+1) = ∑ i ∈ Finset.range n, f i := by
    apply add_right_cancel (b := f 0)
    rw [← Finset.sum_range_succ',Finset.sum_range_succ,he]
  unfold weightSum
  rw [map_sum,Finset.mul_sum]
  refine Eq.trans ?_ hsum
  apply Finset.sum_congr rfl
  intro i _
  simp only [f,map_mul,map_pow,hg,pow_succ',iterate_succ_apply',mul_assoc]

theorem algebraic_period (hx : IsAlgebraic F x) : 0 < minimalPeriod g x := by
  let P := minpoly F x
  let R := P.rootSet E
  have hr : x ∈ R := (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hx.isIntegral)).mpr
    (minpoly.aeval F x)
  have hg (z : R) : g z.val ∈ R := by
    rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hx.isIntegral)]
    rw [Polynomial.aeval_algHom_apply]
    exact (congrArg g (Polynomial.mem_rootSet.mp z.property).2).trans (map_zero g)
  let b : R → R := fun z => ⟨_,hg z⟩
  have hi : Injective b := fun _ _ h => Subtype.ext (g.injective (congrArg Subtype.val h))
  obtain ⟨n,hn,he⟩ := hi.mem_periodicPts (⟨x,hr⟩ : R)
  apply IsPeriodicPt.minimalPeriod_pos hn
  have hh : Semiconj (Subtype.val : R → E) b g := fun _ => rfl
  exact ((hh.iterate_right n) (⟨x,hr⟩ : R)).symm.trans (congrArg Subtype.val he)

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceOrbitWeight


section SourceShiftProjection
namespace ResearchSupport.Defs.Ramanujan.C3.UniCurve
noncomputable section
open Module.End

def nextTerm : Module.End ℂ (ℕ → ℂ) where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_projection (k : ℕ) :
    ∃ L : Module.Dual ℂ (ℕ → ℂ), ∀ c : ℂ, ∀ f ∈ nextTerm.maxGenEigenspace c,
      L f = (c^k)⁻¹ * f k := by
  classical
  let E := nextTerm.maxGenEigenspace
  let A := DFinsupp.lsum ℕ (fun c => (E c).subtype)
  have hi : Function.Injective A := nextTerm.independent_maxGenEigenspace.dfinsupp_lsum_injective
  obtain ⟨R,hR⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let U := DFinsupp.lsum ℕ (fun c => (c^k)⁻¹ • ((LinearMap.proj k : (ℕ → ℂ) →ₗ[ℂ] ℂ).comp (E c).subtype))
  refine ⟨U.comp R,fun c f hf => ?_⟩
  let v : Π₀ c, ↥(E c) := DFinsupp.single c (⟨f,hf⟩ : E c)
  have he : A v = f := by simp [v,A]
  have hr : R f = v := by rw [← he,← LinearMap.comp_apply,hR]; rfl
  rw [LinearMap.comp_apply,hr]
  simp [v,U]

end
end ResearchSupport.Defs.Ramanujan.C3.UniCurve
end SourceShiftProjection


section SourceShiftPolynomial
namespace ResearchSupport.Defs.Ramanujan.C3.UniCurve
noncomputable section
open Module.End

def powerSeq (c : ℂ) (f : ℂ → ℂ) (n : ℕ) := c^n * f n

theorem shift_power (c : ℂ) (f : ℂ → ℂ) (j n : ℕ) :
    ((nextTerm - c • 1)^j) (powerSeq c f) n =
      c^(n+j) * ((fwdDiff (1 : ℂ))^[j] f) n := by
  induction j generalizing n with
  | zero => simp [powerSeq]
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp,LinearMap.sub_apply,LinearMap.smul_apply,
      one_apply_eq_self,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    change ((nextTerm - c • 1)^j) (powerSeq c f) (n+1) - _ = _
    rw [ih,ih,Function.iterate_succ_apply',fwdDiff,Nat.cast_add,Nat.cast_one,
      show n+1+j = n+j.succ by omega,← mul_assoc,← pow_succ',
      mul_sub]
    rfl

theorem powerSeq_mem (c : ℂ) (P : Polynomial ℂ) :
    powerSeq c P.eval ∈ nextTerm.maxGenEigenspace c := by
  apply mem_genEigenspace_top.mpr
  refine ⟨P.natDegree+1,LinearMap.mem_ker.mpr ?_⟩
  funext n
  rw [shift_power,P.fwdDiff_iter_degree_add_one_eq_zero]
  simp

end
end ResearchSupport.Defs.Ramanujan.C3.UniCurve
end SourceShiftPolynomial


section SourceTupleFiniteType
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

open MvPolynomial
variable [Module.Finite ℂ A]

def slotEntry (t : Fin n → G) (i : Fin n) (b : Bool) : A :=
  if b then (t i).val.val else ((t i).val⁻¹).val

omit [Module.Finite ℂ A] in
theorem regular_slotEntry (i : Fin n) (b : Bool) :
    RegularElement (fun t : Fin n → G => slotEntry t i b) := by
  intro l
  exact ⟨X (i,b,l),funext fun t => eval_X _⟩

theorem regular_finite_type (G : Subgroup Aˣ) (n : ℕ) : Algebra.FiniteType ℂ (regularTuples G n) := by
  classical
  let e := Module.finBasis ℂ A
  let v := fun (j : Fin n × Bool × Fin (Module.finrank ℂ A)) (t : Fin n → G) =>
    e.coord j.2.2 (slotEntry t j.1 j.2.1)
  let S := Algebra.adjoin ℂ (Set.range v)
  apply (Subalgebra.fg_iff_finiteType _).mp
  refine ⟨Finset.univ.image v,?_⟩
  rw [Finset.coe_image,Finset.coe_univ,Set.image_univ]
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨j,rfl⟩
    exact regular_slotEntry j.1 j.2.1 _
  rintro _ ⟨p,rfl⟩
  induction p using MvPolynomial.induction_on with
  | C z =>
    have he : tupleFunction G (n := n) (C z) = algebraMap ℂ _ z := funext fun _ => eval_C _
    rw [he]
    exact S.algebraMap_mem _
  | add a b ha hb =>
    have he : tupleFunction G (a+b) = tupleFunction G a + tupleFunction G b :=
      funext fun _ => map_add _ _ _
    rw [he]
    exact S.add_mem ha hb
  | mul_X p j hp =>
    have he : tupleFunction G (p * X j) = tupleFunction G p * tupleFunction G (X j) :=
      funext fun _ => map_mul _ _ _
    rw [he]
    apply S.mul_mem hp
    rcases j with ⟨i,b,l⟩
    have eq : tupleFunction G (X (i,b,l)) = ∑ k, l (e k) • v (i,b,k) := by
      funext t
      change eval _ (X _) = _
      rw [eval_X]
      change l (slotEntry t i b) = _
      conv_lhs => rw [← e.sum_repr (slotEntry t i b),map_sum]
      simp only [Finset.sum_apply,Pi.smul_apply,map_smul,smul_eq_mul,v,Module.Basis.coord_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [eq]
    exact S.sum_mem fun k _ => S.smul_mem (Algebra.subset_adjoin (Set.mem_range_self (i,b,k))) _

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTupleFiniteType


section SourceTupleCharacterValue
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

variable (χ : regularTuples G n →ₐ[ℂ] ℂ)
    {x y : (Fin n → G) → A} (hx : RegularElement x) (hy : RegularElement y)
    [Module.Finite ℂ A]

def RegularElement.value (hx : RegularElement x) (χ : regularTuples G n →ₐ[ℂ] ℂ) : A :=
  let b := Module.finBasis ℂ A
  ∑ i, χ ⟨_,hx (b.coord i)⟩ • b i

theorem RegularElement.read (l : Module.Dual ℂ A) :
    l (hx.value χ) = χ ⟨_,hx l⟩ := by
  let b := Module.finBasis ℂ A
  have e : (⟨_,hx l⟩ : regularTuples G n) = ∑ i, l (b i) • (⟨_,hx (b.coord i)⟩ : regularTuples G n) := by
    apply Subtype.ext
    funext t
    let ev := (Pi.evalAlgHom ℂ (fun _ : Fin n → G => ℂ) t).comp (regularTuples G n).val
    change l (x t) = ev _
    rw [map_sum]
    conv_lhs => rw [← b.sum_repr (x t),map_sum]
    simp only [
      map_smul,smul_eq_mul,Module.Basis.coord_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  rw [e,map_sum]
  unfold value
  simp only [map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def fieldPoint (E : Type) [Field E] [Algebra ℂ E] [Module.Finite ℂ E] : E →ₐ[ℂ] ℂ :=
  IsAlgClosed.lift

theorem tuple_character_exists (M : Ideal (regularTuples G n)) (h : M.IsMaximal) :
    ∃ φ : regularTuples G n →ₐ[ℂ] ℂ, ∀ f ∈ M, φ f = 0 := by
  let _ := regular_finite_type G n
  let _ : Field (regularTuples G n ⧸ M) := Ideal.Quotient.field M
  let _ := finite_of_finite_type_of_isJacobsonRing ℂ (regularTuples G n ⧸ M)
  let f : (regularTuples G n ⧸ M) →ₐ[ℂ] ℂ := fieldPoint _
  refine ⟨f.comp (Ideal.Quotient.mkₐ ℂ M),fun a ha => ?_⟩
  change f (Ideal.Quotient.mk M a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTupleCharacterValue


section SourceTupleValueProduct
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

variable (χ : regularTuples G n →ₐ[ℂ] ℂ)
    {x y : (Fin n → G) → A} (hx : RegularElement x) (hy : RegularElement y)
    [Module.Finite ℂ A]


theorem RegularElement.value_mul :
    (hx.mul hy).value χ = hx.value χ * hy.value χ := by
  let b := Module.finBasis ℂ A
  apply (Module.finBasis ℂ A).repr.injective
  ext j
  let l := b.coord j
  let r := fun i => l.comp (LinearMap.mul ℂ A (b i))
  change l _ = l _
  have e (u v : A) : l (u*v) = ∑ i, b.coord i u * r i v := by
    conv_lhs => rw [← b.sum_repr u]
    simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,r,
      LinearMap.comp_apply,Module.Basis.coord_apply]
    rfl
  have eq : (⟨_,hx.mul hy l⟩ : regularTuples G n) =
      ∑ i, (⟨_,hx (b.coord i)⟩ : regularTuples G n) * ⟨_,hy (r i)⟩ := by
    apply Subtype.ext
    funext t
    let ev := (Pi.evalAlgHom ℂ (fun _ : Fin n → G => ℂ) t).comp (regularTuples G n).val
    change l (x t * y t) = ev _
    rw [map_sum]
    exact e _ _
  rw [e,RegularElement.read,eq,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,RegularElement.read,RegularElement.read]

theorem RegularElement.value_one (he : ∀ t, x t = 1) : hx.value χ = 1 := by
  apply (Module.finBasis ℂ A).repr.injective
  ext j
  let l := (Module.finBasis ℂ A).coord j
  change l _ = l _
  rw [RegularElement.read]
  have e : (⟨_,hx l⟩ : regularTuples G n) = algebraMap ℂ _ (l 1) := by
    apply Subtype.ext
    funext t
    exact congrArg l (he t)
  rw [e,χ.commutes]
  rfl

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTupleValueProduct


section SourceTupleEvaluationPoint
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

open MvPolynomial
variable [Module.Finite ℂ A] (χ : regularTuples G n →ₐ[ℂ] ℂ)

def tupleUnit (j : Fin n) : Aˣ where
  val := (regular_slotEntry j true).value χ
  inv := (regular_slotEntry j false).value χ
  val_inv := by
    rw [← RegularElement.value_mul]
    exact RegularElement.value_one χ _ (fun t => Units.val_inv _)
  inv_val := by
    rw [← RegularElement.value_mul]
    exact RegularElement.value_one χ _ (fun t => Units.inv_val _)

def polynomialSlot (p : TuplePolynomial A n) : regularTuples G n :=
  ⟨tupleFunction G p,p,rfl⟩

theorem evaluate_character (p : TuplePolynomial A n) :
    χ (polynomialSlot p) = tupleEval p (tupleUnit χ) := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    have e : (polynomialSlot (G := G) (n := n) (C z)) = algebraMap ℂ _ z := by
      apply Subtype.ext
      funext t
      exact eval_C _
    rw [e,χ.commutes]
    exact (eval_C _).symm
  | add a b ha hb =>
    have e : polynomialSlot (G := G) (a+b) = polynomialSlot a + polynomialSlot b :=
      Subtype.ext (funext fun _ => map_add _ _ _)
    rw [e,map_add,ha,hb]
    exact (map_add _ _ _).symm
  | mul_X p j hp =>
    have e : polynomialSlot (G := G) (p * X j) = polynomialSlot p * polynomialSlot (X j) :=
      Subtype.ext (funext fun _ => map_mul _ _ _)
    rw [e,map_mul,hp]
    unfold tupleEval
    rw [map_mul,eval_X]
    congr 1
    rcases j with ⟨i,b,l⟩
    have u : polynomialSlot (G := G) (X (i,b,l)) =
        (⟨_,regular_slotEntry i b l⟩ : regularTuples G n) :=
      Subtype.ext (funext fun _ => eval_X _)
    rw [u,← RegularElement.read]
    cases b <;> rfl

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTupleEvaluationPoint


section SourceClosedTuplePoints
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

open MvPolynomial

def UnitClosed (G : Subgroup Aˣ) : Prop :=
  ∀ x : Aˣ, (∀ q : TuplePolynomial A 1, (∀ y ∈ G, tupleEval q (fun _ => y) = 0) →
    tupleEval q (fun _ => x) = 0) → x ∈ G

variable [Module.Finite ℂ A]
theorem tupleUnit_mem (h : UnitClosed G) (χ : regularTuples G n →ₐ[ℂ] ℂ) (j : Fin n) :
    tupleUnit χ j ∈ G := by
  apply h
  intro q hq
  let r : Fin 1 × Bool × (A →ₗ[ℂ] ℂ) → Fin n × Bool × (A →ₗ[ℂ] ℂ) := fun z => (j,z.2)
  have e (t : Fin n → Aˣ) : tupleEval (rename r q) t = tupleEval q (fun _ => t j) := by
    unfold tupleEval
    rw [eval_rename]
    rfl
  have hz : polynomialSlot (G := G) (rename r q) = 0 := by
    apply Subtype.ext
    funext t
    exact (e (fun i => (t i).val)).trans (hq _ (t j).property)
  rw [← e,← evaluate_character,hz,map_zero]

theorem tuple_points (h : UnitClosed G) (n : ℕ) : HasTuplePoints G n := by
  intro M hm
  obtain ⟨χ,hχ⟩ := tuple_character_exists M hm
  let x : Fin n → G := fun j => ⟨tupleUnit χ j,tupleUnit_mem h χ j⟩
  refine ⟨x,?_⟩
  intro f hf
  obtain ⟨p,hp⟩ := f.property
  have e : polynomialSlot p = f := Subtype.ext hp
  rw [← e]
  exact (evaluate_character χ p).symm.trans (hχ _ (e.symm ▸ hf))

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceClosedTuplePoints


section SourceFrameClosedPoints
namespace ResearchSupport.Defs.Ramanujan.C3
open Integration MvPolynomial
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (B : DualFrame W V)

def moveTest (u : (Module.End ℂ V)ˣ) (q : MatrixTest V) :
    TuplePolynomial (Module.End ℂ V) 1 :=
  rename (fun l => (0,true,l.comp (LinearMap.mulRight ℂ u.val))) q

omit [Module.Finite ℂ V] in
theorem moveTest_eval (u x : (Module.End ℂ V)ˣ) (q : MatrixTest V) :
    tupleEval (moveTest u q) (fun _ => x) = test q (x*u).val := by
  unfold tupleEval moveTest
  rw [eval_rename]
  rfl

omit [Module.Finite ℂ V] in
theorem frame_closed : UnitClosed B.G := by
  classical
  let _ := B.groupDelta
  let _ := B.finiteDelta
  let _ := Fintype.ofFinite B.proj.range
  choose r hr using fun i : B.proj.range => i.property
  intro x hx
  by_contra hn
  have sep (i : B.proj.range) : ∃ q : MatrixTest V, Vanishes B.J q ∧
      test q (x * (r i).val⁻¹).val ≠ 0 := by
    by_contra! h
    have a := B.sub (B.closed _ h)
    exact hn (by simpa using B.G.mul_mem a (r i).property)
  choose q hq ht using sep
  let f := fun i => moveTest (r i).val⁻¹ (q i)
  have e := hx (∏ i, f i) (by
    intro y hy
    let z : B.G := ⟨y,hy⟩
    let j : B.proj.range := ⟨B.proj z,z,rfl⟩
    have m : y * (r j).val⁻¹ ∈ B.J := by
      apply (B.kernel (z * (r j)⁻¹)).mp
      rw [map_mul,map_inv,hr]
      exact mul_inv_cancel _
    unfold tupleEval
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact (moveTest_eval _ y _).trans (hq j _ m))
  unfold tupleEval at e
  rw [map_prod] at e
  exact (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (moveTest_eval (r i).val⁻¹ x (q i)).trans_ne (ht i)) e

theorem frame_points (n : ℕ) : HasTuplePoints B.G n := tuple_points (frame_closed B) n

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceFrameClosedPoints


section SourceDoubleSpan
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

def doubleSpan (f : regularTuples G n) : Submodule ℂ (regularTuples G n) :=
  Submodule.span ℂ (Set.range fun z : G × G => doubleShift z.1 z.2 f)

theorem mem_doubleSpan (f : regularTuples G n) : f ∈ doubleSpan f := by
  apply Submodule.subset_span
  refine ⟨(1,1),?_⟩
  apply Subtype.ext
  funext t
  change f.val (fun j => 1 * t j * 1) = f.val t
  simp

theorem stable_doubleSpan (f : regularTuples G n) : DoubleStable J (doubleSpan f) := by
  intro a b _ _ q h
  induction h using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨⟨c,d⟩,rfl⟩ := hq
    apply Submodule.subset_span
    refine ⟨(c*a,b*d),?_⟩
    apply Subtype.ext
    funext t
    change f.val (fun j => c*a*t j*(b*d)) = f.val (fun j => c*(a*t j*b)*d)
    simp only [mul_assoc]
  | zero => exact (doubleSpan f).zero_mem
  | add a b _ _ ha hb => exact (doubleSpan f).add_mem ha hb
  | smul c a _ ha => exact (doubleSpan f).smul_mem c ha

def dualRead {X V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : X → Module.End ℂ V) : Module.Dual ℂ (Module.End ℂ V) →ₗ[ℂ] (X → ℂ) where
  toFun l x := l (ρ x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceDoubleSpan


section SourceFiniteDoubleSpan
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

theorem finite_doubleSpan [Module.Finite ℂ A] (f : regularTuples G n) :
    Module.Finite ℂ (doubleSpan f) := by
  obtain ⟨p,hp⟩ := f.property
  let q := evalLegs G p
  let _ : Module.Finite ℂ (translateSpan q) := translate_finite _ (finite_leg_kernel G p)
  let ρ := cyclicAction q
  let R := LinearMap.range (dualRead ρ)
  let u := (regularTuples G n).val.toLinearMap
  have h : doubleSpan f ≤ R.comap u := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,b⟩,rfl⟩
    let l := (cyclicCovector q).comp (ρ (fun _ => a))
    let v := ρ (fun _ => b) (cyclicVector q)
    let e : Module.Dual ℂ (Module.End ℂ (translateSpan q)) :=
      { toFun := fun T => l (T v)
        map_add' := fun _ _ => map_add l _ _
        map_smul' := fun _ _ => map_smul l _ _ }
    refine ⟨e,?_⟩
    funext t
    change cyclicCovector q (ρ (fun _ => a) (ρ t (ρ (fun _ => b) (cyclicVector q)))) =
      f.val (fun j => a * t j * b)
    rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul]
    rw [cyclic_coefficient]
    exact congrFun hp _
  let z : doubleSpan f →ₗ[ℂ] R := (u.comp (doubleSpan f).subtype).codRestrict R (fun x => h x.property)
  apply Module.Finite.of_injective z
  exact fun x y he => Subtype.ext (Subtype.ext (congrArg (fun a : R => a.val) he))

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceFiniteDoubleSpan


section SourceFiniteTranslationSeparation
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

def SplitFiniteTranslations (G J : Subgroup Aˣ) (n : ℕ) : Prop :=
  ∀ W : Submodule ℂ (regularTuples G n), Module.Finite ℂ W → DoubleStable J W →
    ∀ U : Submodule ℂ (regularTuples G n), U ≤ W → DoubleStable J U →
      ∃ V : Submodule ℂ (regularTuples G n), DoubleStable J V ∧ Disjoint U V ∧ U ⊔ V = W

variable [Module.Finite ℂ A]

theorem finite_invariant_separator (hp : HasTuplePoints G n) (hd : SplitFiniteTranslations G J n)
    {x y : Fin n → G} (hx : RegularClosed (doubleOrbit J x)) (hy : RegularClosed (doubleOrbit J y))
    (h : y ∉ doubleOrbit J x) :
    ∃ f : invariantTuples G J n, f.val x = 0 ∧ f.val y = 1 := by
  obtain ⟨f,hf,hg⟩ := separate_regular hp hx hy (orbit_disjoint h)
  let U := (vanishesOn (doubleOrbit J x ∪ doubleOrbit J y)).restrictScalars ℂ
  have hs : DoubleStable J U := by
    intro a b ha hb q hq z hz
    exact hq _ (hz.imp (fun e => orbit_move e ha hb) (fun e => orbit_move e ha hb))
  have hw : DoubleStable J (doubleSpan f) := stable_doubleSpan f
  obtain ⟨V,hv,hc,he⟩ := hd (doubleSpan f) (finite_doubleSpan f) hw (U ⊓ doubleSpan f)
    inf_le_right (fun a b ha hb q hq => ⟨hs a b ha hb q hq.1,hw a b ha hb q hq.2⟩)
  obtain ⟨u,hu,v,hv',e⟩ := Submodule.mem_sup.mp
    (show f ∈ (U ⊓ doubleSpan f) ⊔ V by rw [he]; exact mem_doubleSpan f)
  have hvw : v ∈ doubleSpan f := (show V ≤ doubleSpan f by exact he ▸ le_sup_right) hv'
  have eq {z} (hz : z ∈ doubleOrbit J x ∪ doubleOrbit J y) : v.val z = f.val z := by
    have a : u.val z + v.val z = f.val z := congrArg (fun q => q.val z) e
    rwa [hu.1 z hz,zero_add] at a
  have fixed (a b : G) (ha : a.val ∈ J) (hb : b.val ∈ J) : doubleShift a b v = v := by
    apply sub_eq_zero.mp
    apply (Submodule.disjoint_def.mp hc) _ _ (V.sub_mem (hv a b ha hb v hv') hv')
    refine ⟨?_,(doubleSpan f).sub_mem (hw a b ha hb v hvw) hvw⟩
    intro z hz
    change v.val (fun i => a * z i * b) - v.val z = 0
    rw [eq hz]
    rcases hz with hz|hz
    · rw [eq (Or.inl (orbit_move hz ha hb)),hf _ (orbit_move hz ha hb),hf _ hz,sub_self]
    · rw [eq (Or.inr (orbit_move hz ha hb)),hg _ (orbit_move hz ha hb),hg _ hz,sub_self]
  exact ⟨⟨v.val,v.property,fun a b ha hb z => congrArg (fun q => q.val z) (fixed a b ha hb)⟩,
    (eq (Or.inl (orbit_self x))).trans (hf x (orbit_self x)),
    (eq (Or.inr (orbit_self y))).trans (hg y (orbit_self y))⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceFiniteTranslationSeparation


section SourceTwistedMonodromySpace
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {V W : Type} [AddCommGroup V] [Module ℂ V]
    [Group W] [TopologicalSpace W] {B : DualFrame W V} {D : WeilFrame W}
    (P Q : LocalWD D B)

def LocalWD.twisted (Y : Module.End ℂ V) : Prop :=
  Tangent B.J Y ∧ ∀ w, conjMap (P.r w).val Y = (D.half w : ℂ)^2 • Y

def LocalWD.openOrbit : Prop :=
  ∃ q : MatrixPolynomial (Module.End ℂ V), atMatrix q P.N ≠ 0 ∧
    ∀ Y, P.twisted Y → atMatrix q Y ≠ 0 →
      ∃ a : B.G, a.val ∈ B.J ∧ (∀ w, a * P.r w * a⁻¹ = P.r w) ∧ conjMap a.val P.N = Y

theorem LocalWD.twisted_segment {X Y : Module.End ℂ V}
    (hX : P.twisted X) (hY : P.twisted Y) (z : ℂ) :
    P.twisted ((1-z) • X + z • Y) := by
  obtain ⟨T,hT⟩ := Conjectures.GeneralizedRamanujan.TangentLinearSpace (Module.End ℂ V) B.J
  constructor
  · exact (hT _).mp (T.add_mem (T.smul_mem _ ((hT _).mpr hX.1)) (T.smul_mem _ ((hT _).mpr hY.1)))
  · intro w
    rw [map_add,map_smul,map_smul,hX.2,hY.2,smul_add,smul_comm (1-z),smul_comm z]

theorem LocalWD.twisted_transport (a : B.G) (h : ∀ w, a * P.r w * a⁻¹ = Q.r w) :
    Q.twisted (conjMap a.val P.N) := by
  refine ⟨Conjectures.GeneralizedRamanujan.TangentConjugation _ B.J a.val
    (B.normal _ a.property) _ P.tangent,?_⟩
  intro w
  rw [← h]
  exact rebase_covariance a.val (P.r w).val _ _ (P.covariance w)

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTwistedMonodromySpace


section SourceOpenMonodromyMatch
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {V W : Type} [AddCommGroup V] [Module ℂ V]
    [Group W] [TopologicalSpace W] {B : DualFrame W V} {D : WeilFrame W}
    (P Q : LocalWD D B)

theorem LocalWD.open_match (hp : P.openOrbit) (hq : Q.openOrbit)
    (a : B.G) (ha : a.val ∈ B.J) (h : ∀ w, a * P.r w * a⁻¹ = Q.r w) : Matches P Q := by
  obtain ⟨p,hp,hu⟩ := hp
  obtain ⟨q,hq,hv⟩ := hq
  have hi (w) : a⁻¹ * Q.r w * (a⁻¹)⁻¹ = P.r w := by rw [← h]; group
  obtain ⟨z,hz,hz'⟩ := meetOnLines p q P.N (conjMap a.val⁻¹ Q.N) (conjMap a.val P.N) Q.N hp hq
  obtain ⟨u,huj,ur,un⟩ := hu _ (P.twisted_segment ⟨P.tangent,P.covariance⟩
    (Q.twisted_transport P a⁻¹ hi) z) hz
  obtain ⟨v,hvj,vr,vn⟩ := hv _ (Q.twisted_segment (P.twisted_transport Q a h)
    ⟨Q.tangent,Q.covariance⟩ z) hz'
  refine ⟨v⁻¹ * (a * u),B.J.mul_mem (B.J.inv_mem hvj) (B.J.mul_mem ha huj),?_,?_⟩
  · intro w
    calc
      _ = v⁻¹ * (a * (u * P.r w * u⁻¹) * a⁻¹) * v := by group
      _ = Q.r w := by rw [ur,h]; nth_rw 1 [← vr w]; group
  · have e : conjMap a.val (conjMap u.val P.N) = conjMap v.val Q.N := by
      rw [un,vn,map_add,map_smul,map_smul,Integration.conj_mul,Subgroup.coe_inv,mul_inv_cancel]
      simp [conj_apply]
    change conjMap (v.val⁻¹ * (a.val * u.val)) P.N = Q.N
    rw [← Integration.conj_mul,← Integration.conj_mul,e,conjugate_cancel]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceOpenMonodromyMatch


section SourcePolynomialFlow
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration MvPolynomial Filter Topology
namespace PolynomialFlow
variable {A : Type} [AddCommGroup A] [Module ℂ A]

abbrev Test (A : Type) [AddCommGroup A] [Module ℂ A] := MvPolynomial (Module.Dual ℂ A) ℂ

def read (p : Test A) (x : A) : ℂ := eval (fun l => l x) p

def Jet (f : ℂ → A) (t : ℂ) (Y : A) : Prop :=
  ∀ l : Module.Dual ℂ A, HasDerivAt (fun s => l (f s)) (l Y) t

def Along (S : Set A) (D : A → A) : Prop :=
  ∀ x ∈ S, ∃ f : ℂ → A, f 0 = x ∧ Jet f 0 (D x) ∧
    ∀ p : Test A, (∀ y ∈ S, read p y = 0) → HasDerivAt (fun t => read p (f t)) 0 0

theorem differentiate (D : A → A) (hD : ∀ l : Module.Dual ℂ A, ∃ q : Test A, ∀ x, read q x = l (D x))
    (p : Test A) : ∃ q : Test A, ∀ (f : ℂ → A) (t : ℂ), Jet f t (D (f t)) →
      HasDerivAt (fun s => read p (f s)) (read q (f t)) t := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,fun f t _ => ?_⟩
    simpa [read] using hasDerivAt_const (𝕜 := ℂ) t c
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    exact ⟨u+v,fun f t h => by simpa only [read,map_add] using (hu f t h).fun_add (hv f t h)⟩
  | mul_X p l hp =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hD l
    refine ⟨u * X l + p * v,fun f t h => ?_⟩
    have he := (hu f t h).fun_mul (h l)
    rw [← hv] at he
    simpa only [read,map_add,map_mul,eval_X] using he

end PolynomialFlow
end
end ResearchSupport.Defs.Ramanujan.C3
end SourcePolynomialFlow


section SourceFlowPreservation
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration MvPolynomial Filter Topology
namespace PolynomialFlow
variable {A : Type} [AddCommGroup A] [Module ℂ A]

theorem preserve {S : Set A} {D : A → A}
    (hD : ∀ l : Module.Dual ℂ A, ∃ q : Test A, ∀ x, read q x = l (D x))
    (hs : Along S D) (u : ℂ → A) (hu : u 0 ∈ S) (hd : ∀ t, Jet u t (D (u t)))
    (p : Test A) (hp : ∀ y ∈ S, read p y = 0) (z : ℂ) :
    read p (u z) = 0 := by
  have van (n : ℕ) : iteratedDeriv n (fun t => read p (u t)) 0 = 0 := by
    induction n generalizing p with
    | zero => simpa using hp _ hu
    | succ n ih =>
      obtain ⟨q,hq⟩ := differentiate D hD p
      have hz (x) (hx : x ∈ S) : read q x = 0 := by
        obtain ⟨f,hf,he,hv⟩ := hs x hx
        rw [← hf] at he ⊢
        exact (hq f 0 he).unique (hv p hp)
      have e : deriv (fun t => read p (u t)) = fun t => read q (u t) :=
        funext fun t => (hq u t (hd t)).deriv
      rw [iteratedDeriv_succ',e]
      exact ih q hz
  obtain ⟨q,hq⟩ := differentiate D hD p
  have ha : Differentiable ℂ (fun t => read p (u t)) :=
    fun t => (hq u t (hd t)).differentiableAt
  have he : analyticOrderAt (fun t => read p (u t)) 0 = ⊤ :=
    ENat.eq_top_iff_forall_ge.mpr fun _ =>
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha.analyticAt 0)).mpr fun i _ => van i
  have hn : AnalyticOnNhd ℂ (fun t => read p (u t)) Set.univ := fun t _ => ha.analyticAt t
  exact congrFun (hn.eq_of_eventuallyEq (g := fun _ => 0) (fun _ _ => analyticAt_const)
    (analyticOrderAt_eq_top.mp he)) z

end PolynomialFlow
end
end ResearchSupport.Defs.Ramanujan.C3
end SourceFlowPreservation


section SourceTangentFlow
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration PolynomialFlow MvPolynomial
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def groupMatrices (J : Subgroup (Module.End ℂ V)ˣ) : Set (Module.End ℂ V) :=
  {x | ∃ g ∈ J, g.val = x}

theorem right_field {J : Subgroup (Module.End ℂ V)ˣ} {Y : Module.End ℂ V}
    (h : Tangent J Y) : Along (groupMatrices J) (fun x => x * Y) := by
  rintro _ ⟨a,ha,rfl⟩
  refine ⟨fun t => a.val * (1 + t • Y),by simp,?_,?_⟩
  · intro l
    simpa only [zero_add,one_mul,mul_add,mul_one,mul_smul_comm,map_add,map_smul,smul_eq_mul] using
      (hasDerivAt_const (0 : ℂ) (l a.val)).fun_add ((hasDerivAt_id' (0 : ℂ)).mul_const (l (a.val * Y)))
  · intro p hp
    let r := fun l : Module.Dual ℂ (Module.End ℂ V) => l.comp (LinearMap.mulLeft ℂ a.val)
    have e (x : Module.End ℂ V) : test (rename r p) x = PolynomialFlow.read p (a.val*x) := by
      unfold test PolynomialFlow.read
      rw [eval_rename]
      rfl
    have hr : Vanishes J (rename r p) := by
      intro b hb
      rw [e]
      exact hp _ ⟨a*b,J.mul_mem ha hb,rfl⟩
    simpa only [e] using h _ hr

theorem tangent_flow {J : Subgroup (Module.End ℂ V)ˣ} (hc : RelativelyClosed J)
    {Y : Module.End ℂ V} (h : Tangent J Y) (u : ℂ → (Module.End ℂ V)ˣ)
    (hu : (u 0).val = 1)
    (hd : ∀ t, Jet (fun s => (u s).val) t ((u t).val * Y)) (z : ℂ) : u z ∈ J := by
  apply hc
  intro p hp
  exact preserve (fun l => ⟨X (l.comp (LinearMap.mulRight ℂ Y)),fun _ => eval_X _⟩)
    (right_field h) (fun t => (u t).val) ⟨1,J.one_mem,hu.symm⟩ hd p
    (by rintro _ ⟨g,hg,rfl⟩; exact hp g hg) z

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTangentFlow


section SourceEndomorphismExponential
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration PolynomialFlow NormedSpace
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

abbrev toOp : Module.End ℂ V ≃ₗ[ℂ] (V →L[ℂ] V) := LinearMap.toContinuousLinearMap

def expLine (Y : Module.End ℂ V) (z : ℂ) : Module.End ℂ V :=
  (exp (z • toOp Y)).toLinearMap

theorem expLine_zero (Y : Module.End ℂ V) : expLine Y 0 = 1 := by
  unfold expLine
  rw [zero_smul,exp_zero]
  rfl

theorem expLine_add (Y : Module.End ℂ V) (z t : ℂ) :
    expLine Y (z+t) = expLine Y z * expLine Y t := by
  let _ := FiniteDimensional.completeSpace ℂ V
  unfold expLine
  rw [add_smul,exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (((Commute.refl (toOp Y)).smul_left z).smul_right t)
    (by rw [expSeries_radius_eq_top]; exact edist_lt_top _ _)
    (by rw [expSeries_radius_eq_top]; exact edist_lt_top _ _)]
  rfl

def exponentialUnit (Y : Module.End ℂ V) (z : ℂ) : (Module.End ℂ V)ˣ where
  val := expLine Y z
  inv := expLine Y (-z)
  val_inv := by rw [← expLine_add,add_neg_cancel,expLine_zero]
  inv_val := by rw [← expLine_add,neg_add_cancel,expLine_zero]

theorem expLine_jet (Y : Module.End ℂ V) (z : ℂ) :
    Jet (expLine Y) z (expLine Y z * Y) := by
  let _ := FiniteDimensional.completeSpace ℂ V
  intro l
  let m := LinearMap.toContinuousLinearMap (l.comp toOp.symm.toLinearMap)
  exact m.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_exp_smul_const (toOp Y) z)

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceEndomorphismExponential


section SourceTangentExponentialFlow
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration PolynomialFlow NormedSpace
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

theorem exponential_mem {J : Subgroup (Module.End ℂ V)ˣ} (hc : RelativelyClosed J)
    {Y : Module.End ℂ V} (h : Tangent J Y) (z : ℂ) :
    exponentialUnit Y z ∈ J :=
  tangent_flow hc h (exponentialUnit Y) (expLine_zero Y) (expLine_jet Y) z

theorem exponential_commutes {Y : Module.End ℂ V} (a : (Module.End ℂ V)ˣ)
    (h : Commute a.val Y) (z : ℂ) :
    Commute a (exponentialUnit Y z) := by
  have e : Commute (toOp a.val) (toOp Y) := by
    apply ContinuousLinearMap.ext
    intro x
    exact LinearMap.congr_fun h.eq x
  apply Units.ext
  exact congrArg ContinuousLinearMap.toLinearMap (e.smul_right z).exp_right.eq

theorem expLine_velocity (Y : Module.End ℂ V) : Velocity (expLine Y) Y := by
  have h := expLine_jet Y 0
  rw [expLine_zero,one_mul] at h
  exact h

theorem inverse_velocity (Y : Module.End ℂ V) : Velocity (fun t => expLine Y (-t)) (-Y) := by
  have h := (expLine_velocity Y).reparam (f := fun t => -t) (by simp) (hasDerivAt_id' (0 : ℂ)).fun_neg
  simpa only [neg_smul,one_smul] using h

theorem conjugation_velocity (Y X : Module.End ℂ V) :
    Velocity (fun t => conjMap (exponentialUnit Y t) X) (Y * X - X * Y) := by
  have h := ((expLine_velocity Y).mul (Velocity.const X)).mul (inverse_velocity Y)
  simp only [neg_zero,expLine_zero,mul_one,one_mul,mul_zero,add_zero,mul_neg,← sub_eq_add_neg] at h
  exact h

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTangentExponentialFlow


section SourcePureOrbitCurve
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration PolynomialFlow NormedSpace
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {W : Type} [Group W] [TopologicalSpace W] {D : WeilFrame W} {B : DualFrame W V}
    (P : LocalWD D B)

def LocalWD.monoOrbit : Set (Module.End ℂ V) :=
  {X | ∃ a : B.G, a.val ∈ B.J ∧ (∀ w, a * P.r w * a⁻¹ = P.r w) ∧ conjMap a.val P.N = X}

omit [FiniteDimensional ℂ V] in
theorem LocalWD.base_mem : P.N ∈ P.monoOrbit :=
  ⟨1,B.J.one_mem,by simp,by simp [conj_apply]⟩

omit [FiniteDimensional ℂ V] in
theorem LocalWD.orbit_translate {a : B.G} (ha : a.val ∈ B.J)
    (hr : ∀ w, a * P.r w * a⁻¹ = P.r w)
    {X : Module.End ℂ V} (hx : X ∈ P.monoOrbit) : conjMap a.val X ∈ P.monoOrbit := by
  obtain ⟨b,hb,h,rfl⟩ := hx
  exact ⟨a*b,B.J.mul_mem ha hb,fun w => by
    rw [mul_inv_rev,mul_assoc a b, mul_assoc,← mul_assoc (b * _),h,← mul_assoc,hr],
    (Integration.conj_mul _ _ _).symm⟩

theorem LocalWD.orbit_curve (hp : PureZero P) {X : Module.End ℂ V} (hx : P.twisted X) :
    ∃ f : ℂ → Module.End ℂ V, f 0 = P.N ∧ Velocity f X ∧ ∀ z, f z ∈ P.monoOrbit := by
  obtain ⟨Y,hy,hc,e⟩ := Conjectures.GeneralizedRamanujan.PureZeroOrbitRank W V D B P hp X hx.1 hx.2
  refine ⟨fun z => conjMap (exponentialUnit Y z) P.N,?_,e ▸ conjugation_velocity Y P.N,?_⟩
  · change expLine Y 0 * P.N * expLine Y (-0) = _
    rw [neg_zero,expLine_zero,one_mul,mul_one]
  intro z
  let a : B.G := ⟨_,B.sub (exponential_mem B.closed hy z)⟩
  refine ⟨a,exponential_mem B.closed hy z,fun w => ?_,rfl⟩
  have t : Commute (P.r w) a := Subtype.ext (exponential_commutes _ (hc w) z).eq
  rw [← t.eq,mul_inv_cancel_right]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourcePureOrbitCurve


section SourcePureOrbitDirections
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration PolynomialFlow NormedSpace
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {W : Type} [Group W] [TopologicalSpace W] {D : WeilFrame W} {B : DualFrame W V}
    (P : LocalWD D B)

omit [FiniteDimensional ℂ V] in
theorem LocalWD.twisted_conjugate {a : B.G} (hr : ∀ w, a * P.r w * a⁻¹ = P.r w)
    {X : Module.End ℂ V} (hx : P.twisted X) : P.twisted (conjMap a.val X) := by
  refine ⟨Conjectures.GeneralizedRamanujan.TangentConjugation _ B.J a.val
    (B.normal _ a.property) _ hx.1,?_⟩
  intro w
  nth_rw 1 [← hr w]
  exact rebase_covariance a.val (P.r w).val _ _ (hx.2 w)

theorem LocalWD.orbit_along (hp : PureZero P) {X : Module.End ℂ V} (hx : P.twisted X) :
    Along P.monoOrbit (fun _ => X) := by
  rintro _ ⟨a,ha,hr,rfl⟩
  have hi (w) : a⁻¹ * P.r w * (a⁻¹)⁻¹ = P.r w := by
    nth_rw 1 [← hr w]
    group
  obtain ⟨f,hf,hv,ho⟩ := P.orbit_curve hp (P.twisted_conjugate hi hx)
  refine ⟨fun t => conjMap a.val (f t),congrArg _ hf,?_,?_⟩
  · intro l
    have h := hv (l.comp (conjMap a.val))
    simp only [LinearMap.comp_apply,Integration.conj_mul,Subgroup.coe_inv,mul_inv_cancel] at h
    simpa only [conj_apply,Units.val_one,inv_one,one_mul,mul_one] using h
  · intro q hq
    have e : (fun t => PolynomialFlow.read q (conjMap a.val (f t))) = fun _ => (0 : ℂ) :=
      funext fun t => hq _ (P.orbit_translate ha hr (ho t))
    rw [e]
    exact hasDerivAt_const _ _

end
end ResearchSupport.Defs.Ramanujan.C3
end SourcePureOrbitDirections


section SourcePureOrbitDensity
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MvPolynomial Integration PolynomialFlow NormedSpace
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {W : Type} [Group W] [TopologicalSpace W] {D : WeilFrame W} {B : DualFrame W V}
    (P : LocalWD D B)

omit [FiniteDimensional ℂ V] in
theorem LocalWD.twisted_difference {X : Module.End ℂ V} (hx : P.twisted X) :
    P.twisted (X - P.N) := by
  obtain ⟨T,hT⟩ := Conjectures.GeneralizedRamanujan.TangentLinearSpace (Module.End ℂ V) B.J
  refine ⟨(hT _).mp (T.sub_mem ((hT _).mpr hx.1) ((hT _).mpr P.tangent)),?_⟩
  intro w
  rw [map_sub,hx.2,P.covariance,smul_sub]

theorem LocalWD.pure_dense (hp : PureZero P) (q : MatrixPolynomial (Module.End ℂ V))
    (hq : ∀ y ∈ P.monoOrbit, atMatrix q y = 0) (X : Module.End ℂ V) (hx : P.twisted X) :
    atMatrix q X = 0 := by
  let Y := X - P.N
  let f := fun t : ℂ => P.N + t • Y
  have h0 : f 0 ∈ P.monoOrbit := by simpa [f] using P.base_mem
  have h1 : f 1 = X := by simp [f,Y]
  have hjet (t : ℂ) : Jet f t Y := by
    intro l
    simpa only [f,map_add,map_smul,smul_eq_mul,one_mul,zero_add] using
      (hasDerivAt_const t (l P.N)).fun_add ((hasDerivAt_id' t).mul_const (l Y))
  rw [← h1]
  exact preserve (D := fun _ => Y) (fun l => ⟨C (l Y),fun _ => eval_C _⟩)
    (P.orbit_along hp (P.twisted_difference hx)) f h0 hjet q hq 1

end
end ResearchSupport.Defs.Ramanujan.C3
end SourcePureOrbitDensity


section SourceUpperInertia
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem trunc_stable (X : Module.End ℂ V) (z : ℂ) {m n : ℕ}
    (hm : X^m = 0) (hn : X^n = 0) : truncated m X z = truncated n X z := by
  have e (i : ℕ) (hi : X^i = 0) (hle : i ≤ max m n) :
      truncated i X z = truncated (max m n) X z := by
    apply Finset.sum_subset (Finset.range_mono hle)
    intro j _ hj
    rw [pow_eq_zero_of_le (Nat.le_of_not_gt (mt Finset.mem_range.mpr hj)) hi,smul_zero]
  exact (e m hm (le_max_left _ _)).trans (e n hn (le_max_right _ _)).symm

variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F}
    {B : DualFrame (absoluteGaloisGroup F) V} {ι : PadicAlgCl ℓ ≃+* ℂ}
    {s : GlobalLabel F ℓ ι B} {p : PlaceLift v} {t : TameSystem p ℓ}
    {P : LocalWD p.frame (localDual B p)} {φ : p.weil × SL →* B.G}

theorem WDRestriction.upper_inertia (h : WDRestriction s p t P)
    (hc : Completes P φ) (a : p.frame.degree.ker) :
    s.σ (p.toGlobal a.val) = (show B.G from P.r a.val) * φ (1,upper (tameValue t ι a)) := by
  obtain ⟨_,m,_,hm,ha⟩ := h
  obtain ⟨_,n,_,hn,hu⟩ := hc.1
  apply Subtype.ext
  apply Units.ext
  change _ = (P.r a.val).val.val * wdValue φ (1,upper (tameValue t ι a))
  rw [ha,trunc_stable _ _ hm hn]
  exact congrArg ((P.r a.val).val.val * ·) (hu _).symm

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceUpperInertia


section SourceWeilContraction
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration Filter Topology
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W V} {P : LocalWD D B} {φ : W × SL →* B.G}

theorem Completes.contract (hc : Completes P φ) (w : W) (z : ℂ) (u : ℂˣ) :
    φ (1,diagonal u) * (P.r w * φ (1,upper z)) * (φ (1,diagonal u))⁻¹ =
    P.r w * φ (1,upper ((u : ℂ)^2 * z)) := by
  have e : Commute (φ (1,diagonal u)) (P.r w) := by
    rw [← hc.1.1 w]
    apply Commute.map
    change (1,diagonal u) * (w,diagonal (D.half w)) = (w,diagonal (D.half w)) * (1,diagonal u)
    ext1
    · simp
    · simp only [Prod.snd_mul,← map_mul,mul_comm u]
  rw [← mul_assoc,e.eq,mul_assoc,mul_assoc,← map_inv,← map_mul,← map_mul]
  apply congrArg (P.r w * ·)
  apply congrArg φ
  exact Prod.ext (by simp) (by simp only [Prod.snd_mul,Prod.snd_inv,← mul_assoc,diagUpper])

theorem trunc_read_limit (n : ℕ) (hn : 2 ≤ n) (X A : Module.End ℂ V)
    (l : Module.Dual ℂ (Module.End ℂ V)) (z : ℂ) :
    Tendsto (fun t : ℂ => l (A * truncated n X (t^2 * z))) (𝓝[≠] 0) (𝓝 (l A)) := by
  have e (t : ℂ) : l (A * truncated n X (t^2 * z)) =
      ∑ k ∈ Finset.range n, ((t^2*z)^k / (k.factorial : ℂ)) * l (A * X^k) := by
    simp only [truncated,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
  have h : Continuous (fun t : ℂ => l (A * truncated n X (t^2*z))) := by
    simp_rw [e]
    exact continuous_finsetSum _ fun k _ =>
      (((continuous_id.pow 2).mul continuous_const).pow k |>.div_const _).mul continuous_const
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul,truncated_zero_time n hn,mul_one]
    using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceWeilContraction


section SourceFrobResidual
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F}
    {B : DualFrame (absoluteGaloisGroup F) V} {ι : PadicAlgCl ℓ ≃+* ℂ}
    {s : GlobalLabel F ℓ ι B} {p : PlaceLift v} {t : TameSystem p ℓ}
    {P : LocalWD p.frame (localDual B p)} {φ : p.weil × SL →* B.G}



def frobResidual (s : GlobalLabel F ℓ ι B) (p : PlaceLift v)
    (P : LocalWD p.frame (localDual B p)) : B.G :=
  (show B.G from P.r p.geometricFrob)⁻¹ * s.σ (p.toGlobal p.geometricFrob)

theorem residual_mem (s : GlobalLabel F ℓ ι B) (p : PlaceLift v)
    (P : LocalWD p.frame (localDual B p)) : (frobResidual s p P).val ∈ B.J := by
  letI := B.groupDelta
  apply (B.kernel _).mp
  rw [frobResidual,map_mul,map_inv,s.overAction,inv_mul_eq_one]
  exact P.overAction _

theorem WDRestriction.residual_unipotent (h : WDRestriction s p t P) :
    IsNilpotent ((frobResidual s p P).val.val - 1) := by
  obtain ⟨_,u,hu,_,he⟩ := h.1
  change IsNilpotent ((↑((P.r p.geometricFrob).val⁻¹) : Module.End ℂ V) *
    (s.σ (p.toGlobal p.geometricFrob)).val.val - 1)
  rw [he,← mul_assoc,Units.inv_mul,one_mul]
  exact hu

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceFrobResidual


section SourceCompletionCentralizer
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F}
    {B : DualFrame (absoluteGaloisGroup F) V} {ι : PadicAlgCl ℓ ≃+* ℂ}
    {s : GlobalLabel F ℓ ι B} {p : PlaceLift v} {t : TameSystem p ℓ}
    {P : LocalWD p.frame (localDual B p)} {φ : p.weil × SL →* B.G}




theorem residual_centralizes_label (h : WDRestriction s p t P)
    (u : B.G) (eu : u = frobResidual s p P) (hu : ∀ w, Commute u.val.val (P.r w).val.val) (hn : Commute u.val.val P.N) :
    ∀ w, Commute u (s.σ (p.toGlobal w)) := by
  let H := (Subgroup.centralizer ({u} : Set B.G)).comap (s.σ.comp p.toGlobal)
  have hs : Subgroup.closure (insert p.frame.frob (p.frame.degree.ker : Set p.weil)) ≤ H := by
    rw [Subgroup.closure_le]
    rintro a (rfl|ha)
    · change s.σ (p.toGlobal p.geometricFrob) ∈ Subgroup.centralizer ({u} : Set B.G)
      have e : s.σ (p.toGlobal p.geometricFrob) = (show B.G from P.r p.geometricFrob) * u := by
        rw [eu,frobResidual,mul_inv_cancel_left]
      rw [Subgroup.mem_centralizer_iff,e]
      intro y hy
      have ey : y = u := hy
      rw [ey]
      have hc : Commute u (show B.G from P.r p.geometricFrob) :=
        Subtype.ext (Units.ext (hu _).eq)
      exact (hc.mul_right (Commute.refl u)).eq
    · obtain ⟨n,_,_,he⟩ := h.2
      change s.σ (p.toGlobal a) ∈ Subgroup.centralizer ({u} : Set B.G)
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      have ey : y = u := hy
      rw [ey]
      apply Subtype.ext
      apply Units.ext
      change u.val.val * (s.σ (p.toGlobal a)).val.val = (s.σ (p.toGlobal a)).val.val * u.val.val
      rw [he ⟨a,ha⟩]
      apply (hu a).mul_right
      unfold truncated
      rw [Commute,SemiconjBy,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_smul_comm,smul_mul_assoc,(hn.pow_right i).eq]
  rw [inertiaGenerates _ _ p.frame.degree_frob] at hs
  intro w
  exact Subgroup.mem_centralizer_iff.mp (show s.σ (p.toGlobal w) ∈ Subgroup.centralizer ({u} : Set B.G)
    from hs (Subgroup.mem_top w)) u rfl

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceCompletionCentralizer


section SourceStripDegrees
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F}
    {B : DualFrame (absoluteGaloisGroup F) V} {ι : PadicAlgCl ℓ ≃+* ℂ}
    {s : GlobalLabel F ℓ ι B} {p : PlaceLift v} {t : TameSystem p ℓ}
    {P : LocalWD p.frame (localDual B p)} {φ : p.weil × SL →* B.G}





def stripDegrees {W G : Type} [Group W] [Group G] (d : W →* Multiplicative ℤ)
    (σ : W →* G) (u : G) (h : ∀ w, Commute u (σ w)) : W →* G where
  toFun w := σ w * u ^ (-(d w).toAdd)
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul,toAdd_mul,neg_add,zpow_add]
    rw [mul_assoc,← mul_assoc (σ y),← ((h y).zpow_left _).eq,mul_assoc,mul_assoc]

theorem residual_strip (h : WDRestriction s p t P)
    (u : B.G) (eu : u = frobResidual s p P)
    (hu : ∀ w, Commute u.val.val (P.r w).val.val) (hn : Commute u.val.val P.N) :
    ∃ τ : p.weil →* B.G, τ p.geometricFrob = P.r p.geometricFrob ∧
      (∀ a : p.frame.degree.ker, τ a.val = s.σ (p.toGlobal a.val)) ∧
      ∀ w, s.σ (p.toGlobal w) = τ w * u ^ (p.frame.degree w).toAdd := by
  refine ⟨stripDegrees p.frame.degree (s.σ.comp p.toGlobal) u
    (residual_centralizes_label h u eu hu hn),?_,?_,?_⟩
  · change s.σ (p.toGlobal p.geometricFrob) * u ^ (-(1 : ℤ)) = _
    rw [zpow_neg,zpow_one,eu,frobResidual]
    rw [mul_inv_rev,inv_inv,mul_inv_cancel_left]
  · intro a
    change s.σ (p.toGlobal a.val) * u ^ (-(p.frame.degree a.val).toAdd) = _
    rw [show p.frame.degree a.val = 1 from a.property]
    simp
  · intro w
    change _ = s.σ (p.toGlobal w) * u ^ (-(p.frame.degree w).toAdd) * _
    rw [zpow_neg,inv_mul_cancel_right]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceStripDegrees


section SourceSpecializeStrip
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F}
    {B : DualFrame (absoluteGaloisGroup F) V} {ι : PadicAlgCl ℓ ≃+* ℂ}
    {s : GlobalLabel F ℓ ι B} {p : PlaceLift v} {t : TameSystem p ℓ}
    {P : LocalWD p.frame (localDual B p)} {φ : p.weil × SL →* B.G}


theorem WDRestriction.upper_after_strip (h : WDRestriction s p t P) (hc : Completes P φ)
    (τ : p.weil →* B.G) (hi : ∀ a : p.frame.degree.ker, τ a.val = s.σ (p.toGlobal a.val))
    (hf : τ p.geometricFrob = P.r p.geometricFrob) (w : p.weil) :
    ∃ z : ℂ, τ w = (show B.G from P.r w) * φ (1,upper z) := by
  let d := (p.frame.degree w).toAdd
  let f := p.geometricFrob
  let a : p.frame.degree.ker := ⟨(f^d)⁻¹ * w, by
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_zpow,inv_mul_eq_one]
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow]
    change d • (1 : ℤ) = d
    simp⟩
  have e : w = f^d * a.val := by simp [a]
  refine ⟨tameValue t ι a,?_⟩
  rw [e,τ.map_mul (f^d) a.val,hi a,h.upper_inertia hc a,P.r.map_mul (f^d) a.val,map_zpow,P.r.map_zpow f d]
  have he : τ f = (show B.G from P.r f) := hf
  rw [he]
  exact (mul_assoc _ _ _).symm

open Filter Topology
theorem WDRestriction.specialize_strip (h : WDRestriction s p t P)
    (hc : Completes P φ)
    (τ : p.weil →* B.G) (hi : ∀ a : p.frame.degree.ker, τ a.val = s.σ (p.toGlobal a.val))
    (hf : τ p.geometricFrob = P.r p.geometricFrob) :
    MatrixSpecialization τ P.r B.J := by
  let u : ℂ → ℂˣ := fun z => if hz : z = 0 then 1 else Units.mk0 z hz
  refine ⟨fun z => φ (1,diagonal (u z)),fun z => hc.2.1 _,?_⟩
  intro w l
  obtain ⟨z,hz⟩ := h.upper_after_strip hc τ hi hf w
  obtain ⟨_,n,hn,_,hu⟩ := hc.1
  apply (trunc_read_limit n hn P.N (P.r w).val.val l z).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have ex : (u x : ℂ) = x := by
    have hx' : x ≠ 0 := hx
    simp [u,hx']
  have e : φ (1,diagonal (u x)) * τ w * (φ (1,diagonal (u x)))⁻¹ =
      (show B.G from P.r w) * φ (1,upper (x^2*z)) := by
    rw [hz]
    have he := hc.contract w z (u x)
    rw [ex] at he
    exact he
  rw [e]
  exact congrArg (fun y => l ((P.r w).val.val * y)) (hu _).symm

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceSpecializeStrip


section SourceStripWords
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F}
    {B : DualFrame (absoluteGaloisGroup F) V} {ι : PadicAlgCl ℓ ≃+* ℂ}
    {s : GlobalLabel F ℓ ι B} {p : PlaceLift v} {t : TameSystem p ℓ}
    {P : LocalWD p.frame (localDual B p)} {φ : p.weil × SL →* B.G}



theorem WDRestriction.strip_words (h : WDRestriction s p t P) (hp : PureZero P)
    (u : B.G) (eu : u = frobResidual s p P)
    (hu : ∀ w, Commute u.val.val (P.r w).val.val) (hn : Commute u.val.val P.N) :
    ∃ τ : p.weil →* B.G, (∀ w, s.σ (p.toGlobal w) = τ w * u ^ (p.frame.degree w).toAdd) ∧
      (∀ w, Commute u (τ w)) ∧ jointValue (J := B.J) τ = jointValue P.r := by
  obtain ⟨φ,hc,_⟩ := hp
  obtain ⟨τ,hf,hi,he⟩ := residual_strip h u eu hu hn
  refine ⟨τ,he,?_,specialized_values _ _ (h.specialize_strip hc τ hi hf)⟩
  intro w
  have hw := residual_centralizes_label h u eu hu hn w
  rw [he w] at hw
  have hx := hw.mul_right ((Commute.refl u).zpow_right (-(p.frame.degree w).toAdd))
  rw [zpow_neg,mul_inv_cancel_right] at hx
  exact hx

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceStripWords


section SourceTangentTraceDual
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration LinearMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {J : Subgroup (Module.End ℂ V)ˣ}

def TangentTraceFaithful (J : Subgroup (Module.End ℂ V)ˣ) : Prop :=
  ∀ X, Tangent J X → (∀ Y, Tangent J Y → trace ℂ V (X * Y) = 0) → X = 0

theorem TangentTraceFaithful.represents (h : TangentTraceFaithful J)
    (l : Module.Dual ℂ (Module.End ℂ V)) :
    ∃ X, Tangent J X ∧ ∀ Y, Tangent J Y → l Y = trace ℂ V (X * Y) := by
  obtain ⟨L,hL⟩ := Conjectures.GeneralizedRamanujan.TangentLinearSpace _ J
  let f : L →ₗ[ℂ] Module.Dual ℂ L :=
    { toFun := fun X => (trace ℂ V).comp ((mulLeft ℂ X.val).comp L.subtype)
      map_add' := by
        intro X Y
        ext Z
        simp [add_mul]
      map_smul' := by
        intro c X
        ext Z
        simp }
  have hi : Function.Injective f := by
    rw [← ker_eq_bot,eq_bot_iff]
    intro X hx
    change f X = 0 at hx
    change X = 0
    apply Subtype.ext
    apply h _ ((hL _).mp X.property)
    intro Y hy
    exact DFunLike.congr_fun hx (⟨Y,(hL _).mpr hy⟩ : L)
  have hs := (injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℂ L = Module.finrank ℂ (Module.Dual ℂ L) by simp)).mp hi
  obtain ⟨X,hX⟩ := hs (l.comp L.subtype)
  exact ⟨X.val,(hL _).mp X.property,fun Y hy =>
    (DFunLike.congr_fun hX (⟨Y,(hL _).mpr hy⟩ : L)).symm⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTangentTraceDual


section SourceTraceCentralizer
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration LinearMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {J : Subgroup (Module.End ℂ V)ˣ}


omit [Module.Finite ℂ V] in
theorem tangent_inner {u : (Module.End ℂ V)ˣ} (hu : u ∈ J)
    {X : Module.End ℂ V} (hx : Tangent J X) : Tangent J (conjMap u X) :=
  Conjectures.GeneralizedRamanujan.TangentConjugation _ J u
    (fun _ hg => J.mul_mem (J.mul_mem hu hg) (J.inv_mem hu)) X hx

theorem TangentTraceFaithful.centralizer (h : TangentTraceFaithful J)
    (l : Module.Dual ℂ (Module.End ℂ V)) {u : (Module.End ℂ V)ˣ} (hu : u ∈ J)
    (he : ∀ Y, Tangent J Y → l (conjMap u Y) = l Y) :
    ∃ X, Tangent J X ∧ Commute u.val X ∧ ∀ Y, Tangent J Y → l Y = trace ℂ V (X * Y) := by
  obtain ⟨X,hx,hl⟩ := h.represents l
  refine ⟨X,hx,?_,hl⟩
  obtain ⟨L,hL⟩ := Conjectures.GeneralizedRamanujan.TangentLinearSpace _ J
  have e : conjMap u⁻¹ X - X = 0 := by
    apply h _ ((hL _).mp (L.sub_mem ((hL _).mpr (tangent_inner (J.inv_mem hu) hx)) ((hL _).mpr hx)))
    intro Y hy
    rw [sub_mul,map_sub,sub_eq_zero,← hl Y hy,← he Y hy,hl _ (tangent_inner hu hy)]
    simp only [conj_apply,inv_inv,mul_assoc]
    rw [trace_mul_comm ℂ (u⁻¹).val]
    simp only [mul_assoc]
  have a := congrArg (u.val * ·) (sub_eq_zero.mp e)
  rw [conj_apply,inv_inv,← mul_assoc,← mul_assoc,Units.mul_inv,one_mul] at a
  exact a.symm

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTraceCentralizer


section SourceUnipotentPowerCurve
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
namespace UniCurve
variable {A : Type} [Ring A] [Algebra ℂ A]

def path (x : A) (n : ℕ) (z : ℂ) : A :=
  ∑ i ∈ Finset.range n, ((descPochhammer ℂ i).eval z / (i.factorial : ℂ)) • x^i

theorem path_nat {x : A} {n : ℕ} (h : x^n = 0) (k : ℕ) :
    path x n k = (x+1)^k := by
  let f := fun i : ℕ => (k.choose i : ℂ) • x^i
  have a : path x n k = ∑ i ∈ Finset.range (max n (k+1)), f i := by
    unfold path
    simp_rw [← Nat.cast_choose_eq_descPochhammer_div]
    apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
    intro i _ hi
    simp [pow_eq_zero_of_le (Nat.le_of_not_gt (mt Finset.mem_range.mpr hi)) h]
  rw [a,(Commute.one_right x).add_pow]
  have b : ∀ i : ℕ, x^i * (1:A)^(k-i) * k.choose i = f i := by
    intro i
    simp [f,Nat.cast_smul_eq_nsmul,nsmul_eq_mul,Nat.cast_comm]
  simp_rw [b]
  symm
  apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
  intro i _ hi
  simp [f,Nat.choose_eq_zero_of_lt (Nat.le_of_not_gt (mt Finset.mem_range.mpr hi))]

theorem poly_nat {p q : Polynomial ℂ} (h : ∀ n : ℕ, p.eval (n : ℂ) = q.eval (n : ℂ)) : p = q :=
  Polynomial.eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective
    (Nat.cast_injective (R := ℂ))).mono (by rintro _ ⟨n,rfl⟩; exact h n))

end UniCurve
end
end ResearchSupport.Defs.Ramanujan.C3
end SourceUnipotentPowerCurve


section SourcePowerInterpolation
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
namespace UniCurve
variable {A : Type} [Ring A] [Algebra ℂ A]


def PolyFun (f : ℂ → ℂ) : Prop := ∃ p : Polynomial ℂ, ∀ t, f t = p.eval t

theorem PolyFun.const (c : ℂ) : PolyFun (fun _ => c) :=
  ⟨Polynomial.C c,by simp⟩

theorem PolyFun.add {f g} (hf : PolyFun f) (hg : PolyFun g) :
    PolyFun (fun z => f z + g z) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,by simp [hp,hq]⟩

theorem PolyFun.mul {f g} (hf : PolyFun f) (hg : PolyFun g) :
    PolyFun (fun z => f z * g z) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,by simp [hp,hq]⟩

theorem PolyFun.ext_nat {f g} (hf : PolyFun f) (hg : PolyFun g)
    (h : ∀ n : ℕ, f n = g n) : f = g := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  have e := poly_nat (p := p) (q := q) (fun n => by rw [← hp,← hq,h])
  funext z
  rw [hp,hq,e]

theorem PolyFun.eval {I : Type} (p : MvPolynomial I ℂ) (f : ℂ → I → ℂ)
    (h : ∀ i, PolyFun (fun z => f z i)) : PolyFun (fun z => MvPolynomial.eval (f z) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using const c
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (h i)

theorem path_poly (x : A) (n : ℕ) (l : Module.Dual ℂ A) :
    PolyFun (fun z => l (path x n z)) := by
  refine ⟨∑ i ∈ Finset.range n, descPochhammer ℂ i *
    Polynomial.C ((i.factorial : ℂ)⁻¹ * l (x^i)),fun t => ?_⟩
  simp [path,Polynomial.eval_finsetSum,div_eq_mul_inv,mul_assoc]

theorem path_add {x : A} {n : ℕ} (h : x^n = 0) (s t : ℂ) :
    path x n (s+t) = path x n s * path x n t := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub,sub_eq_zero]
  have shift (a : ℂ) : PolyFun (fun z => l (path x n (a+z))) := by
    obtain ⟨p,hp⟩ := path_poly x n l
    exact ⟨p.comp (Polynomial.C a + Polynomial.X),by simp [Polynomial.eval_comp,hp]⟩
  have e (k : ℕ) : ∀ z : ℂ, l (path x n (k+z)) = l (path x n k * path x n z) := by
    apply congrFun ((shift k).ext_nat (path_poly x n (l.comp (LinearMap.mulLeft ℂ (path x n k)))) ?_)
    intro j
    simp only [← Nat.cast_add,path_nat h,LinearMap.comp_apply,LinearMap.mulLeft_apply,pow_add]
  rw [add_comm s t]
  apply congrFun ((shift t).ext_nat (path_poly x n (l.comp (LinearMap.mulRight ℂ (path x n t)))) ?_)
  intro k
  rw [add_comm t]
  exact e k t

end UniCurve
end
end ResearchSupport.Defs.Ramanujan.C3
end SourcePowerInterpolation


section SourcePowerTrace
namespace ResearchSupport.Defs.Ramanujan.C3.UniCurve
noncomputable section
open Integration LinearMap
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {J : Subgroup (Module.End ℂ V)ˣ} {u : (Module.End ℂ V)ˣ} {n : ℕ}

theorem path_zero (h : (u.val - 1)^n = 0) : path (u.val - 1) n 0 = 1 := by
  simpa using path_nat h 0

def powerUnit (h : (u.val - 1)^n = 0) (z : ℂ) : (Module.End ℂ V)ˣ where
  val := path (u.val-1) n z
  inv := path (u.val-1) n (-z)
  val_inv := by rw [← path_add h,add_neg_cancel,path_zero h]
  inv_val := by rw [← path_add h,neg_add_cancel,path_zero h]

theorem power_nat (h : (u.val - 1)^n = 0) (k : ℕ) : powerUnit h k = u^k := by
  apply Units.ext
  change path (u.val - 1) n k = _
  rw [path_nat h,sub_add_cancel,Units.val_pow_eq_pow_val]

theorem power_mem (hc : RelativelyClosed J) (hu : u ∈ J) (h : (u.val - 1)^n = 0)
    (z : ℂ) : powerUnit h z ∈ J := by
  apply hc
  intro p hp
  have hq : PolyFun (fun t => test p (powerUnit h t).val) :=
    PolyFun.eval p (fun t l => l (powerUnit h t).val) (path_poly _ _)
  have e := hq.ext_nat (.const 0) (fun k => by
    rw [power_nat h]; exact hp _ (J.pow_mem hu k))
  exact congrFun e z

theorem path_trace [Module.Finite ℂ V] {X : Module.End ℂ V}
    (hc : Commute u.val X) (h : (u.val - 1)^n = 0) (hn : 0 < n) (t : ℂ) :
    trace ℂ V (X * path (u.val - 1) n t) = trace ℂ V X := by
  unfold path
  rw [Finset.mul_sum,map_sum,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
  · simp
  intro i _ hi'
  rw [mul_smul_comm,map_smul]
  have he := ((hc.symm.sub_right (Commute.one_right X)).pow_right i).isNilpotent_mul_left
    ((show IsNilpotent (u.val - 1) from ⟨n,h⟩).pow_of_pos hi')
  rw [(isNilpotent_trace_of_isNilpotent he).eq_zero,smul_zero]

end
end ResearchSupport.Defs.Ramanujan.C3.UniCurve
end SourcePowerTrace


section SourcePowerPair
namespace ResearchSupport.Defs.Ramanujan.C3.UniCurve
noncomputable section
open Module.End

inductive PowerPair (k : ℕ) : (ℕ → ℂ) → ℂ → Prop
  | term (c : ℂ) (hc : c ≠ 0) (f : ℂ → ℂ) (hf : PolyFun f) :
      PowerPair k (powerSeq c f) (f k)
  | add {f g : ℕ → ℂ} {a b : ℂ} : PowerPair k f a → PowerPair k g b →
      PowerPair k (f+g) (a+b)

variable {k : ℕ} {f g : ℕ → ℂ} {a b : ℂ}

theorem PowerPair.mul (h : PowerPair k f a) (h' : PowerPair k g b) :
    PowerPair k (f*g) (a*b) := by
  induction h with
  | add _ _ ih jh => rw [add_mul,add_mul]; exact ih.add jh
  | term c hc p hp =>
    induction h' with
    | add _ _ ih jh => rw [mul_add,mul_add]; exact ih.add jh
    | term d hd q hq =>
      have e : powerSeq c p * powerSeq d q = powerSeq (c*d) (fun z => p z * q z) := by
        funext n
        simp only [powerSeq,Pi.mul_apply,mul_pow]
        ring
      rw [e]
      exact .term _ (mul_ne_zero hc hd) _ (hp.mul hq)

theorem PowerPair.const (k : ℕ) (c : ℂ) : PowerPair k (fun _ => c) c := by
  have e : powerSeq 1 (fun _ => c) = fun _ => c := by funext n; simp [powerSeq]
  rw [← e]
  exact .term _ one_ne_zero _ (PolyFun.const c)

theorem PowerPair.read (h : PowerPair k f a) (hz : ∀ n, f n = 0) : a = 0 := by
  obtain ⟨L,hL⟩ := shift_projection k
  suffices he : L f = a by rw [← he,show f = 0 from funext hz,map_zero]
  clear hz
  induction h with
  | add _ _ ih jh => rw [map_add,ih,jh]
  | term c hc p hp =>
    obtain ⟨P,hP⟩ := hp
    rw [show p = P.eval from funext hP,hL c _ (powerSeq_mem c P)]
    simp [powerSeq,hc]

end
end ResearchSupport.Defs.Ramanujan.C3.UniCurve
end SourcePowerPair


section SourcePowerVector
namespace ResearchSupport.Defs.Ramanujan.C3.UniCurve
noncomputable section
open Module.End

open Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (s u : (Module.End ℂ V)ˣ) (hs : s.val.IsSemisimple) {m : ℕ}
    (hu : (u.val-1)^m = 0) (k : ℕ)

include hs hu in
theorem power_vector (l : Module.Dual ℂ V) (v : V) :
    PowerPair k (fun n => l ((u.val^n) ((s.val^n) v))) (l ((u.val^k) v)) := by
  have hv : v ∈ ⨆ c : ℂ, s.val.eigenspace c := by rw [hs.iSup_eigenspace_eq_top];trivial
  refine Submodule.iSup_induction (motive := fun x => PowerPair k
    (fun n => l ((u.val^n) ((s.val^n) x))) (l ((u.val^k) x))) _ hv ?_ ?_ ?_
  · intro c x hx
    rw [mem_eigenspace_iff] at hx
    by_cases hc : c = 0
    · have h0 : x = 0 := by
        have e' := congrArg (fun y => (s⁻¹).val y) hx
        simpa [hc,← mul_apply_eq_comp] using e'
      simpa [h0] using PowerPair.const k 0
    have ep (n : ℕ) : (s.val^n) x = c^n • x := by
      induction n with
      | zero => simp
      | succ j ih => rw [pow_succ',mul_apply_eq_comp,ih,map_smul,hx,← mul_smul,pow_succ]
    let f := fun z => l ((path (u.val-1) m z) x)
    let ev : Module.End ℂ V →ₗ[ℂ] V := {
      toFun := fun T => T x
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    have hf : PolyFun f := path_poly (u.val-1) m (l.comp ev)
    have he (n : ℕ) : f n = l ((u.val^n) x) := by simp [f,path_nat hu]
    have eq : (fun n : ℕ => l ((u.val^n) ((s.val^n) x))) = powerSeq c f := by
      funext n
      simp [powerSeq,ep,he]
    rw [eq,← he]
    exact .term _ hc _ hf
  · simpa using PowerPair.const k 0
  · intro x y hx hy
    simpa only [map_add,Pi.add_def] using hx.add hy

end
end ResearchSupport.Defs.Ramanujan.C3.UniCurve
end SourcePowerVector


section SourcePowerMatrix
namespace ResearchSupport.Defs.Ramanujan.C3.UniCurve
noncomputable section
open Module.End

open Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (s u : (Module.End ℂ V)ˣ) (hs : s.val.IsSemisimple) {m : ℕ}
    (hu : (u.val-1)^m = 0) (k : ℕ)

theorem PowerPair.sum {I : Type} (a : Finset I) (f : I → ℕ → ℂ) (g : I → ℂ)
    (h : ∀ i, PowerPair k (f i) (g i)) :
    PowerPair k (fun n => ∑ i ∈ a, f i n) (∑ i ∈ a, g i) := by
  classical
  induction a using Finset.induction_on with
  | empty => simpa using PowerPair.const k 0
  | @insert i a hi ih =>
    simpa only [Finset.sum_insert hi,Pi.add_def] using (h i).add ih

include hs hu in
theorem power_matrix (l : Module.Dual ℂ (Module.End ℂ V)) :
    PowerPair k (fun n => l (u.val^n * s.val^n)) (l (u.val^k)) := by
  let b := Module.finBasis ℂ V
  let L (i) : Module.Dual ℂ V := l.comp (b.coord i).smulRightₗ
  have eq (T : Module.End ℂ V) : l T = ∑ i, L i (T (b i)) := by
    change l T = ∑ i, l ((b.coord i).smulRight (T (b i)))
    rw [← map_sum]
    apply congrArg l
    ext x
    simp only [LinearMap.sum_apply,LinearMap.smulRight_apply,Module.Basis.coord_apply,
      ← map_smul,← map_sum,Module.Basis.sum_repr]
  simp only [eq,mul_apply_eq_comp]
  exact PowerPair.sum k _ _ _ (fun i => power_vector s u hs hu k (L i) (b i))

end
end ResearchSupport.Defs.Ramanujan.C3.UniCurve
end SourcePowerMatrix


section SourcePowerVanish
namespace ResearchSupport.Defs.Ramanujan.C3.UniCurve
noncomputable section
open Module.End

open Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (s u : (Module.End ℂ V)ˣ) (hs : s.val.IsSemisimple) {m : ℕ}
    (hu : (u.val-1)^m = 0) (k : ℕ)

include hs hu in
theorem power_test (P : MatrixTest V) :
    PowerPair k (fun n => test P (u.val^n * s.val^n)) (test P (u.val^k)) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa [test] using PowerPair.const k c
  | add P Q hp hq => simpa only [test,map_add,Pi.add_def] using hp.add hq
  | mul_X P i hp =>
    simpa only [test,map_mul,MvPolynomial.eval_X,Pi.mul_def] using
      hp.mul (power_matrix s u hs hu k i)

include hs hu in
theorem power_closed (J : Subgroup (Module.End ℂ V)ˣ) (hc : RelativelyClosed J)
    (h : Commute u s) (hx : u*s ∈ J) : u ∈ J := by
  apply hc
  intro P hp
  have he := (power_test s u hs hu 1 P).read (fun n => by
    have hh := hp _ (J.pow_mem hx n)
    rwa [h.mul_pow,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val] at hh)
  simpa using he

end
end ResearchSupport.Defs.Ramanujan.C3.UniCurve
end SourcePowerVanish


section SourcePowerCoset
namespace ResearchSupport.Defs.Ramanujan.C3.UniCurve
noncomputable section
open Module.End

open Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (s u : (Module.End ℂ V)ˣ) (hs : s.val.IsSemisimple) {m : ℕ}
    (hu : (u.val-1)^m = 0) (k : ℕ)

omit [Module.Finite ℂ V] in
theorem unipotent_pow (hn : IsNilpotent (u.val-1)) (d : ℕ) :
    IsNilpotent ((u^d).val - 1) := by
  have h : Commute (u.val - 1) (∑ i ∈ Finset.range d, u.val^i) :=
    Commute.sum_right _ _ _ (fun i _ => ((Commute.refl u.val).sub_left (Commute.one_left _)).pow_right _)
  rw [Units.val_pow_eq_pow_val,← mul_geom_sum]
  exact h.isNilpotent_mul_right hn

include hs hu in
theorem power_coset (J : Subgroup (Module.End ℂ V)ˣ) (hc : RelativelyClosed J)
    (h : Commute u s) (d : ℕ) (hd : d ≠ 0) (hx : (u*s)^d ∈ J) : u ∈ J := by
  rw [h.mul_pow] at hx
  obtain ⟨n,hn⟩ := unipotent_pow u ⟨m,hu⟩ d
  have hsd : (s^d).val.IsSemisimple := by rw [Units.val_pow_eq_pow_val];exact hs.pow d
  have he := power_closed (s^d) (u^d) hsd hn J hc ((h.pow_left d).pow_right d) hx
  apply hc
  intro P hp
  have hq : PolyFun (fun z => test P (powerUnit hu z).val) :=
    PolyFun.eval P (fun z l => l (powerUnit hu z).val) (path_poly _ _)
  obtain ⟨q,hq⟩ := hq
  have hzero : q = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : Function.Injective (fun j : ℕ => ((d*j : ℕ) : ℂ)) := by
      intro a b hab
      dsimp only at hab
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) (by exact_mod_cast hab)
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨j,rfl⟩
    change q.eval ((d*j : ℕ) : ℂ) = Polynomial.eval ((d*j : ℕ) : ℂ) 0
    rw [Polynomial.eval_zero,← hq]
    dsimp only
    rw [power_nat,pow_mul]
    exact hp _ (J.pow_mem he j)
  have e := hq (1 : ℕ)
  dsimp only at e
  rw [power_nat,pow_one,hzero,Polynomial.eval_zero] at e
  exact e

end
end ResearchSupport.Defs.Ramanujan.C3.UniCurve
end SourcePowerCoset


section SourceUnitJordan
namespace ResearchSupport.Defs.Ramanujan.C3.UniCurve
noncomputable section
open Module.End

open Integration
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (s u : (Module.End ℂ V)ˣ) (hs : s.val.IsSemisimple) {m : ℕ}
    (hu : (u.val-1)^m = 0) (k : ℕ)

open Algebra
theorem unit_jordan (x : (Module.End ℂ V)ˣ) :
    ∃ S U : (Module.End ℂ V)ˣ, S.val.IsSemisimple ∧ IsNilpotent (U.val-1) ∧
      Commute U S ∧ x = U*S := by
  obtain ⟨D,hD,T,hT,hn,hs,he⟩ := exists_isNilpotent_isSemisimple (f := x.val)
  have hdx : Commute D x.val :=
    (commute_of_mem_adjoin_singleton_of_commute hD (Commute.refl x.val)).symm
  have hi : IsUnit T := by
    have := hn.neg.isUnit_add_left_of_commute x.isUnit hdx.neg_left
    rwa [he,add_comm D,add_assoc,add_neg_cancel,add_zero] at this
  obtain ⟨S,rfl⟩ := hi
  have hc : Commute D S.val := by
    rw [he] at hdx
    exact add_left_cancel (by simpa only [mul_add,add_mul] using hdx.eq : D*D + D*S.val = D*D + S.val*D)
  let U := x * S⁻¹
  have hu : U.val = 1 + D * (S⁻¹).val := by
    simp [U,he,add_mul,add_comm]
  have hus : Commute U S := by
    apply Units.ext
    change U.val * S.val = S.val * U.val
    rw [hu]
    exact (Commute.one_left _).add_left
      (hc.mul_left (Commute.refl S.val).units_inv_left)
  refine ⟨S,U,hs,?_,hus,(inv_mul_cancel_right x S).symm⟩
  rw [hu,add_comm,add_sub_cancel_right]
  exact hc.units_inv_right.isNilpotent_mul_right hn

end
end ResearchSupport.Defs.Ramanujan.C3.UniCurve
end SourceUnitJordan


section SourceNilShiftSpace
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {S D X Y : Module.End ℂ V}

theorem nil_shift_le (h : Commute S D) (hn : IsNilpotent D) (c : ℂ) :
    S.genEigenspace c ⊤ ≤ (S+D).genEigenspace c ⊤ := by
  intro v hv
  obtain ⟨n,hn⟩ := hn
  have hd : v ∈ D.genEigenspace 0 ⊤ := mem_genEigenspace_top.mpr ⟨n,by simp [hn]⟩
  simpa using genEigenspace_inf_le_add S D c 0 ⊤ ⊤ h (show v ∈ _ ⊓ _ from ⟨hv,hd⟩)

theorem nil_shift_space (h : Commute S D) (hn : IsNilpotent D) (hs : S.IsSemisimple)
    (c : ℂ) : (S+D).genEigenspace c ⊤ = S.eigenspace c := by
  rw [← hs.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
  apply le_antisymm _ (nil_shift_le h hn c)
  simpa using nil_shift_le ((h.add_left (Commute.refl D)).neg_right) hn.neg c

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceNilShiftSpace


section SourceJordanIntertwiner
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {S D X Y : Module.End ℂ V}

theorem shift_intertwiner (a c : ℂ) (h : X * Y = a • (Y * X)) (v : V)
    (hv : v ∈ X.genEigenspace c ⊤) : Y v ∈ X.genEigenspace (a*c) ⊤ := by
  have h1 (w : V) : (X - (a*c) • 1) (Y w) = a • Y ((X - c • 1) w) := by
    have e : X (Y w) = a • Y (X w) := DFunLike.congr_fun h w
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,e,map_sub,
      map_smul,smul_sub,mul_smul]
  obtain ⟨n,hn⟩ := mem_genEigenspace_top.mp hv
  apply mem_genEigenspace_top.mpr
  have hp (k : ℕ) : ((X - (a*c) • 1)^k) (Y v) = a^k • Y (((X - c • 1)^k) v) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ a,pow_succ' (X - c • 1),mul_apply_eq_comp,ih,map_smul,
        h1,mul_smul,mul_apply_eq_comp]
  exact ⟨n,by rw [LinearMap.mem_ker,hp,LinearMap.mem_ker.mp hn,map_zero,smul_zero]⟩

theorem jordan_intertwiner [Module.Finite ℂ V] (hc : Commute S D) (hn : IsNilpotent D)
    (hs : S.IsSemisimple) (a : ℂ) (h : (S+D) * Y = a • (Y * (S+D))) :
    S * Y = a • (Y * S) := by
  rw [← sub_eq_zero,← LinearMap.ker_eq_top,← top_le_iff,← hs.iSup_eigenspace_eq_top]
  apply iSup_le
  intro c v hv
  have h' := shift_intertwiner a c h v ((nil_shift_space hc hn hs c).symm ▸ hv)
  rw [nil_shift_space hc hn hs,mem_eigenspace_iff] at h'
  rw [mem_eigenspace_iff] at hv
  rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,LinearMap.smul_apply,
    mul_apply_eq_comp,mul_apply_eq_comp,h',hv,map_smul,mul_smul]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceJordanIntertwiner


section SourcePeriodicRead
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {S D X Y : Module.End ℂ V}

open Polynomial
theorem periodic_read [Module.Finite ℂ V] (A B : Module.End ℂ V)
    (h : ∀ a : ℂ, ∀ y : V, A y = a • y → B y = a • y)
    (v : V) (n : ℕ) (hn : 0 < n) (hv : (A^n) v = v) : B v = A v := by
  let K := LinearMap.ker (A^n - (1 : Module.End ℂ V))
  have ha (x : V) (hx : x ∈ K) : (A^n) x = x := by
    simpa [K,LinearMap.mem_ker,sub_eq_zero] using hx
  have hk : ∀ x ∈ K, A x ∈ K := by
    intro x hx
    change (A x) ∈ LinearMap.ker _
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,one_apply_eq_self,
      ← mul_apply_eq_comp,← pow_succ,pow_succ',mul_apply_eq_comp,ha x hx]
  let C : Module.End ℂ K := A.restrict hk
  have he (x : K) : (C^n) x = x := by
    apply Subtype.ext
    rw [show ((C^n) x).val = (A^n) x.val from by
      suffices ∀ j : ℕ, ((C^j) x).val = (A^j) x.val from this n
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
        exact congrArg A ih]
    exact ha x.val x.property
  have hs : C.IsSemisimple := by
    apply isSemisimple_of_squarefree_aeval_eq_zero
      (separable_X_pow_sub_C (1 : ℂ) (show (n : ℂ) ≠ 0 by exact_mod_cast hn.ne') one_ne_zero).squarefree
    simp [show C^n = 1 from LinearMap.ext he]
  have eq : B.comp K.subtype = A.comp K.subtype := by
    rw [← sub_eq_zero,← LinearMap.ker_eq_top,← top_le_iff,← hs.iSup_eigenspace_eq_top]
    apply iSup_le
    intro a x hx
    have he' : A x.val = a • x.val := congrArg Subtype.val (mem_eigenspace_iff.mp hx)
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    exact (h a x.val he').trans he'.symm
  exact DFunLike.congr_fun eq ⟨v, by simp [K,LinearMap.mem_ker,hv]⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourcePeriodicRead
