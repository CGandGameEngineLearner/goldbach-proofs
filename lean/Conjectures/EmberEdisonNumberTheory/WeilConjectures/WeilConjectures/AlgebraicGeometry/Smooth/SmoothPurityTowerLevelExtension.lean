/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityNormalizedTowers
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.System.SystemSingleDerivedEvaluation
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.System.SystemDerivedEvaluation
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleTorAmplitudeSupport
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Scalar.ScalarExtensionFunctor
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Finite.FiniteCtfTriangulated
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Constructible.ConstructibleSingleSupport

/-!
# The left adjoint of level evaluation on coefficient towers

For a scheme `T` and the coefficient tower data `D`, the exact level evaluation
`D(T, 𝒪_E/ℓ^•) ⥤ D(T, 𝒪_E/ℓ^{n+1})` has a left adjoint `L_n`: the derived extension from one
coefficient level, whose level `m ≤ n` is the derived scalar extension along
`𝒪_E/ℓ^{n+1} → 𝒪_E/ℓ^{m+1}` and whose levels above `n` vanish.

## Main results

* `AlgebraicGeometry.ProEtale.spDerivedCoefficientLevelAdjunction`: the adjunction
  `L_n ⊣ Ev_n`.
* `AlgebraicGeometry.ProEtale.spDerivedCoefficientEvaluation_isRightAdjoint`: level evaluation is a
  right adjoint.
* `AlgebraicGeometry.ProEtale.spDerivedCoefficientEvaluation_isIso_iff`: level evaluations jointly
  detect isomorphisms.
* `AlgebraicGeometry.ProEtale.spDerivedCoefficientEvaluation_isIso_unit`: the unit of any left
  adjoint of level `n` evaluation is invertible.
* `AlgebraicGeometry.ProEtale.isZero_spDerivedCoefficientEvaluation_obj_of_lt`: such a left adjoint
  has vanishing levels above `n`.
* `AlgebraicGeometry.ProEtale.spConstructibleTorTowers_levelExtension_obj`: `L_n` sends an object of
  `D^b_ctf(T, 𝒪_E/ℓ^{n+1})` to a constructible tower.

## Implementation details

The constructibility statement is reduced to the finite-level statement that derived scalar
extension along `𝒪_E/ℓ^{n+1} → 𝒪_E/ℓ^{m+1}` preserves constructibility of cohomology and Tor
amplitude (`spFiniteConstructibleTor_systemDerivedTensor`). The derived scalar extension of the
tower data is identified with `scalarExtensionFunctor` along the quotient map by uniqueness of
left adjoints (`spSystemDerivedTensorIso`), and the latter preserves constructibility and Tor
amplitude by `scalarExtensionFunctor_preserves_constructible_tor`.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section

set_option autoImplicit false
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E] (T : Scheme.{u})
  (D : SpCoefficientTowersAbelian l E T)

/-- The derived equivalence of coefficient towers with strict semilinear systems. -/
def spDerivedCoefficientSystemEquivalence :
    spDerivedCoefficientTowers l E T D ≌
      DerivedCategory (SheafOfModules.StrictRingSystem.{u + 1, u, u + 1}
        (spCoefficientCommRings l E T)) :=
  letI := D.hasDerived
  letI := D.equivalenceAdditive
  D.equivalence.mapDerivedCategory

/-- The left adjoint `L_n` of level evaluation: derived extension from the level `n`. -/
def spDerivedCoefficientLevelExtension (n : ℕ) :
    Scheme.proEtaleDerivedCategory T
        (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)) ⥤
      spDerivedCoefficientTowers l E T D :=
  (SheafOfModules.systemSingleDerivedExtension (spCoefficientCommRings l E T) n
    D.scalar D.tensor).derived ⋙ (spDerivedCoefficientSystemEquivalence l E T D).inverse

/-- The adjunction `L_n ⊣ Ev_n` between the derived extension from level `n` and level
evaluation. -/
def spDerivedCoefficientLevelAdjunction (n : ℕ) :
    spDerivedCoefficientLevelExtension l E T D n ⊣ spDerivedCoefficientEvaluation l E T D n :=
  letI := D.hasDerived
  letI := D.equivalenceAdditive
  ((SheafOfModules.systemSingleDerivedExtension (spCoefficientCommRings l E T) n
    D.scalar D.tensor).adjunction.comp
      (spDerivedCoefficientSystemEquivalence l E T D).symm.toAdjunction).ofNatIsoRight
    (Functor.mapDerivedCategoryCompIso D.equivalence.functor
      (SheafOfModules.systemEvaluation (spCoefficientCommRings l E T) n))

/-- Level evaluation on the derived category of coefficient towers is a right adjoint. -/
theorem spDerivedCoefficientEvaluation_isRightAdjoint (n : ℕ) :
    (spDerivedCoefficientEvaluation l E T D n).IsRightAdjoint :=
  (spDerivedCoefficientLevelAdjunction l E T D n).isRightAdjoint

/-- The level `m` of `L_n M` is the level `m` of the derived extension of `M` in strict
systems. -/
def spDerivedCoefficientEvaluationLevelExtensionIso (n m : ℕ)
    (M : Scheme.proEtaleDerivedCategory T
      (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1))) :
    (spDerivedCoefficientEvaluation l E T D m).obj
        ((spDerivedCoefficientLevelExtension l E T D n).obj M) ≅
      (SheafOfModules.derivedSystemEvaluation (spCoefficientCommRings l E T) m).obj
        ((SheafOfModules.systemSingleDerivedExtension (spCoefficientCommRings l E T) n
          D.scalar D.tensor).derived.obj M) :=
  letI := D.hasDerived
  letI := D.equivalenceAdditive
  (Functor.mapDerivedCategoryCompIso D.equivalence.functor
      (SheafOfModules.systemEvaluation (spCoefficientCommRings l E T) m)).symm.app _ ≪≫
    (SheafOfModules.derivedSystemEvaluation (spCoefficientCommRings l E T) m).mapIso
      ((spDerivedCoefficientSystemEquivalence l E T D).counitIso.app _)

/-- Level evaluation of derived coefficient towers is level evaluation of strict systems after
the derived equivalence. -/
def spDerivedCoefficientSystemEvaluationIso (m : ℕ) :
    (spDerivedCoefficientSystemEquivalence l E T D).inverse ⋙
        spDerivedCoefficientEvaluation l E T D m ≅
      SheafOfModules.derivedSystemEvaluation (spCoefficientCommRings l E T) m :=
  letI := D.hasDerived
  letI := D.equivalenceAdditive
  Functor.isoWhiskerLeft _ (Functor.mapDerivedCategoryCompIso D.equivalence.functor
      (SheafOfModules.systemEvaluation (spCoefficientCommRings l E T) m)).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (spDerivedCoefficientSystemEquivalence l E T D).counitIso _ ≪≫
    Functor.leftUnitor _

/-- Level evaluations jointly detect isomorphisms of derived coefficient towers. -/
theorem spDerivedCoefficientEvaluation_isIso_iff {K L : spDerivedCoefficientTowers l E T D}
    (f : K ⟶ L) : IsIso f ↔ ∀ m : ℕ, IsIso ((spDerivedCoefficientEvaluation l E T D m).map f) := by
  let := D.hasDerived
  let := D.equivalenceAdditive
  refine ⟨fun _ m ↦ inferInstance, fun h ↦ ?_⟩
  have : IsIso ((spDerivedCoefficientSystemEquivalence l E T D).functor.map f) := by
    rw [SheafOfModules.systemDerivedEvaluation_isIso_iff]
    intro m
    exact (NatIso.isIso_map_iff (Functor.mapDerivedCategoryCompIso D.equivalence.functor
      (SheafOfModules.systemEvaluation (spCoefficientCommRings l E T) m)) f).2 (h m)
  exact isIso_of_reflects_iso f (spDerivedCoefficientSystemEquivalence l E T D).functor

/-- Level `n` of the derived extension from level `n` is the identity. -/
def spDerivedCoefficientLevelExtensionCompEvaluationIso (n : ℕ) :
    spDerivedCoefficientLevelExtension l E T D n ⋙ spDerivedCoefficientEvaluation l E T D n ≅
      𝟭 _ :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (spDerivedCoefficientSystemEvaluationIso l E T D n) ≪≫
    SheafOfModules.systemSingleDerivedBelow (spCoefficientCommRings l E T) (Nat.le_refl n)
      D.scalar D.tensor ≪≫
    D.tensor.derivedUnit _ n

/-- The unit of any left adjoint of level evaluation is an isomorphism. -/
theorem spDerivedCoefficientEvaluation_isIso_unit {n : ℕ}
    {L : Scheme.proEtaleDerivedCategory T
        (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)) ⥤
      spDerivedCoefficientTowers l E T D}
    (a : L ⊣ spDerivedCoefficientEvaluation l E T D n) : IsIso a.unit :=
  a.isIso_unit_of_iso (Functor.isoWhiskerRight
    (a.leftAdjointUniq (spDerivedCoefficientLevelAdjunction l E T D n)) _ ≪≫
      spDerivedCoefficientLevelExtensionCompEvaluationIso l E T D n)

/-- The levels above `n` of a left adjoint of level `n` evaluation vanish. -/
theorem isZero_spDerivedCoefficientEvaluation_obj_of_lt {m n : ℕ} (hm : n < m)
    {L : Scheme.proEtaleDerivedCategory T
        (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)) ⥤
      spDerivedCoefficientTowers l E T D}
    (a : L ⊣ spDerivedCoefficientEvaluation l E T D n)
    (M : Scheme.proEtaleDerivedCategory T
      (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1))) :
    Limits.IsZero ((spDerivedCoefficientEvaluation l E T D m).obj (L.obj M)) :=
  (SheafOfModules.systemSingleDerivedAbove D.scalar D.tensor (spCoefficientCommRings l E T) m n
    hm M).of_iso ((spDerivedCoefficientEvaluation l E T D m).mapIso
      ((a.leftAdjointUniq (spDerivedCoefficientLevelAdjunction l E T D n)).app M) ≪≫
    spDerivedCoefficientEvaluationLevelExtensionIso l E T D n m M)

attribute [-instance] CategoryTheory.catToReflQuiver in
/-- The transition `𝒪_E/ℓ^{n+1} → 𝒪_E/ℓ^{m+1}` of the constant coefficient ring tower is the
constant sheaf of the quotient map. -/
theorem spCoefficientCommRings_map_homOfLE {m n : ℕ} (h : m ≤ n) :
    (spCoefficientCommRings.{u, u} l E T).map (homOfLE h).op =
      Scheme.proEtaleConstantRingMap (T := T)
        (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1)) :
          Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1) →+*
            Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (m + 1)) := by
  induction n, h using Nat.le_induction with
  | base =>
    have e : (homOfLE (Nat.le_refl m)).op = 𝟙 (Opposite.op m) := rfl
    rw [e, CategoryTheory.Functor.map_id, Scheme.proEtaleConstantRingMap, Ideal.Quotient.factor_eq]
    symm
    exact CategoryTheory.Functor.map_id _ _
  | succ n hmn ih =>
    have e : (homOfLE (hmn.trans n.le_succ)).op = (homOfLE n.le_succ).op ≫ (homOfLE hmn).op :=
      rfl
    rw [e, CategoryTheory.Functor.map_comp, ih]
    dsimp only [spCoefficientCommRings]
    rw [Functor.ofOpSequence_map_homOfLE_succ, Scheme.proEtaleConstantRingMap,
      Scheme.proEtaleConstantRingMap, ← CategoryTheory.Functor.map_comp]
    congr 1
    ext ⟨x⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

/-- The derived scalar extension of the tower data along `𝒪_E/ℓ^{n+1} → 𝒪_E/ℓ^{m+1}` is the
derived scalar extension along the quotient map, by uniqueness of left adjoints. -/
def spSystemDerivedTensorIso {m n : ℕ} (h : m ≤ n) :
    SheafOfModules.systemDerivedTensor D.scalar (spCoefficientCommRings l E T) h ≅
      scalarExtensionFunctor
        (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1)) :
          Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1) →+*
            Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (m + 1)) T :=
  (D.scalar _).adjunction.leftAdjointUniq
    ((Scheme.proEtaleRingDerivedExtensionAdjunction (Scheme.proEtaleConstantRingMap (T := T)
      _)).ofNatIsoRight (eqToIso (congrArg (fun a ↦ (SheafOfModules.restrictScalars
        ((sheafCompose _ (forget₂ CommRingCat RingCat)).map a)).mapDerivedCategory)
          (spCoefficientCommRings_map_homOfLE l E T h))).symm)

/-- Every element of `𝒪_E/ℓ^{n+1}` is killed by `ℓ^{n+1}`. -/
theorem spEllQuotient_pow_smul_eq_zero (n : ℕ)
    (x : Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)) :
    (l ^ (n + 1)) • x = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk _), ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow]
  exact Ideal.mul_mem_right _ _
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _)

section Constructibility

variable {T}

/-- Membership in `D^b_ctf` is invariant under isomorphism. -/
theorem spFiniteConstructibleTor_of_iso (A : Type u) [CommRing A] [Finite A]
    {K L : Scheme.proEtaleDerivedCategory T A} (e : K ≅ L)
    (h : spFiniteConstructibleTor T A K) : spFiniteConstructibleTor T A L := by
  obtain ⟨⟨a, b, hab, hz⟩, hc, c, d, ht⟩ := h
  refine ⟨⟨a, b, hab, fun i hi ↦ (hz i hi).of_iso ?_⟩, fun i ↦ ?_, c, d, ht.of_iso e⟩
  · exact (@DerivedCategory.homologyFunctor _ _ _ (HasDerivedCategory.standard _) i).mapIso e.symm
  · exact Scheme.constructible_of_iso T A
      ((@DerivedCategory.homologyFunctor _ _ _ (HasDerivedCategory.standard _) i).mapIso e) (hc i)

/-- A zero object lies in `D^b_ctf` and has Tor amplitude in every interval. -/
theorem spFiniteConstructibleTor_of_isZero (A : Type u) [CommRing A] [Finite A]
    {K : Scheme.proEtaleDerivedCategory T A} (hK : Limits.IsZero K) {c d : ℤ} (hcd : c ≤ d) :
    spFiniteConstructibleTor T A K ∧ Scheme.HasProEtaleTorAmplitude T A K c d := by
  have hH (i : ℤ) : Limits.IsZero
      ((@DerivedCategory.homologyFunctor _ _ _ (HasDerivedCategory.standard _) i).obj K) :=
    (@DerivedCategory.homologyFunctor _ _ _ (HasDerivedCategory.standard _) i).map_isZero hK
  have hamp : Scheme.HasProEtaleTorAmplitude T A K c d := by
    refine ⟨hcd, ?_⟩
    intro L P hL f hf hP M i _hi
    obtain ⟨F, _, _, hcomp⟩ := Scheme.tensor_functor T A M
    obtain ⟨e⟩ := hL
    obtain ⟨q⟩ := hcomp L P f hf hP
    have hz := F.map_isZero (hK.of_iso e)
    exact ((DerivedCategory.homologyFunctor (Scheme.torModules T A) i).map_isZero hz).of_iso
      ((DerivedCategory.homologyFunctor (Scheme.torModules T A) i).mapIso q.symm)
  exact ⟨⟨⟨0, 0, le_rfl, fun i _ ↦ hH i⟩,
    fun i ↦ Scheme.constructibleProEtale_of_isZero T A _ (hH i), c, d, hamp⟩, hamp⟩

/-- **Derived scalar extension preserves `D^b_ctf`.** For `T` separated and of finite type over a
field `k` and `m ≤ n`, derived scalar extension along `𝒪_E/ℓ^{n+1} → 𝒪_E/ℓ^{m+1}` sends an
object of `D^b_ctf(T, 𝒪_E/ℓ^{n+1})` with Tor amplitude in `[c, d]` to an object of
`D^b_ctf(T, 𝒪_E/ℓ^{m+1})` with Tor amplitude in `[c, d]`. -/
theorem spFiniteConstructibleTor_systemDerivedTensor (k : Type u) [Field k]
    [T.Over (Spec (.of k))] [IsSeparated (T ↘ Spec (.of k))]
    [LocallyOfFiniteType (T ↘ Spec (.of k))] [QuasiCompact (T ↘ Spec (.of k))]
    {m n : ℕ} (h : m ≤ n)
    (M : Scheme.proEtaleDerivedCategory T
      (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)))
    (hM : spFiniteConstructibleTor T
      (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)) M)
    {c d : ℤ} (hTor : Scheme.HasProEtaleTorAmplitude T
      (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)) M c d) :
    spFiniteConstructibleTor T (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (m + 1))
        ((SheafOfModules.systemDerivedTensor D.scalar (spCoefficientCommRings l E T) h).obj M) ∧
      Scheme.HasProEtaleTorAmplitude T
        (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (m + 1))
        ((SheafOfModules.systemDerivedTensor D.scalar (spCoefficientCommRings l E T) h).obj M)
        c d := by
  obtain ⟨⟨a, b, _, hab⟩, hc, -⟩ := hM
  have hfin : Set.Finite {i : ℤ | ¬ Limits.IsZero ((DerivedCategory.homologyFunctor
      (Scheme.proEtaleRingModules T (Scheme.proEtaleConstantRing T
        (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)))) i).obj M)} := by
    refine (Set.finite_Icc a b).subset fun i hi ↦ ?_
    by_contra hne
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hne
    exact hi (hab i (hne.imp id id))
  obtain ⟨-, hc', ht⟩ := scalarExtensionFunctor_preserves_constructible_tor l
    ⟨n + 1, spEllQuotient_pow_smul_eq_zero l E n⟩ ⟨m + 1, spEllQuotient_pow_smul_eq_zero l E m⟩
    _ T M hfin hc c d hTor
  let e := (spSystemDerivedTensorIso l E T D h).app M
  refine ⟨spFiniteConstructibleTor_of_iso _ e.symm ⟨⟨c, d, ht.1, fun i hi ↦ ?_⟩, hc', c, d, ht⟩,
    ht.of_iso e.symm⟩
  by_contra hne
  have := Scheme.proEtaleCohomologicalSupport_subset_of_hasProEtaleTorAmplitude _ _ _ c d ht hne
  rw [Set.mem_Icc] at this
  omega

/-- **`L_n` preserves constructibility.** For `T` separated and of finite type over a field `k`,
the derived extension from level `n` sends an object of `D^b_ctf(T, 𝒪_E/ℓ^{n+1})` to a
constructible tower. -/
theorem spConstructibleTorTowers_levelExtension_obj (k : Type u) [Field k]
    [T.Over (Spec (.of k))] [IsSeparated (T ↘ Spec (.of k))]
    [LocallyOfFiniteType (T ↘ Spec (.of k))] [QuasiCompact (T ↘ Spec (.of k))] (n : ℕ)
    (M : Scheme.proEtaleDerivedCategory T
      (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)))
    (hM : spFiniteConstructibleTor T
      (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)) M) :
    spConstructibleTorTowers l E T D ((spDerivedCoefficientLevelExtension l E T D n).obj M) := by
  obtain ⟨c, d, hcd⟩ := hM.2.2
  have hlev (m : ℕ) :
      spFiniteConstructibleTor T
          (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (m + 1))
          ((spDerivedCoefficientEvaluation l E T D m).obj
            ((spDerivedCoefficientLevelExtension l E T D n).obj M)) ∧
        Scheme.HasProEtaleTorAmplitude T
          (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (m + 1))
          ((spDerivedCoefficientEvaluation l E T D m).obj
            ((spDerivedCoefficientLevelExtension l E T D n).obj M)) c d := by
    by_cases hm : m ≤ n
    · obtain ⟨h₁, h₂⟩ := spFiniteConstructibleTor_systemDerivedTensor l E D k hm M hM hcd
      let e := spDerivedCoefficientEvaluationLevelExtensionIso l E T D n m M ≪≫
        (SheafOfModules.systemSingleDerivedBelow (spCoefficientCommRings l E T) hm
          D.scalar D.tensor).app M
      exact ⟨spFiniteConstructibleTor_of_iso _ e.symm h₁, h₂.of_iso e.symm⟩
    · exact spFiniteConstructibleTor_of_isZero _
        ((SheafOfModules.systemSingleDerivedAbove D.scalar D.tensor
          (spCoefficientCommRings l E T) m n (Nat.lt_of_not_ge hm) M).of_iso
          (spDerivedCoefficientEvaluationLevelExtensionIso l E T D n m M)) hcd.1
  refine ⟨fun m ↦ (hlev m).1, c, d, c, d, hcd.1, hcd.1, fun m ↦ ⟨fun i hi ↦ ?_, (hlev m).2⟩⟩
  by_contra hne
  have := Scheme.proEtaleCohomologicalSupport_subset_of_hasProEtaleTorAmplitude _ _ _ c d
    (hlev m).2 hne
  rw [Set.mem_Icc] at this
  omega

end Constructibility

end AlgebraicGeometry.ProEtale
