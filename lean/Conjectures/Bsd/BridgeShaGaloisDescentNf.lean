import Mathlib
import Conjectures.Bsd.BridgeShaCohomToRational

/-!
Finite descent for degree-one Galois cohomology.

The normalized cocycles on a finite quotient form a subgroup of a finite power
of the group of rational points. Reducing *inside this subgroup* avoids any
torsion-freeness assumption on the point group.
-/

noncomputable section

namespace FiniteCocycleDescent

open scoped Pointwise

section Congruence

/-- A finitely generated abelian group has only finitely many classes modulo n. -/
theorem finiteMod (M : Type) [AddCommGroup M] [Module.Finite ℤ M]
    (n : ℕ) [NeZero n] : Finite (M ⧸ (n : ℤ) • (⊤ : Submodule ℤ M)) := by
  have : Finite (ℤ ⧸ Ideal.span {(n : ℤ)}) :=
    Finite.of_injective _ (Int.quotientSpanNatEquivZMod n).injective
  rw [← Submodule.ideal_span_singleton_smul]
  exact Submodule.finite_quotient_smul _ Module.Finite.fg_top

variable {G F B : Type} [Group G] [Group F] [AddCommGroup B]
    {A : TopRep ℤ G}

/-- Cocycles expressed through a finite quotient and an auxiliary point group.
The coefficient homomorphism need not be injective. -/
def tables (q : G →* F) (e : B →+ A) : Submodule ℤ (F → B) := by
  refine ⟨⟨⟨{d | ∀ g : G, ∀ s : F,
    e (d (q g * s)) = e (d (q g)) + A.ρ g (e (d s))}, ?_⟩, ?_⟩, ?_⟩
  · intro d t hd ht g s
    simp only [Pi.add_apply, map_add, hd g s, ht g s]
    abel
  · intro g s
    simp
  · intro z d hd g s
    simp only [Pi.smul_apply, map_zsmul, hd g s, smul_add]

theorem factor (q : G →* F) (onto : Function.Surjective q)
    (e : B →+ A)
    (fixed : ∀ P : A, (∀ g : G, q g = 1 → A.ρ g P = P) → P ∈ e.range)
    (c : G → A) (cross : ∀ g h, c (g*h) = c g + A.ρ g (c h))
    (triv : ∀ g, q g = 1 → c g = 0) :
    ∃ d : tables q e, ∀ g : G, e (d.val (q g)) = c g := by
  have same {x y : G} (he : q x = q y) : c x = c y := by
    have hz := triv (y⁻¹ * x) (by rw [map_mul, map_inv, he, inv_mul_cancel])
    calc
      c x = c (y * (y⁻¹ * x)) := by rw [mul_inv_cancel_left]
      _ = c y := by rw [cross, hz, map_zero, add_zero]
  have mem (g : G) : c g ∈ e.range := by
    apply fixed
    intro h hh
    have eq : c (h * g) = c g := same (by rw [map_mul, hh, one_mul])
    rwa [cross, triv h hh, zero_add] at eq
  choose lift hlift using onto
  choose d hd using fun s => mem (lift s)
  have he (g : G) : e (d (q g)) = c g := (hd _).trans (same (hlift _))
  refine ⟨⟨d, ?_⟩, he⟩
  intro g s
  rw [← hlift s]
  rw [← map_mul, he, he, he, cross]

theorem trace [Fintype F] {q : G →* F} {e : B →+ A} (d : tables q e) :
    ∃ P : A, ∀ g : G, (Fintype.card F : ℤ) • e (d.val (q g)) = A.ρ g P - P := by
  refine ⟨-∑ s : F, e (d.val s), fun g => ?_⟩
  have h := Equiv.sum_comp (Equiv.mulLeft (q g)) (fun s => e (d.val s))
  change (∑ s : F, e (d.val (q g * s))) = ∑ s : F, e (d.val s) at h
  simp_rw [d.property g] at h
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← map_sum] at h
  rw [Nat.cast_smul_eq_nsmul, map_neg, neg_sub_neg]
  exact eq_sub_iff_add_eq.mpr h

/-- Finiteness for any family distinguished modulo principal crossed maps. -/
theorem finite_family [Finite F] [Module.Finite ℤ B] {I : Type}
    (q : G →* F) (onto : Function.Surjective q)
    (e : B →+ A)
    (fixed : ∀ P : A, (∀ g : G, q g = 1 → A.ρ g P = P) → P ∈ e.range)
    (c : I → G → A) (cross : ∀ i g h, c i (g*h) = c i g + A.ρ g (c i h))
    (triv : ∀ i g, q g = 1 → c i g = 0)
    (sep : ∀ i j, ∀ P : A, (∀ g, c i g - c j g = A.ρ g P - P) → i = j) :
    Finite I := by
  classical
  let _ := Fintype.ofFinite F
  choose d hd using fun i => factor q onto e fixed _ (cross i) (triv i)
  let D := tables q e
  let n := Fintype.card F
  have : Module.Finite ℤ D := Module.Finite.of_injective D.subtype D.subtype_injective
  have : NeZero n := ⟨Fintype.card_ne_zero⟩
  have := finiteMod D n
  let S := (n : ℤ) • (⊤ : Submodule ℤ D)
  apply Finite.of_injective (fun i => (Submodule.Quotient.mk (d i) : D ⧸ S))
  intro i j he
  obtain ⟨t, _, ht⟩ :=
    (Submodule.mem_smul_pointwise_iff_exists _ (n : ℤ) _).mp ((Submodule.Quotient.eq S).mp he)
  obtain ⟨P, hp⟩ := trace (q := q) (e := e) t
  apply sep i j P
  intro g
  have eq := congrArg (fun w : D => e (w.val (q g))) ht
  change e ((n : ℤ) • t.val (q g)) = e ((d i).val (q g) - (d j).val (q g)) at eq
  rw [map_zsmul, map_sub, hd, hd] at eq
  exact eq.symm.trans (hp g)

end Congruence

open CategoryTheory ContinuousCohomology LocalClassComparison
open Conjectures.Bsd

section Change

variable {G H J : Type} [Group G] [Group H] [Group J]
    [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace H] [IsTopologicalGroup H]
    [TopologicalSpace J] [IsTopologicalGroup J]
    {A : TopRep.{0} ℤ G} {B : TopRep.{0} ℤ H}
    (φ : H →ₜ* G) (f : TopRep.res φ.toMonoidHom A ⟶ B)

/-- On representatives the cohomology map is literally postcomposition
on coefficients and precomposition on group elements. -/
theorem value (z : cocycles A 1) (h : H) :
    let w := (cocyclesMap φ f 1).hom z
    ((B.homogeneousCochains.iCycles 1).hom w).val 1 h =
      f.hom (((A.homogeneousCochains.iCycles 1).hom z).val 1 (φ h)) := by
  intro w
  have e : (B.homogeneousCochains.iCycles 1).hom w =
      ((cochainsMap φ f).f 1).hom ((A.homogeneousCochains.iCycles 1).hom z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap φ f) 1) z
  rw [e]
  change f.hom (((A.homogeneousCochains.iCycles 1).hom z).val (φ 1) (φ h)) = _
  rw [map_one]

theorem natural (z : cocycles A 1) :
    (ContinuousCohomology.map φ f 1).hom ((π A 1).hom z) =
      (π B 1).hom ((cocyclesMap φ f 1).hom z) :=
  ConcreteCategory.congr_hom (π_map φ f 1) z

/-- The criterion for vanishing after changing both the group and coefficients. -/
theorem map_zero_iff (x : continuousCohomology 1 A) :
    (ContinuousCohomology.map φ f 1).hom x = 0 ↔
      ∃ P : B, ∀ h, f.hom (crossed x (φ h)) = B.ρ h P - P := by
  have e := natural φ f (representative x)
  rw [represents] at e
  rw [e]
  refine (PortShaCrossedZero H B _).trans ?_
  apply exists_congr
  intro P
  apply forall_congr'
  intro h
  rw [value]
  rfl

/-- Local triviality survives base change, using a witness on the composite
group map. No compatibility of the arbitrary lifts of classes is needed. -/
theorem map_local_zero (x : continuousCohomology 1 A) (ψ : J →ₜ* H)
    (P : A) (hP : ∀ t, crossed x (φ (ψ t)) = A.ρ (φ (ψ t)) P - P) :
    (ContinuousCohomology.map ψ (𝟙 _) (X := B) 1).hom
      ((ContinuousCohomology.map φ f 1).hom x) = 0 := by
  have e := natural φ f (representative x)
  rw [represents] at e
  rw [e, natural]
  refine (PortShaCrossedZero J _ _).2 ⟨f.hom P, fun t => ?_⟩
  rw [value]
  change ((B.homogeneousCochains.iCycles 1).hom
    ((cocyclesMap φ f 1).hom (representative x))).val 1 (ψ t) = B.ρ (ψ t) (f.hom P) - f.hom P
  rw [value]
  change f.hom (crossed x (φ (ψ t))) = _
  rw [hP]
  let _ : Module ℤ (TopRep.res φ.toMonoidHom A) := (TopRep.res φ.toMonoidHom A).hV2
  let _ : Module ℤ B := B.hV2
  exact (map_sub f.hom _ _).trans
    (congrArg (· - f.hom P) (DFunLike.congr_fun (f.hom.isIntertwining' (ψ t)) P))

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem equivariance (g : H) (P : A) : f.hom (A.ρ (φ g) P) = B.ρ g (f.hom P) := by
  let _ : Module ℤ (TopRep.res φ.toMonoidHom A) := (TopRep.res φ.toMonoidHom A).hV2
  let _ : Module ℤ B := B.hV2
  exact DFunLike.congr_fun (f.hom.isIntertwining' g) P

/-- A finite kernel comparison for arbitrary bijective coefficient changes,
expressed using a finite quotient of the source Galois group. -/
theorem finite_kernel {F R : Type} [Group F] [Finite F] [AddCommGroup R] [Module.Finite ℤ R]
    (q : G →* F) (onto : Function.Surjective q)
    (cover : ∀ g, q g = 1 → ∃ h, φ h = g)
    (e : R →+ A)
    (fixed : ∀ P : A, (∀ g : G, q g = 1 → A.ρ g P = P) → P ∈ e.range)
    (bij : Function.Bijective f.hom) :
    Finite (ContinuousCohomology.map φ f 1).hom.toAddMonoidHom.ker := by
  let D := (ContinuousCohomology.map φ f 1).hom.toAddMonoidHom.ker
  have normalize (x : D) : ∃ P : A, ∀ g, q g = 1 →
      crossed x.val g = A.ρ g P - P := by
    obtain ⟨Q, hQ⟩ := (map_zero_iff φ f x.val).mp x.property
    obtain ⟨P, rfl⟩ := bij.2 Q
    refine ⟨P, fun g hg => ?_⟩
    obtain ⟨h, rfl⟩ := cover _ hg
    apply bij.1
    rw [hQ, map_sub, equivariance]
  choose P hP using normalize
  let c := fun (x : D) (g : G) => crossed x.val g - (A.ρ g (P x) - P x)
  apply finite_family q onto e fixed c
  · intro x g h
    unfold c
    rw [law, map_mul, map_sub, map_sub]
    change crossed x.val g + A.ρ g (crossed x.val h) - (A.ρ g (A.ρ h (P x)) - P x) = _
    abel
  · intro x g hg
    exact sub_eq_zero.mpr (hP x g hg)
  · intro x y Q h
    apply Subtype.ext
    refine (LocalClassComparison.eq_iff _ _).2 ⟨Q + (P x - P y), fun g => ?_⟩
    have e' := h g
    unfold c at e'
    calc
      _ = (crossed x.val g - (A.ρ g (P x) - P x) -
          (crossed y.val g - (A.ρ g (P y) - P y))) +
          ((A.ρ g (P x) - P x) - (A.ρ g (P y) - P y)) := by abel
      _ = _ := by rw [e', map_add, map_sub]; abel

end Change

theorem finite_subgroup {V W : Type} [AddCommGroup V] [AddCommGroup W]
    (S : AddSubgroup V) (T : AddSubgroup W) (p : V →+ W)
    (localizes : ∀ x ∈ S, p x ∈ T) (hk : Finite p.ker) (ht : Finite T) : Finite S := by
  let r := (p.domRestrict S).codRestrict T (fun x => localizes _ x.property)
  apply (AddMonoidHom.finite_iff_finite_ker_range r).mpr
  refine ⟨?_, inferInstance⟩
  exact Finite.of_injective
    (fun x : r.ker => (⟨x.val.val, congrArg Subtype.val (AddMonoidHom.mem_ker.mp x.property)⟩ :
      p.ker)) (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)))

open Field

section Fields

variable (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

omit [IsGalois K L] in
/-- For an algebraic extension the chosen lift is onto. -/
theorem bijective_lift : Function.Bijective (prolong (algebraMap K L)) := by
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
    { prolong (algebraMap K L) with
      commutes' := fun x => (prolong_base _ _).trans
        (IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) x).symm }
  let j := IsAlgClosure.equivOfAlgebraic K L (AlgebraicClosure L) (AlgebraicClosure K)
  refine ⟨i.injective, fun y => ?_⟩
  obtain ⟨x, hx⟩ := (Algebra.IsAlgebraic.algHom_bijective (j.toAlgHom.comp i)).2 (j y)
  exact ⟨x, j.injective hx⟩

def closureEquiv : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L :=
  AlgEquiv.ofBijective
    ({ prolong (algebraMap K L) with
       commutes' := fun x => (prolong_base _ _).trans
        (IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) x).symm } :
          AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (bijective_lift K L)

abbrev resG : absoluteGaloisGroup L →ₜ* absoluteGaloisGroup K :=
  absoluteGaloisGroup.map (algebraMap K L)

omit [IsGalois K L] in
theorem compatible (h : absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    closureEquiv K L ((resG K L h).toAlgHom x) = h.toAlgHom (closureEquiv K L x) :=
  prolong_map (algebraMap K L) h x

/-- Transport to the second algebraic closure before taking the finite quotient. -/
def finiteQuotient : absoluteGaloisGroup K →* Gal(L/K) :=
  (AlgEquiv.restrictNormalHom L).comp (closureEquiv K L).autCongr.toMonoidHom

theorem ontoQuotient : Function.Surjective (finiteQuotient K L) := by
  have : Algebra.IsAlgebraic K (AlgebraicClosure L) :=
    Algebra.IsAlgebraic.trans K L _
  exact (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure L)).comp
    (closureEquiv K L).autCongr.surjective

omit [IsGalois K L] in
theorem conj_res (h : absoluteGaloisGroup L) :
    (closureEquiv K L).autCongr (resG K L h) = h.restrictScalars K := by
  apply AlgEquiv.ext
  intro y
  obtain ⟨x, rfl⟩ := (closureEquiv K L).surjective y
  change closureEquiv K L ((resG K L h).toAlgHom
    ((closureEquiv K L).symm (closureEquiv K L x))) = _
  rw [AlgEquiv.symm_apply_apply]
  exact compatible K L h x

theorem quotient_res (h : absoluteGaloisGroup L) :
    finiteQuotient K L (resG K L h) = 1 := by
  change ((closureEquiv K L).autCongr (resG K L h)).restrictNormal L = 1
  rw [conj_res]
  apply AlgEquiv.ext
  intro x
  apply (algebraMap L (AlgebraicClosure L)).injective
  rw [AlgEquiv.restrictNormal_commutes]
  exact h.commutes x

theorem cover (g : absoluteGaloisGroup K) (hg : finiteQuotient K L g = 1) :
    ∃ h, resG K L h = g := by
  let s := (closureEquiv K L).autCongr g
  change s.restrictNormal L = 1 at hg
  let h : absoluteGaloisGroup L :=
    { s.toRingEquiv with
      commutes' := fun x => by
        change s (algebraMap L _ x) = _
        rw [← s.restrictNormal_commutes L, hg]
        rfl }
  exact ⟨h, (closureEquiv K L).autCongr.injective (conj_res K L h)⟩

end Fields

section Points

open WeierstrassCurve.Affine
open scoped Classical

variable {K : Type} [Field K] (E : WeierstrassCurve.Affine K)
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]

def push : geometric E →+ geometric (E.baseChange L) :=
  Point.map (W' := E) (closureEquiv K L).toAlgHom

theorem push_bijective : Function.Bijective (push E L) := by
  refine ⟨Point.map_injective (W' := E) (closureEquiv K L).toAlgHom, ?_⟩
  intro P
  change (E.baseChange (AlgebraicClosure L)).Point at P
  refine ⟨Point.map (W' := E) (closureEquiv K L).symm.toAlgHom P, ?_⟩
  cases P with
  | zero => rfl
  | some x y h =>
    exact (Point.some.injEq ..).mpr ⟨(closureEquiv K L).apply_symm_apply x,
      (closureEquiv K L).apply_symm_apply y⟩

theorem push_acts (g : absoluteGaloisGroup L) (P : geometric E) :
    push E L ((geometric E).ρ (resG K L g) P) =
      (geometric (E.baseChange L)).ρ g (push E L P) := by
  change (E.baseChange (AlgebraicClosure K)).Point at P
  cases P with
  | zero => rfl
  | some x y h => exact (Point.some.injEq ..).mpr ⟨compatible K L g x, compatible K L g y⟩

def coefficients :
    TopRep.res (resG K L).toMonoidHom (geometric E) ⟶ geometric (E.baseChange L) := by
  let _ : TopologicalSpace (E.baseChange (AlgebraicClosure K)).Point := ⊥
  let _ : TopologicalSpace ((E.baseChange L).baseChange (AlgebraicClosure L)).Point := ⊥
  have : DiscreteTopology (E.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩
  have : DiscreteTopology ((E.baseChange L).baseChange (AlgebraicClosure L)).Point := ⟨rfl⟩
  have : DiscreteTopology (geometric E) := ⟨rfl⟩
  refine TopRep.ofHom ⟨⟨(push E L).toIntLinearMap, continuous_of_discreteTopology⟩, ?_⟩
  intro g
  exact ContinuousLinearMap.ext (push_acts E L g)

variable [DecidableEq L]

def rational : (E.baseChange L).Point →+ geometric (E.baseChange L) :=
  Point.baseChange (W' := E) L (AlgebraicClosure L)

omit [FiniteDimensional K L] in
theorem from_fixed [CharZero L] (P : geometric (E.baseChange L))
    (fixed : ∀ g : absoluteGaloisGroup L, (geometric (E.baseChange L)).ρ g P = P) :
    P ∈ (rational E L).range := by
  change (E.baseChange (AlgebraicClosure L)).Point at P
  cases P with
  | zero => exact ⟨0, rfl⟩
  | some x y h =>
    have eq (g : Gal(AlgebraicClosure L/L)) : g x = x ∧ g y = y :=
      (Point.some.injEq ..).mp (fixed g)
    obtain ⟨a, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
      (k := L) x).mpr (fun g => (eq g).1)
    obtain ⟨b, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
      (k := L) y).mpr (fun g => (eq g).2)
    have hab : (E.baseChange L).Nonsingular a b :=
      (E.baseChange_nonsingular (Algebra.ofId L (AlgebraicClosure L)).injective a b).mp h
    exact ⟨.some a b hab, rfl⟩

variable [IsGalois K L] [CharZero L]

theorem finKer [Module.Finite ℤ (E.baseChange L).Point] :
    Finite (ContinuousCohomology.map (resG K L)
      (coefficients E L) 1).hom.toAddMonoidHom.ker := by
  let b := AddEquiv.ofBijective (push E L) (push_bijective E L)
  apply finite_kernel _ _ (finiteQuotient K L) (ontoQuotient K L) (cover K L)
    (b.symm.toAddMonoidHom.comp (rational E L)) _ (push_bijective E L)
  intro P hP
  have fix (g : absoluteGaloisGroup L) :
      (geometric (E.baseChange L)).ρ g (push E L P) = push E L P := by
    rw [← push_acts, hP _ (quotient_res K L g)]
  obtain ⟨Q, hQ⟩ := from_fixed E L _ fix
  exact ⟨Q, (congrArg b.symm hQ).trans (b.symm_apply_apply P)⟩

end Points

open NumberField IsDedekindDomain

section Places

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in
theorem arch (w : InfinitePlace L) :
    ∃ (v : InfinitePlace K) (b : v.Completion →+* w.Completion),
      ∀ x : K, algebraMap L _ (algebraMap K L x) = b (algebraMap K _ x) := by
  let v := w.comap (algebraMap K L)
  have : w.LiesOver v := ⟨rfl⟩
  refine ⟨v, AbsoluteValue.Completion.map v.1 w.1, fun x => ?_⟩
  exact (AbsoluteValue.Completion.map_coe v.1 w.1 (WithAbs.toAbs v.1 x)).symm

omit [FiniteDimensional K L] in
theorem finitePlace (w : HeightOneSpectrum (RingOfIntegers L)) :
    ∃ (v : HeightOneSpectrum (RingOfIntegers K))
      (b : v.adicCompletion K →+* w.adicCompletion L),
      ∀ x : K, algebraMap L _ (algebraMap K L x) = b (algebraMap K _ x) := by
  let v := w.under (RingOfIntegers K)
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hc := (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver K L v w).continuous
  let b := UniformSpace.Completion.mapRingHom _ hc
  refine ⟨v, (HeightOneSpectrum.adicCompletion.equiv L w).symm.toRingHom.comp
    (b.comp (HeightOneSpectrum.adicCompletion.equiv K v).toRingHom), fun x => ?_⟩
  exact congrArg (HeightOneSpectrum.adicCompletion.equiv L w).symm
    (UniformSpace.Completion.mapRingHom_coe hc (WithVal.toVal (v.valuation K) x)).symm

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in
/-- Pulling a trivial class around a commuting square of fields gives
triviality for the restriction of every compatible change of coefficients.
The square of *chosen* maps on absolute Galois groups can commute only
up to conjugation. -/
theorem square {A : TopRep.{0} ℤ (absoluteGaloisGroup K)}
    {B : TopRep.{0} ℤ (absoluteGaloisGroup L)}
    (a : TopRep.res (resG K L).toMonoidHom A ⟶ B)
    (x : continuousCohomology 1 A)
    {V W : Type} [Field V] [Field W] (v : K →+* V) (w : L →+* W) (b : V →+* W)
    (comm : ∀ u, w (algebraMap K L u) = b (v u))
    (hx : (ContinuousCohomology.map (absoluteGaloisGroup.map v) (𝟙 _) (X := A) 1).hom x = 0) :
    (ContinuousCohomology.map (absoluteGaloisGroup.map w) (𝟙 _) (X := B) 1).hom
      ((ContinuousCohomology.map (resG K L) a 1).hom x) = 0 := by
  let j := (prolong w).comp (prolong (algebraMap K L))
  let r := fun g => resG K L (absoluteGaloisGroup.map w g)
  have base : ∀ u, j (algebraMap K _ u) = algebraMap W _ (b (v u)) := by
    intro u
    unfold j
    rw [RingHom.comp_apply, prolong_base, prolong_base, comm]
  have act : ∀ g u, j ((r g).toAlgHom u) = g.toAlgHom (j u) := by
    intro g u
    unfold r j resG
    rw [RingHom.comp_apply, prolong_map, prolong_map]
    rfl
  obtain ⟨P, hP⟩ := at_embedding x v hx b j base r act
  exact map_local_zero _ a x _ P hP

omit [FiniteDimensional K L] in
theorem localizes {A : TopRep.{0} ℤ (absoluteGaloisGroup K)}
    {B : TopRep.{0} ℤ (absoluteGaloisGroup L)}
    (a : TopRep.res (resG K L).toMonoidHom A ⟶ B)
    (x : continuousCohomology 1 A) (hx : x ∈ localKernel A) :
    (ContinuousCohomology.map (resG K L) a 1).hom x ∈ localKernel B := by
  constructor
  · apply (mem_tateShafarevich _ _ _ _).2
    intro w
    obtain ⟨v, b, hb⟩ := arch (K := K) w
    exact square a x (algebraMap K v.Completion) _ b hb
      ((mem_tateShafarevich _ _ _ _).1 hx.1 v)
  · apply (mem_tateShafarevich _ _ _ _).2
    intro w
    obtain ⟨v, b, hb⟩ := finitePlace (K := K) w
    exact square a x (algebraMap K (v.adicCompletion K)) _ b hb
      ((mem_tateShafarevich _ _ _ _).1 hx.2 v)

/-- The finite generation requirement is only upstairs. -/
theorem descend (E : WeierstrassCurve.Affine K) [IsGalois K L] [DecidableEq L]
    [Module.Finite ℤ (E.baseChange L).Point]
    (finite : Finite (localKernel (geometric (E.baseChange L)))) :
    Finite (localKernel (geometric E)) :=
  finite_subgroup _ _ (ContinuousCohomology.map (resG K L) (coefficients E L)
    1).hom.toAddMonoidHom (localizes (coefficients E L)) (finKer E L) finite

end Places

end FiniteCocycleDescent

theorem Conjectures.Bsd.BridgeShaGaloisDescentNf : (Conjectures.Bsd.BridgeShaMega.GaloisDescentNumberFieldBridge.{0}) := by
  intro K _ _ _ E _ _ L _ _ _ _ _ _ _ _ hL
  exact FiniteCocycleDescent.descend (L := L) E hL
