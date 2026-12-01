import New.Congruences.FirstOrder.RitterWeissLocalGlobal
import New.Congruences.FirstOrder.MinusPartInjection
import Mathlib.LinearAlgebra.Finsupp.SumProd
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Flat.TorsionFree
import New.Congruences.BrumerStark.DyadicCounting

/-!
# The dyadic minus injection of the assembled Ritter–Weiss sequence

DKSW Proposition 4.7 uses a place fixed by complex conjugation in the
degree-zero permutation lattice. First take the integral quotient by 1+c,
then extend scalars to the flat ring of 2-adic integers.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open LinearMap
open scoped MonoidAlgebra TensorProduct

variable {D J : Type} [Group D] [Fintype J] (S : J → Subgroup D)

private abbrev Orbit := Σ j, D ⧸ S j
private abbrev Lattice := ∀ j, (Representation.ofMulAction ℤ D (D ⧸ S j)).asModule

private def orbitCoordinates : Lattice S ≃ₗ[ℤ] (Orbit S →₀ ℤ) :=
  (LinearEquiv.piCongrRight (fun j ↦ (Representation.ofMulAction ℤ D (D ⧸ S j)).asModuleEquiv.trans
    (MonoidAlgebra.coeffLinearEquiv ℤ))).trans (Finsupp.sigmaFinsuppLEquivPiFinsupp ℤ).symm

private theorem orbitCoordinates_apply (x : Lattice S) (w : Orbit S) :
    orbitCoordinates S x w = (MonoidAlgebra.coeffLinearEquiv ℤ (x w.1)) w.2 := rfl

variable [Fintype D]

private theorem orbitCoordinates_degree (x : Lattice S) :
    (orbitCoordinates S x).sum (fun _ a ↦ a) = (Representation.trivial ℤ D ℤ).asModuleEquiv
      (totalPlaceDegree S x) := by
  classical
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_sigma]
  rw [totalPlaceDegree, sumLocal_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ w : D ⧸ S j, (MonoidAlgebra.coeffLinearEquiv ℤ (x j)) w) =
    (MonoidAlgebra.coeffLinearEquiv ℤ (x j)).sum (fun _ a ↦ a)
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]

omit [Fintype D] in
private theorem orbitCoordinates_translate (g : D) (x : Lattice S) (w : Orbit S) :
    orbitCoordinates S (MonoidAlgebra.of ℤ D g • x) w =
      orbitCoordinates S x ⟨w.1, g⁻¹ • w.2⟩ := by
  rw [orbitCoordinates_apply, orbitCoordinates_apply]
  let ρ := Representation.ofMulAction ℤ D (D ⧸ S w.1)
  change (ρ.asModuleEquiv (MonoidAlgebra.of ℤ D g • x w.1)).coeff w.2 = _
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
  exact Representation.coeff_ofMulAction g (x w.1) w.2

variable {M N : Type} [AddCommGroup M] [Module ℤ[D] M] [AddCommGroup N] [Module ℤ[D] N]

/-- The integral image of 1+c used in the minus quotient. -/
def normImage (c : D) (M : Type) [AddCommGroup M] [Module ℤ[D] M] : Submodule ℤ M :=
  range (LinearMap.id + (smulAddHom ℤ[D] M (MonoidAlgebra.of ℤ D c)).toIntLinearMap)

/-- The map on integral minus quotients induced by a group-ring map. -/
def minusMap (c : D) (i : M →ₗ[ℤ[D]] N) : (M ⧸ normImage c M) →ₗ[ℤ] (N ⧸ normImage c N) :=
  (normImage c M).mapQ (normImage c N) i.toAddMonoidHom.toIntLinearMap <| by
    rintro _ ⟨a, rfl⟩
    refine ⟨i a, ?_⟩
    change i a + MonoidAlgebra.of ℤ D c • i a = i (a + MonoidAlgebra.of ℤ D c • a)
    rw [map_add, map_smul]

variable {P₁ : Type} [AddCommGroup P₁] [Module ℤ[D] P₁]

omit [Fintype D] in
/-- Taking the quotient by 1+c preserves a right exact sequence. -/
theorem minusMap_right_exact (c : D) (i : M →ₗ[ℤ[D]] N) (q : N →ₗ[ℤ[D]] P₁)
    (he : Function.Exact i q) (hq : Function.Surjective q) :
    Function.Exact (minusMap c i) (minusMap c q) ∧ Function.Surjective (minusMap c q) := by
  refine ⟨?_, ?_⟩
  · have he' : Function.Exact i.toAddMonoidHom.toIntLinearMap q.toAddMonoidHom.toIntLinearMap := he
    apply (he'.exact_mapQ_iff _ _).2
    rintro y ⟨_, t, ht⟩
    obtain ⟨x,rfl⟩ := hq t
    refine ⟨x + MonoidAlgebra.of ℤ D c • x, ⟨x,rfl⟩,?_⟩
    change q (x + MonoidAlgebra.of ℤ D c • x) = y
    rw [map_add, map_smul]
    exact ht
  · intro y
    obtain ⟨z,rfl⟩ := (normImage c P₁).mkQ_surjective y
    obtain ⟨x,rfl⟩ := hq z
    exact ⟨(normImage c N).mkQ x,rfl⟩

/-- A fixed decomposition coset kills the possible 2-torsion obstruction
for an extension by the degree-zero lattice. -/
theorem minusMap_injective_of_fixed_coset (c : D) (hc : c*c = 1)
    {v : Σ j, D ⧸ S j} (hfix : (⟨v.1, c • v.2⟩ : Σ j, D ⧸ S j) = v)
    (i : M →ₗ[ℤ[D]] N) (hi : Function.Injective i)
    (q : N →ₗ[ℤ[D]] ker (totalPlaceDegree S)) (hq : Function.Surjective q) (he : Function.Exact i q) :
    Function.Injective (minusMap c i) := by
  classical
  let t := MonoidAlgebra.of ℤ D c
  let cN := smulAddHom ℤ[D] N t
  let A := (range i).toAddSubgroup
  let pr : N →+ (Orbit S →₀ ℤ) := (orbitCoordinates S).toAddMonoidHom.comp
    ((ker (totalPlaceDegree S)).subtype.toAddMonoidHom.comp q.toAddMonoidHom)
  let act (w : Orbit S) : Orbit S := ⟨w.1, c • w.2⟩
  have invol : Function.Involutive act := fun ⟨j, w⟩ ↦ by simp [act, smul_smul, hc]
  have hker (b : N) : pr b = 0 ↔ b ∈ A := by
    change orbitCoordinates S (q b).val = 0 ↔ _
    rw [(orbitCoordinates S).map_eq_zero_iff]
    exact (show (q b).val = 0 ↔ q b = 0 from
      ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩).trans (he b)
  have hlift (y : Orbit S →₀ ℤ) (hy : y.sum (fun _ a ↦ a) = 0) : ∃ b, pr b = y := by
    let x := (orbitCoordinates S).symm y
    have hx : totalPlaceDegree S x = 0 := by
      apply (Representation.trivial ℤ D ℤ).asModuleEquiv.injective
      rw [← orbitCoordinates_degree, LinearEquiv.apply_symm_apply]
      exact hy
    obtain ⟨b, hb⟩ := hq ⟨x, hx⟩
    refine ⟨b, ?_⟩
    change orbitCoordinates S (q b).val = y
    rw [hb]
    exact (orbitCoordinates S).apply_symm_apply y
  have hcN (b : N) : cN (cN b) = b := by
    change MonoidAlgebra.of ℤ D c • (MonoidAlgebra.of ℤ D c • b) = b
    rw [smul_smul, ← map_mul, hc, map_one, one_smul]
  have hact (b : N) (w : Orbit S) : pr (cN b) w = pr b (act w) := by
    change orbitCoordinates S (q (t • b)).val w = _
    rw [map_smul]
    exact (orbitCoordinates_translate S c (q b).val w).trans <| by
      rw [inv_eq_of_mul_eq_one_right hc]
      rfl
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective (normImage c M) z
  have him : i a ∈ normImage c N := (Submodule.Quotient.mk_eq_zero _).mp hz
  obtain ⟨b, hb⟩ := him
  change b + cN b = i a at hb
  obtain ⟨_, ⟨a', rfl⟩, ha'⟩ := add_conj_mem_of_permutation (fun (x : ℤ) h ↦ by omega)
    cN hcN A pr hker hlift invol (show act v = v from hfix) hact b (hb ▸ ⟨a, rfl⟩)
  apply (Submodule.Quotient.mk_eq_zero _).2
  refine ⟨a', hi ?_⟩
  change i (a' + t • a') = i a
  rw [map_add, map_smul]
  exact ha'.symm.trans hb

/-- An involution in a chosen decomposition group fixes its identity coset. -/
theorem minusMap_injective_of_place_sequence (c : D) (hc : c*c = 1) {j₀ : J} (hfix : c ∈ S j₀)
    (i : M →ₗ[ℤ[D]] N) (hi : Function.Injective i)
    (q : N →ₗ[ℤ[D]] ker (totalPlaceDegree S)) (hq : Function.Surjective q) (he : Function.Exact i q) :
    Function.Injective (minusMap c i) := by
  apply minusMap_injective_of_fixed_coset S c hc (v := ⟨j₀, QuotientGroup.mk 1⟩) _ i hi q hq he
  apply congrArg (Sigma.mk j₀)
  change QuotientGroup.mk (c * 1) = (QuotientGroup.mk 1 : D ⧸ S j₀)
  exact QuotientGroup.eq.mpr (by simpa using (S j₀).inv_mem hfix)

section BaseChange

variable (R : Type*) [CommRing R] {X : Type*} [AddCommGroup X]

omit [Fintype D] in
/-- After identifying the minus class term with its arithmetic coordinates, the
minus sequence stays right exact over any coefficient ring. -/
theorem minusMap_baseChange_right_exact (c : D) (i : M →ₗ[ℤ[D]] N) (q : N →ₗ[ℤ[D]] P₁)
    (he : Function.Exact i q) (hq : Function.Surjective q) (e : X ≃ₗ[ℤ] (M ⧸ normImage c M)) :
    Function.Exact (((minusMap c i) ∘ₗ e.toLinearMap).baseChange R) ((minusMap c q).baseChange R) ∧
      Function.Surjective ((minusMap c q).baseChange R) := by
  obtain ⟨middle, onto⟩ := minusMap_right_exact c i q he hq
  have exact' := (Function.Surjective.comp_exact_iff_exact (p := e.toLinearMap) e.surjective).2 middle
  exact ⟨lTensor_exact R exact' onto, lTensor_surjective R onto⟩

/-- A fixed place gives left exactness in the same coordinates over flat coefficients. -/
theorem minusMap_baseChange_injective_of_place_sequence [Module.Flat ℤ R]
    (c : D) (hc : c * c = 1) {j₀ : J} (hfix : c ∈ S j₀) (i : M →ₗ[ℤ[D]] N)
    (hi : Function.Injective i) (q : N →ₗ[ℤ[D]] ker (totalPlaceDegree S))
    (hq : Function.Surjective q) (he : Function.Exact i q) (e : X ≃ₗ[ℤ] (M ⧸ normImage c M)) :
    Function.Injective (((minusMap c i) ∘ₗ e.toLinearMap).baseChange R) :=
  Module.Flat.lTensor_preserves_injective_linearMap _
    ((minusMap_injective_of_place_sequence S c hc hfix i hi q hq he).comp e.injective)

end BaseChange

variable {C : Type} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
  [TopologicalSpace D] [∀ j, Fintype (S j)]
  {σ : Representation ℤ D C} {P : J → Type} [∀ j, AddCommGroup (P j)]
  [∀ j, TopologicalSpace (P j)] [∀ j, DiscreteTopology (P j)]
  {τ : ∀ j, Representation ℤ (S j) (P j)} {U : Type} [AddCommGroup U] [Module ℤ[D] U]

/-- DKSW Proposition 4.7 on the assembled Tate cone: the induced class
inclusion remains injective in the dyadic minus quotient. -/
theorem dyadicMinusInjection (F : New.Z2 σ) (p : ∀ j, New.Z2 (τ j))
    (v : ∀ j, (τ j).IntertwiningMap (σ.comp (S j).subtype))
    (h : ∀ j, CompatibleClasses (p j) F (subgroupIncl (S j)) (v j)) (u : U →ₗ[ℤ[D]] σ.asModule)
    (c : D) (hc : c*c = 1) {j₀ : J} (hfix : c ∈ S j₀) :
    Function.Injective ((minusMap c (rayClassInjection F S p v h u)).lTensor ℤ_[2]) :=
  Module.Flat.lTensor_preserves_injective_linearMap _
    (minusMap_injective_of_place_sequence S c hc hfix _ (rayClassInjection_injective F S p v h u)
      _ (degreeZeroProjection_surjective F S p v h u) (rayClassInjection_exact F S p v h u))

section PlaceIndex

variable {G I : Type} [Group G] [Fintype G] [Fintype I] (T : I → Subgroup G)

omit [Fintype G] in
/-- When c fixes every coset above the selected places it
acts trivially on the degree-zero lattice, including the degree relation. -/
theorem smul_degreeZero_of_mem (c : G) (h : ∀ i, c ∈ (T i).normalCore)
    (x : ker (totalPlaceDegree T)) : MonoidAlgebra.of ℤ G c • x = x := by
  apply Subtype.ext
  apply (orbitCoordinates T).injective
  ext w
  change orbitCoordinates T (MonoidAlgebra.of ℤ G c • x.val) w = orbitCoordinates T x.val w
  rw [orbitCoordinates_translate]
  obtain ⟨i, w⟩ := w
  have hw : c⁻¹ • w = w := by
    induction w using Quotient.inductionOn with
    | h g =>
      change QuotientGroup.mk (c⁻¹ * g) = (QuotientGroup.mk g : G ⧸ T i)
      apply QuotientGroup.eq.mpr
      simpa [mul_assoc] using h i g⁻¹
  rw [hw]

local instance (i : I) : Fintype (G ⧸ T i) := Fintype.ofFinite _

/-- Identify the actual degree-zero term of the cone with the integral
functions on the places above the selected set whose total sum vanishes. -/
private def degreeZeroCoordinates : ker (totalPlaceDegree T) ≃+ New.BrumerStark.degreeZero (Orbit T) := by
  classical
  let e := (orbitCoordinates T).trans (Finsupp.linearEquivFunOnFinite ℤ ℤ (Orbit T))
  have hdeg (x : Lattice T) : (∑ w, e x w) =
      (Representation.trivial ℤ G ℤ).asModuleEquiv (totalPlaceDegree T x) := by
    rw [← orbitCoordinates_degree, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    rfl
  refine {
    toFun := fun x ↦ ⟨e x.val, (hdeg x.val).trans (by rw [x.property, map_zero])⟩
    invFun := fun y ↦ ⟨e.symm y.val, ?_⟩
    left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
    map_add' := fun x y ↦ Subtype.ext (map_add e x.val y.val) }
  apply (Representation.trivial ℤ G ℤ).asModuleEquiv.injective
  rw [map_zero, ← hdeg, e.apply_symm_apply]
  exact y.property

/-- DKSW (25) on the degree-zero quotient of the assembled integral cone. -/
theorem card_degreeZero_minus (c : G) (h : ∀ i, c ∈ (T i).normalCore) [Nonempty I] :
    Nat.card ((ker (totalPlaceDegree T)) ⧸ normImage c (ker (totalPlaceDegree T))) =
      2 ^ (Nat.card (Σ i, G ⧸ T i) - 1) := by
  classical
  let : Nonempty (Orbit T) := ⟨⟨Classical.arbitrary I, QuotientGroup.mk 1⟩⟩
  let e := degreeZeroCoordinates T
  let H := normImage c (ker (totalPlaceDegree T))
  have hN : H.toAddSubgroup.map e.toAddMonoidHom = (New.BrumerStark.doubling (Orbit T)).range := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      refine ⟨e x, ?_⟩
      change e x + e x = e (x + MonoidAlgebra.of ℤ G c • x)
      rw [smul_degreeZero_of_mem T c h, map_add]
    · rintro ⟨y,rfl⟩
      refine ⟨_,⟨e.symm y,rfl⟩,?_⟩
      change e (e.symm y + MonoidAlgebra.of ℤ G c • e.symm y) = y + y
      rw [smul_degreeZero_of_mem T c h, map_add, e.apply_symm_apply]
  exact (Nat.card_congr (QuotientAddGroup.congr _ _ e hN).toEquiv).trans <| by
    simpa only [Nat.card_eq_fintype_card] using
      (New.BrumerStark.card_degreeZero_quotient_two (Ω := Orbit T))

/-- The class and place factors in DKSW (21)–(22) for Σ_c. This applies
directly to the maps out of the arithmetic assembled cone. -/
theorem card_minus_of_place_sequence [Nonempty I] (c : G) (hc : c*c = 1) (hfix : ∀ i, c ∈ (T i).normalCore)
    {A B : Type} [AddCommGroup A] [Module ℤ[G] A] [AddCommGroup B] [Module ℤ[G] B]
    (i : A →ₗ[ℤ[G]] B) (hi : Function.Injective i) (q : B →ₗ[ℤ[G]] ker (totalPlaceDegree T))
    (hq : Function.Surjective q) (he : Function.Exact i q) :
    Nat.card (B ⧸ normImage c B) =
      Nat.card (A ⧸ normImage c A) * 2 ^ (Nat.card (Σ j, G ⧸ T j) - 1) := by
  let i' := minusMap c i
  let q' := minusMap c q
  have hi' : Function.Injective i' :=
    minusMap_injective_of_place_sequence T c hc ((T _).normalCore_le (hfix (Classical.arbitrary I))) i hi q hq he
  obtain ⟨hex,hs⟩ := minusMap_right_exact c i q he hq
  let e := (LinearEquiv.ofInjective i' hi').trans (LinearEquiv.ofEq i'.range q'.ker hex.linearMap_ker_eq.symm)
  have hcard := AddSubgroup.card_ker_mul_card_of_surjective (show Function.Surjective q'.toAddMonoidHom from hs)
  change Nat.card q'.ker * _ = _ at hcard
  rw [← Nat.card_congr e.toEquiv, card_degreeZero_minus T c hfix] at hcard
  exact hcard.symm

variable [TopologicalSpace G] [∀ i, Fintype (T i)] [Nonempty I]
  {C U₁ : Type} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
  {η : Representation ℤ G C} [AddCommGroup U₁] [Module ℤ[G] U₁]
  {Q : I → Type} [∀ i, AddCommGroup (Q i)] [∀ i, TopologicalSpace (Q i)] [∀ i, DiscreteTopology (Q i)]
  {θ : ∀ i, Representation ℤ (T i) (Q i)}

/-- Cardinality of the actual minus Ritter–Weiss module for Σ_c, before
projecting onto any individual character block. -/
theorem card_assembled_minus (F : New.Z2 η) (p : ∀ i, New.Z2 (θ i))
    (v : ∀ i, (θ i).IntertwiningMap (η.comp (T i).subtype))
    (h : ∀ i, CompatibleClasses (p i) F (subgroupIncl (T i)) (v i)) (u : U₁ →ₗ[ℤ[G]] η.asModule)
    (c : G) (hc : c*c = 1) (hfix : ∀ i, c ∈ (T i).normalCore) :
    let A := η.asModule ⧸ (range u ⊔ ⨆ i, range (inducedCoefficient T v i))
    let B := AssembledModule F T p v h u
    Nat.card (B ⧸ normImage c B) =
      Nat.card (A ⧸ normImage c A) * 2 ^ (Nat.card (Σ i, G ⧸ T i) - 1) :=
  card_minus_of_place_sequence T c hc hfix _ (rayClassInjection_injective F T p v h u) _
    (degreeZeroProjection_surjective F T p v h u) (rayClassInjection_exact F T p v h u)

end PlaceIndex

end New.OddPart.RitterWeiss.Tate
