import New.Congruences.FirstOrder.DyadicLayerAnnihilation
import New.Congruences.FirstOrder.RitterWeissLayer
import New.Congruences.BrumerStark.DyadicIdelicAnnihilation

/-!
# The native character sum for the dyadic layer

The finite family may consist just of the inverse classes that lift to
Galois elements. The coefficients are integral and the characters have
values in the native bounded 2-adic coefficient module.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField
open scoped TensorProduct MonoidAlgebra DiscreteCoefficients

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
local notation "realBase" => maximalRealSubfield E
local instance (b : ℕ) : Algebra realBase (layerField 2 E b) := layerBaseAlgebra b

variable (b : ℕ) (q : FinPlace (maximalRealSubfield E))
local notation "H" => layerField 2 E b
local notation "GalH" => H ≃ₐ[realBase] H
local notation "dyadicSet" => dyadicPlaces (E := E) b
local notation "archSet" => (Finset.univ : Finset (InfinitePlace H))
local notation "S₂" => New.placesDividing H 2
local notation "modulus" => layerPlacesAbove 2 E b q
local notation "w₀" => layerRealPlace (ℓ := 2) (E := E) b
local notation "i₀" => (Sum.inr (Subtype.mk w₀ (Finset.mem_univ _) : archSet) : dyadicSet ⊕ archSet)
local notation "stabilizers" => orbitDecomposition (F := realBase) dyadicSet archSet i₀
local notation "embeddings" => orbitEmbedding (F := realBase) dyadicSet archSet i₀

private theorem existsUnique_kernel_reading
    {R A Q M T V : Type*} [CommRing R] [AddCommGroup Q]
    [AddCommGroup M] [Module R M] [AddCommGroup T] [Module R T] [AddCommGroup V] [Module R V]
    (repr : A → Q) (onto : Function.Surjective repr) (read : Q →ₗ[ℤ] V)
    (f : R ⊗[ℤ] Q →ₗ[R] M) (π : M →ₗ[R] T) (hi : Function.Injective f)
    (ker_spec : ∀ y, π y = 0 ↔ ∃! x, f x = y)
    (cycle : R → A → M) (norm : ∀ r a, f (r ⊗ₜ[ℤ] repr a) = cycle r a) :
    ∃! χ : LinearMap.ker π →ₗ[R] V, ∀ r a, ∃ hy : π (cycle r a) = 0,
      χ ⟨cycle r a, hy⟩ = r • read (repr a) := by
  have mem (x) : f x ∈ LinearMap.ker π :=
    (ker_spec (f x)).2 ⟨x, rfl, fun _ h ↦ hi h⟩
  let inc := f.codRestrict (LinearMap.ker π) mem
  have bij : Function.Bijective inc := by
    refine ⟨fun _ _ h ↦ hi (congrArg Subtype.val h), fun y ↦ ?_⟩
    obtain ⟨x, hx, _⟩ := (ker_spec y).1 y.property
    exact ⟨x, Subtype.ext hx⟩
  let e := LinearEquiv.ofBijective inc bij
  let χ := (read.liftBaseChange R).comp e.symm.toLinearMap
  have gen (r a) (hy : π (cycle r a) = 0) :
      (⟨cycle r a, hy⟩ : LinearMap.ker π) = e (r ⊗ₜ[ℤ] repr a) := Subtype.ext (norm r a).symm
  have eval (r a) (hy : π (cycle r a) = 0) : χ ⟨cycle r a, hy⟩ = r • read (repr a) := by
    rw [gen r a hy]
    change read.liftBaseChange R (e.symm (e _)) = _
    rw [e.symm_apply_apply, LinearMap.liftBaseChange_tmul]
  have belongs (r a) : π (cycle r a) = 0 := by
    rw [← norm]
    exact mem _
  refine ⟨χ, fun r a ↦ ⟨belongs r a, eval r a _⟩, fun χ' hχ' ↦ ?_⟩
  have agree : χ'.comp e.toLinearMap = χ.comp e.toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun r q ↦ ?_
    obtain ⟨a, rfl⟩ := onto q
    obtain ⟨hy, value⟩ := hχ' r a
    change χ' (e (r ⊗ₜ[ℤ] repr a)) = χ (e (r ⊗ₜ[ℤ] repr a))
    rw [← gen r a hy]
    exact value.trans (eval r a hy).symm
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  exact LinearMap.congr_fun agree x

/-- Every bounded minus ray character is the unique linear character on the entire
kernel of the dyadic place projection with its prescribed values on full idèle
cycles. The character keeps the original coefficient module at exponent `B`. -/
theorem existsUnique_layer_kernel_character
    (hq : (2 : 𝓞 realBase) ∉ q.asIdeal) (z : New.Z2 (galoisClassRep realBase H))
    (p : ∀ j, New.Z2 (orbitLocalRep (F := realBase) dyadicSet archSet i₀ j))
    (h : ∀ j, CompatibleClasses (p j) z (subgroupIncl (stabilizers j)) (embeddings j))
    (B : ℕ) (ψ : rayClassDualMinus 2 E ℤ_[2] b B S₂ modulus
      (placesDividing_stable_twist b 1 true) (layerPlacesAbove_stable_twist b 1 true q)) :
    let u := layerResidualCoefficient (E := E) b q
    let c := layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
    let place := (minusMap c (degreeZeroProjection z stabilizers p embeddings h u)).baseChange ℤ_[2]
    let inc := rayClassInjection z stabilizers p embeddings h u
    let ray := classProjection realBase (rayIdeleSubgroup H S₂ modulus)
    ∃! χ : LinearMap.ker place →ₗ[ℤ_[2]] (Unit → New.QuotSpan ((2 : ℤ_[2]) ^ B)),
      ∀ (r : ℤ_[2]) (x : (galoisClassRep realBase H).asModule),
        ∃ hx : place (r ⊗ₜ[ℤ] Submodule.Quotient.mk (inc (Submodule.Quotient.mk x))) = 0,
        χ ⟨_, hx⟩ = r • ψ.1 (ray x) := by
  intro u c place inc ray
  let R := LinearMap.range (LinearMap.id + layerRayAction (ℓ := 2) b q 1 true)
  have hmem : R ≤ LinearMap.ker ψ.1.toIntLinearMap := by
    rintro _ ⟨y, rfl⟩
    change ψ.1 (y + layerRayAction b q 1 true y) = 0
    exact (map_add ψ.1 _ _).trans ((congrArg (ψ.1 y + ·) (ψ.property y)).trans (add_neg_cancel _))
  let ex := exists_layer_ray_minus_injection b q hq z p h
  let read := R.liftQ ψ.1.toIntLinearMap hmem
  have onto : Function.Surjective (fun x ↦ R.mkQ (ray x)) :=
    R.mkQ_surjective.comp (classProjection_surjective (F := realBase) (rayIdeleSubgroup H S₂ modulus))
  refine existsUnique_kernel_reading (R := ℤ_[2]) (V := Unit → New.QuotSpan ((2 : ℤ_[2]) ^ B))
    (fun x ↦ R.mkQ (ray x)) onto read ex.choose place ex.choose_spec.1
    (layer_ray_minus_unique_preimage b q hq z p h).2
    (fun r x ↦ r ⊗ₜ[ℤ] Submodule.Quotient.mk (inc (Submodule.Quotient.mk x))) ex.choose_spec.2.1

private theorem kernel_reading_of_zero_cycle
    {R M T V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup T] [Module R T] [AddCommGroup V] [Module R V]
    {π : M →ₗ[R] T} (χ : LinearMap.ker π →ₗ[R] V) {m : M} {v : V}
    (hm : m = 0) (hv : ∃ hx : π m = 0, χ ⟨m, hx⟩ = (1 : R) • v) : v = 0 := by
  obtain ⟨hx, hval⟩ := hv
  have hzero : (⟨m, hx⟩ : LinearMap.ker π) = 0 := Subtype.ext hm
  exact (one_smul R v).symm.trans (hval.symm.trans ((congrArg χ hzero).trans χ.map_zero))

set_option synthInstance.maxHeartbeats 80000 in
/-- Annihilation of the actual cone by the lifted group-ring element gives
the weighted native ray-character sum required in the dyadic Galois caller. -/
theorem layer_native_character_sum {ι : Type} (s : Finset ι)
    (θ : ι → ℤ) (g : ι → Gal(New.Ω / E)) (ε : ι → Bool)
    (hq : (2 : 𝓞 realBase) ∉ q.asIdeal) (z : New.Z2 (galoisClassRep realBase H))
    (p : ∀ j, New.Z2 (orbitLocalRep (F := realBase) dyadicSet archSet i₀ j))
    (h : ∀ j, CompatibleClasses (p j) z (subgroupIncl (stabilizers j)) (embeddings j))
    (hθ : let N := AssembledModule z stabilizers p embeddings h (layerResidualCoefficient (E := E) b q)
      let c := layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
      ∀ t : N, (1 : ℤ_[2]) ⊗ₜ[ℤ] (Submodule.Quotient.mk
        ((∑ i ∈ s, θ i • MonoidAlgebra.of ℤ GalH (layerAction (ℓ := 2) b (g i) (ε i))) • t : N) :
          N ⧸ normImage c N) = 0)
    (B : ℕ) (ψ : rayClassDualMinus 2 E ℤ_[2] b B S₂ modulus
      (placesDividing_stable_twist b 1 true) (layerPlacesAbove_stable_twist b 1 true q))
    (a : Additive (IdeleRayClassGroup H S₂ modulus)) :
    ∑ i ∈ s, θ i • ψ.1 ((twistRayClassAut b (g i) (ε i)
      (placesDividing_stable_twist b (g i) (ε i)) (layerPlacesAbove_stable_twist b (g i) (ε i) q)).toAdditive a) = 0 := by
  let ρ := galoisClassRep realBase H
  let π := classProjection realBase (rayIdeleSubgroup H S₂ modulus)
  obtain ⟨x, rfl⟩ := classProjection_surjective (F := realBase) (rayIdeleSubgroup H S₂ modulus) a
  let Θ : ℤ[GalH] := ∑ i ∈ s, θ i • MonoidAlgebra.of ℤ GalH (layerAction (ℓ := 2) b (g i) (ε i))
  obtain ⟨χ, eval, _⟩ := existsUnique_layer_kernel_character b q hq z p h B ψ
  let u := layerResidualCoefficient (E := E) b q
  let N := AssembledModule z stabilizers p embeddings h u
  let c := layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
  let J : ρ.asModule →ₗ[ℤ[GalH]] N := rayClassInjection z stabilizers p embeddings h u ∘ₗ Submodule.mkQ _
  let cycle (t : N) := (1 : ℤ_[2]) ⊗ₜ[ℤ] (Submodule.Quotient.mk t : N ⧸ normImage c N)
  have hzero : cycle (J (Θ • x)) = 0 := (congrArg cycle (J.map_smul Θ x)).trans (hθ (J x))
  have hz : ψ.1 (π (Θ • x)) = 0 := kernel_reading_of_zero_cycle χ hzero (eval 1 (Θ • x))
  have hact (i : ι) : π (MonoidAlgebra.of ℤ GalH (layerAction (ℓ := 2) b (g i) (ε i)) • x) =
      layerRayAction b q (g i) (ε i) (π x) := layerRayProjection_twist b q (g i) (ε i) x
  change ∑ i ∈ s, θ i • ψ.1 (layerRayAction b q (g i) (ε i) (π x)) = 0
  simpa only [Θ, Finset.sum_smul, smul_assoc, map_sum, map_zsmul, hact] using hz

section InverseClasses

open scoped Classical

local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ

private abbrev hasInverseLift (r : labels) := ∃ (g : Gal(New.Ω / E)) (ε : Bool), layerClass 2 E b g ε = r⁻¹

private def inverseLift (r : labels) : Gal(New.Ω / E) × Bool :=
  if h : hasInverseLift (E := E) b r then (h.choose, h.choose_spec.choose) else (1, false)

/-- The element of the integral layer group ring associated with the
coefficients of the inverse-class action. Labels outside the image have
zero contribution. -/
def inverseClassTheta (θ : labels → ℤ) : ℤ[GalH] :=
  ∑ r ∈ Finset.univ.filter (hasInverseLift (E := E) b), θ r • MonoidAlgebra.of ℤ GalH
    (layerAction (ℓ := 2) b (inverseLift (E := E) b r).1 (inverseLift (E := E) b r).2)

/-- Representatives of the same cyclotomic class induce the same
automorphism of the layer. -/
theorem layerAction_eq_of_layerClass_eq {g g' : Gal(New.Ω / E)} {ε ε' : Bool}
    (he : layerClass 2 E b g ε = layerClass 2 E b g' ε') :
    layerAction (ℓ := 2) b g ε = layerAction b g' ε' := by
  obtain ⟨rfl, hk⟩ := layerClass_eq_iff.mp he
  apply AlgEquiv.ext
  intro x
  have hx : (g⁻¹ * g') • x.val = x.val := x.property ⟨_, hk⟩
  have heq : g' • x.val = g • x.val := by
    simpa only [mul_smul, smul_inv_smul] using congrArg (fun z : New.Ω ↦ g • z) hx
  apply Subtype.ext
  cases ε
  · exact heq.symm
  · exact congrArg New.cmConj heq.symm

/-- One can compute the annihilator using any representatives for the
inverse labels in the image of the class map. -/
theorem inverseClassTheta_eq_sum_of_lifts (θ : labels → ℤ) (g : labels → Gal(New.Ω / E)) (ε : labels → Bool)
    (hrep : ∀ r, (∃ (t : Gal(New.Ω / E)) (e : Bool), layerClass 2 E b t e = r⁻¹) →
      layerClass 2 E b (g r) (ε r) = r⁻¹) :
    inverseClassTheta (E := E) b θ =
      ∑ r ∈ Finset.univ.filter (fun r ↦ ∃ (t : Gal(New.Ω / E)) (e : Bool), layerClass 2 E b t e = r⁻¹),
        θ r • MonoidAlgebra.of ℤ GalH (layerAction (ℓ := 2) b (g r) (ε r)) := by
  apply Finset.sum_congr rfl
  intro r hr
  have hl := (Finset.mem_filter.mp hr).2
  have he := layerAction_eq_of_layerClass_eq b (hl.choose_spec.choose_spec.trans (hrep r hl).symm)
  simp only [inverseLift, dite_eq_left hl, he]

/-- The idèlic hypothesis of the native Galois bridge, with exactly its
choice of inverse-class representatives and zero on labels without lifts. -/
theorem inverseClass_character_sum (z : New.Z2 (galoisClassRep realBase H))
  (p : ∀ j, New.Z2 (orbitLocalRep (F := realBase) dyadicSet archSet i₀ j))
  (h : ∀ j, CompatibleClasses (p j) z (subgroupIncl (stabilizers j)) (embeddings j))
    (hq : (2 : 𝓞 realBase) ∉ q.asIdeal) (θ : labels → ℤ)
    (hθ : let N := AssembledModule z stabilizers p embeddings h (layerResidualCoefficient (E := E) b q)
      let c := layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
      ∀ t : N, (1 : ℤ_[2]) ⊗ₜ[ℤ] (Submodule.Quotient.mk
        (inverseClassTheta (E := E) b θ • t) : N ⧸ normImage c N) = 0)
    (B : ℕ) (ψ : rayClassDualMinus 2 E ℤ_[2] b B S₂ modulus
      (placesDividing_stable_twist b 1 true) (layerPlacesAbove_stable_twist b 1 true q))
    (a : Additive (IdeleRayClassGroup H S₂ modulus)) :
    ∑ r : labels, θ r • (if hl : ∃ (g : Gal(New.Ω / E)) (ε : Bool), layerClass 2 E b g ε = r⁻¹ then
      ψ.1 ((twistRayClassAut b hl.choose hl.choose_spec.choose
        (placesDividing_stable_twist b hl.choose hl.choose_spec.choose)
        (layerPlacesAbove_stable_twist b hl.choose hl.choose_spec.choose q)).toAdditive a)
      else 0) = 0 := by
  let S := Finset.univ.filter (hasInverseLift (E := E) b)
  have hsum := layer_native_character_sum b q S θ (fun r ↦ (inverseLift (E := E) b r).1)
    (fun r ↦ (inverseLift (E := E) b r).2) hq z p h hθ B ψ a
  refine Eq.trans ?_ hsum
  dsimp only [S]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hl : hasInverseLift (E := E) b r
  · simp only [ite_eq_left hl, dite_eq_left hl, inverseLift]
  · simp only [ite_eq_right hl, dite_eq_right hl, smul_zero]

/-- The native localization statement at two, from the compatible arithmetic
cocycles and annihilation on their actual smoothed minus cones. -/
theorem localizedAnnihilation_of_layer_cone (z : New.Z2 (galoisClassRep realBase H))
  (p : ∀ j, New.Z2 (orbitLocalRep (F := realBase) dyadicSet archSet i₀ j))
  (h : ∀ j, CompatibleClasses (p j) z (subgroupIncl (stabilizers j)) (embeddings j))
    (hcone : ∀ η : Ideal (𝓞 realBase) →* ℤ, IsRelSymbol 2 E η →
      ∀ (q : FinPlace realBase) (q₀ : labels),
      ((q₀.1 : ZMod (2 ^ b)) = (q.q : ZMod (2 ^ b))) →
      ((q₀.2 : ℤ) = η q.asIdeal) →
      (∀ r : ℕ, r.Prime → (r : 𝓞 realBase) ∈ q.asIdeal → Module.finrank ℚ realBase + 1 < r) →
      ∀ v : labels → ℂ, (∀ i, IsDirichletValue (classCoeff 2 η b i) 0 (v i)) →
      ∀ θ : labels → ℤ, (∀ i, (θ i : ℂ) = v i - (q.q : ℂ) * v (i * q₀⁻¹)) →
      let N := AssembledModule z stabilizers p embeddings h (layerResidualCoefficient (E := E) b q)
      let c := layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
      ∀ t : N, (1 : ℤ_[2]) ⊗ₜ[ℤ] (Submodule.Quotient.mk
        (inverseClassTheta (E := E) b θ • t) : N ⧸ normImage c N) = 0) :
    LocalizedAnnihilationStatement 2 E b := by
  apply localizedAnnihilation_of_idelic
  intro η hη q q₀ hq₁ hq₂ hchar v hv θ hθ
  have hq : (2 : 𝓞 realBase) ∉ q.asIdeal := by
    intro h2
    exact Units.ne_zero q₀.2 (hq₂.trans (hη.apply_of_dvd q h2))
  exact inverseClass_character_sum b q z p h hq θ (hcone η hη q q₀ hq₁ hq₂ hchar v hv θ hθ)

end InverseClasses

end New.OddPart.RitterWeiss.Tate
