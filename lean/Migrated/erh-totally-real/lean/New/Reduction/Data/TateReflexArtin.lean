import New.Reduction.Data.TateReflexPrimeRay

/-! # The half-transfer on the entire reflex-field subgroup

Chebotarev over the reflex field matches both ray values at a degree-one
prime. The extension to the normal closure may have any residue degree. -/

noncomputable section
open NumberField Finset QuotientGroup
open scoped Classical
namespace New.CMType
variable (E : Type) [Field E] [CMType E] [Algebra E Ω]
local notation "L" => galoisClosureC E
local notation "R" => reflexField E
local instance : Algebra L Ω := tateSplittingAlgebra E
local instance : Algebra R Ω := tateReflexAlgebra E

private theorem localNat_unit {K : Type} [Field K] [NumberField K] {r : FinPlace K} {n : ℕ}
    (h : (n : 𝓞 K) ∉ r.asIdeal) : Valued.v (n : LocField r) = 1 := by
  rw [← map_natCast (algebraMap K (LocField r)), v_algebraMap_eq_valuation]
  exact (r.valuation_eq_one_iff_notMem (K := K)).mpr h

/-- The actual finite-level marked class for an arbitrary reflex-field automorphism. -/
theorem tateHalfTransfer_reflex_ray (b : E →ₐ[ℚ] L) (g : Gal(Ω/R)) (N : ℕ) [NeZero N] :
    tateRayProjection E N (tateHalfTransfer E g.toRingEquiv.toRatAlgEquiv) =
      reflexArithmeticClass E b N g := by
  let i : Gal(Ω/R) →* Gal(Ω/ℚ) := MonoidHom.mk' (fun s ↦ s.toRingEquiv.toRatAlgEquiv) (fun _ _ ↦ rfl)
  have hi : Continuous i := (isClosedEmbedding_of_smul_eq_smul (K := ℚ) («L» := R) i (fun _ _ ↦ rfl)).continuous
  let μ (s : Gal(Ω/R)) := tateRayProjection E N (tateHalfTransfer E (i s))
  let ν := reflexArithmeticClass E b N
  let _ : DiscreteTopology (finiteRayClass E N) := QuotientGroup.discreteTopology
    (Subgroup.isOpen_mono le_sup_right (finiteRayUnits_isOpen E (NeZero.ne N)))
  let _ : DiscreteTopology (finiteRayClass R N) := QuotientGroup.discreteTopology
    (Subgroup.isOpen_mono le_sup_right (finiteRayUnits_isOpen R (NeZero.ne N)))
  have hμ : Continuous μ := (continuous_tateRayProjection E N).comp ((continuous_tateHalfTransfer E).comp hi)
  have hν : Continuous ν := (continuous_of_discreteTopology (f := reflexRayClassNorm E b N)).comp
    (continuous_arithmeticRayClass R N)
  let W := μ ⁻¹' {μ g} ∩ ν ⁻¹' {ν g}
  have hW : IsOpen W := ((isOpen_discrete _).preimage hμ).inter ((isOpen_discrete _).preimage hν)
  let D := (NumberField.discr E).natAbs
  have : NeZero D := ⟨Int.natAbs_ne_zero.mpr (discr_ne_zero E)⟩
  obtain ⟨r,hr,hp,A,hA,s,hs,hf,_⟩ := chebotarev (K := R) hW ⟨g,rfl,rfl⟩
    ((finite_natCast_mem (K := R) N).union (finite_natCast_mem (K := R) D))
  have : Fact r.q.Prime := ⟨hp⟩
  have hpr : (r.q : 𝓞 R) ∈ r.asIdeal := Ideal.absNorm_mem _
  have outside (n : ℕ) (hn : (n : 𝓞 R) ∉ r.asIdeal) : ¬r.q ∣ n := by
    rintro ⟨k,rfl⟩
    exact hn (by rw [Nat.cast_mul]; exact r.asIdeal.mul_mem_right _ hpr)
  have hn := outside N (fun h ↦ hr (Or.inl h))
  have hd : ¬ (r.q : ℤ) ∣ NumberField.discr E := fun h ↦ outside D
    (fun hh ↦ hr (Or.inr hh)) (by simpa [D] using Int.natAbs_dvd_natAbs.mpr h)
  obtain ⟨j,hj⟩ := exists_comap_intQpBar_eq (hA.valuation_natCast_lt_one_iff.mpr hpr)
  have hL : IsPlaceOver A (tateSplittingPrime E j) := hj ▸ isPlaceOver_placeOfEmb (K := L) (j := j)
  have hbelow : IsPlaceOver A ((tateSplittingPrime E j).below R) := by
    intro x
    rw [FinPlace.mem_comap]
    exact hL (algebraMap (𝓞 R) (𝓞 L) x)
  have he := hbelow.unique hA
  have hdeg : ((tateSplittingPrime E j).below R).asIdeal.inertiaDeg ℤ = 1 := by
    rw [he]
    exact Nat.pow_right_injective hp.one_lt (by simpa using (r.q_eq_pow_inertiaDeg hpr).symm)
  have hF : IsFrob ((intQpBar r.q).comap j) r.q (i s) := hj ▸ And.intro hf.1 hf.2
  have hu (w) (hw : w ∈ finPlacesAbove E r.q) := ramificationIdx_eq_one_of_not_dvd_discr hd
    ((mem_finPlacesAbove_iff hp).mp hw)
  have hprime := halfTransfer_reflex_prime_ray E j hF hu (tateMarks_stable_reflex E s) b N hn hdeg
  dsimp only at hprime
  rw [he] at hprime
  have hNbad : (N : 𝓞 R) ∉ r.asIdeal := fun h ↦ hr (Or.inl h)
  have hNr := localNat_unit (K := R) (r := r) (n := N) hNbad
  have hνs := reflexArithmeticClass_frobenius E b (q := N) (w := r) (A := A) (g := s) hA hNr hf
  exact (show μ s = μ g from hs.1).symm.trans (hprime.trans (hνs.symm.trans (show ν s = ν g from hs.2)))

/-- Milne 10.9 on Artin symbols for every finite idele of the reflex field. -/
theorem tateHalfTransfer_reflex (b : E →ₐ[ℚ] L) (g : Gal(Ω/R)) (a : (𝔸f R)ˣ)
    (ha : artinMap Gal(Ω/R) a = g) :
    tateHalfTransfer E g.toRingEquiv.toRatAlgEquiv = artinMap Gal(Ω/E) (a.map (reflexFiniteNorm E b)) := by
  apply eq_of_tateRayProjections
  intro N hN
  rw [tateHalfTransfer_reflex_ray E b g N, reflexArithmeticClass_artin E b N a g ha, tateRayProjection_artin]

end New.CMType
