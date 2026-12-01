import New.Reduction.Data.TateReflexPrimes

/-! # The half-transfer and the reflex symbol at degree-one primes

The first-return term at each selected prime contributes its positive ray
class. Comparing divisors and the components away from the rational prime
recovers the ray class even when the level is divisible by 2. -/

noncomputable section
open NumberField Finset MulAction Subgroup QuotientGroup IsDedekindDomain FractionalIdeal
open scoped Classical nonZeroDivisors Pointwise
namespace New.CMType
variable (E : Type) [Field E] [CMType E] [Algebra E Ω]
local notation "G" => Gal(Ω/ℚ)
local notation "M" => E →ₐ[ℚ] Ω
local notation "Q" => G ⧸ tateFixer E
local notation "L" => galoisClosureC E
local notation "R" => reflexField E
local instance : Algebra L Ω := tateSplittingAlgebra E
local instance : Algebra R Ω := tateReflexAlgebra E
variable {p : ℕ} [hp : Fact p.Prime] (j : Ω →+* PadicAlgCl p)
local notation "Vj" => ValuationSubring.comap (intQpBar p) j

private def markedIdeles : (𝔸f E)ˣ :=
  ∏ w ∈ tateMarkedPlaces E j, locIdele w (uniformizer w)

private theorem markedPlace_above {w : FinPlace E} (hw : w ∈ tateMarkedPlaces E j) :
    w ∈ finPlacesAbove E p := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp hw
  rw [← place_markCoset]
  exact tatePlace_mem E j _

private theorem ray_return {g : G} (hF : IsFrob ((intQpBar p).comap j) p g)
    (hu : ∀ w ∈ finPlacesAbove E p, w.asIdeal.ramificationIdx ℤ = 1)
    (N : ℕ) [NeZero N] (hpN : ¬p ∣ N) (q : Q) :
    tateRayProjection E N (QuotientGroup.mk ((tateSystem E).correction (tateSystem E)
      (g ^ Function.minimalPeriod (g • ·) q) (tateCosetEquiv E q))) =
        QuotientGroup.mk (locIdele (tatePlace E j q) (uniformizer _)) := by
  let w := tatePlace E j q
  let ρ := tateCosetEquiv E q
  let n := Function.minimalPeriod (g • ·) q
  have hq : (g^n) • q = q := (smul_iterate_apply g n q).symm.trans Function.iterate_minimalPeriod
  have hρ : tateAction E (g^n) ρ = ρ := (tateCosetEquiv_smul E _ _).symm.trans (congrArg _ hq)
  have hA : IsPlaceOver ((tateLift E ρ)⁻¹ • Vj) w := by
    intro x
    rw [smul_eq_comap, comap_apply_lt_one_iff, inv_inv]
    change Vj (tateLift E ρ (algebraMap E Ω (x : E))) < 1 ↔ x ∈ (tatePlace E j q).asIdeal
    rw [tateLift_on, tatePlace, mem_placeOfEmb, comap_apply_lt_one_iff, Selmer.valuation_intQpBar_lt_one_iff]
    rfl
  have hret : IsFrob ((tateLift E ρ)⁻¹ • Vj) w.q ((tateSystem E).correction (tateSystem E) (g^n) ρ) := by
    have hf := (hF.pow n).conj (tateLift E ρ)⁻¹
    rw [inv_inv] at hf
    have hn : w.q = p^n :=
      (w.q_eq_pow_inertiaDeg ((mem_finPlacesAbove_iff hp.out).mp (tatePlace_mem E j q))).trans
        (congrArg (fun k : ℕ ↦ p^k) (tateFrobenius_fibre E j hF q (hu _ (tatePlace_mem E j q))).1.symm)
    rw [hn]
    let c := (tateSystem E).correction (tateSystem E) (g^n) ρ
    have hc : c.toRingEquiv.toRatAlgEquiv = (tateLift E ρ)⁻¹ * (g^n) * tateLift E ρ := by
      apply AlgEquiv.ext
      intro x
      change (tateLift E (tateAction E (g^n) ρ)).symm ((g^n) (tateLift E ρ x)) = _
      rw [hρ]
      rfl
    have hf' := hc.symm ▸ hf
    exact ⟨hf'.1,hf'.2⟩
  have hwN := tate_local_unit E (n := N) (w.isPrime.notMem_of_isCoprime_of_mem
    (hp.out.coprime_iff_not_dvd.mpr hpN).cast ((mem_finPlacesAbove_iff hp.out).mp (tatePlace_mem E j q)))
  exact arithmeticRayClass_frobenius E hA hwN hret

private theorem half_ray {g : G} (hF : IsFrob ((intQpBar p).comap j) p g)
    (hu : ∀ w ∈ finPlacesAbove E p, w.asIdeal.ramificationIdx ℤ = 1)
    (hg : ∀ ρ : E →ₐ[ℚ] Ω, tateAction E g ρ ∈ tateMarks E ↔ ρ ∈ tateMarks E)
    (N : ℕ) [NeZero N] (hpN : ¬p ∣ N) :
    tateRayProjection E N (tateHalfTransfer E g) = QuotientGroup.mk (markedIdeles E j) := by
  let O := orbitRel.Quotient (zpowers g) Q
  let _ := Fintype.ofFinite O
  let B := finPlacesAbove E p
  let S := tateMarkedPlaces E j
  let e := Equiv.ofBijective _ (bijective_tateOrbitPlace E j hF hu)
  let f (w : FinPlace E) := (QuotientGroup.mk' (principalIdele.range ⊔ finiteRayUnits E N)) (locIdele w (uniformizer w))
  have hsb : S ⊆ B := fun w hw ↦ markedPlace_above E j hw
  have hprod : (∏ w : ↥B, if w.val ∈ S then f w.val else 1) = (QuotientGroup.mk (markedIdeles E j) : finiteRayClass E N) := by
    rw [prod_coe_sort B (fun w ↦ if w ∈ S then f w else 1),prod_ite_mem,inter_eq_right.mpr hsb]
    exact (map_prod (QuotientGroup.mk' (principalIdele.range ⊔ finiteRayUnits E N)) _ S).symm
  rw [← hprod,tateHalfTransfer,(tateSystem E).product_over_marked_cycles g hg,map_prod]
  refine Fintype.prod_equiv e _ _ fun o ↦ ?_
  have hmark := tatePlace_marked_iff E j hF hu hg o.out
  change _ = if tatePlace E j o.out ∈ S then f _ else 1
  by_cases hm : tateCosetEquiv E o.out ∈ tateMarks E
  · rw [ite_eq_left hm,ite_eq_left (hmark.mpr hm)]
    exact ray_return E j hF hu N hpN o.out
  · rw [ite_eq_right hm,ite_eq_right (fun h ↦ hm (hmark.mp h)),map_one]

omit [Algebra E Ω] hp in
private theorem reflex_local_away (b : E →ₐ[ℚ] L) {r : FinPlace R} (hr : (p : 𝓞 R) ∈ r.asIdeal)
    (u : (LocField r)ˣ) {w : FinPlace E} (hw : (p : 𝓞 E) ∉ w.asIdeal) :
    reflexFiniteNorm E b (locIdele r u).val w = 1 := by
  obtain ⟨W,hW⟩ := FinPlace.comap_surjective b.toRingHom w
  have hpW : (p : 𝓞 L) ∉ W.asIdeal := by rwa [← hW,FinPlace.mem_comap,map_natCast] at hw
  apply (locMap b.toRingHom hW).injective
  rw [map_one,← adeleMap_apply _ hW,apply_reflexFiniteNorm,reflexFiniteProduct,MonoidHom.finsetProd_apply]
  change (evalAt W) (∏ i ∈ inverseMarks E b, _) = 1
  rw [map_prod]
  apply prod_eq_one
  intro i _
  have hne : W.comap i.toRingHom ≠ r := by
    rintro he
    rw [← he,FinPlace.mem_comap,map_natCast] at hr
    exact hpW hr
  change adeleMap i.toRingHom (locIdele r u).val W = 1
  rw [adeleMap_apply i.toRingHom (u := W.comap i.toRingHom) rfl,locIdele_apply_of_ne hne,map_one]

/-- The arithmetic ray value of the marked half-transfer is the actual reflex norm
of a uniformizer at the degree-one reflex prime. The model field's residue degree
may be arbitrary. -/
theorem halfTransfer_reflex_prime_ray {g : G} (hF : IsFrob ((intQpBar p).comap j) p g)
    (hu : ∀ w ∈ finPlacesAbove E p, w.asIdeal.ramificationIdx ℤ = 1)
    (hg : ∀ ρ : E →ₐ[ℚ] Ω, tateAction E g ρ ∈ tateMarks E ↔ ρ ∈ tateMarks E)
    (b : E →ₐ[ℚ] L) (N : ℕ) [NeZero N] (hpN : ¬p ∣ N)
    (hdeg : ((tateSplittingPrime E j).below R).asIdeal.inertiaDeg ℤ = 1) :
    let r := (tateSplittingPrime E j).below R
    tateRayProjection E N (tateHalfTransfer E g) =
      QuotientGroup.mk ((locIdele r (uniformizer r)).map (reflexFiniteNorm E b)) := by
  let r := (tateSplittingPrime E j).below R
  let a := (locIdele r (uniformizer r)).map (reflexFiniteNorm E b)
  let I := markedIdeles E j
  let S := tateMarkedPlaces E j
  have hpR : (p : 𝓞 R) ∈ r.asIdeal := by
    change _ ∈ (FinPlace.comap (algebraMap R L) (tateSplittingPrime E j)).asIdeal
    rw [FinPlace.mem_comap,map_natCast]
    exact natCast_mem_placeOfEmb _
  have hdiv : ideleDivisor E I = ideleDivisor E a := by
    have hloc {F : Type} [Field F] [NumberField F] (w : FinPlace F) :
        ideleDivisor F (locIdele w (uniformizer w)) = CMTypeNorm.primeDivisor w :=
      (exists_idele_divisor_hom (K := F)).choose_spec.2.2.1 w
    change ideleDivisor E (∏ w ∈ S, _) = ideleDivisor E _
    rw [map_prod,← reflexIdealNorm_divisor,hloc]
    simp_rw [hloc]
    apply fractionalIdeal_count_ext
    intro w
    rw [count_reflex_prime_one E j hF hu hg b hdeg]
    change count E w ((Units.coeHom _) (∏ v ∈ S, CMTypeNorm.primeDivisor v)) = _
    rw [map_prod]
    change count E w (∏ v ∈ S, (CMTypeNorm.primeDivisor v).val) = _
    rw [count_prod E w S _ (fun v _ ↦ (CMTypeNorm.primeDivisor v).ne_zero)]
    simp only [CMTypeNorm.primeDivisor,FractionalIdeal.coe_mk0,count_maximal]
    simp [S]
  have hunit : I / a ∈ idelesUnitOff (K := E) ∅ := by
    rw [← ideleDivisor_ker,MonoidHom.mem_ker,map_div,hdiv,div_self']
  rw [half_ray E j hF hu hg N hpN]
  apply QuotientGroup.eq_iff_div_mem.mpr
  apply (le_sup_right : finiteRayUnits E N ≤ principalIdele.range ⊔ _)
  change I/a ∈ finiteRayUnits E N
  intro w
  have hv := mem_idelesUnitOff.mp hunit w (Set.notMem_empty w)
  refine ⟨hv,?_⟩
  by_cases hw : w ∈ finPlacesAbove E p
  · rw [tate_local_unit E (n := N) (w.isPrime.notMem_of_isCoprime_of_mem
      (hp.out.coprime_iff_not_dvd.mpr hpN).cast ((mem_finPlacesAbove_iff hp.out).mp hw))]
    exact (Valued.v.map_sub _ _).trans (by simp [hv])
  · have hI : ideleAt w I = 1 := by
      change ideleAt w (∏ v ∈ S, _) = 1
      rw [map_prod]
      apply prod_eq_one
      intro v hv
      exact ideleAt_locIdele_of_ne (show w ≠ v from fun h ↦ hw (h.symm ▸ markedPlace_above E j hv)) _
    have ha : (ideleAt w a).val = 1 := reflex_local_away E b hpR _ (fun h ↦ hw ((mem_finPlacesAbove_iff hp.out).mpr h))
    change Valued.v ((ideleAt w (I/a)).val - 1) ≤ _
    rw [map_div,Units.val_div_eq_div_val,hI,ha,Units.val_one,_root_.div_one,sub_self,map_zero]
    exact bot_le

end New.CMType
