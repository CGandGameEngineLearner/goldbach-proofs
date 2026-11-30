import New.Congruences.FirstOrder.RitterWeissGalois
import Lib.ClassField.Global.RayClassGroup

/-!
# Galois action on the residual Ritter–Weiss coefficients

Finite congruences are preserved by transport of the normalized valuation.
At complex smoothing places, continuous ring homomorphisms commute with
the exponential. These two facts give the residual equivariance in (56).
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open GroundTheory.Global.AdeleBaseChange NumberField
open scoped NumberField.AdeleRing NumberField.LiesOver

variable {F K : Type} [Field F] [Field K] [NumberField K] [Algebra F K]

/-- Agreement of the class field theory and native finite completion maps. -/
theorem finiteCompletionMap_eq_locMap (g : K ≃ₐ[F] K) (w : FinPlace K) :
    finiteCompletionMap g.toRingEquiv w = locMap g.toRingHom (w := w) rfl := by
  let t := g.toRingEquiv
  let : Algebra K K := t.toRingHom.toAlgebra
  apply RingHom.ext
  refine (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap K (comapPrime t w)).eq ?_ ?_ ?_
  · intro x
    exact (finiteCompletionMap_algebraMap t w x).trans (locMap_algebraMap g.toRingHom rfl x).symm
  · exact GroundTheory.Global.SemiLocal.continuous_completionMap _ _
  · exact continuous_locMap _ _

/-- Galois transport on finite idèles. -/
def finiteTransport (g : K ≃ₐ[F] K) : (𝔸f K)ˣ →* (𝔸f K)ˣ := Units.map (New.adeleMap g.toRingHom).toMonoidHom

theorem finitePart_smul (g : K ≃ₐ[F] K) (x : IdeleGroup (𝓞 K) K) :
    finitePart K (g • x) = finiteTransport g (finitePart K x) := by
  apply Units.ext
  apply Subtype.ext
  funext w
  change (g • x.val).2 w = (New.adeleMap g.toRingHom x.val.2) w
  rw [smul_snd, finiteCompletionMap_eq_locMap, adeleMap_apply g.toRingHom rfl]
  rfl

theorem finiteTransport_one (x : (𝔸f K)ˣ) : finiteTransport (1 : K ≃ₐ[F] K) x = x := by
  exact Units.ext (adeleMap_id x.val)

theorem finiteTransport_mul (g h : K ≃ₐ[F] K) (x : (𝔸f K)ˣ) :
    finiteTransport (g * h) x = finiteTransport g (finiteTransport h x) :=
  Units.ext (adeleMap_adeleMap g.toRingHom h.toRingHom x.val).symm

/-- The ray conditions at finite primes in DKSW (56). -/
abbrev finiteRayConditions (B : Finset (FinPlace K)) (T : Set (FinPlace K)) :=
  idelesUnitOff (B : Set (FinPlace K)) ⊓ ⨅ w : T, (LocInt w.val).principalUnitGroup.comap (ideleAt w.val)

private theorem principal_condition_iff (w : FinPlace K) (x : (𝔸f K)ˣ) :
    ideleAt w x ∈ (LocInt w).principalUnitGroup ↔ Valued.v (x.val w - 1) < 1 :=
  Valuation.isEquiv_iff_val_lt_one.mp (Valuation.isEquiv_valuation_valuationSubring _).symm

/-- The subgroup computed by the local complexes is exactly the ray
subgroup in the native class field theory dictionary. -/
theorem finiteRayConditions_eq (B : Finset (FinPlace K)) (T : Set (FinPlace K)) :
    finiteRayConditions B T = rayIdeleSubgroup K (B : Set (FinPlace K)) T := by
  ext x
  constructor
  · rintro ⟨hoff, hT⟩
    exact ⟨fun w hw ↦ (principal_condition_iff w x).mp (Subgroup.mem_iInf.mp hT ⟨w, hw⟩),
      fun w hw ↦ mem_idelesUnitOff.mp hoff w (fun h ↦ hw (Or.inl h))⟩
  · rintro ⟨hcongr, hoff⟩
    refine ⟨mem_idelesUnitOff.mpr (fun w hw ↦ ?_), Subgroup.mem_iInf.mpr fun w ↦
      (principal_condition_iff _ _).mpr (hcongr w.val w.property)⟩
    by_cases ht : w ∈ T
    · exact valued_eq_one_of_sub_one_lt_one (hcongr w ht)
    · exact hoff w (fun h ↦ h.elim hw ht)

theorem finiteTransport_mem_residual (B : Finset (FinPlace K)) (T : Set (FinPlace K))
    (hB : ∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B)
    (hT : ∀ (g : K ≃ₐ[F] K) w, w ∈ T → g • w ∈ T)
    (g : K ≃ₐ[F] K) {x : (𝔸f K)ˣ} (hx : x ∈ residualUnits B (finiteRayConditions B T)) :
    finiteTransport g x ∈ residualUnits B (finiteRayConditions B T) := by
  obtain ⟨⟨hoff, hcongr⟩, hone⟩ := hx
  have hbelow (w : FinPlace K) : w.comap g.toRingHom = g⁻¹ • w := comapPrime_eq_inv_smul g w
  have hval (w : FinPlace K) : (finiteTransport g x).val w = locMap g.toRingHom (hbelow w) (x.val (g⁻¹ • w)) :=
    adeleMap_apply g.toRingHom (hbelow w) x.val
  refine ⟨⟨mem_idelesUnitOff.mpr ?_, Subgroup.mem_iInf.mpr ?_⟩, Subgroup.mem_iInf.mpr ?_⟩
  · intro w hw
    rw [hval, v_locMap_eq_of_surjective _ _ g.surjective]
    apply mem_idelesUnitOff.mp hoff
    exact fun h ↦ hw (by simpa using hB g _ h)
  · intro w
    have h := Subgroup.mem_iInf.mp hcongr (⟨g⁻¹ • w.val, hT _ _ w.property⟩ : T)
    apply (principal_condition_iff _ _).mpr
    rw [hval, ← map_one (locMap g.toRingHom (hbelow w.val)), ← map_sub, v_locMap_eq_of_surjective _ _ g.surjective]
    exact (principal_condition_iff _ _).mp h
  · intro w
    have h := Subgroup.mem_iInf.mp hone (⟨g⁻¹ • w.val, hB _ _ w.property⟩ : B)
    apply Units.ext
    change (finiteTransport g x).val w.val = 1
    rw [hval, show x.val (g⁻¹ • w.val) = 1 from congrArg Units.val h, map_one]

end New.OddPart.RitterWeiss.Tate
