import New.Congruences.FirstOrder.RitterWeissResidualOrbits
import New.Congruences.FirstOrder.RitterWeissUnmarkedCohomology
import New.Congruences.FirstOrder.RitterWeissSmoothingUnits
import New.Congruences.FirstOrder.RitterWeissAuxiliaryCohomology

/-! # Both positive-degree vanishings on the actual residual idèles -/

noncomputable section
set_option maxHeartbeats 300000
namespace New.OddPart.RitterWeiss.Tate
open NumberField LinearMap
open scoped NumberField.AdeleRing MonoidAlgebra Classical

abbrev cocyclesPrincipal {P U : Type} [Group P] [AddCommGroup U] (ρ : Representation ℤ P U) :=
  ∀ z : P → U, (∀ g h : P, z (g*h) = z g + ρ g (z h)) → ∃ m : U, ∀ g : P, z g = ρ g m - m

abbrev factorSetsPrincipal {P U : Type} [Group P] [AddCommGroup U] (ρ : Representation ℤ P U) :=
  ∀ u : P × P → U, (∀ g h k : P, ρ g (u (h,k)) - u (g*h,k) + u (g,h*k) - u (g,h) = 0) →
    ∃ c : P → U, ∀ g h : P, u (g,h) = ρ g (c h) - c (g*h) + c g

theorem principal_of_vanishing {P U : Type} [Group P] [AddCommGroup U] (ρ : Representation ℤ P U)
    (h : New.Selmer.H1Vanishes ℤ P ρ.asModule ∧ New.Selmer.H2Vanishes ℤ P ρ.asModule) :
    cocyclesPrincipal ρ ∧ factorSetsPrincipal ρ := by
  let e := ρ.asModuleEquiv
  constructor
  · intro z hz
    obtain ⟨m, hm⟩ := h.1 (fun g ↦ e.symm (z g)) fun g t ↦ by
      rw [hz, map_add, asModule_single_smul, LinearEquiv.apply_symm_apply]
    refine ⟨e m, fun g ↦ ?_⟩
    have he := congrArg e (hm g)
    rw [LinearEquiv.apply_symm_apply, map_sub, asModule_single_smul, LinearEquiv.apply_symm_apply] at he
    exact he
  · intro u hu
    obtain ⟨c, hc⟩ := h.2 (fun t ↦ e.symm (u t)) fun g t k ↦ by
      rw [asModule_single_smul, LinearEquiv.apply_symm_apply, ← map_sub, ← map_add, ← map_sub, hu, map_zero]
    refine ⟨fun g ↦ e (c g), fun g t ↦ ?_⟩
    have he := congrArg e (hc g t)
    rw [LinearEquiv.apply_symm_apply, map_add, map_sub, asModule_single_smul, LinearEquiv.apply_symm_apply] at he
    exact he

private theorem principal_of_bijective_nsmul {p : ℕ} [Fact p.Prime] {P U : Type} [Group P] [Fintype P] [AddCommGroup U]
    (ρ : Representation ℤ P U) (hP : IsPGroup p P) (hs : Function.Bijective (fun x : U ↦ p • x)) :
    cocyclesPrincipal ρ ∧ factorSetsPrincipal ρ := by
  apply principal_of_vanishing
  apply cohomology_of_card_bijective
  obtain ⟨n, hn⟩ := hP.exists_card_eq
  rw [← Nat.card_eq_fintype_card, hn]
  have hscale : Function.Bijective (fun x : ρ.asModule ↦ p • x) := hs
  clear hn
  induction n with
  | zero =>
    simp only [pow_zero, one_smul]
    exact Function.bijective_id
  | succ n ih =>
    rw [pow_succ]
    simpa only [mul_smul, Function.comp_def] using ih.comp hscale

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
variable (B : Finset (FinPlace K)) (T : Set (FinPlace K))
  (hB : ∀ (g : K ≃ₐ[F] K) v, v ∈ B → g • v ∈ B)
  (hT : ∀ (g : K ≃ₐ[F] K) v, v ∈ T → g • v ∈ T)
local notation "G" => K ≃ₐ[F] K
local notation "W" => residualUnits B (rayIdeleSubgroup K B T)
local notation "hW" => nativeResidual_stable B T hB hT
local notation "A" => (Finset.univ : Finset (InfinitePlace K))
local notation "D(" w ")" => MulAction.stabilizer G (Sum.inl w : RWPlace K)
local notation "uRep(" w ")" => auxiliaryUnitRep (F := F) w W hW

private theorem local_principal {p : ℕ} [Fact p.Prime] (w : FinPlace K) (Q : Subgroup D(w)) (hQ : IsPGroup p Q)
    (hp : w ∈ T → w ∉ B → (p : 𝓞 K) ∉ w.asIdeal)
    (hu : w ∉ B → w ∉ T → w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    cocyclesPrincipal (uRep(w).comp Q.subtype) ∧ factorSetsPrincipal (uRep(w).comp Q.subtype) := by
  by_cases hb : w ∈ B
  · have hs (x : auxiliaryUnitsAt w W) : x.val = 1 := by
      have he : ideleAt w (locIdele w x.val) = 1 := Subgroup.mem_iInf.mp x.property.2 ⟨w, hb⟩
      exact Units.ext ((locIdele_apply_self w x.val).symm.trans (congrArg Units.val he))
    have : Subsingleton (Additive (auxiliaryUnitsAt w W)) :=
      ⟨fun x y ↦ Additive.toMul.injective (Subtype.ext ((hs x.toMul).trans (hs y.toMul).symm))⟩
    exact ⟨fun _ _ ↦ ⟨0, fun _ ↦ Subsingleton.elim ..⟩, fun _ _ ↦ ⟨0, fun _ _ ↦ Subsingleton.elim ..⟩⟩
  by_cases ht : w ∈ T
  · let ρ : Representation ℤ Q (Additive (auxiliaryUnitsAt w W)) := uRep(w).comp Q.subtype
    let : Fintype Q := Fintype.ofFinite Q
    exact principal_of_bijective_nsmul ρ hQ (bijective_pow_residual_at_smoothing w hb ht (hp ht hb))
  exact ⟨unmarkedUnits_h1 w Q B T hB hT hb ht (hu hb ht),
    unmarkedUnits_h2 w Q B T hB hT hb ht (hu hb ht)⟩

/-- The two vanishings after restriction to any finite p-subgroup. This
accounts for all finite orbits, including smoothing places and the trivial
coordinates at B. -/
theorem residual_h1_h2 {p : ℕ} [Fact p.Prime] (P : Subgroup G) (hP : IsPGroup p P)
    (hp : ∀ w ∈ T, w ∉ B → (p : 𝓞 K) ∉ w.asIdeal)
    (hu : ∀ w ∉ B, w ∉ T → w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    RestrictionH1H2 P (residualRep (F := F) W A hW (fun _ _ _ ↦ Finset.mem_univ _)).asModule := by
  let e := residualOrbitEquiv B T hB hT
  let O := Quotient (MulAction.orbitRel G (FinPlace K))
  let M (i : O) := (Rep.ind D(i.out).subtype (Rep.of uRep(i.out))).ρ.asModule
  let : ∀ i, AddCommGroup (M i) := fun i ↦ inferInstanceAs (AddCommGroup (Rep.ind D(i.out).subtype (Rep.of uRep(i.out))).ρ.asModule)
  let : ∀ i, Module ℤ[G] (M i) := fun i ↦ inferInstanceAs (Module ℤ[G] (Rep.ind D(i.out).subtype (Rep.of uRep(i.out))).ρ.asModule)
  let : ∀ i, Module ℤ[P] (M i) := fun i ↦ restrictSubgroupModule P (M i)
  let X := (residualRep (F := F) W A hW (fun _ _ _ ↦ Finset.mem_univ _)).asModule
  let : Module ℤ[P] X := restrictSubgroupModule P X
  let eP := restrictSubgroupLinearEquiv P e
  let iso : X ≃ₗ[ℤ[P]] (∀ i : O, M i) :=
    { toFun := eP, invFun := eP.symm, left_inv := eP.symm_apply_apply,
      right_inv := eP.apply_symm_apply, map_add' := eP.map_add, map_smul' := eP.map_smul }
  have atOrbit (w : FinPlace K) (r : G) := local_principal B T hB hT w (conjImageInS D(w) P r)
    ((hP.to_subgroup (conjSubgroup D(w) P r)).of_injective (conjMulEquiv D(w) P r).symm.toMonoidHom
      (conjMulEquiv D(w) P r).symm.injective) (hp w) (hu w)
  exact ⟨h1Vanishes_of_linearEquiv iso.symm (h1Vanishes_pi fun i : O ↦
      h1Vanishes_ind D(i.out) P uRep(i.out) fun r ↦ (atOrbit i.out r).1),
    h2Vanishes_of_linearEquiv iso.symm (h2Vanishes_pi fun i : O ↦
      h2Vanishes_ind D(i.out) P uRep(i.out) fun r ↦ (atOrbit i.out r).2)⟩

end New.OddPart.RitterWeiss.Tate
