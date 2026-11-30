import New.Derivatives.Vacuum.MarkedChartConstruction

/-! # Normalizing the tame presentation on the primitive vacuum -/

noncomputable section
namespace New.MarkedFrame

open CategoryTheory AlgebraicGeometry NumberField Variety Space IsLocalRing
open scoped MonoidalCategory

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]
variable {X : Type} [FinComplexSpace X] {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A]
    (U : Uniformisation A X) {ι : Type} [Finite ι] {N : LineBundle A.left ι}
    {B : ThetaTori.LatticeForm U.lattice} [IsPosRiemann B] {χ : X → ℂ} {θ : X → ι → ℂ}
    {F : X → ℂ} {m : ℕ}

private theorem norm_origin_unit {v : (embValRing (p := p))} (h : IsUnit v) : ‖ιₚ (v : ℂ)‖ = 1 := by
  let f : (embValRing (p := p)) →+* valRingCp p := (ιₚ.comp (embValRing (p := p)).subtype).codRestrict _ fun x ↦ x.property
  exact isUnit_integer_iff_norm_eq_one.mp (h.map f)

/-- Nonvanishing on the special-fibre orbit gives a unit coordinate for one
integral translate. Reading that translate on the generic origin bounds the
normalized frame there by a torsion value of the physical section. -/
theorem exists_primitive_theta_presentation
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N B χ θ)
    (hm : IsUnit (m : (embValRing (p := p)))) (hm0 : m ≠ 0)
    (htors : ∀ (a : X), a ∈ RealComplexForm.dualLattice (L := U.lattice) B → (m • a : X) ∈ (U.lattice : Submodule ℤ X))
    (hlift : ∀ (a : X), a ∈ RealComplexForm.dualLattice (L := U.lattice) B → ∃ T : Module.End (embValRing (p := p)) (N.H0 (embValRing (p := p))), IsTranslationLift N (U.expMap a) T)
    (hχ : ∀ (l : X), l ∈ (U.lattice : Submodule ℤ X) → IsOfFinOrder (χ l))
    (hF : F ∈ B.thetaSpace (L := U.lattice) χ) (hF₀ : F ≠ 0)
    (hbound : ∀ (a : X), a ∈ RealComplexForm.dualLattice (L := U.lattice) B → ‖ιₚ (B.thetaShift a F 0)‖ ≤ 1) :
    ∃ θ' : X → ι → ℂ, ∃ H' : HasThetaCoords U.lattice (atGeneric U.expMap) N B χ θ',
      F ∈ LinearMap.range (thetaEval H') ∧
      ∀ i, LandsIn (U.expMap 0).left (N.opens i) → ‖ιₚ (θ' 0 i)‖ ≤ 1 := by
  obtain ⟨c,hc,r,hread,horbit⟩ := exists_sections_of_translation_stable U H hm
    htors (N := ⊤) (fun a ha ↦ (hlift a ha).imp fun T hT ↦ ⟨hT,by simp⟩)
    (fun _ ↦ trivial) (f := fun _ : Unit ↦ F) (fun _ ↦ hF) () hF₀
  let s : N.H0 (embValRing (p := p)) := (r ()).val
  let θ' (z : X) (j : ι) := c⁻¹ * θ z j
  let H' : HasThetaCoords U.lattice (atGeneric U.expMap) N B χ θ' :=
    ⟨H.isLinearSystem, H.isAppellHumbert, fun j ↦ (B.thetaSpace χ).smul_mem c⁻¹ (H.mem_thetaSpace j),
      fun z ↦ (H.hasFieldCoords z).smul (inv_ne_zero hc).isUnit⟩
  have hs : thetaEval H' s = F := by
    apply (thetaEval_eq_iff H' s F).mpr
    intro j z hz
    have hθ : θ z j ≠ 0 := (mul_ne_zero_iff.mp hz).2
    rw [show s.val j _ _ = _ from hread () j z hθ]
    dsimp only [θ']
    field_simp
  refine ⟨θ',H',⟨s,hs⟩,?_⟩
  intro i hi
  let t := (U.expMap 0).left
  let t₀ := specMap (residue (embValRing (p := p))) ≫ t
  have hit : LandsIn t₀ (N.opens i) := hi.comp _
  obtain ⟨a,ha,_,j,hj⟩ := horbit (ResidueField (embValRing (p := p))) t₀
  let tr := (translation (U.expMap a)).left
  have hsj : s.val j ⟨ResidueField (embValRing (p := p))⟩ (t₀ ≫ tr) ≠ 0 := hj
  have hopen : LandsIn (t₀ ≫ tr) (N.opens j) := by
    by_contra hz
    exact hsj (s.prop.2 _ _ _ hz)
  obtain ⟨T,hT⟩ := hlift a ha
  obtain ⟨d,hd⟩ := exists_thetaEval_eq_unit_smul_thetaShift H' a hm0 (htors _ ha) (hχ _ (htors _ ha)) hT
  obtain ⟨w,hw,hte⟩ := hT
  have hwopen : LandsIn t₀ ((N.mul (N.pull tr).inv).opens (i,j)) :=
    landsIn_inf.mpr ⟨hit,landsIn_preimage.mpr hopen⟩
  have hr := hte s i j _ t₀ hit hopen
  have hn : (T s).val i ⟨ResidueField (embValRing (p := p))⟩ t₀ ≠ 0 :=
    hr ▸ mul_ne_zero ((hw.2 (i,j) _ t₀ hwopen).ne_zero) hsj
  let v : (embValRing (p := p)) := (T s).val i (CommRingCat.of (embValRing (p := p))) t
  have hv : IsUnit v := by
    by_contra h
    apply hn
    exact ((T s).prop.1.1 i (CommRingCat.ofHom (residue (embValRing (p := p)))) t hi).trans ((residue_eq_zero_iff v).mpr h)
  have hvc := (T s).prop.1.1 i (CommRingCat.ofHom (embValRing (p := p)).subtype) t hi
  have hzero : θ' 0 i ≠ 0 := ((H'.hasFieldCoords 0 i).1.mp (hi.comp _)).ne_zero
  have heq := (thetaEval_eq_iff H' (T s) _).mp (hd s) i 0 hzero
  rw [hs] at heq
  have hgen : (T s).val i _ (atGeneric U.expMap 0) = (v : ℂ) := hvc
  rw [hgen] at heq
  have hmul := (eq_div_iff hzero).mp heq
  change (v : ℂ) * θ' 0 i = (d : (embValRing (p := p))) * B.thetaShift a F 0 at hmul
  have hnorm := congrArg (fun z : ℂ ↦ ‖ιₚ z‖) hmul
  simp only [map_mul, norm_mul, norm_origin_unit hv, norm_origin_unit d.isUnit, one_mul] at hnorm
  exact hnorm.le.trans (hbound a ha)

end New.MarkedFrame

namespace New.Parameters

open CategoryTheory AlgebraicGeometry NumberField Space Variety MarkedFrame ERH.VacuumDescent
open scoped MonoidalCategory

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A]
    {U : Uniformisation A (P.Φ s × Unit → ℂ)} {κ ι : Type} [Finite ι]
    {L : LineBundle A.left κ} {N : LineBundle A.left ι}
    {q : ℕ} {χ : (P.Φ s × Unit → ℂ) → ℂ} {θ : (P.Φ s × Unit → ℂ) → ι → ℂ}

set_option maxHeartbeats 300000 in
/-- Normalize a tame presentation of the norm-form line so that the actual
vacuum is integral and every frame containing the integral identity has bounded
value there. Only the characteristic on the period lattice is needed. -/
theorem exists_primitive_vacuum_presentation
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (hΛ : U.lattice = realLattice (P.E s) Unit) (hq : q ≠ 0) (hqO : IsUnit (q : embValRing (p := p)))
    (hpull : N.picClass = (L.pull (q • 𝟙 A).left).picClass) (hpar : L.picClass.ParallelogramLaw)
    (hχ : ∀ γ ∈ idealLattice (P.E s) Unit,
      χ (realImage γ) = (stdLattice.semichar (finiteImage (q • γ)))⁻¹)
    (hVac : P.HasIntegralVacuum) :
    ∃ θ' : (P.Φ s × Unit → ℂ) → ι → ℂ, ∃ H' : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ',
      (fun z ↦ entireTheta (intVacuum (stdSpace (P.E s) Unit)) (q • z)) ∈ LinearMap.range (thetaEval H') ∧
      ∀ i, LandsIn (U.expMap 0).left (N.opens i) → ‖ιₚ (θ' 0 i)‖ ≤ 1 := by
  let W := stdSpace (P.E s) Unit
  let F := entireTheta (intVacuum W)
  let B : ThetaTori.LatticeForm U.lattice := pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)
  have hBr : B = q ^ 2 • fockForm _ := pullForm_nsmul_id_eq (U := U) _ _
  let _ : IsPosRiemann B := hBr ▸ (isPosRiemann_fockForm (X := P.Φ s × Unit)).nsmul (pow_ne_zero _ hq)
  have hl := dualLattice_lifts_of_pull hpull hΛ hpar
  have hv : F = P.vacuumScale s • W.entireTheta W.vacElem := by
    dsimp only [F]
    rw [intVacuum, Fintype.card_unique, pow_one, ← W.entireThetaHom_apply, map_smul, W.entireThetaHom_apply]
  have hF := isThetaFunction_iff_ahMultiplier.mp (W.isThetaFunction_iff.mpr ⟨_,hv.symm⟩)
  apply exists_primitive_theta_presentation U (B := B) H
    (m := q ^ 2) (by simpa using hqO.pow 2) (pow_ne_zero _ hq)
    (fun a ha ↦ (hl a ha).1) (fun a ha ↦ (hl a ha).2)
  · intro l hl'
    obtain ⟨γ,hγ,rfl⟩ := mem_realLattice.mp (hΛ ▸ hl')
    rw [hχ _ hγ]
    obtain ⟨m,hm,heq⟩ := (stdLattice.isOfFinOrder_semichar (finiteImage (q • γ))).exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,by rw [inv_pow,heq,inv_one]⟩
  · refine ⟨hF.1.comp (show Differentiable ℂ (fun z : P.Φ s × Unit → ℂ ↦ q • z) by fun_prop), ?_⟩
    intro l hl' z
    obtain ⟨γ,hγ,rfl⟩ := mem_realLattice.mp (hΛ ▸ hl')
    have hr : realImage (q • γ) = q • realImage γ := map_nsmul realImageHom _ _
    change F (q • (z + realImage γ)) = χ (realImage γ) * Complex.exp
      (fockForm _ (q • realImage γ) (q • z) + fockForm _ (q • realImage γ) (q • realImage γ) / 2) * F (q • z)
    rw [smul_add, ← hr, hχ _ hγ]
    exact hF.2 (q • γ) ((idealLattice _ _).nsmul_mem hγ q) (q • z)
  · intro hz
    have hn : F ≠ 0 := hv ▸ smul_ne_zero (P.vacuumScale_ne_zero s) W.entireTheta_vacElem_ne_zero
    apply hn
    funext z
    have hz' : F (q • ((q : ℂ)⁻¹ • z)) = 0 := congrFun hz _
    rwa [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.mpr hq)] at hz'
  · intro a ha
    obtain ⟨γ,_,hγ⟩ := mem_realLattice.mp (hΛ ▸ (hl a ha).1)
    let β := (q : P.E s)⁻¹ • γ
    have hb : realImage β = q • a := by
      have hβ : q • β = γ := by
        change q • ((q : P.E s)⁻¹ • γ) = γ
        rw [← Nat.cast_smul_eq_nsmul (P.E s), smul_inv_smul₀ (Nat.cast_ne_zero.mpr hq)]
      have hh : q • realImage β = q • (q • a) := by
        calc
          q • realImage β = realImage (q • β) := (map_nsmul (realImageHom (E := P.E s) (n := Unit)) q β).symm
          _ = q ^ 2 • a := by rw [hβ]; exact hγ
          _ = q • (q • a) := by rw [sq, mul_smul]
      rw [← Nat.cast_smul_eq_nsmul ℂ q (realImage β), ← Nat.cast_smul_eq_nsmul ℂ q (q • a)] at hh
      simpa only [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hq : (q : ℂ) ≠ 0)] using congrArg ((q : ℂ)⁻¹ • ·) hh
    have ht := (isVacuumScale_vacuumScale hVac s).torsion_readings p β
    rw [← hv] at ht
    change ‖ιₚ (B.thetaShift a (fun z ↦ F (q • z)) 0)‖ ≤ 1
    have heq : B.thetaShift a (fun z ↦ F (q • z)) 0 = ratShift β F 0 := by
      change Complex.exp (-(fockForm _ (q • a) (q • (0 : P.Φ s × Unit → ℂ)) +
        fockForm _ (q • a) (q • a) / 2)) * F (q • (0 + a)) =
        Complex.exp (-(fockForm _ (realImage β) 0 + fockForm _ (realImage β) (realImage β) / 2)) *
          F (0 + realImage β)
      rw [hb, smul_zero, zero_add, zero_add]
    rw [heq]
    exact ht

end New.Parameters
