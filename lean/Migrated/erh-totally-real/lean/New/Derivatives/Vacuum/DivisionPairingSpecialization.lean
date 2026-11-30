import New.Derivatives.Vacuum.DivisionLatticeMarking
import Lib.General.Geometry.SmoothResidueLift

/-! # Specialization of the theta commutator on the primitive generator -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField New Module
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

open New.Variety

/-- The commutator of two translations on a fibre is determined on one nonzero
specialized integral section. The integral relation is only needed on that section. -/
theorem translation_commutator_of_specialization
    {R k : Type} [CommRing R] [Field k] (φ : R →+* k)
    {A : Over (Spec (CommRingCat.of R))} [AddObj A] [ModuleObj ℤ A]
    {B : Over (Spec (CommRingCat.of k))} [IsAbelianScheme B] (hB : HasConstFunctions B.hom)
    {f : B.left ⟶ A.left} {I J : Type} {L : New.LineBundle A.left I} {M : New.LineBundle B.left J}
    (P : L.H0 R →ₛₗ[φ] M.H0 k) (hP : IsSectionLift M L f P)
    {x y : 𝟙_ _ ⟶ A} {x' y' : 𝟙_ _ ⟶ B}
    (hx : (New.translation x').left ≫ f = f ≫ (New.translation x).left)
    (hy : (New.translation y').left ≫ f = f ≫ (New.translation y).left)
    {T U : End R (L.H0 R)} (hT : IsTranslationLift L x T) (hU : IsTranslationLift L y U)
    {c : R} {s : L.H0 R} (hs : P s ≠ 0) (hcomm : T (U s) = c • U (T s))
    {T' U' : End k (M.H0 k)} (hT' : IsTranslationLift M x' T') (hU' : IsTranslationLift M y' U') :
    ∀ v, T' (U' v) = φ c • U' (T' v) := by
  have ht := hT'.comp hP
  have hu := hU'.comp hP
  rw [hx] at ht
  rw [hy] at hu
  obtain ⟨a, ha⟩ := ht.exists_eq_smul hB (hP.comp hT)
  obtain ⟨b, hb⟩ := hu.exists_eq_smul hB (hP.comp hU)
  have left := hT'.mul hU'
  rw [add_comm x' y'] at left
  obtain ⟨d, hd⟩ := left.exists_eq_smul hB (hU'.mul hT')
  have scaled : T' (U' (P s)) = φ c • U' (T' (P s)) := by
    change ∀ z, T' (P z) = a • P (T z) at ha
    change ∀ z, U' (P z) = b • P (U z) at hb
    rw [hb, map_smul, ha, hcomm, map_smulₛₗ, ha, map_smul, hb]
    module
  have hn : U' (T' (P s)) ≠ 0 := by
    simpa [map_eq_zero_iff _ hU'.injective, map_eq_zero_iff _ hT'.injective] using hs
  have eq : d = φ c := smul_left_injective k hn ((hd (P s)).symm.trans scaled)
  intro v
  rw [← eq]
  exact hd v


variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    (σ : K →+* ℂ) (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
local notation "Oᵥ" => embValRing (p := p)
local notation "κ" => IsLocalRing.ResidueField Oᵥ

/-- Base change of the integral group to the valuation ring of the chosen reading. -/
abbrev arcGroup := (Over.pullback (integralBase σ p)).obj M.group

/-- Projection from the valuation-ring model to the original model. -/
abbrev arcProjection : (arcGroup σ M p).left ⟶ M.X := pullback.fst M.group.hom (integralBase σ p)

/-- The line whose sections specialize to the powered geometric line. -/
abbrev arcPower (N : ℕ) := (M.line.pull (arcProjection σ M p)).pow N

private abbrev rmap := specMap (IsLocalRing.residue Oᵥ)

private def fibreToArc : (Over.map (rmap p)).obj (specialFibre σ M p) ⟶ arcGroup σ M p :=
  Over.homMk (pullback.lift (fibreMap σ M p) ((specialFibre σ M p).hom ≫ rmap p)
    (by rw [Category.assoc]; exact ((Over.mapPullbackAdj (residueBase σ p)).counit.app M.group).w))
    (by simp [arcGroup])

private theorem fibreToArc_projection :
    (fibreToArc σ M p).left ≫ arcProjection σ M p = fibreMap σ M p := pullback.lift_fst ..

private theorem fibreToArc_linear {U : Over (Spec (CommRingCat.of κ))} (x y : U ⟶ specialFibre σ M p) :
    (Over.map (rmap p)).map (x + y) ≫ fibreToArc σ M p =
      (Over.map (rmap p)).map x ≫ fibreToArc σ M p + (Over.map (rmap p)).map y ≫ fibreToArc σ M p := by
  let h := Variety.isGroupBaseChange_counit (O := ℤ) (A := M.group) (integralBase σ p)
  let h' := Variety.isGroupBaseChange_counit (O := ℤ) (A := M.group) (residueBase σ p)
  apply h.pointEquiv.injective
  rw [map_add]
  have e (v : U ⟶ specialFibre σ M p) :
      (h.pointEquiv ((Over.map (rmap p)).map v ≫ fibreToArc σ M p)).left = (h'.pointEquiv v).left := by
    change (v.left ≫ (fibreToArc σ M p).left) ≫ arcProjection σ M p = v.left ≫ fibreMap σ M p
    rw [Category.assoc, fibreToArc_projection]
  let assoc : (Over.map (integralBase σ p)).obj ((Over.map (rmap p)).obj U) ⟶
      (Over.map (residueBase σ p)).obj U := Over.homMk (𝟙 _) (by simp [residueBase, rmap])
  have ee (v : U ⟶ specialFibre σ M p) :
      h.pointEquiv ((Over.map (rmap p)).map v ≫ fibreToArc σ M p) =
        assoc ≫ h'.pointEquiv v := by
    apply Over.OverMorphism.ext
    simpa [assoc] using e v
  rw [ee, ee, ee, map_add, comp_add]

variable {σ M p} {N : ℕ} {S : M.chart → PointFn M.X}
    {F : (InfinitePlace E × Unit → ℂ) → ℂ} {D : M.TorsionCharts σ F S}

/-- A division label gives a section of the valuation-ring model of the abelian variety. -/
def TorsionCharts.DivisionPoint.arcSection (t : D.DivisionPoint p N) : 𝟙_ _ ⟶ arcGroup σ M p :=
  (Variety.isGroupBaseChange_counit (O := ℤ) (A := M.group) (integralBase σ p)).pointEquiv.symm
    (Over.homMk t.lift (by
      change t.lift ≫ M.group.hom = 𝟙 _ ≫ integralBase σ p
      rw [Category.id_comp]
      exact t.integralPoint.w))

/-- The arc section projects to the original integral lift of the division label. -/
theorem TorsionCharts.DivisionPoint.arcSection_projection (t : D.DivisionPoint p N) :
    t.arcSection.left ≫ arcProjection σ M p = t.lift := by
  let H := Variety.isGroupBaseChange_counit (O := ℤ) (A := M.group) (integralBase σ p)
  have h : H.pointEquiv t.arcSection = _ := H.pointEquiv.apply_symm_apply _
  exact congrArg Over.Hom.left h

open TorsionCharts.DivisionPoint

private theorem divisionPoint_fibreToArc (t : D.DivisionPoint p N) :
    (Over.map (rmap p)).map t.reduction ≫ fibreToArc σ M p =
      CartesianMonoidalCategory.toUnit ((Over.map (rmap p)).obj (𝟙_ _)) ≫ t.arcSection := by
  let h := Variety.isGroupBaseChange_counit (O := ℤ) (A := M.group) (integralBase σ p)
  apply h.pointEquiv.injective
  apply Over.OverMorphism.ext
  change (t.reduction.left ≫ (fibreToArc σ M p).left) ≫ arcProjection σ M p = (_ ≫ t.arcSection.left) ≫ arcProjection σ M p
  rw [Category.assoc, Category.assoc, arcSection_projection, fibreToArc_projection, t.reduction_fibreMap]
  rfl

private theorem translation_fibreToArc (t : D.DivisionPoint p N) :
    (New.translation t.reduction).left ≫ (fibreToArc σ M p).left =
      (fibreToArc σ M p).left ≫ (New.translation t.arcSection).left := by
  let f := fibreToArc σ M p
  have red := divisionPoint_fibreToArc t
  have action : (Over.map (rmap p)).map (New.translation t.reduction) ≫ f = f ≫ New.translation t.arcSection := by
    unfold New.translation
    rw [fibreToArc_linear, comp_add, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
      CategoryTheory.Functor.map_comp, Category.assoc, red]
    congr 1
    simp
  exact congrArg (fun v ↦ v.left) action


private theorem power_pull_eq :
    fibrePower σ M p N = (arcPower σ M p N).pull (fibreToArc σ M p).left := by
  simp only [arcPower, fibrePower, New.LineBundle.pow, New.LineBundle.pull_pi,
    ← New.LineBundle.pull_comp, fibreToArc_projection]

/-- The tensor power of the actual section over the valuation ring. -/
def arcPowerSection (hS : M.line.IsSection S) :
    (arcPower σ M p N).H0 Oᵥ :=
  productOfPullbacks (A := arcGroup σ M p) M.line (fun _ ↦ arcProjection σ M p) hS

/-- Specialization of integral sections of the actual tensor power to its closed fibre. -/
def specializePower :
    (arcPower σ M p N).H0 Oᵥ →ₛₗ[IsLocalRing.residue Oᵥ] (fibrePower σ M p N).H0 κ :=
  pullSections (IsLocalRing.residue Oᵥ) (fibreToArc σ M p).w power_pull_eq

/-- The residue of an arbitrary integral power section at a division point
is the reduction of its coefficient on the same integral chart. -/
theorem TorsionCharts.DivisionPoint.specializePower_value (t : D.DivisionPoint p N) (x : (arcPower σ M p N).H0 Oᵥ) :
    (specializePower x).val (fun _ ↦ t.chart) (.of κ) t.reduction.left =
      IsLocalRing.residue Oᵥ (x.val (fun _ ↦ t.chart) (.of Oᵥ) t.arcSection.left) := by
  have land : LandsIn t.arcSection.left ((arcPower σ M p N).opens (fun _ ↦ t.chart)) :=
    (landsIn_iInf _).mpr fun _ ↦ landsIn_preimage.mpr (t.arcSection_projection ▸ t.lands)
  have eq := congrArg Over.Hom.left (divisionPoint_fibreToArc t)
  change t.reduction.left ≫ (fibreToArc σ M p).left = rmap p ≫ t.arcSection.left at eq
  change x.val _ _ (t.reduction.left ≫ (fibreToArc σ M p).left) = _
  rw [eq]
  exact (x.prop.1.1 _ (CommRingCat.ofHom (IsLocalRing.residue Oᵥ)) t.arcSection.left land)

theorem specializePower_section (hS : M.line.IsSection S) :
    specializePower (arcPowerSection (σ := σ) (p := p) (N := N) hS) = reducedPowerSection (σ := σ) (p := p) (N := N) hS := by
  classical
  apply H0_ext
  intro i _ _ B x hx
  have hland : LandsIn (x ≫ (fibreToArc σ M p).left) ((arcPower σ M p N).opens i) := by
    change LandsIn x (((arcPower σ M p N).pull (fibreToArc σ M p).left).opens i)
    rwa [← power_pull_eq]
  change (if LandsIn (x ≫ (fibreToArc σ M p).left) ((arcPower σ M p N).opens i) then _ else _) = _
  change LandsIn x (⨅ a : Fin N, fibreMap σ M p ⁻¹ᵁ M.line.opens (i a)) at hx
  simp [hland, reducedPowerSection, productOfPullbacks, Category.assoc, fibreToArc_projection, hx]

private theorem nsmul_arcSection (t : D.DivisionPoint p N) : N • t.arcSection = 0 := by
  let H := Variety.isGroupBaseChange_counit (O := ℤ) (A := M.group) (integralBase σ p)
  apply H.pointEquiv.injective
  rw [map_nsmul, map_zero]
  have hm : H.pointEquiv t.arcSection ≫ (N • 𝟙 M.group) = N • H.pointEquiv t.arcSection := by
    rw [comp_nsmul, Category.comp_id]
  rw [← hm]
  apply Over.OverMorphism.ext
  change (t.arcSection.left ≫ arcProjection σ M p) ≫ M.multiple N = _
  rw [arcSection_projection, t.killed]
  rfl

/-- The integral division point lifts to a translation of the tensor power over the
valuation ring, by the same parallelogram law used on the special fibre. -/
theorem TorsionCharts.DivisionPoint.exists_arcTranslationLift (t : D.DivisionPoint p N)
    (hc : Pic.ParallelogramLaw (A := M.group) M.line.picClass) :
    ∃ T : End Oᵥ ((arcPower σ M p N).H0 Oᵥ), IsTranslationLift (arcPower σ M p N) t.arcSection T := by
  have h := parallelogram_baseChange (integralBase σ p) M.line hc
  apply (exists_isTranslationLift_iff (A := arcGroup σ M p)).2
  simp [arcPower, h.nsmul_pairing_eq_pairing_nsmul, ← comp_nsmul, nsmul_arcSection, Pic.pairing.eq_1]

/-- Translation by an integral division point preserves the space of lifted sections,
even if specialization to the complete space of residue sections is not surjective. -/
theorem TorsionCharts.DivisionPoint.maps_specializePower_range (t : D.DivisionPoint p N)
    (hc : Pic.ParallelogramLaw (A := M.group) M.line.picClass)
    {T : End κ ((fibrePower σ M p N).H0 κ)}
    (hT : IsTranslationLift (fibrePower σ M p N) t.reduction T)
    (w : (specializePower (σ := σ) (M := M) (p := p) (N := N)).range) :
    T w ∈ (specializePower (σ := σ) (M := M) (p := p) (N := N)).range := by
  let r := specializePower (σ := σ) (M := M) (p := p) (N := N)
  have hr : IsSectionLift (fibrePower σ M p N) (arcPower σ M p N) (fibreToArc σ M p).left r :=
    isSectionLift_pullSections (IsLocalRing.residue Oᵥ) (fibreToArc σ M p).w power_pull_eq
  obtain ⟨U, hU⟩ := t.exists_arcTranslationLift hc
  have comp := hT.comp hr
  rw [translation_fibreToArc t] at comp
  obtain ⟨c, eq⟩ := comp.exists_eq_smul
    (hasConstFunctions_of_isPullback (A := specialFibre σ M p) (IsPullback.id_horiz _)) (hr.comp hU)
  obtain ⟨v, hv⟩ := w.property
  change T w.val ∈ r.range
  rw [← hv, show T (r v) = c • r (U v) from eq v]
  exact r.range.smul_mem c ⟨U v, rfl⟩

/-- A commutator test on the one primitive integral tensor-power section yields the
signed commutator for all reduced sections and all choices of lifts on the actual fibre. -/
theorem TorsionCharts.commutator_of_arcSection (D : M.TorsionCharts σ F S)
    (hS : M.line.IsSection S) (hc : Pic.ParallelogramLaw (A := M.group) M.line.picClass)
    (hN : 2 ≤ N) (hv : reducedPowerSection (σ := σ) (p := p) (N := 1) hS ≠ 0)
    (comm : ∀ (t u : D.DivisionPoint p N) (T U : End Oᵥ ((arcPower σ M p N).H0 Oᵥ)),
      IsTranslationLift (arcPower σ M p N) t.arcSection T →
      IsTranslationLift (arcPower σ M p N) u.arcSection U →
      T (U (arcPowerSection hS)) = integralRatPhase ((N : E) • t.label) u.label • U (T (arcPowerSection hS))) :
    ∀ (t u : D.DivisionPoint p N) (T U : End κ ((fibrePower σ M p N).H0 κ)),
      IsTranslationLift (fibrePower σ M p N) t.reduction T →
      IsTranslationLift (fibrePower σ M p N) u.reduction U →
      ∀ v, T (U v) = residueRatPhase ((N : E) • t.label) u.label • U (T v) := by
  obtain ⟨x, i, hi, hval⟩ := (fibre_tests_of_nonzero_reduction hS hc hN hv).1
  have hne := reducedPowerSection_ne_zero (N := N) hS hi hval
  intro t u T U hT hU
  obtain ⟨T₀, hT₀⟩ := t.exists_arcTranslationLift hc
  obtain ⟨U₀, hU₀⟩ := u.exists_arcTranslationLift hc
  have hP : IsSectionLift (fibrePower σ M p N) (arcPower σ M p N) (fibreToArc σ M p).left specializePower :=
    isSectionLift_pullSections (IsLocalRing.residue Oᵥ) (fibreToArc σ M p).w power_pull_eq
  have hconst := hasConstFunctions_of_isPullback (A := specialFibre σ M p) (IsPullback.id_horiz _)
  exact translation_commutator_of_specialization (IsLocalRing.residue Oᵥ) hconst specializePower hP
    (translation_fibreToArc t) (translation_fibreToArc u) hT₀ hU₀
    ((specializePower_section hS).trans_ne hne) (comm t u T₀ U₀ hT₀ hU₀) hT hU

/-- A commutator test on the one primitive integral tensor-power section yields the
signed commutator for all reduced sections and all choices of lifts on the actual fibre. -/
theorem TorsionCharts.principalWeilComparison_of_arcSection (D : M.TorsionCharts σ F S)
    (hS : M.line.IsSection S) (hc : Pic.ParallelogramLaw (A := M.group) M.line.picClass)
    (hN : 2 ≤ N) (hv : reducedPowerSection (σ := σ) (p := p) (N := 1) hS ≠ 0)
    [FiniteDimensional κ ((fibrePower σ M p N).H0 κ)]
    (size : finrank κ ((fibrePower σ M p N).H0 κ) ≤ N ^ Fintype.card (InfinitePlace E × Unit))
    (comm : ∀ (t u : D.DivisionPoint p N) (T U : End Oᵥ ((arcPower σ M p N).H0 Oᵥ)),
      IsTranslationLift (arcPower σ M p N) t.arcSection T →
      IsTranslationLift (arcPower σ M p N) u.arcSection U →
      T (U (arcPowerSection hS)) = integralRatPhase ((N : E) • t.label) u.label • U (T (arcPowerSection hS))) :
    D.PrincipalWeilComparison p N :=
  ⟨inferInstance, size, D.commutator_of_arcSection hS hc hN hv comm⟩


/-- At each point of the geometric special fibre a section over the valuation ring
has a nonzero reduction. Both the translating point and the requested point lift
along the smooth group. -/
theorem exists_liftable_at_point_of_nonzero_reduction (o : 𝟙_ _ ⟶ specialFibre σ M p) (hS : M.line.IsSection S)
    (par : Pic.ParallelogramLaw (A := M.group) M.line.picClass) (hN : 2 ≤ N)
    (hv : reducedPowerSection (σ := σ) (M := M) (p := p) (N := 1) hS ≠ 0) :
    ∃ i, LandsIn o.left ((fibrePower σ M p N).opens i) ∧
      ∃ w : (arcPower σ M p N).H0 Oᵥ, (specializePower w).val i _ o.left ≠ 0 := by
  classical
  let : IsAbsIntegrallyClosed Oᵥ := IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ
  let : IsAlgClosed κ := (IsAbsIntegrallyClosed.of_surjective
    (IsLocalRing.residue_surjective (R := Oᵥ))).isAlgClosed
  let A := arcGroup σ M p
  let B := specialFibre σ M p
  let f := (fibreToArc σ M p).left
  let red := rmap p
  let L := M.line.pull (arcProjection σ M p)
  let L' := M.line.pull (fibreMap σ M p)
  let D := (Over.map red).obj (𝟙_ (Over (Spec (CommRingCat.of κ))))
  let j : (𝟙_ _ ⟶ B) →+ (D ⟶ A) := AddMonoidHom.mk'
    (fun v ↦ (Over.map red).map v ≫ fibreToArc σ M p) (fibreToArc_linear σ M p)
  let q : (𝟙_ _ ⟶ A) →+ (D ⟶ A) := AddMonoidHom.mk'
    (fun v ↦ CartesianMonoidalCategory.toUnit D ≫ v) (fun v w ↦ comp_add ..)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  obtain ⟨x, i, hx, hsx⟩ := (fibre_tests_of_nonzero_reduction hS par hN hv).1
  obtain ⟨a, ha, hsa, hma, hsma⟩ := exists_translated_opposite_nonzero L' o (hS.pull (fibreMap σ M p))
    (landsIn_preimage.mpr hx) hsx (by omega : m ≠ 0)
  have lift (a : 𝟙_ _ ⟶ B) : ∃ b : 𝟙_ _ ⟶ A, q b = j a := by
    obtain ⟨b₀, hb₀, hbπ⟩ := exists_smoothPoint_lift A.hom (IsLocalRing.residue Oᵥ)
      IsLocalRing.residue_surjective (a.left ≫ f) (𝟙 _) (by
        rw [Category.assoc, (fibreToArc σ M p).w]
        change a.left ≫ B.hom ≫ red = red ≫ 𝟙 _
        rw [← Category.assoc, a.w, Over.tensorUnit_hom]
        exact (Category.id_comp red).trans (Category.comp_id red).symm)
    let b : 𝟙_ _ ⟶ A := Over.homMk b₀ hbπ
    exact ⟨b, Over.OverMorphism.ext hb₀⟩
  obtain ⟨u, hu⟩ := lift o
  obtain ⟨b, lifted⟩ := lift a
  have opp : q (-(m • b)) = j (-(m • a)) := by rw [map_neg, map_nsmul, lifted, map_neg, map_nsmul]
  have transfer {y : 𝟙_ _ ⟶ B} {z : 𝟙_ _ ⟶ A} (eq : q z = j y) (hy : LandsIn y.left (L'.opens i))
      (hne : S i _ (y.left ≫ fibreMap σ M p) ≠ 0) :
      LandsIn z.left (L.opens i) ∧ IsUnit (S i _ (z.left ≫ arcProjection σ M p)) := by
    have pr : red ≫ z.left = y.left ≫ f := congrArg Over.Hom.left eq
    have proj : red ≫ z.left ≫ arcProjection σ M p = y.left ≫ fibreMap σ M p := by
      rw [← Category.assoc, pr, Category.assoc, fibreToArc_projection]
    have hres : LandsIn (red ≫ z.left) (L.opens i) :=
      landsIn_preimage.mpr (by rw [Category.assoc, proj]; exact landsIn_preimage.mp hy)
    have closed : red (IsLocalRing.closedPoint κ) = IsLocalRing.closedPoint Oᵥ :=
      IsLocalRing.comap_closedPoint (IsLocalRing.residue Oᵥ)
    have hz : LandsIn z.left (L.opens i) := landsIn_iff_mem.mpr
      (closed ▸ (landsIn_iff_mem.mp hres : z.left (red (IsLocalRing.closedPoint κ)) ∈ L.opens i))
    refine ⟨hz, (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_⟩
    exact (hS.1 i (CommRingCat.ofHom (IsLocalRing.residue Oᵥ)) _ (landsIn_preimage.mp hz)).symm.trans_ne (proj ▸ hne)
  obtain ⟨hb, hsb⟩ := transfer (show q (b + u) = j (a + o) by rw [map_add, map_add, hu, lifted]) ha hsa
  obtain ⟨hmb, hsmb⟩ := transfer (show q (-(m • b) + u) = j (-(m • a) + o) by rw [map_add, map_add, hu, opp]) hma hsma
  obtain ⟨i, hi, w, hw⟩ := exists_pointUnit_of_opposite L u (parallelogram_baseChange _ M.line par)
    (hS.pull _) b hb hsb hmb hsmb
  have atPoint : o.left ≫ f = red ≫ u.left := congrArg Over.Hom.left hu.symm
  have hred : LandsIn o.left ((fibrePower σ M p (m + 1)).opens i) := by
    rw [power_pull_eq]
    exact landsIn_preimage.mpr (atPoint ▸ hi.comp red)
  refine ⟨i, hred, w, ?_⟩
  change w.val i _ (o.left ≫ f) ≠ 0
  rw [atPoint, w.property.1.1 i (CommRingCat.ofHom (IsLocalRing.residue Oᵥ)) _ hi]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hw

/-- The reduced value at the origin of a lifted power section generates the fibre for
every power of degree at least two. Lift a pair of opposite nonvanishing translates
through the smooth model and take their product over the valuation ring. -/
theorem exists_liftable_origin_of_nonzero_reduction (hS : M.line.IsSection S)
    (par : Pic.ParallelogramLaw (A := M.group) M.line.picClass) (hN : 2 ≤ N)
    (hv : reducedPowerSection (σ := σ) (M := M) (p := p) (N := 1) hS ≠ 0) :
    ∃ i, LandsIn (0 : 𝟙_ _ ⟶ specialFibre σ M p).left ((fibrePower σ M p N).opens i) ∧
      ∃ w : (arcPower σ M p N).H0 Oᵥ, originEvaluation i (specializePower w) ≠ 0 :=
  exists_liftable_at_point_of_nonzero_reduction 0 hS par hN hv

/-- Integral sections of each degree at least two generate the powered line over
the valuation ring. The complement of their nonvanishing charts is proper over
the local base, so it suffices to cover the geometric special fibre. -/
theorem exists_generators_arcPower (hS : M.line.IsSection S)
    (par : Pic.ParallelogramLaw (A := M.group) M.line.picClass) (hN : 2 ≤ N)
    (hv : reducedPowerSection (σ := σ) (M := M) (p := p) (N := 1) hS ≠ 0) :
    ∃ (T : Type) (_ : Finite T) (v : T → (arcPower σ M p N).H0 Oᵥ),
      ∀ i (k : Type) [Field k] (t : Spec (CommRingCat.of k) ⟶ (arcGroup σ M p).left),
        LandsIn t ((arcPower σ M p N).opens i) → ∃ j, (v j).val i _ t ≠ 0 := by
  classical
  let A := arcGroup σ M p
  let B := specialFibre σ M p
  let L := arcPower σ M p N
  let f := (fibreToArc σ M p).left
  let red := rmap p
  let pt := 𝟙_ (Over (Spec (CommRingCat.of κ))) ⟶ B
  let : IsAbsIntegrallyClosed Oᵥ := IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ
  let : IsAlgClosed κ := (IsAbsIntegrallyClosed.of_surjective
    (IsLocalRing.residue_surjective (R := Oᵥ))).isAlgClosed
  choose i hit s value using fun o : pt ↦ exists_liftable_at_point_of_nonzero_reduction o hS par hN hv
  choose r hr using fun o : pt ↦ ((s o).property.1.1 (i o)).exists_ofSection
  let U (o : pt) := A.left.basicOpen (r o)
  let V := ⨆ o, U o
  have inside (o : pt) : LandsIn (o.left ≫ f) (U o) := by
    have hit' := hit o
    rw [power_pull_eq] at hit'
    have hi : LandsIn (o.left ≫ f) (L.opens (i o)) := landsIn_preimage.mp hit'
    apply (PointFn.landsIn_basicOpen hi _).mpr
    rw [hr o _ _ hi, isUnit_iff_ne_zero]
    exact value o
  have fibre (y : B.left) : f y ∈ V := by
    by_contra hy
    obtain ⟨o, miss⟩ := exists_point_mem B (f ⁻¹ᵁ V).isOpen.isClosed_compl.isLocallyClosed ⟨y, hy⟩
    apply miss
    change f (o.left (default : Spec (CommRingCat.of κ))) ∈ V
    apply TopologicalSpace.Opens.mem_iSup.mpr
    refine ⟨o, ?_⟩
    change (o.left ≫ f) (default : Spec (CommRingCat.of κ)) ∈ U o
    simpa only [Subsingleton.elim (default : Spec (CommRingCat.of κ)) (IsLocalRing.closedPoint κ)] using
      landsIn_iff_mem.mp (inside o)
  have square : IsPullback f B.hom A.hom red := by
    apply IsPullback.of_right (h₁₂ := pullback.fst M.group.hom (integralBase σ p)) (h₂₂ := integralBase σ p)
    · rw [show f ≫ pullback.fst M.group.hom (integralBase σ p) = fibreMap σ M p from fibreToArc_projection σ M p]
      exact IsPullback.of_hasPullback M.group.hom (residueBase σ p)
    · exact (fibreToArc σ M p).w
    · exact IsPullback.of_hasPullback _ _
  have cover (x : A.left) : x ∈ V := by
    by_contra h
    let Z := A.hom '' (V : Set A.left)ᶜ
    have closed : IsClosed Z := A.hom.isClosedMap _ V.isOpen.isClosed_compl
    have atClosed : IsLocalRing.closedPoint Oᵥ ∈ Z := by
      by_contra ho
      have full := (IsLocalRing.closedPoint_mem_iff (⟨Zᶜ, closed.isOpen_compl⟩ : (Spec (CommRingCat.of Oᵥ)).Opens)).mp ho
      have inOpen : A.hom x ∈ (⟨Zᶜ, closed.isOpen_compl⟩ : (Spec (CommRingCat.of Oᵥ)).Opens) := full ▸ trivial
      exact inOpen ⟨x, h, rfl⟩
    obtain ⟨z, hz, eq⟩ := atClosed
    obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback square z (IsLocalRing.closedPoint κ)
      (eq.trans (IsLocalRing.comap_closedPoint (IsLocalRing.residue Oᵥ)).symm)
    exact hz (hy ▸ fibre y)
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun o ↦ (U o : Set A.left)) (fun o ↦ (U o).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr (TopologicalSpace.Opens.mem_iSup.mp (cover x)))
  have cov : TopologicalSpace.IsOpenCover (fun o : T ↦ U o.val) := top_unique fun x _ ↦ by
    obtain ⟨o, ho⟩ := Set.mem_iUnion.mp (hT (Set.mem_univ x))
    obtain ⟨hoT, hx⟩ := Set.mem_iUnion.mp ho
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨o, hoT⟩, hx⟩
  refine ⟨T, inferInstance, fun o ↦ s o.val, ?_⟩
  intro j k _ t hj
  obtain ⟨o, ho⟩ := exists_landsIn_of_isOpenCover cov t
  have hi := ho.mono (A.left.basicOpen_le (r o.val))
  have nz := ((PointFn.landsIn_basicOpen hi (r o.val)).mp ho).ne_zero
  rw [hr _ _ _ hi, (s o.val).property.1.2 _ _ _ _ hi hj] at nz
  exact ⟨o, right_ne_zero_of_mul nz⟩

end ERH.VacuumDescent.CubicalFibreModel
