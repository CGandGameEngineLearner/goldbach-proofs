import New.Derivatives.Sharpness.QuotientSectionJets
import New.Derivatives.Sharpness.GradedQuotientSections

/-!
# Comparison with the quotient in the actual special-fibre frame

The jet point on the integral model determines a point of its special fibre
by the pullback universal property. Comparing the inherited level line with
the quotient line contributes a unit of the finite jet ring. Thus the whole
jet of this unit, including its higher coefficients, acts in the comparison.
-/

noncomputable section

namespace New.LevelPrimeJetImage

open CategoryTheory AlgebraicGeometry IntegralSectionJets JetModuleCriterion Module
open IsLocalRing (ResidueField residue)

variable {R σ : Type} [CommRing R] [IsLocalRing R] {d : ℕ}
  {A : Over (Spec (CommRingCat.of R))}
  (y : Over.mk (specMap (algebraMap R (JetRing σ R d))) ⟶ A)


variable {A₀ Q : Over (Spec (CommRingCat.of (ResidueField R)))}
  (j₀ : A₀.left ⟶ A.left) (cart : IsPullback j₀ A₀.hom A.hom (specMap (residue R)))

private theorem jetReduction_square :
    (specMap (changeBase (residue R) d) ≫ y.left) ≫ A.hom =
      specMap (algebraMap (ResidueField R) (JetRing σ (ResidueField R) d)) ≫ specMap (residue R) := by
  rw [Category.assoc, y.w]
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact congrArg (Ideal.Quotient.mk _) (MvPolynomial.map_C (residue R) r)

/-- The infinitesimal point on the actual special fibre. -/
def specialFiberJetPoint :
    Over.mk (specMap (algebraMap (ResidueField R) (JetRing σ (ResidueField R) d))) ⟶ A₀ :=
  Over.homMk (cart.lift _ _ (jetReduction_square y)) (cart.lift_snd _ _ (jetReduction_square y))

theorem specialFiberJetPoint_comp :
    (specialFiberJetPoint y j₀ cart).left ≫ j₀ = specMap (changeBase (residue R) d) ≫ y.left :=
  IsPullback.lift_fst cart _ _ (jetReduction_square y)

/-- Reduction to the actual special fibre commutes with restriction of jets. -/
theorem specialFiberJetPoint_step
    (y' : Over.mk (specMap (algebraMap R (JetRing σ R (d+1)))) ⟶ A)
    (h : specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ R) (d+1)) ≫
      y'.left = y.left) :
    specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ (ResidueField R))
      (d+1)) ≫ (specialFiberJetPoint y' j₀ cart).left = (specialFiberJetPoint y j₀ cart).left := by
  apply cart.hom_ext
  · rw [Category.assoc, specialFiberJetPoint_comp, specialFiberJetPoint_comp, ← h, ← Category.assoc,
      ← Category.assoc]
    congr 1
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rfl
  · rw [Category.assoc, (specialFiberJetPoint y' j₀ cart).w, (specialFiberJetPoint y j₀ cart).w]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    rfl

variable {ι ι' P C B : Type} [Group P] [Fintype P] [Fintype C] [Fintype B]
  [DecidableEq C] [DecidableEq B]
  (L : LineBundle A.left ι) (i : ι) (hy : LandsIn y.left (L.opens i))
  (e : ((P × C) × B) → L.H0 R)
  (N : LineBundle Q.left ι') (q : A₀ ⟶ Q) (i' : ι')
  (b : Basis ((P × C) × B) (ResidueField R) ((N.pull q.left).H0 (ResidueField R)))

include hy in
/-- With its specified comparison frame, the physical matrix takes jets of
downstairs sections into the orbit-sum image. The unit and the inclusion are
in the same charts as `specialFiberJetEval`. -/
theorem specialFiber_quotient_sectionJet_le_orbitSum
    (hy' : LandsIn (specialFiberJetPoint y j₀ cart).left ((N.pull q.left).opens i'))
    (cmp : (N.pull q.left).H0 (ResidueField R) →ₗ[(ResidueField R)] (L.pull j₀).H0 (ResidueField R))
    (f : ι × ι' → PointFn A₀.left)
    (fr : Variety.IsPullbackVia (L.pull j₀) (N.pull q.left) (𝟙 A₀.left) cmp f)
    (hb : ∀ w, cmp (b w) = Variety.pullSections (residue R) cart.w rfl (e w))
    (g : P → (A₀ ⟶ A₀)) (hq : ∀ h, g h ≫ q = q)
    (perm : ∀ (h a : P) (x : C) (v : B),
      quotientDeck N q (g h) (hq h) (b ((a, x), v)) = b ((h * a, x), v)) :
    let t := specialFiberJetPoint y j₀ cart
    let unit := f (i,i') _ t.left
    let read : JetRing σ (ResidueField R) d →ₗ[(ResidueField R)] JetSpace σ d (ResidueField R) :=
      (LinearMap.pi fun β : JetIdx σ d ↦ IntegralSectionJets.coeff β.1 β.2).comp
        (LinearMap.mulLeft (ResidueField R) unit)
    IsUnit unit ∧
      LinearMap.range (read.comp (sectionOnJet N i' (t ≫ q))) ≤
        (Submodule.span (ResidueField R) (Set.range fun w : C × B ↦ orbitSum (C_p := P) (κ := (ResidueField R)) w.1 w.2)).map
          (specialFiberJetEval L i y e) := by
  classical
  intro t unit read
  have ht : LandsIn t.left ((L.pull j₀).opens i) := by
    change LandsIn (t.left ≫ j₀) (L.opens i)
    rw [specialFiberJetPoint_comp]
    exact hy.comp _
  have ht' : LandsIn (t.left ≫ 𝟙 A₀.left) ((N.pull q.left).opens i') := by simpa using hy'
  refine ⟨fr.1.2 (i,i') _ t.left (landsIn_inf.mpr ⟨ht, ht'⟩), ?_⟩
  have basisRead (w : (P × C) × B) :
      (e w).val i _ (specMap (changeBase (residue R) d) ≫ y.left) =
        unit * sectionOnJet (N.pull q.left) i' t (b w) := by
    have hh := fr.2 (b w) i i' _ t.left ht ht'
    rw [hb] at hh
    change (e w).val i _ (t.left ≫ j₀) = unit * (b w).val i' _ (t.left ≫ 𝟙 A₀.left) at hh
    have atLevel : t.left ≫ j₀ = _ := specialFiberJetPoint_comp y j₀ cart
    rw [atLevel, Category.comp_id] at hh
    simpa [sectionOnJet] using hh
  have compare : specialFiberJetEval L i y e =
      (read.comp (sectionOnJet (N.pull q.left) i' t)).comp b.equivFun.symm.toLinearMap := by
    apply (Pi.basisFun (ResidueField R) ((P × C) × B)).ext
    intro w
    rw [Pi.basisFun_apply]
    have single : b.equivFun.symm (Pi.single w 1) = b w := by
      apply b.equivFun.injective
      simp [Basis.equivFun_apply, Pi.single_apply]
    ext β
    simp only [specialFiberJetEval, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
      Matrix.of_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, single, read, LinearMap.pi_apply,
      LinearMap.mulLeft_apply, basisRead]
  rw [compare]
  exact quotient_section_reading_le_orbitSum N q i' t read b g hq perm

section CubeImage

variable {n D : ℕ}
  (tower : (j : ℕ) → Over.mk (specMap (algebraMap R (JetRing σ R j))) ⟶ A)
  (step : ∀ j, specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ R) (j+1)) ≫
      (tower (j+1)).left = (tower j).left)
  (M : LineBundle Q.left ι') (i₀ : ι')

/-- Push the reduced points to the quotient. -/
def quotientJetTower (j : ℕ) := specialFiberJetPoint (tower j) j₀ cart ≫ q

include step in
theorem quotientJetTower_step (j : ℕ) :
    specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ (ResidueField R)) (j+1)) ≫
      (quotientJetTower j₀ cart q tower (j+1)).left = (quotientJetTower j₀ cart q tower j).left := by
  change _ ≫ _ ≫ q.left = _ ≫ q.left
  rw [← Category.assoc, specialFiberJetPoint_step _ _ _ _ (step j)]

variable [Fintype σ]

include step in
/-- The quotient sections in `levelPrime_smallJet_exact_general` are the actual
sections of tensor powers of `M`. The cube sections are read in its one chosen
frame on the quotient. Any comparison frame on the special fibre is allowed. -/
theorem physicalJetMatrix_hev_quot
    (hn : 3*D ≤ n)
    (hL : LandsIn (tower D).left (L.opens i))
    (hM : LandsIn (quotientJetTower j₀ cart q tower 0).left (M.opens i₀))
    (b₀ : Basis ((P × C) × B) (ResidueField R) (((M.pow n).pull q.left).H0 (ResidueField R)))
    (cmp : ((M.pow n).pull q.left).H0 (ResidueField R) →ₗ[ResidueField R] (L.pull j₀).H0 (ResidueField R))
    (f : ι × (Fin n → ι') → PointFn A₀.left)
    (fr : Variety.IsPullbackVia (L.pull j₀) ((M.pow n).pull q.left) (𝟙 A₀.left) cmp f)
    (hb : ∀ w, cmp (b₀ w) = Variety.pullSections (residue R) cart.w rfl (e w))
    (g : P → (A₀ ⟶ A₀)) (hq : ∀ h, g h ≫ q = q)
    (perm : ∀ (h a : P) (x : C) (v : B),
      quotientDeck (M.pow n) q (g h) (hq h) (b₀ ((a, x), v)) = b₀ ((h*a, x), v))
    (s₀ : (M.pow 3).H0 (ResidueField R)) (s : σ → (M.pow 3).H0 (ResidueField R))
    (h : (M.pow (n-3*D)).H0 (ResidueField R)) :
    let t := quotientJetTower j₀ cart q tower
    let expand := fun m ↦ sectionExpansion (M.pow m) (fun _ ↦ i₀) t
    let v₀ := expand 3 s₀
    let v := fun j ↦ expand 3 (s j)
    MvPowerSeries.constantCoeff v₀ ≠ 0 →
    (∀ j, MvPowerSeries.constantCoeff (v j) = 0) →
    (∃ (u : MvPowerSeries σ (ResidueField R)) (inv : σ → MvPowerSeries σ (ResidueField R)),
      v₀*u = 1 ∧ (∀ j, MvPowerSeries.constantCoeff (inv j) = 0) ∧
      ∀ j, (inv j).subst (fun z ↦ v z*u) = MvPowerSeries.X j) →
    MvPowerSeries.constantCoeff (expand _ h) ≠ 0 →
    (quotientGerms M i₀ t n).map (jetTrunc D) ≤
      (Submodule.span (ResidueField R) (Set.range fun w : C × B ↦
        orbitSum (C_p := P) (κ := ResidueField R) w.1 w.2)).map (specialFiberJetEval L i (tower D) e) := by
  classical
  intro t expand v₀ v hv₀ hv ⟨u, inv, hu, hi, hinv⟩ hh
  have trans := quotientJetTower_step j₀ cart q tower step
  have inside := landsIn_jetTower (fun j ↦ (t j).left) trans _ hM
  have insidePow (m j : ℕ) : LandsIn (t j).left ((M.pow m).opens fun _ ↦ i₀) :=
    (landsIn_iInf _).2 fun _ ↦ inside j
  have full := (map_jetTrunc_graded_eq_top_of_cubeMonomials hn (quotientGerms M i₀ t)
    (quotientGerms_one M i₀ t inside trans) (quotientGerms_mul M i₀ t inside trans)
    (show v₀ ∈ quotientGerms M i₀ t 3 from ⟨s₀, rfl⟩) hv₀
    (fun j ↦ (show v j ∈ quotientGerms M i₀ t 3 from ⟨s j, rfl⟩)) hv hu hi hinv
    (show expand _ h ∈ quotientGerms M i₀ t (n-3*D) from ⟨h, rfl⟩) hh).2
  have onto := sectionOnJet_surjective_of_expansion (M.pow n) (fun _ ↦ i₀) t
    (insidePow n) trans D full
  have comp := specialFiber_quotient_sectionJet_le_orbitSum (tower D) j₀ cart L i hL e
    (M.pow n) q (fun _ ↦ i₀) b₀ (insidePow n D) cmp f fr hb g hq perm
  intro w _
  apply comp.2
  obtain ⟨a, ha⟩ := (jetRingCoeffs_bijective D).2 w
  obtain ⟨z, hz⟩ := comp.1
  obtain ⟨s', hs'⟩ := onto (↑(z⁻¹) * a)
  refine ⟨s', ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
  have val : sectionOnJet (M.pow n) (fun _ ↦ i₀) (specialFiberJetPoint (tower D) j₀ cart ≫ q) s' = _ := hs'
  rw [val, ← hz, ← mul_assoc, Units.mul_inv, one_mul]
  exact ha

end CubeImage

end New.LevelPrimeJetImage

end
