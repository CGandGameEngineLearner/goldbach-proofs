import Lib.Shimura.ThetaGroup
import New.Derivatives.Sharpness.PhysicalIndicatorJetMatrix
import New.Derivatives.Sharpness.LevelPrimePermutationDescent

/-!
# Pullback of quotient sections into the split deck-orbit jet image

A line bundle on the quotient has a canonical deck action on its pullback.
In the geometric weight basis this action permutes the first coordinate. The
coefficients of each pulled-back section are therefore constant on those
orbits. Restriction to the given infinitesimal point commutes with pullback.
-/

noncomputable section

namespace New.LevelPrimeJetImage

open CategoryTheory AlgebraicGeometry JetModuleCriterion IntegralSectionJets Module

variable {κ σ ι : Type} [Field κ] {A Q : Over (Spec (CommRingCat.of κ))}
  (N : LineBundle Q.left ι) (q : A ⟶ Q) (i : ι) {d : ℕ}
  (y : Over.mk (specMap (algebraMap κ (JetRing σ κ d))) ⟶ A)

/-- Restriction of an actual line-bundle section to its finite list of jet coefficients. -/
def sectionJet {Z : Over (Spec (CommRingCat.of κ))} (L : LineBundle Z.left ι) (i : ι)
    (t : Over.mk (specMap (algebraMap κ (JetRing σ κ d))) ⟶ Z) :
    L.H0 κ →ₗ[κ] JetSpace σ d κ :=
  (LinearMap.pi fun β : JetIdx σ d ↦ IntegralSectionJets.coeff β.1 β.2).comp (sectionOnJet L i t)

/-- Pull sections of a quotient line back to the covering scheme. -/
def pullFromQuotient : N.H0 κ →ₗ[κ] (N.pull q.left).H0 κ :=
  Variety.pullSections (RingHom.id κ) (by simp) rfl

/-- Canonical lift of a deck map on a line already pulled back from the quotient. -/
def quotientDeck (g : A ⟶ A) (hg : g ≫ q = q) : Module.End κ ((N.pull q.left).H0 κ) :=
  Variety.pullSections (f := g.left) (RingHom.id κ) (by simp)
    (show N.pull q.left = (N.pull q.left).pull g.left by
      rw [← LineBundle.pull_comp, ← Over.comp_left, hg])

/-- Every pulled-back section is fixed by a deck map over the quotient. -/
theorem quotientDeck_pull (g : A ⟶ A) (hg : g ≫ q = q) (s : N.H0 κ) :
    quotientDeck N q g hg (pullFromQuotient N q s) = pullFromQuotient N q s := by
  ext j B t
  change s.val j B ((t ≫ g.left) ≫ q.left) = s.val j B (t ≫ q.left)
  rw [Category.assoc, ← Over.comp_left, hg]

/-- An fpqc quotient whose local-ring fibres are deck orbits identifies sections
downstairs with deck-fixed sections of the pulled-back line. -/
theorem mem_range_pullFromQuotient_iff_deck_fixed [Flat q.left] [Surjective q.left]
    [QuasiCompact q.left] {H : Type*} (g : H → (A ⟶ A)) (hg : ∀ h, g h ≫ q = q)
    (fibres : ∀ (B : Type) [CommRing B] [IsLocalRing B] (x y : Spec (.of B) ⟶ A.left),
      x ≫ q.left = y ≫ q.left → ∃ h, x ≫ (g h).left = y)
    (s : (N.pull q.left).H0 κ) :
    s ∈ LinearMap.range (pullFromQuotient N q) ↔ ∀ h, quotientDeck N q (g h) (hg h) s = s := by
  classical
  constructor
  · rintro ⟨v, rfl⟩ h
    exact quotientDeck_pull N q (g h) (hg h) v
  intro fixed
  have desc (j : ι) (B : CommRingCat) (x y : Spec B ⟶ A.left) (xy : x ≫ q.left = y ≫ q.left)
      (hx : LandsIn (x ≫ q.left) (N.opens j)) : s.val j B x = s.val j B y := by
    have hy := xy ▸ hx
    apply PrimeSpectrum.toPiLocalization_injective B
    funext p
    let φ : B ⟶ CommRingCat.of (Localization.AtPrime p.asIdeal) := CommRingCat.ofHom (algebraMap B _)
    change φ (s.val j B x) = φ (s.val j B y)
    rw [← s.prop.1.1 j φ x hx, ← s.prop.1.1 j φ y hy]
    obtain ⟨h, orbit⟩ := fibres _ (Spec.map φ ≫ x) (Spec.map φ ≫ y)
      (by simp only [Category.assoc, xy])
    have inv := congrArg (fun v : (N.pull q.left).H0 κ ↦ v.val j _ (Spec.map φ ≫ x)) (fixed h)
    change s.val j _ ((Spec.map φ ≫ x) ≫ (g h).left) = s.val j _ (Spec.map φ ≫ x) at inv
    exact orbit ▸ inv.symm
  have chart (j : ι) : ∃ w : Γ(Q.left, N.opens j), ∀ (B : CommRingCat) (x : Spec B ⟶ A.left),
      LandsIn (x ≫ q.left) (N.opens j) → PointFn.ofSection w B (x ≫ q.left) = s.val j B x := by
    obtain ⟨w, hw⟩ := PointFn.exists_ofSection_glue (U := N.opens j) q.left isOpenCover_top
      (fun _ ↦ s.val j) (fun _ ↦ (s.prop.1.1 j).mono inf_le_left)
      (fun _ _ B x y xy hx _ _ ↦ desc j B x y xy hx)
    exact ⟨w, fun B x hx ↦ hw () B x hx landsIn_top⟩
  choose w hw using chart
  let v (j : ι) := PointFn.ofSection (w j)
  have hv : N.IsSection v := by
    refine ⟨fun _ ↦ PointFn.isRegularOn_ofSection _, fun j k B x hj hk ↦ ?_⟩
    have rhs : (N.transition j k * v k).IsRegularOn (N.opens j ⊓ N.opens k) :=
      ((N.regular j k).mul (PointFn.isRegularOn_ofSection (w k))).mono (le_inf le_rfl inf_le_right)
    apply ((PointFn.isRegularOn_ofSection (w j)).mono inf_le_left).ext_of_dominant_of_isOpenCover
      q.left rhs isOpenCover_top _ B x (landsIn_inf.mpr ⟨hj, hk⟩)
    intro _ C t ht _
    obtain ⟨hj, hk⟩ := landsIn_inf.mp ht
    change PointFn.ofSection (w j) C (t ≫ q.left) =
      N.transition j k C (t ≫ q.left) * PointFn.ofSection (w k) C (t ≫ q.left)
    rw [hw j C t hj, hw k C t hk]
    exact s.prop.1.2 j k C t hj hk
  let t : N.H0 κ := ⟨v, hv, fun j _ _ h ↦ PointFn.ofSection_eq_zero h (w j)⟩
  exact ⟨t, Variety.H0_ext fun {j} _ _ B x hx ↦ hw j B x hx⟩

variable {P C B : Type} [Group P] [Fintype P] [Fintype C] [Fintype B]
  [DecidableEq C] [DecidableEq B]

/-- Quotient-jet inclusion for sections of the actual descended line. The
kernel acts on the weight basis by its given deck translations. Both jet maps
are evaluations at the same point upstairs and its image under the quotient. -/
theorem quotient_section_reading_le_orbitSum {J : Type*} [AddCommGroup J] [Module κ J]
    (read : JetRing σ κ d →ₗ[κ] J)
    (b : Basis ((P × C) × B) κ ((N.pull q.left).H0 κ))
    (g : P → (A ⟶ A)) (hq : ∀ h, g h ≫ q = q)
    (permutation : ∀ (h a : P) (x : C) (v : B),
      quotientDeck N q (g h) (hq h) (b ((a, x), v)) = b ((h * a, x), v)) :
    LinearMap.range (read.comp (sectionOnJet N i (y ≫ q))) ≤
      (Submodule.span κ (Set.range fun t : C × B ↦ orbitSum (C_p := P) (κ := κ) t.1 t.2)).map
        ((read.comp (sectionOnJet (N.pull q.left) i y)).comp b.equivFun.symm.toLinearMap) := by
  classical
  rintro _ ⟨s, rfl⟩
  let S := pullFromQuotient N q s
  refine ⟨b.equivFun S, (mem_span_orbitSum_iff_translation_fixed _).2 ?_, ?_⟩
  · intro h a x v
    have mapCoord : (b.coord ((h * a, x), v)).comp (quotientDeck N q (g h) (hq h)) =
        b.coord ((a, x), v) := by
      apply b.ext
      rintro ⟨⟨a', x'⟩, v'⟩
      simp [permutation, Basis.coord_apply, Finsupp.single_apply]
    have h := LinearMap.congr_fun mapCoord S
    simpa only [LinearMap.comp_apply, S, quotientDeck_pull, Basis.equivFun_apply,
      Basis.coord_apply] using h
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, b.equivFun.symm_apply_apply]
    rfl

/-- Quotient-jet inclusion for sections of the actual descended line. The
kernel acts on the weight basis by its given deck translations. Both jet maps
are evaluations at the same point upstairs and its image under the quotient. -/
theorem quotient_sectionJet_le_orbitSum
    (b : Basis ((P × C) × B) κ ((N.pull q.left).H0 κ))
    (g : P → (A ⟶ A)) (hq : ∀ h, g h ≫ q = q)
    (permutation : ∀ (h a : P) (x : C) (v : B),
      quotientDeck N q (g h) (hq h) (b ((a, x), v)) = b ((h * a, x), v)) :
    LinearMap.range (sectionJet N i (y ≫ q)) ≤
      (Submodule.span κ (Set.range fun t : C × B ↦ orbitSum (C_p := P) (κ := κ) t.1 t.2)).map
        ((sectionJet (N.pull q.left) i y).comp b.equivFun.symm.toLinearMap) :=
  quotient_section_reading_le_orbitSum N q i y
    (LinearMap.pi fun β : JetIdx σ d ↦ IntegralSectionJets.coeff β.1 β.2) b g hq permutation

end New.LevelPrimeJetImage

end
