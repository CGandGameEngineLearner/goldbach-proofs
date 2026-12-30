import Conjectures.Liuxiv.FunctorialityFromReciprocity
import Conjectures.Liuxiv.QuasiSplitReciprocityReduction
import Conjectures.Liuxiv.SimpleFactorOrbitCentralizer

/-!
# Centralizers and reciprocity under change of splitting group

Liu, liuxiv:2612.0205v2, pp. 3–4, 7–9, 16, 28–29, 390–391.
The centralizer is taken in the dual group, and the denominator is the
invariant part of its center. The splitting quotient changes neither.
-/

namespace Liuxiv.SplittingCentralizerReciprocity

open SemidirectProduct LGroupHomomorphism FunctorialityFromReciprocity
open QuasiSplitReciprocityReduction SimpleFactorOrbitCentralizer

section Centralizers

variable {H Δ W : Type*} [Group H] [Group Δ] [Group W]
  (τ : Δ →* MulAut H) {N : Subgroup Δ} [N.Normal] (hn : N ≤ τ.ker)

/-- Inside H, the center of the semidirect product cuts out Z(H)^Δ. -/
def fixedCenter : Subgroup H := (Subgroup.center (H ⋊[τ] Δ)).comap inl

theorem mem_fixedCenter_iff (z : H) :
    z ∈ fixedCenter τ ↔ z ∈ Subgroup.center H ∧ ∀ δ, τ δ z = z := by
  change (inl z : H ⋊[τ] Δ) ∈ Subgroup.center _ ↔ _
  rw [Subgroup.mem_center_iff, Subgroup.mem_center_iff]
  constructor
  · intro h
    constructor
    · intro a
      apply (inl_injective (φ := τ))
      rw [map_mul, map_mul, h]
    · intro δ
      have he := congrArg SemidirectProduct.left (h (inr δ))
      simpa only [mul_left, right_inr, left_inr, right_inl, left_inl, one_mul,
        map_one, MulAut.one_apply, mul_one] using he
  · rintro ⟨hc, hf⟩ x
    apply SemidirectProduct.ext
    · simp only [mul_left, right_inl, left_inl, hf, map_one, MulAut.one_apply, hc]
    · simp only [mul_right, right_inl, one_mul, mul_one]

/-- Only the first coordinate is needed to test commutation with inl z. -/
theorem commute_project_iff (x : H ⋊[τ] Δ) (z : H) :
    Commute (splittingQuotientHom τ hn x) (inl z) ↔ Commute x (inl z) := by
  have hi : splittingQuotientHom τ hn (inl z) = inl z :=
    SemidirectProduct.ext rfl (map_one (QuotientGroup.mk' N))
  rw [← hi]
  constructor
  · intro h
    have he := h.eq
    rw [← map_mul, ← map_mul] at he
    have hl := congrArg SemidirectProduct.left he
    exact SemidirectProduct.ext hl
      (by simp only [mul_right, right_inl, one_mul, mul_one])
  · exact fun h => h.map _

theorem fixedCenter_descend :
    fixedCenter (descendAction τ hn) = fixedCenter τ := by
  ext z
  rw [mem_fixedCenter_iff, mem_fixedCenter_iff]
  refine and_congr_right fun _ => ⟨fun h δ => h (QuotientGroup.mk δ), ?_⟩
  intro h q
  obtain ⟨δ, rfl⟩ := QuotientGroup.mk'_surjective N q
  exact h δ

variable (ρ : W →* H ⋊[τ] Δ)

theorem mem_dualCentralizer_commute (z : H) :
    z ∈ dualCentralizer ρ ↔ ∀ w, Commute (ρ w) (inl z) := by
  change inl z ∈ Subgroup.centralizer (Set.range ρ) ↔ _
  rw [Subgroup.mem_centralizer_iff]
  exact ⟨fun h w => h _ ⟨w, rfl⟩, by rintro h _ ⟨w, rfl⟩; exact h w⟩

theorem fixedCenter_le : fixedCenter τ ≤ dualCentralizer ρ := by
  intro z hz
  exact (mem_dualCentralizer_commute τ ρ z).mpr fun w =>
    Subgroup.mem_center_iff.mp (show inl z ∈ Subgroup.center (H ⋊[τ] Δ) from hz) (ρ w)

theorem dualCentralizer_project :
    dualCentralizer ((splittingQuotientHom τ hn).comp ρ) = dualCentralizer ρ := by
  ext z
  rw [mem_dualCentralizer_commute, mem_dualCentralizer_commute]
  exact forall_congr' fun w => commute_project_iff τ hn (ρ w) z

/-- Finiteness of the coset space. Neither subgroup itself need be finite. -/
def FiniteModCenter : Prop :=
  Finite ((dualCentralizer ρ) ⧸ (fixedCenter τ).subgroupOf (dualCentralizer ρ))

theorem finiteModCenter_project_iff :
    FiniteModCenter (descendAction τ hn) ((splittingQuotientHom τ hn).comp ρ) ↔
      FiniteModCenter τ ρ := by
  unfold FiniteModCenter
  rw [dualCentralizer_project, fixedCenter_descend]

end Centralizers

/-- A dictionary between the uniform class type in Proposition 3.8 and
the actual Frobenius fibres in Theorem 1.2. The encoding only needs to be
injective at each fixed place. Local comparisons are required on their
natural domains, with no condition on Satake values at nonspherical places.

Here A is the chosen quasi-split group and H denotes its dual. The
parameters of A are represented on the smaller splitting group. -/
structure Realization
    {Place GroupH ParamH LeviM ParamM TwistB SimpleTriple RepM RepH Satake W Δ H : Type*}
    [Group W] [Group Δ] [Group H]
    (D : QuasiSplitReductionData Place GroupH ParamH LeviM ParamM TwistB SimpleTriple RepM RepH Satake)
    (A : GroupH) (p : W →* Δ) (τ : Δ →* MulAut H) {N : Subgroup Δ} [N.Normal]
    (hn : N ≤ τ.ker) where
  inertia : Place → Subgroup W
  frob : Place → W
  HUnram : Place → Prop
  ssQ : (H ⋊[descendAction τ hn] (Δ ⧸ N)) → (H ⋊[descendAction τ hn] (Δ ⧸ N))
  ssQ_right : ∀ x, (ssQ x).right = x.right
  param : ParamH → (W →* H ⋊[descendAction τ hn] (Δ ⧸ N))
  over : ∀ η w, (param η w).right = QuotientGroup.mk (p w)
  good_eq : ∀ η, D.goodPlaces A η =
    goodPlaces13 HUnram (fun v => ∀ w ∈ inertia v, param η w = 1)
  center_iff : ∀ η, D.centralizerFiniteModCenter A η ↔
    FiniteModCenter (descendAction τ hn) (param η)
  satake : RepH → (v : Place) → Quot (TwistedConj τ (p (frob v)))
  encode : ∀ v : Place,
    Quot (TwistedConj (descendAction τ hn) (QuotientGroup.mk (p (frob v)))) → Satake
  injective : ∀ v, Function.Injective (encode v)
  satake_eq : ∀ Pi v, D.HSpherical A Pi v → D.satakeH A Pi v =
    encode v (splittingFrobClassEquiv τ hn (p (frob v)) (satake Pi v))
  class_eq : ∀ η v, v ∈ D.goodPlaces A η → D.paramClassH A η v =
    encode v (Quot.mk _ (ssQ (param η (frob v))).left)

namespace Realization

variable {Place GroupH ParamH LeviM ParamM TwistB SimpleTriple RepM RepH Satake W Δ H : Type*}
  [Group W] [Group Δ] [Group H]
  {D : QuasiSplitReductionData Place GroupH ParamH LeviM ParamM TwistB SimpleTriple RepM RepH Satake}
  {A : GroupH} {p : W →* Δ} {τ : Δ →* MulAut H} {N : Subgroup Δ} [N.Normal] {hn : N ≤ τ.ker}
  (R : Realization D A p τ hn)

/-- The full target open, before any restriction to good input places. -/
def Matches (q : W →* H ⋊[descendAction τ hn] (Δ ⧸ N)) (Pi : RepH) : Prop :=
  (FiniteModCenter (descendAction τ hn) q → D.HCuspidal A Pi) ∧
    ∀ v ∈ goodPlaces13 R.HUnram (fun v => ∀ w ∈ R.inertia v, q w = 1),
      D.HSpherical A Pi v ∧
      splittingFrobClassEquiv τ hn (p (R.frob v)) (R.satake Pi v) =
        Quot.mk _ (R.ssQ (q (R.frob v))).left

/-- Decode the equality obtained from Proposition 3.8 without choosing a
different representation at each place. -/
theorem of_occurrence (η : ParamH)
    (ho : ∀ M σ, ∀ x ∈ D.simpleFactors A η M σ, D.occurrence x) :
    ∃ Pi, R.Matches (R.param η) Pi := by
  obtain ⟨Pi, hc, hl⟩ := proposition3_8 D A η ho
  refine ⟨Pi, fun h => hc ((R.center_iff η).mpr h), ?_⟩
  intro v hv
  have hgood : v ∈ D.goodPlaces A η := (R.good_eq η).symm ▸ hv
  obtain ⟨hs, he⟩ := hl v hgood
  refine ⟨hs, R.injective v ?_⟩
  exact (R.satake_eq Pi v hs).symm.trans (he.trans (R.class_eq η v hgood))

theorem of_branches (h₂ : Part2ClassicalHypotheses D.simpleType D.occurrence)
    (h₅ : Part5ExceptionalHypotheses D.simpleType D.occurrence)
    (q : W →* H ⋊[descendAction τ hn] (Δ ⧸ N)) (hq : ∃ η, R.param η = q) :
    ∃ Pi, R.Matches q Pi := by
  obtain ⟨η, rfl⟩ := hq
  exact R.of_occurrence η fun _ _ x _ => theorem25_6_of_type_cases _ _ h₂ h₅ x

theorem of_classical (h₂ : Part2ClassicalHypotheses D.simpleType D.occurrence) (η : ParamH)
    (hc : ∀ M σ, ∀ x ∈ D.simpleFactors A η M σ, (D.simpleType x).isClassical = true) :
    ∃ Pi, R.Matches (R.param η) Pi :=
  R.of_occurrence η fun M σ x hx =>
    occurrence_classical_of_part2 _ _ h₂ x (hc M σ x hx)

/-- Supply the precise theorem13 field of FunctorialityReductionData
with the parameter predicate given by the range of R.param. -/
theorem theorem13 (h₂ : Part2ClassicalHypotheses D.simpleType D.occurrence)
    (h₅ : Part5ExceptionalHypotheses D.simpleType D.occurrence) :
    ∀ q : W →* H ⋊[descendAction τ hn] (Δ ⧸ N),
      (∀ w, (q w).right = QuotientGroup.mk (p w)) → (∃ η, R.param η = q) →
      ∃ Pi, ∀ v ∈ goodPlaces13 R.HUnram (fun v => ∀ w ∈ R.inertia v, q w = 1),
        D.HSpherical A Pi v ∧ splittingFrobClassEquiv τ hn (p (R.frob v)) (R.satake Pi v) =
          Quot.mk _ (R.ssQ (q (R.frob v))).left := by
  intro q _ hq
  obtain ⟨Pi, _, hl⟩ := R.of_branches h₂ h₅ q hq
  exact ⟨Pi, hl⟩

/-- Form of reciprocity on the common splitting group. Even on the
potentially larger open of the projected parameter the class can be read
before projection. The centralizer condition is likewise read upstairs. -/
theorem on_common_group (h₂ : Part2ClassicalHypotheses D.simpleType D.occurrence)
    (h₅ : Part5ExceptionalHypotheses D.simpleType D.occurrence)
    (ρ : W →* H ⋊[τ] Δ) (hr : ∀ w, (ρ w).right = p w)
    (hq : ∃ η, R.param η = (splittingQuotientHom τ hn).comp ρ)
    (ss : (H ⋊[τ] Δ) → (H ⋊[τ] Δ))
    (hsr : ∀ x, (ss x).right = x.right)
    (hss : ∀ x, R.ssQ (splittingQuotientHom τ hn x) = splittingQuotientHom τ hn (ss x)) :
    ∃ Pi, (FiniteModCenter τ ρ → D.HCuspidal A Pi) ∧
      ∀ v ∈ goodPlaces13 R.HUnram
          (fun v => ∀ w ∈ R.inertia v, (splittingQuotientHom τ hn).comp ρ w = 1),
        D.HSpherical A Pi v ∧ (ss (ρ (R.frob v))).right = p (R.frob v) ∧ R.satake Pi v =
          Quot.mk (TwistedConj τ (p (R.frob v))) (ss (ρ (R.frob v))).left := by
  obtain ⟨Pi, hc, hl⟩ := R.of_branches h₂ h₅ _ hq
  refine ⟨Pi, fun h => hc ((finiteModCenter_project_iff τ hn ρ).mpr h), ?_⟩
  intro v hv
  obtain ⟨hs, he⟩ := hl v hv
  refine ⟨hs, (hsr _).trans (hr _), (splittingFrobClassEquiv τ hn (p (R.frob v))).injective ?_⟩
  rw [he, MonoidHom.comp_apply, hss, splittingFrobClassEquiv_mk]
  rfl

end Realization

namespace Realization

variable {Place GroupH ParamH LeviM ParamM TwistB SimpleTriple RepM RepH Satake W Δ H G : Type*}
  [Group W] [Group Δ] [Group H] [Group G]
  {D : QuasiSplitReductionData Place GroupH ParamH LeviM ParamM TwistB SimpleTriple RepM RepH Satake}
  {A : GroupH} {p : W →* Δ} {τ : Δ →* MulAut H} {N : Subgroup Δ} [N.Normal] {hn : N ≤ τ.ker}
  (R : Realization D A p τ hn)

/-- The last step of p. 391, retaining the conditional cuspidality statement
from Theorem 1.3. The source representation is fixed through its spherical
locus and Satake classes. The parameter from Proposition 2.4, the global
parameter condition of Proposition 2.5, and (25.11) are separate hypotheses. -/
theorem lift_after_transfer
    (h₂ : Part2ClassicalHypotheses D.simpleType D.occurrence)
    (h₅ : Part5ExceptionalHypotheses D.simpleType D.occurrence)
    (φ : Δ →* MulAut G) (d : WeilCocycleData (φ.comp p) (τ.comp p))
    (ρπ : W →* G ⋊[φ] Δ) (hr : ∀ w, (ρπ w).right = p w)
    (GUnram splitUnram piSph : Place → Prop)
    (hsplit : ∀ v, GUnram v → R.HUnram v → splitUnram v)
    (hI : ∀ v ∈ goodPlacesPi GUnram splitUnram piSph, ∀ w ∈ R.inertia v, ρπ w = 1)
    (hq : ∃ η, R.param η = (splittingQuotientHom τ hn).comp (transferParam p φ τ d ρπ hr))
    (ss : (H ⋊[τ] Δ) → (H ⋊[τ] Δ))
    (hsr : ∀ x, (ss x).right = x.right)
    (hss : ∀ x, R.ssQ (splittingQuotientHom τ hn x) = splittingQuotientHom τ hn (ss x))
    (sπ : (v : Place) → Quot (TwistedConj φ (p (R.frob v))))
    (h25 : ∀ v ∈ goodPlaces12 GUnram R.HUnram (fun v => ∀ w ∈ R.inertia v, d.a w = 1) piSph,
      Quot.mk (TwistedConj τ (p (R.frob v))) (ss (transferParam p φ τ d ρπ hr (R.frob v))).left =
        rFrobClass p φ τ d (R.frob v) (sπ v)) :
    ∃ Pi, (FiniteModCenter τ (transferParam p φ τ d ρπ hr) → D.HCuspidal A Pi) ∧
      ∀ v ∈ goodPlaces12 GUnram R.HUnram (fun v => ∀ w ∈ R.inertia v, d.a w = 1) piSph,
        D.HSpherical A Pi v ∧ R.satake Pi v = rFrobClass p φ τ d (R.frob v) (sπ v) := by
  obtain ⟨Pi, hc, hl⟩ := R.on_common_group h₂ h₅ _ (transferParam_right p φ τ d ρπ hr) hq ss hsr hss
  have hsub := goodPlaces12_subset_13 p φ τ hn d ρπ hr R.inertia
    GUnram R.HUnram piSph splitUnram hsplit hI
  refine ⟨Pi, hc, ?_⟩
  intro v hv
  obtain ⟨hs, _, he⟩ := hl v (hsub hv)
  exact ⟨hs, he.trans (h25 v hv)⟩

end Realization

section Examples

open Equiv

/-- Here the projection really kills a nonidentity splitting coordinate,
while its effective action is nontrivial. -/
theorem sign_example :
    (∃ δ : Perm (Fin 3), δ ≠ 1 ∧
      splittingQuotientHom signConjAction le_rfl (inr δ) = 1) ∧
    (∃ q, descendAction signConjAction le_rfl q ≠ 1) ∧
    dualCentralizer ((splittingQuotientHom signConjAction le_rfl).comp inr) =
      dualCentralizer (inr : Perm (Fin 3) →* Perm (Fin 3) ⋊[signConjAction] Perm (Fin 3)) := by
  obtain ⟨δ, hδ, hk⟩ := signConjAction_ker_nontrivial
  refine ⟨⟨δ, hδ, ?_⟩, signConjAction_quotient_nontrivial,
    dualCentralizer_project signConjAction le_rfl inr⟩
  exact SemidirectProduct.ext rfl
    ((QuotientGroup.eq_one_iff δ (N := signConjAction.ker)).mpr hk)

/-- For a commutative dual group with trivial splitting action the
centralizer can be infinite while its quotient has one element. -/
theorem trivial_action_example {H Δ W : Type*} [CommGroup H] [Group Δ] [Group W]
    (ρ : W →* H ⋊[(1 : Δ →* MulAut H)] Δ) :
    dualCentralizer ρ = ⊤ ∧ FiniteModCenter 1 ρ := by
  have hz : fixedCenter (1 : Δ →* MulAut H) = ⊤ := by
    apply top_unique
    intro z _
    exact (mem_fixedCenter_iff _ _).mpr
      ⟨Subgroup.mem_center_iff.mpr (fun a => mul_comm a z), fun _ => rfl⟩
  have hc : dualCentralizer ρ = ⊤ :=
    top_unique (hz ▸ fixedCenter_le 1 ρ)
  refine ⟨hc, ?_⟩
  unfold FiniteModCenter
  rw [hz, hc]
  have hh : (⊤ : Subgroup H).subgroupOf (⊤ : Subgroup H) = ⊤ := by
    exact top_unique (fun _ _ => trivial)
  rw [hh]
  infer_instance

end Examples

end Liuxiv.SplittingCentralizerReciprocity
