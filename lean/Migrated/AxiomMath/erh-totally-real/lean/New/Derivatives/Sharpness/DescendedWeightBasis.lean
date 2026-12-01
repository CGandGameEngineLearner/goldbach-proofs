import New.Derivatives.Sharpness.QuotientSectionJets
import Lib.Shimura.LevelPrimeTranslationLift

/-!
# The special-fibre weight basis of the descended line

A Picard-class descent gives the change of frame on actual sections. Every
such change intertwines the two deck actions of bounded p-power order: their
scalar discrepancy would be a p-power root of unity in characteristic p.
-/

noncomputable section

namespace New.LevelPrimeJetImage

open CategoryTheory AlgebraicGeometry Module Variety

variable {k P I J : Type} [Field k] [Group P] {A Q : Over (Spec (CommRingCat.of k))}
  (L : LineBundle A.left I) (N : LineBundle Q.left J) (q : A ⟶ Q)
  (g : P → (A ⟶ A)) (g1 : g 1 = 𝟙 A) (gm : ∀ a b, g (a*b) = g a ≫ g b)
  (hg : ∀ a, g a ≫ q = q)

/-- Canonical pullbacks on the descended bundle form the deck representation. -/
def quotientDeckRep : P →* Module.End k ((N.pull q.left).H0 k) where
  toFun a := quotientDeck N q (g a) (hg a)
  map_one' := by
    ext s j B t
    change s.val j B (t ≫ (g 1).left) = s.val j B t
    rw [g1, Over.id_left, Category.comp_id]
  map_mul' a b := by
    ext s j B t
    change s.val j B (t ≫ (g (a*b)).left) = s.val j B ((t ≫ (g a).left) ≫ (g b).left)
    rw [gm, Over.comp_left, Category.assoc]

omit [Group P] in
private theorem quotientDeck_lift (a : P) :
    IsSectionLift (N.pull q.left) (N.pull q.left) (g a).left (quotientDeck N q (g a) (hg a)) :=
  isSectionLift_pullSections (RingHom.id k) (by simp) _

/-- A descended Picard class furnishes the required comparison on sections
in both directions. Finiteness here follows from the given weight basis. -/
theorem picClass_sectionEquiv [FiniteDimensional k (L.H0 k)]
    (hc : L.picClass = (N.pull q.left).picClass) :
    ∃ E : (N.pull q.left).H0 k ≃ₗ[k] L.H0 k,
      IsSectionLift L (N.pull q.left) (𝟙 A.left) E := by
  obtain ⟨f, hf⟩ := exists_isSectionLift (𝟙 A)
    (show L.picClass = (N.pull q.left).picClass.pull (𝟙 A.left) by simpa using hc)
  obtain ⟨v, hv⟩ := exists_isSectionLift (𝟙 A)
    (show (N.pull q.left).picClass = L.picClass.pull (𝟙 A.left) by simpa using hc.symm)
  have hfi := hf.injective
  have hvi := hv.injective
  let _ : FiniteDimensional k ((N.pull q.left).H0 k) := FiniteDimensional.of_injective f hfi
  have dim := le_antisymm (LinearMap.finrank_le_finrank_of_injective hfi)
    (LinearMap.finrank_le_finrank_of_injective hvi)
  exact ⟨f.linearEquivOfInjective hfi dim, hf⟩

/-- On a group with constant functions the change of frame is an equivalence
even before a finite basis of sections has been constructed. The composite
of the two changes is proportional to the identity in the opposite direction. -/
theorem picClass_sectionEquiv_of_constFunctions [AddObj A] (hA : HasConstFunctions A.hom)
    (hc : L.picClass = (N.pull q.left).picClass) :
    ∃ E : (N.pull q.left).H0 k ≃ₗ[k] L.H0 k,
      IsSectionLift L (N.pull q.left) (𝟙 A.left) E := by
  obtain ⟨f, hf⟩ := exists_isSectionLift (𝟙 A)
    (show L.picClass = (N.pull q.left).picClass.pull (𝟙 A.left) by simpa using hc)
  obtain ⟨v, hv⟩ := exists_isSectionLift (𝟙 A)
    (show (N.pull q.left).picClass = L.picClass.pull (𝟙 A.left) by simpa using hc.symm)
  have comp : IsSectionLift L L (𝟙 A.left) (f ∘ v) := by simpa using hf.comp hv
  let F : L.H0 k →ₗ[k] L.H0 k := pullSections (f := 𝟙 A.left) (RingHom.id k) (by simp) (.refl L)
  have plain : IsSectionLift L L (𝟙 A.left) F := isSectionLift_pullSections _ _ _
  obtain ⟨c, compare⟩ := plain.exists_eq_smul hA comp
  refine ⟨LinearEquiv.ofBijective f ⟨hf.injective, fun s ↦ ⟨c • v s, ?_⟩⟩, hf⟩
  rw [map_smul, ← show F s = c • f (v s) from compare s]
  ext i B t
  exact congrArg (s.val i B) (Category.comp_id t)

include g1 gm in
/-- The comparison intertwines the deck actions without a choice of phases.
The p-primary condition is essential here and perfectness is unnecessary. -/
theorem picClass_sectionEquiv_intertwines [AddObj A] (hA : HasConstFunctions A.hom)
    (p : ℕ) [ExpChar k p] (hP : ∀ a : P, ∃ m : ℕ, a^(p^m) = 1)
    (E : (N.pull q.left).H0 k ≃ₗ[k] L.H0 k) (hE : IsSectionLift L (N.pull q.left) (𝟙 A.left) E)
    (T : P →* Module.End k (L.H0 k))
    (hT : ∀ a, IsSectionLift L L (g a).left (T a))
    (a : P) (s : (N.pull q.left).H0 k) :
    E (quotientDeck N q (g a) (hg a) s) = T a (E s) := by
  let D := quotientDeckRep N q g g1 gm hg
  have hLeft : IsSectionLift L (N.pull q.left) (g a).left (E ∘ D a) := by
    simpa [D, quotientDeckRep] using hE.comp (quotientDeck_lift N q g hg a)
  have hRight : IsSectionLift L (N.pull q.left) (g a).left (T a ∘ E) := by
    simpa using (hT a).comp hE
  obtain ⟨c, hc⟩ := hLeft.exists_eq_smul hA hRight
  have hpow (n : ℕ) (v : (N.pull q.left).H0 k) :
      E ((D a ^ n) v) = c^n • (T a ^ n) (E v) := by
    induction n generalizing v with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ' c, pow_succ' (T a), mul_apply_eq_comp, mul_apply_eq_comp]
      rw [show E (D a ((D a ^ n) v)) = c • T a (E ((D a ^ n) v)) from hc _, ih,
        map_smul, smul_smul]
  obtain ⟨m, hm⟩ := hP a
  by_cases hs : E s = 0
  · change E (D a s) = T a (E s)
    rw [show E (D a s) = c • T a (E s) from hc s, hs, map_zero, smul_zero]
  have h := hpow (p^m) s
  rw [← map_pow, hm, map_one, ← map_pow, hm, map_one] at h
  have hc1 : c^(p^m) = 1 := smul_left_injective k hs <| by simpa using h.symm
  have hc' : c = 1 := by
    simpa using (ExpChar.pow_prime_pow_mul_eq_one_iff p m 1 c).mp (by simpa using hc1)
  simpa [D, quotientDeckRep, hc'] using hc s

variable {C B : Type} [Fintype P] [Fintype C] [Fintype B]

include g1 gm in
/-- Transport the physical weight basis to the pullback of the quotient
line. This supplies the comparison map, frame, and deck-permutation inputs
to `physicalJetMatrix_hev_quot` from the single Picard-class equality and
the action on the physical basis. -/
theorem exists_descendedWeightBasis [AddObj A] (hA : HasConstFunctions A.hom)
    (p : ℕ) [ExpChar k p] (hP : ∀ a : P, ∃ m : ℕ, a^(p^m) = 1)
    (hc : L.picClass = (N.pull q.left).picClass)
    (b : Basis ((P × C) × B) k (L.H0 k)) (T : P →* Module.End k (L.H0 k))
    (hT : ∀ a, IsSectionLift L L (g a).left (T a))
    (perm : ∀ h a x v, T h (b ((a,x),v)) = b ((h*a,x),v)) :
    ∃ (b₀ : Basis ((P × C) × B) k ((N.pull q.left).H0 k))
      (E : (N.pull q.left).H0 k ≃ₗ[k] L.H0 k) (f : I × J → PointFn A.left),
      IsPullbackVia L (N.pull q.left) (𝟙 A.left) E f ∧ (∀ w, E (b₀ w) = b w) ∧
      ∀ h a x v, quotientDeck N q (g h) (hg h) (b₀ ((a,x),v)) = b₀ ((h*a,x),v) := by
  let _ : FiniteDimensional k (L.H0 k) := Module.Finite.of_basis b
  obtain ⟨E, hE⟩ := picClass_sectionEquiv L N q hc
  obtain ⟨f, hf⟩ := hE
  refine ⟨b.map E.symm, E, f, hf, fun w ↦ by simp, fun h a x v ↦ E.injective ?_⟩
  rw [picClass_sectionEquiv_intertwines L N q g g1 gm hg hA p hP E ⟨f, hf⟩ T hT]
  simpa using perm h a x v

end New.LevelPrimeJetImage

end
