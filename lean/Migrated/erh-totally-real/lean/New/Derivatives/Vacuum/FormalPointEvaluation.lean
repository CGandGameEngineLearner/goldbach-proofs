import New.Derivatives.Vacuum.EtaleMatchedPoint
import Lib.GroupScheme.Tate.Evaluation
import Lib.General.Algebra.IntegralPowerSeries

/-!
# Integral points near a base point are values of the formal point

Let `A` be a scheme locally of finite type over a ring `O`, with étale coordinates `z` on an affine
open `V` (`New.IsEtaleChart`), let `β` be a ring map from `O` to the integers `New.valRingCp p` of
`ℂ_p`, let `x₀` be a point of `A` over `β` with values in these integers landing in `V`, and let
`I` be the formal point along `z` at `x₀` (`New.existsUnique_formalPoint`), a point with values in
the power series over the integers of `ℂ_p`.

Every other integral point `Q` over `β` with the same reduction as `x₀` modulo the maximal ideal is
a value of the formal point: the differences `ξ y = z y (Q) - z y (x₀)` have norm `< 1`, and `Q`
is `I` pulled back along the evaluation of power series at `ξ`.

## Main definitions and results

* `New.MarkedFrame.evalInt`: the evaluation of power series over the integers of `ℂ_p` at a point
  whose coordinates have norm `< 1`, a ring homomorphism to the integers of `ℂ_p`;
  `New.MarkedFrame.hasSum_evalInt` identifies its value with the sum of the series.
* `New.MarkedFrame.landsIn_of_residue`: a point with values in a local ring lands in an open as
  soon as its reduction modulo the maximal ideal does.
* `New.MarkedFrame.eq_evalInt_comp_formalPoint`: the statement above.
* `New.MarkedFrame.specMap_comp_atGeneric`: over `ℂ_p`, the complex point of a section of an
  abelian scheme over a valuation ring of `ℂ` is its integral point.
* `New.MarkedFrame.exists_eval_of_reduces_to_zero`: a section of an abelian scheme that reduces to
  the zero section is, over `ℂ_p`, a value of the formal point at the zero section.

## Relation to the literature

Known: for a smooth scheme over a complete valuation ring of rank one, the points with a given
reduction form an open polydisc in étale coordinates (Bosch–Lütkebohmert–Raynaud, *Néron models*,
§2.2, Prop. 11 and §2.3, Prop. 5: Hensel's lemma for smooth schemes). The proof here lifts through
the quotients by the powers of one element `ϖ` of norm `< 1`, which are square-zero extensions of
each other; finite type is used to find a single `ϖ` modulo which the two points agree.
-/

noncomputable section

namespace New.MarkedFrame

open CategoryTheory AlgebraicGeometry MvPowerSeries CommRingCat PointFn
open scoped MonoidalCategory

/-! ### Evaluation of integral power series -/

section Evaluation

/-- A power series over the integers of `ℂ_p`, read over `ℂ_p`, has coefficients of norm `≤ 1`. -/
lemma norm_coeff_map_subtype_le_one {Y : Type} {p : ℕ} [Fact p.Prime]
    (F : MvPowerSeries Y (valRingCp p)) (a : Y →₀ ℕ) :
    ‖coeff a (MvPowerSeries.map (valRingCp p).subtype F)‖ ≤ 1 := by
  rw [coeff_map]
  exact (coeff a F).property

/-- An element of the maximal ideal of the integers of `ℂ_p` has norm `< 1`. -/
lemma norm_lt_one_of_mem_maximalIdeal {p : ℕ} [Fact p.Prime] {a : valRingCp p}
    (h : a ∈ IsLocalRing.maximalIdeal (valRingCp p)) : ‖(a : ℂ_[p])‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_integer_iff_norm_eq_one] at h
  exact lt_of_le_of_ne (mem_valRingCp.1 a.property) h

/-- **Evaluation of integral power series.** For a point `ξ` whose coordinates are integers of
`ℂ_p` of norm `< 1`, the ring homomorphism sending a power series over the integers of `ℂ_p` to
its value at `ξ`, the sum of the convergent series. -/
def evalInt {Y : Type} [Fintype Y] {p : ℕ} [Fact p.Prime] (ξ : Y → valRingCp p)
    (hξ : ∀ y, ‖(ξ y : ℂ_[p])‖ < 1) : MvPowerSeries Y (valRingCp p) →+* valRingCp p where
  toFun F :=
    ⟨Tate.Evaluation.eval (fun y ↦ (ξ y : ℂ_[p])) (MvPowerSeries.map (valRingCp p).subtype F),
      Tate.Evaluation.norm_eval_le_one (norm_coeff_map_subtype_le_one F) hξ⟩
  map_one' := Subtype.ext
    ((congrArg (Tate.Evaluation.eval _) (map_one _)).trans (Tate.Evaluation.eval_one _))
  map_mul' F G := Subtype.ext
    ((congrArg (Tate.Evaluation.eval _) (map_mul _ F G)).trans
      (Tate.Evaluation.eval_mul (norm_coeff_map_subtype_le_one F)
        (norm_coeff_map_subtype_le_one G) hξ))
  map_zero' := Subtype.ext
    ((congrArg (Tate.Evaluation.eval _) (map_zero _)).trans (Tate.Evaluation.eval_zero _))
  map_add' F G := Subtype.ext
    ((congrArg (Tate.Evaluation.eval _) (map_add _ F G)).trans
      (Tate.Evaluation.eval_add (norm_coeff_map_subtype_le_one F)
        (norm_coeff_map_subtype_le_one G) hξ))

variable {Y : Type} [Fintype Y] {p : ℕ} [Fact p.Prime] (ξ : Y → valRingCp p)
  (hξ : ∀ y, ‖(ξ y : ℂ_[p])‖ < 1)

/-- The value of `New.MarkedFrame.evalInt` in `ℂ_p` is the value of the series read over `ℂ_p`. -/
lemma coe_evalInt (F : MvPowerSeries Y (valRingCp p)) :
    ((evalInt ξ hξ F : valRingCp p) : ℂ_[p]) =
      Tate.Evaluation.eval (fun y ↦ (ξ y : ℂ_[p]))
        (MvPowerSeries.map (valRingCp p).subtype F) := rfl

/-- The value of a constant series is the constant. -/
@[simp]
lemma evalInt_C (c : valRingCp p) : evalInt ξ hξ (C c) = c :=
  Subtype.ext ((congrArg (Tate.Evaluation.eval _) (MvPowerSeries.map_C _ c)).trans
    (Tate.Evaluation.eval_C _ _))

/-- The value of the variable `y` at `ξ` is the coordinate `ξ y`. -/
@[simp]
lemma evalInt_X (y : Y) : evalInt ξ hξ (MvPowerSeries.X y) = ξ y :=
  Subtype.ext ((congrArg (Tate.Evaluation.eval _) (MvPowerSeries.map_X _ y)).trans
    (Tate.Evaluation.eval_X _ y))

/-- The value of an integral series `F` at `ξ` is the sum of its terms `coeff a F * ξ ^ a`. -/
lemma hasSum_evalInt (F : MvPowerSeries Y (valRingCp p)) :
    HasSum (fun a : Y →₀ ℕ ↦ ((coeff a F : valRingCp p) : ℂ_[p]) *
        a.prod fun y n ↦ (ξ y : ℂ_[p]) ^ n)
      ((evalInt ξ hξ F : valRingCp p) : ℂ_[p]) :=
  Tate.Evaluation.hasSum_eval (norm_coeff_map_subtype_le_one F) hξ

/-- If all coordinates of `ξ` are multiples of `ϖ`, the value of a series at `ξ` is congruent to
its constant term modulo `ϖ`. -/
lemma evalInt_sub_constantCoeff_mem (F : MvPowerSeries Y (valRingCp p)) (ϖ : valRingCp p)
    (h : ∀ y, ξ y ∈ Ideal.span {ϖ}) :
    evalInt ξ hξ F - constantCoeff F ∈ Ideal.span {ϖ} := by
  rw [Ideal.mem_span_singleton, valRingCp.dvd_iff_norm_le]
  have hr : ∀ y, ‖(ξ y : ℂ_[p])‖ ≤ ‖(ϖ : ℂ_[p])‖ := fun y ↦
    (valRingCp.dvd_iff_norm_le _ _).1 (Ideal.mem_span_singleton.1 (h y))
  have hf := norm_coeff_map_subtype_le_one F
  have h1 := Tate.Evaluation.norm_eval_sub_constantCoeff_le hf hξ (norm_nonneg (ϖ : ℂ_[p]))
    fun a ha ↦ (Tate.Evaluation.norm_term_le hf hr a).trans
      (pow_le_of_le_one (norm_nonneg _) (mem_valRingCp.1 ϖ.property)
        ((Finsupp.degree_eq_zero_iff a).not.mpr ha))
  rw [constantCoeff_map] at h1
  exact h1

end Evaluation

/-! ### Auxiliary algebra -/

section Algebra

/-- Ring maps out of the target of a ring map of finite type are determined by their composite
with it and by their values at finitely many elements. -/
lemma exists_finset_ringHom_ext {B₀ B : Type} [CommRing B₀] [CommRing B] {j : B₀ →+* B}
    (hj : j.FiniteType) :
    ∃ s : Finset B, ∀ {T : Type} [CommRing T] (φ ψ : B →+* T),
      φ.comp j = ψ.comp j → (∀ g ∈ s, φ g = ψ g) → φ = ψ := by
  let _ := j.toAlgebra
  obtain ⟨s, hs⟩ := (hj : Algebra.FiniteType B₀ B).out
  refine ⟨s, fun φ ψ hb hg ↦ RingHom.ext fun b ↦ ?_⟩
  have hb' : b ∈ Algebra.adjoin B₀ (s : Set B) := hs ▸ Algebra.mem_top
  induction hb' using Algebra.adjoin_induction with
  | mem x hx => exact hg x hx
  | algebraMap r => exact RingHom.congr_fun hb r
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

/-- Finitely many integers of `ℂ_p` of norm `< 1` have a common divisor of norm `< 1`. -/
lemma exists_dvd_of_norm_lt_one {p : ℕ} [Fact p.Prime] (T : Finset (valRingCp p))
    (hT : ∀ t ∈ T, ‖(t : ℂ_[p])‖ < 1) :
    ∃ ϖ : valRingCp p, ‖(ϖ : ℂ_[p])‖ < 1 ∧ ∀ t ∈ T, ϖ ∣ t := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp, by simp⟩
  · obtain ⟨ϖ, hϖ, hmax⟩ := T.exists_max_image (fun t ↦ ‖(t : ℂ_[p])‖) hne
    exact ⟨ϖ, hT ϖ hϖ, fun t ht ↦ (valRingCp.dvd_iff_norm_le _ _).2 (hmax t ht)⟩

variable {R : Type} [CommRing R]

/-- The reduction of a ring modulo the `n`-th power of an element `ϖ`. -/
abbrev redPow (ϖ : R) (n : ℕ) : R →+* R ⧸ Ideal.span {ϖ ^ n} := Ideal.Quotient.mk _

lemma span_pow_succ_le (ϖ : R) (n : ℕ) :
    Ideal.span {ϖ ^ (n + 1)} ≤ Ideal.span {ϖ ^ n} :=
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow ϖ n.le_succ)

/-- For `1 ≤ n`, the map from `R` modulo `ϖ ^ (n + 1)` to `R` modulo `ϖ ^ n` is a square-zero
extension. -/
lemma isSqZeroExt_factor_span_pow (ϖ : R) {n : ℕ} (hn : 1 ≤ n) :
    IsSqZeroExt (ofHom (Ideal.Quotient.factor (span_pow_succ_le ϖ n))) where
  coe_surjective q := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  mul_eq_zero {a b} ha hb := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have ha' : a ∈ Ideal.span {ϖ ^ n} := Ideal.Quotient.eq_zero_iff_mem.1 ha
    have hb' : b ∈ Ideal.span {ϖ ^ n} := Ideal.Quotient.eq_zero_iff_mem.1 hb
    rw [← map_mul]
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    rw [Ideal.mem_span_singleton] at ha' hb' ⊢
    exact (pow_dvd_pow ϖ (by omega : n + 1 ≤ n + n)).trans
      (by rw [pow_add]; exact mul_dvd_mul ha' hb')

end Algebra

/-! ### Points with values in a local ring -/

section Local

/-- A point with values in a local ring lands in an open as soon as its reduction modulo the
maximal ideal does. -/
lemma landsIn_of_residue {R : Type} [CommRing R] [IsLocalRing R] {S : Scheme.{0}} {V : S.Opens}
    {Q : Spec (of R) ⟶ S} (h : LandsIn (specMap (IsLocalRing.residue R) ≫ Q) V) :
    LandsIn Q V := by
  have : IsLocalHom (ofHom (IsLocalRing.residue R)).hom :=
    inferInstanceAs (IsLocalHom (IsLocalRing.residue R))
  rw [landsIn_iff_mem] at h ⊢
  have h_pt := Spec_closedPoint (f := ofHom (IsLocalRing.residue R))
  change Q (Spec.map (ofHom (IsLocalRing.residue R))
    (IsLocalRing.closedPoint (IsLocalRing.ResidueField R))) ∈ V at h
  rwa [h_pt] at h

end Local

/-! ### Integral points with the reduction of the base point -/

section Main

/-- **Integral points near the base point are values of the formal point.** Let `A` be locally of
finite type over `O`, with étale coordinates `z` on the affine open `V`, let `x₀` be a point over
`β` with values in the integers of `ℂ_p` landing in `V`, and let `I` be the formal point along `z`
at `x₀`. Let `Q` be another such point with the same reduction as `x₀` modulo the maximal ideal.
Then the differences `ξ y = z y (Q) - z y (x₀)` have norm `< 1`, and `Q` is `I` pulled back along
the evaluation of power series at `ξ`. -/
theorem eq_evalInt_comp_formalPoint {O Y : Type} [Fintype Y] [CommRing O] {A : Over (Spec ⟨O⟩)}
    [LocallyOfFiniteType A.hom]
    {p : ℕ} [Fact p.Prime] {V : A.left.Opens} {z : Y → Γ(A.left, V)}
    (hV : IsAffineOpen V) (hz : IsEtaleChart A.hom V z)
    {β : O →+* valRingCp p}
    {x₀ : Spec (of (valRingCp p)) ⟶ A.left} (hx₀_f : x₀ ≫ A.hom = specMap β)
    (hx₀_V : LandsIn x₀ V)
    {I : Spec (of (MvPowerSeries Y (valRingCp p))) ⟶ A.left}
    (hI_f : I ≫ A.hom = specMap ((C (σ := Y) (R := valRingCp p)).comp β))
    (hI_V : LandsIn I V)
    (hI_coords : ∀ y, ofSection (z y) _ I = C (ofSection (z y) _ x₀) + MvPowerSeries.X y)
    (hI_const : specMap (constantCoeff (σ := Y) (R := valRingCp p)) ≫ I = x₀)
    {Q : Spec (of (valRingCp p)) ⟶ A.left} (hQ_f : Q ≫ A.hom = specMap β) (hQ_V : LandsIn Q V)
    (hQ_res : specMap (IsLocalRing.residue (valRingCp p)) ≫ Q =
      specMap (IsLocalRing.residue (valRingCp p)) ≫ x₀) :
    ∃ (ξ : Y → valRingCp p) (hξ : ∀ y, ‖(ξ y : ℂ_[p])‖ < 1),
      (∀ y, ξ y = ofSection (z y) _ Q - ofSection (z y) _ x₀) ∧
      Q = specMap (evalInt ξ hξ) ≫ I := by
  classical
  -- The ring maps `Γ(A, V) → _` of the three points.
  let q : Γ(A.left, V) →+* valRingCp p := (evalSection Q hQ_V).hom
  let q₀ : Γ(A.left, V) →+* valRingCp p := (evalSection x₀ hx₀_V).hom
  let qI : Γ(A.left, V) →+* MvPowerSeries Y (valRingCp p) := (evalSection I hI_V).hom
  have hq (g : Γ(A.left, V)) : ofSection g _ Q = q g := ofSection_eq hQ_V g
  have hq₀ (g : Γ(A.left, V)) : ofSection g _ x₀ = q₀ g := ofSection_eq hx₀_V g
  have hqI (g : Γ(A.left, V)) : ofSection g _ I = qI g := ofSection_eq hI_V g
  have hq₀I (g : Γ(A.left, V)) : q₀ g = constantCoeff (qI g) := by
    rw [← hq₀ g, ← hqI g, ← hI_const]
    exact isRegularOn_ofSection g (ofHom (constantCoeff (σ := Y) (R := valRingCp p))) I hI_V
  -- (1) The values of a function at `Q` and at `x₀` differ by an element of norm `< 1`.
  have h_res (g : Γ(A.left, V)) : ‖((q g - q₀ g : valRingCp p) : ℂ_[p])‖ < 1 := by
    have h1 : IsLocalRing.residue (valRingCp p) (q g) =
        IsLocalRing.residue (valRingCp p) (q₀ g) := by
      rw [← hq g, ← hq₀ g]
      have e1 := isRegularOn_ofSection g (ofHom (IsLocalRing.residue (valRingCp p))) Q hQ_V
      have e2 := isRegularOn_ofSection g (ofHom (IsLocalRing.residue (valRingCp p))) x₀ hx₀_V
      exact e1.symm.trans ((congrArg (ofSection g _) hQ_res).trans e2)
    have h2 : q g - q₀ g ∈ IsLocalRing.maximalIdeal (valRingCp p) := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, h1, sub_self]
    exact norm_lt_one_of_mem_maximalIdeal h2
  -- (2) Finitely many generators of `Γ(A, V)` over `O`, and the element `ϖ`.
  have hle : V ≤ A.hom ⁻¹ᵁ ⊤ := by simp
  let j : Γ(Spec (CommRingCat.of O), ⊤) →+* Γ(A.left, V) := (A.hom.appLE ⊤ V hle).hom
  have hfin : j.FiniteType :=
    LocallyOfFiniteType.finiteType_appLE A.hom (isAffineOpen_top _) hV hle
  obtain ⟨s, hs⟩ := exists_finset_ringHom_ext hfin
  have hj {B : CommRingCat.{0}} (t : Spec B ⟶ A.left) (ht : LandsIn t V)
      (a : Γ(Spec (CommRingCat.of O), ⊤)) :
      ofSection (j a) B t = ofSection a B (t ≫ A.hom) := ofSection_appLE A.hom hle a ht
  have hqj : q.comp j = q₀.comp j := RingHom.ext fun a ↦ by
    change q (j a) = q₀ (j a)
    rw [← hq, ← hq₀, hj Q hQ_V, hj x₀ hx₀_V, hQ_f, hx₀_f]
  let ξ : Y → valRingCp p := fun y ↦ q (z y) - q₀ (z y)
  have hξ : ∀ y, ‖(ξ y : ℂ_[p])‖ < 1 := fun y ↦ h_res (z y)
  obtain ⟨ϖ, hϖ, hdvd⟩ := exists_dvd_of_norm_lt_one
    (s.image (fun g ↦ q g - q₀ g) ∪ Finset.univ.image ξ) (by
      intro t ht
      rcases Finset.mem_union.1 ht with h | h
      · obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 h
        exact h_res g
      · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 h
        exact hξ y)
  have hξϖ : ∀ y, ξ y ∈ Ideal.span {ϖ} := fun y ↦ Ideal.mem_span_singleton.2
    (hdvd _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))))
  -- The candidate: the formal point evaluated at `ξ`.
  let Q' : Spec (of (valRingCp p)) ⟶ A.left := specMap (evalInt ξ hξ) ≫ I
  have hQ'_V : LandsIn Q' V := hI_V.comp _
  have hQ'_f : Q' ≫ A.hom = specMap β := by
    change (specMap (evalInt ξ hξ) ≫ I) ≫ A.hom = _
    rw [Category.assoc, hI_f, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ evalInt_C ξ hξ (β a)))
  have hq' (g : Γ(A.left, V)) : ofSection g _ Q' = evalInt ξ hξ (qI g) := by
    rw [← hqI g]
    exact isRegularOn_ofSection g (ofHom (evalInt ξ hξ)) I hI_V
  -- (3) `Q` and the candidate have the same coordinates.
  have h_coord (y : Y) : ofSection (z y) _ Q' = ofSection (z y) _ Q := by
    rw [hq', ← hqI, hI_coords, hq₀, hq, map_add]
    exact (congrArg₂ (· + ·) (evalInt_C ξ hξ _) (evalInt_X ξ hξ y)).trans (add_sub_cancel _ _)
  -- (4) They agree modulo every power of `ϖ`.
  have key : ∀ n : ℕ, 1 ≤ n →
      specMap (redPow ϖ n) ≫ Q = specMap (redPow ϖ n) ≫ Q' := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine point_eq_of_ofSection_eq hV (hQ_V.comp _) (hQ'_V.comp _) fun g ↦ ?_
      rw [isRegularOn_ofSection g (ofHom (redPow ϖ 1)) Q hQ_V,
        isRegularOn_ofSection g (ofHom (redPow ϖ 1)) Q' hQ'_V, hq, hq']
      have h1 : redPow ϖ 1 (q g) = redPow ϖ 1 (q₀ g) :=
        RingHom.congr_fun (hs ((redPow ϖ 1).comp q) ((redPow ϖ 1).comp q₀)
          (by rw [RingHom.comp_assoc, RingHom.comp_assoc, hqj]) fun g hg ↦
            Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (by
              rw [pow_one]
              exact hdvd _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg))))) g
      have h2 : redPow ϖ 1 (evalInt ξ hξ (qI g)) = redPow ϖ 1 (q₀ g) := by
        rw [hq₀I]
        refine Ideal.Quotient.eq.2 ?_
        rw [pow_one]
        exact evalInt_sub_constantCoeff_mem ξ hξ (qI g) ϖ hξϖ
      exact h1.trans h2.symm
    | succ n hn ih =>
      have hsq := isSqZeroExt_factor_span_pow ϖ hn
      let ψ : of (valRingCp p ⧸ Ideal.span {ϖ ^ (n + 1)}) ⟶ of (valRingCp p ⧸ Ideal.span {ϖ ^ n}) :=
        ofHom (Ideal.Quotient.factor (span_pow_succ_le ϖ n))
      have hψ (P : Spec (of (valRingCp p)) ⟶ A.left) :
          Spec.map ψ ≫ specMap (redPow ϖ (n + 1)) ≫ P = specMap (redPow ϖ n) ≫ P := by
        rw [← Category.assoc, ← Spec.map_comp]
        rfl
      have h_over (P : Spec (of (valRingCp p)) ⟶ A.left) (hP : P ≫ A.hom = specMap β) :
          (specMap (redPow ϖ (n + 1)) ≫ P) ≫ A.hom = specMap ((redPow ϖ (n + 1)).comp β) := by
        rw [Category.assoc, hP, ← Spec.map_comp]
        rfl
      have hx_over : (specMap (redPow ϖ n) ≫ Q) ≫ A.hom =
          Spec.map ψ ≫ specMap ((redPow ϖ (n + 1)).comp β) := by
        rw [Category.assoc, hQ_f, ← Spec.map_comp, ← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ rfl))
      have hx_coords : ψ ∘ (fun y ↦ redPow ϖ (n + 1) (q (z y))) =
          (fun g ↦ ofSection g _ (specMap (redPow ϖ n) ≫ Q)) ∘ z := by
        funext y
        rw [Function.comp_apply, Function.comp_apply,
          isRegularOn_ofSection (z y) (ofHom (redPow ϖ n)) Q hQ_V, hq]
        rfl
      obtain ⟨_, -, h_unique⟩ := hz (specMap (redPow ϖ n) ≫ Q) _ (hQ_V.comp _) hx_over hx_coords
      have e1 := h_unique (Over.homMk (specMap (redPow ϖ (n + 1)) ≫ Q) (h_over Q hQ_f))
        ⟨hψ Q, funext fun y ↦
          (isRegularOn_ofSection (z y) (ofHom (redPow ϖ (n + 1))) Q hQ_V).trans
            (congrArg _ (hq _))⟩
      have e2 := h_unique (Over.homMk (specMap (redPow ϖ (n + 1)) ≫ Q') (h_over Q' hQ'_f))
        ⟨(hψ Q').trans ih.symm, funext fun y ↦
          (isRegularOn_ofSection (z y) (ofHom (redPow ϖ (n + 1))) Q' hQ'_V).trans
            (congrArg _ ((h_coord y).trans (hq _)))⟩
      exact congrArg (fun w ↦ w.left) (e1.trans e2.symm)
  -- (5) The powers of `ϖ` tend to zero.
  refine ⟨ξ, hξ, fun y ↦ ?_, ?_⟩
  · rw [hq, hq₀]
  · refine point_eq_of_ofSection_eq hV hQ_V hQ'_V fun g ↦ ?_
    rw [hq, hq']
    have hmem (n : ℕ) : ‖((q g - evalInt ξ hξ (qI g) : valRingCp p) : ℂ_[p])‖ ≤
        ‖(ϖ : ℂ_[p])‖ ^ (n + 1) := by
      have h := congrArg (ofSection g _) (key (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))
      rw [isRegularOn_ofSection g (ofHom (redPow ϖ (n + 1))) Q hQ_V,
        isRegularOn_ofSection g (ofHom (redPow ϖ (n + 1))) Q' hQ'_V, hq, hq'] at h
      have h' : q g - evalInt ξ hξ (qI g) ∈ Ideal.span {ϖ ^ (n + 1)} := Ideal.Quotient.eq.1 h
      rw [Ideal.mem_span_singleton, valRingCp.dvd_iff_norm_le] at h'
      exact h'.trans_eq (by simp)
    have hzero : ‖((q g - evalInt ξ hξ (qI g) : valRingCp p) : ℂ_[p])‖ = 0 := by
      have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (ϖ : ℂ_[p])) hϖ).comp
        (Filter.tendsto_add_atTop_nat 1)
      exact le_antisymm (ge_of_tendsto' hlim hmem) (norm_nonneg _)
    exact sub_eq_zero.1 (Subtype.ext (norm_eq_zero.1 hzero))

end Main

/-! ### Sections of an abelian scheme that reduce to zero -/

section Sections

/-- Over `ℂ_p`, the complex point of a section of `A` and its integral point agree. -/
theorem specMap_comp_atGeneric {X O : Type} [Fintype X] [CommRing O] [ValuativeArc O]
    {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (U : Uniformisation A (X → ℂ)) {β : O →+* valRingCp p}
    (hβ : ∀ a : O, (β a : ℂ_[p]) = ιₚ (algebraMap O ℂ a)) (u : X → ℂ) :
    specMap (ιₚ (p := p)) ≫ atGeneric U.expMap u =
      specMap (valRingCp p).subtype ≫ specMap β ≫ (U.expMap u).left := by
  have h : atGeneric U.expMap u = ValuativeArc.genericPt ≫ (U.expMap u).left := rfl
  rw [h, ValuativeArc.genericPt_eq, ← Category.assoc, ← Category.assoc, ← Spec.map_comp,
    ← Spec.map_comp]
  refine congrArg (· ≫ _) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_)))
  exact (hβ a).symm

/-- **A section that reduces to zero is a value of the formal point.** Let `A` be an abelian scheme
over a valuation ring `O` of `ℂ` with a uniformisation, `z` étale coordinates on an affine open `V`
containing the zero section, `β` a ring map from `O` to the integers of `ℂ_p` compatible with
`ιₚ`, and `I` the formal point along `z` at the zero section. If the section `exp u` has the
reduction of the zero section modulo the maximal ideal of the integers of `ℂ_p`, then its
coordinates `ξ y = z y (exp u) - z y (0)` have norm `< 1`, and over `ℂ_p` its complex point is `I`
evaluated at `ξ`. -/
theorem exists_eval_of_reduces_to_zero {X Y O : Type} [Fintype X] [Fintype Y] [CommRing O]
    [ValuativeArc O] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] {p : ℕ} [Fact p.Prime]
    [PadicPlace p] (U : Uniformisation A (X → ℂ)) {V : A.left.Opens} {z : Y → Γ(A.left, V)}
    {β : O →+* valRingCp p} (hV : IsAffineOpen V) (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left V)
    (hβ : ∀ a : O, (β a : ℂ_[p]) = ιₚ (algebraMap O ℂ a))
    {I : Spec (of (MvPowerSeries Y (valRingCp p))) ⟶ A.left}
    (hI_f : I ≫ A.hom = specMap ((C (σ := Y) (R := valRingCp p)).comp β))
    (hI_V : LandsIn I V)
    (hI_coords : ∀ y, ofSection (z y) _ I =
      C (ofSection (z y) _ (integralZero (A := A) β)) + MvPowerSeries.X y)
    (hI_const : specMap (constantCoeff (σ := Y) (R := valRingCp p)) ≫ I = integralZero β)
    (u : X → ℂ)
    (hu : specMap (IsLocalRing.residue (valRingCp p)) ≫ specMap β ≫ (U.expMap u).left =
      specMap (IsLocalRing.residue (valRingCp p)) ≫ integralZero (A := A) β) :
    ∃ (ξ : Y → valRingCp p) (hξ : ∀ y, ‖(ξ y : ℂ_[p])‖ < 1),
      (∀ y, ξ y = ofSection (z y) _ (specMap β ≫ (U.expMap u).left) -
        ofSection (z y) _ (integralZero (A := A) β)) ∧
      specMap (ιₚ (p := p)) ≫ atGeneric U.expMap u =
        specMap ((valRingCp p).subtype.comp (evalInt ξ hξ)) ≫ I := by
  have hz_f : integralZero (A := A) β ≫ A.hom = specMap β := by
    rw [integralZero, Category.assoc, Over.w]
    exact Category.comp_id _
  have hz_V : LandsIn (integralZero (A := A) β) V := h₀.comp _
  have hQ_f : (specMap β ≫ (U.expMap u).left) ≫ A.hom = specMap β := by
    rw [Category.assoc, Over.w]
    exact Category.comp_id _
  have hQ_V : LandsIn (specMap β ≫ (U.expMap u).left) V :=
    landsIn_of_residue (by rw [hu]; exact hz_V.comp _)
  obtain ⟨ξ, hξ, hξ_eq, hQ⟩ :=
    eq_evalInt_comp_formalPoint hV hz hz_f hz_V hI_f hI_V hI_coords hI_const hQ_f hQ_V hu
  refine ⟨ξ, hξ, hξ_eq, ?_⟩
  rw [specMap_comp_atGeneric U hβ u, hQ, ← Category.assoc, ← Spec.map_comp]
  rfl

end Sections

end New.MarkedFrame
