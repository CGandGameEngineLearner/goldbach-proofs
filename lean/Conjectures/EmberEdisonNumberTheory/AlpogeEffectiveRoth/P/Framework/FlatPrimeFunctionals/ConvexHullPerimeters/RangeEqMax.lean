module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.Range

@[expose] public section

open Bornology Real
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SinCosTheory

theorem cosSinIdentity_3 (θ : ℝ) (p q : EuclideanPlane) : cosSin θ (p + q) = cosSin θ p + cosSin θ q := by
  simp only [cosSin, PiLp.add_apply]; ring

theorem cosSinIdentity (θ : ℝ) (p q : EuclideanPlane) : cosSin θ (p - q) = cosSin θ p - cosSin θ q := by
  simp only [cosSin, PiLp.sub_apply]; ring

theorem cosSinIdentity_4 (θ t : ℝ) (p : EuclideanPlane) : cosSin θ (t • p) = t * cosSin θ p := by
  simp only [cosSin, PiLp.smul_apply, smul_eq_mul]; ring

theorem cosSinEqZero (θ : ℝ) : cosSin θ 0 = 0 := by simp [cosSin]

theorem cosSinEqCos (θ a b : ℝ) : cosSin θ !₂[a, b] = a * cos θ + b * sin θ := by simp [cosSin]

theorem cosSinIdentity_2 (θ : ℝ) (p : EuclideanPlane) : cosSin (θ + π) p = -cosSin θ p := by
  simp only [cosSin, cos_add_pi, sin_add_pi]; ring

theorem normEqPow_2 (p : EuclideanPlane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem normEqPow (p : EuclideanPlane) : ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
  rw [← normEqPow_2, sqrt_sq (norm_nonneg p)]

theorem cosSinLeNorm (θ : ℝ) (p : EuclideanPlane) : |cosSin θ p| ≤ ‖p‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg p)
  rw [normEqPow_2, cosSin]
  nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (p 0 * sin θ - p 1 * cos θ)]

theorem cosSinBound_3 (θ : ℝ) (p q : EuclideanPlane) : cosSin θ p ≤ cosSin θ q + dist p q := by
  have h := (le_abs_self _).trans (cosSinLeNorm θ (p - q))
  rw [cosSinIdentity, ← dist_eq_norm] at h
  linarith

theorem continuousGtCosSin (p : EuclideanPlane) : Continuous fun θ => cosSin θ p := by
  unfold cosSin; fun_prop

theorem continuousCosSin (θ : ℝ) : Continuous (cosSin θ) := by
  unfold cosSin; fun_prop

theorem cosSinBound_2 (θ θ' : ℝ) (p : EuclideanPlane) : cosSin θ p ≤ cosSin θ' p + 2 * ‖p‖ * dist θ θ' := by
  have key : ∀ (i : Fin 2) (x : ℝ), |x| ≤ |θ - θ'| → p i * x ≤ ‖p‖ * |θ - θ'| := fun i x hx =>
    (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
      mul_le_mul (PiLp.norm_apply_le p i) hx (abs_nonneg _) (norm_nonneg _)
  have h0 := key 0 _ (abs_cos_sub_cos_le θ θ')
  have h1 := key 1 _ (abs_sin_sub_sin_le θ θ')
  rw [Real.dist_eq, cosSin, cosSin]
  linarith

section sets
variable {K K' : Set EuclideanPlane} {θ : ℝ}

theorem bddAboveCosSin (hK : IsBounded K) (θ : ℝ) : BddAbove (cosSin θ '' K) := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine ⟨R, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (le_abs_self _).trans ((cosSinLeNorm θ p).trans (hR p hp))

theorem cosSinBound (hK : IsBounded K) {p : EuclideanPlane} (hp : p ∈ K) (θ : ℝ) : cosSin θ p ≤ valueEqZero_7 K θ :=
  le_csSup (bddAboveCosSin hK θ) ⟨p, hp, rfl⟩

theorem cBound_4 (hNeInProof : K.Nonempty) {c : ℝ} (h : ∀ p ∈ K, cosSin θ p ≤ c) : valueEqZero_7 K θ ≤ c :=
  csSup_le (hNeInProof.image _) (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)

theorem emptyIdentity_4 : valueEqZero_7 ∅ = fun _ => 0 := by
  funext θ; simp [valueEqZero_7]

theorem cBoundHKLe (h : K ⊆ K') (hNeInProof : K.Nonempty) (hK' : IsBounded K') (θ : ℝ) : valueEqZero_7 K θ ≤ valueEqZero_7 K' θ :=
  cBound_4 hNeInProof fun _ hp => cosSinBound hK' (h hp) θ

theorem cosSinIdentity_5 (p : EuclideanPlane) (θ : ℝ) : valueEqZero_7 {p} θ = cosSin θ p := by simp [valueEqZero_7]

theorem periodicInProof (K : Set EuclideanPlane) : Function.Periodic (valueEqZero_7 K) (2 * π) := fun θ => by
  have : cosSin (θ + 2 * π) = cosSin θ := by
    funext p; simp only [cosSin, cos_add_two_pi, sin_add_two_pi]
  rw [valueEqZero_7, valueEqZero_7, this]

theorem continuousInProof_3 (hK : IsBounded K) : Continuous (valueEqZero_7 K) := by
  rcases K.eq_empty_or_nonempty with rfl | hNeInProof
  · rw [emptyIdentity_4]; exact continuous_const
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine (LipschitzWith.of_le_add_mul' (2 * R) fun θ θ' => cBound_4 hNeInProof fun p hp => ?_).continuous
  have h1 := cosSinBound_2 θ θ' p
  have h2 := cosSinBound hK hp θ'
  have h3 := mul_le_mul_of_nonneg_right (hR p hp) (dist_nonneg (x := θ) (y := θ'))
  linarith

open Pointwise in
theorem hasFiniteSupportGt (hK : IsBounded K) (hK' : IsBounded K') (h : K.Nonempty) (h' : K'.Nonempty) (θ : ℝ) :
    valueEqZero_7 (K + K') θ = valueEqZero_7 K θ + valueEqZero_7 K' θ := by
  have himage : cosSin θ '' (K + K') = cosSin θ '' K + cosSin θ '' K' :=
    Set.image_image2_distrib (cosSinIdentity_3 θ)
  rw [valueEqZero_7, himage, csSup_add (h.image _) (bddAboveCosSin hK θ) (h'.image _) (bddAboveCosSin hK' θ)]
  rfl

open Pointwise in
theorem mulIdentity_294 (K : Set EuclideanPlane) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : valueEqZero_7 (t • K) θ = t * valueEqZero_7 K θ := by
  have himage : cosSin θ '' (t • K) = t • cosSin θ '' K := by
    rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
    exact Set.image_congr fun p _ => cosSinIdentity_4 θ t p
  rw [valueEqZero_7, himage, Real.sSup_smul_of_nonneg ht]
  rfl

theorem convexHullIdentity_2 (hK : IsBounded K) : valueEqZero_7 (convexHull ℝ K) = valueEqZero_7 K := by
  rcases K.eq_empty_or_nonempty with rfl | hNeInProof
  · rw [convexHull_empty]
  funext θ
  refine le_antisymm (cBound_4 hNeInProof.convexHull fun p hp => ?_)
    (cBoundHKLe (subset_convexHull ℝ K) hNeInProof (isBounded_convexHull.2 hK) θ)
  have hlinImpl : IsLinearMap ℝ (cosSin θ) := ⟨cosSinIdentity_3 θ, cosSinIdentity_4 θ⟩
  exact convexHull_min (fun q hq => cosSinBound hK hq θ) (convex_halfSpace_le hlinImpl (valueEqZero_7 K θ)) hp

end sets

section families
variable {V : Type} [Fintype V] {θ : ℝ}

theorem isBoundedRange (y : V → EuclideanPlane) : IsBounded (Set.range y) := (Set.finite_range y).isBounded

theorem cosSinLeRange (y : V → EuclideanPlane) (v : V) (θ : ℝ) : cosSin θ (y v) ≤ valueEqZero_7 (Set.range y) θ :=
  cosSinBound (isBoundedRange y) ⟨v, rfl⟩ θ

omit [Fintype V] in
theorem rangeLeC [Nonempty V] {y : V → EuclideanPlane} {c : ℝ} (h : ∀ v, cosSin θ (y v) ≤ c) :
    valueEqZero_7 (Set.range y) θ ≤ c :=
  cBound_4 (Set.range_nonempty y) (by rintro _ ⟨v, rfl⟩; exact h v)

theorem continuousRange (y : V → EuclideanPlane) : Continuous (valueEqZero_7 (Set.range y)) :=
  continuousInProof_3 (isBoundedRange y)

omit [Fintype V] in
theorem rangeEqCos (y : V → EuclideanPlane) (θ : ℝ) :
    valueEqZero_7 (Set.range y) θ = ⨆ v, (y v 0 * cos θ + y v 1 * sin θ) := by
  rw [valueEqZero_7, ← Set.range_comp]
  rfl

theorem rangeIdentity_62 [Nonempty V] (y : V → EuclideanPlane) (c : EuclideanPlane) (θ : ℝ) :
    valueEqZero_7 (Set.range fun v => y v + c) θ = valueEqZero_7 (Set.range y) θ + cosSin θ c := by
  refine le_antisymm (rangeLeC fun v => ?_) (le_sub_iff_add_le.1 (rangeLeC fun v => ?_))
  · rw [cosSinIdentity_3]
    exact add_le_add_left (cosSinLeRange y v θ) _
  · rw [le_sub_iff_add_le, ← cosSinIdentity_3]
    exact cosSinLeRange (fun v => y v + c) v θ

theorem rangeEqMax_4 [Nonempty V] (y : V → EuclideanPlane) (b : EuclideanPlane) (θ : ℝ) :
    valueEqZero_7 (Set.range fun o : Option V => o.elim b y) θ = max (cosSin θ b) (valueEqZero_7 (Set.range y) θ) := by
  refine le_antisymm (rangeLeC ?_) (max_le ?_ (rangeLeC fun v => ?_))
  · rintro (_ | v)
    · exact le_max_left _ _
    · exact (cosSinLeRange y v θ).trans (le_max_right _ _)
  · exact cosSinLeRange (fun o : Option V => o.elim b y) none θ
  · exact cosSinLeRange (fun o : Option V => o.elim b y) (some v) θ

theorem rangeEqMax (p q : EuclideanPlane) (θ : ℝ) : valueEqZero_7 (Set.range ![p, q]) θ = max (cosSin θ p) (cosSin θ q) := by
  refine le_antisymm (rangeLeC fun i => ?_)
    (max_le (cosSinLeRange ![p, q] 0 θ) (cosSinLeRange ![p, q] 1 θ))
  fin_cases i <;> simp

theorem rangeEqMax_5 (p q r : EuclideanPlane) (θ : ℝ) :
    valueEqZero_7 (Set.range ![p, q, r]) θ = max (cosSin θ p) (max (cosSin θ q) (cosSin θ r)) := by
  refine le_antisymm (rangeLeC fun i => ?_) (max_le (cosSinLeRange ![p, q, r] 0 θ)
    (max_le (cosSinLeRange ![p, q, r] 1 θ) (cosSinLeRange ![p, q, r] 2 θ)))
  fin_cases i <;> simp

end families

end ArithmeticProofFramework.FlatRealization.SinCosTheory
