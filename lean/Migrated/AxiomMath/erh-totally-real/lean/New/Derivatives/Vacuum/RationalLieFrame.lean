import New.Derivatives.Vacuum.RationalChartFrame
import Lib.CM.Colmez.TangentRestriction

/-!
# Rational Lie vectors and the rational chart of the exponential

Let `A` be a commutative group scheme over a field `K ⊆ ℂ` with complex fibre `A'`, uniformised
by `U`. A direction `w` of the uniformising space is a *rational Lie vector*
(`New.MarkedFrame.IsRationalLieVector`) if the derivative at `0` along `c ↦ exp (c • w)` is a
tangent vector of `A` over `K`: a point of `A` over the dual numbers `K[ε]`, zero modulo `ε`,
whose `ε`-part on every function regular near the zero section is the derivative of that
function along the line. This is the form over `K` of the integral Lie vectors
(`New.MarkedFrame.IsIntegralLieVector`) of the local integral models.

* `New.MarkedFrame.isRationalLieVector_of_coords`: in an étale chart `z` at the zero section,
  `w` is a rational Lie vector as soon as the derivatives of the coordinates `z i` in the
  direction `w` lie in `K`.
* `New.MarkedFrame.exists_map_eq_rationalChartSeries_of_isRationalLieVector`: if the scaled
  coordinate directions `t s • e_s` are rational Lie vectors, the coordinates of the chart along
  `w ↦ exp (t * w)` are power series over `K`, without constant term, with linearly independent
  linear terms.
* `New.MarkedFrame.exists_scale_isRationalLieVector`: complex multiplications with multipliers
  in `K` that separate the coordinates give scales `t` for which the directions `t s • e_s` are
  rational Lie vectors.

## Relation to the literature

Known: the tangent space of `A` over `K` is a `K`-form of the tangent space of the complex torus,
and the periods of `A` are the coordinates of a `K`-rational frame in the coordinates of the
uniformisation (Shimura, *Abelian varieties with complex multiplication and modular functions*,
§32; Deligne, *Valeurs de fonctions L et périodes d'intégrales*, §1.7).
-/

noncomputable section

namespace New.MarkedFrame

open CategoryTheory AlgebraicGeometry MvPowerSeries CommRingCat PointFn TrivSqZeroExt
  CartesianMonoidalCategory New.Arakelov
open scoped MonoidalCategory

variable {K : Type} [Field K] [Algebra K ℂ] {A : Over (Spec (of K))} [AddObj A]
  {A' : Over (Spec (of ℂ))} [IsAbelianScheme A']
  {p : (Over.map (specMap (algebraMap K ℂ))).obj A' ⟶ A}
  {X ι : Type} [Fintype X] [Fintype ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  (U : Uniformisation A' (X → ℂ))

/-- The direction `w` of the uniformising space is a rational Lie vector of `A`: some point `v`
of `A` over the dual numbers `K[ε]`, zero modulo `ε`, has on every function `s` regular near the
zero section the `ε`-part `d/dc s (exp (c • w))` at `c = 0`. -/
def IsRationalLieVector (U : Uniformisation A' (X → ℂ))
    (p : (Over.map (specMap (algebraMap K ℂ))).obj A' ⟶ A) (w : X → ℂ) : Prop :=
  ∃ v : Over.mk (specMap (inlHom K K)) ⟶ A,
    IsInfinitesimal (ofHom (fstHom K K K).toRingHom) v ∧
    ∀ (V : A.left.Opens), LandsIn (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left V →
      ∀ s : Γ(A.left, V), algebraMap K ℂ (ofSection s _ v.left).snd =
        deriv (fun c : ℂ ↦ ofSection s (of ℂ) (atGeneric U.expMap (c • w) ≫ p.left)) 0

omit [Algebra K ℂ] in
/-- The zero point over a base `t` is the zero section composed with `t`. -/
lemma zero_left_eq {T : Scheme} (t : T ⟶ Spec (of K)) :
    (0 : Over.mk t ⟶ A).left = t ≫ (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left := by
  have h := congrArg CommaMorphism.left
    (comp_zero (toUnit (Over.mk t)) : toUnit (Over.mk t) ≫ (0 : 𝟙_ _ ⟶ A) = 0)
  exact h.symm

/-- The zero point of the complex fibre, pushed to `A`, is the complex point of the zero
section. -/
lemma exp_zero_comp (h : IsGroupBaseChange (R := ℤ) (specMap (algebraMap K ℂ)) p) :
    atGeneric U.expMap 0 ≫ p.left =
      specMap (algebraMap K ℂ) ≫ (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left := by
  rw [atGeneric_eq]
  change (U.expMap 0).left ≫ p.left = _
  rw [map_zero]
  have := h.pullSection_comp (0 : 𝟙_ (Over (Spec (of K))) ⟶ A)
  rwa [map_zero] at this

omit [Fintype ι] in
/-- **A direction with rational chart derivatives is a rational Lie vector.** Let `z` be étale
coordinates at the zero section. If the derivatives at `0` of the coordinates `z i` along the
exponential in the direction `w` lie in `K`, the tangent vector over `K` with these coordinates
is the derivative of the exponential in the direction `w`, on every function regular near the
zero section. -/
theorem isRationalLieVector_of_coords
    (h : IsGroupBaseChange (R := ℤ) (specMap (algebraMap K ℂ)) p)
    (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left V) (w : X → ℂ) (u : ι → K)
    (hu : ∀ i, fderiv ℂ (fun w ↦ ofSection (z i) (of ℂ) (atGeneric U.expMap w ≫ p.left)) 0 w =
      algebraMap K ℂ (u i)) : IsRationalLieVector U p w := by
  let zero : Spec (of K) ⟶ A.left := (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left
  let tK : Spec (of (TrivSqZeroExt K K)) ⟶ Spec (of K) := specMap (inlHom K K)
  let ψK : of (TrivSqZeroExt K K) ⟶ of K := ofHom (fstHom K K K).toRingHom
  have h0K : LandsIn (0 : Over.mk tK ⟶ A).left V := by
    rw [zero_left_eq]
    exact h₀.comp _
  -- the tangent vector over `K` with the coordinates `u`
  obtain ⟨y, ⟨hy, hyc⟩, -⟩ := hz.existsUnique_tangentCoords_eq h0K
    (isSqZeroExt_fstHom (R := K) (M := K)) (fun i ↦ (inr (u i) : TrivSqZeroExt K K))
    (fun k ↦ fst_inr K (u k))
  have hψtK : Spec.map ψK ≫ tK = 𝟙 _ := by
    change Spec.map ψK ≫ Spec.map (ofHom (inlHom K K)) = _
    rw [← Spec.map_comp, ← Spec.map_id]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
    simp [ψK]
  have hred : Spec.map ψK ≫ y.left = zero := by
    have h1 := congrArg CommaMorphism.left hy
    change Spec.map ψK ≫ y.left = (0 : Over.mk (Spec.map ψK ≫ tK) ⟶ A).left at h1
    rw [h1, zero_left_eq, hψtK, Category.id_comp]
  have hyV {V' : A.left.Opens} (h₀' : LandsIn zero V') : LandsIn y.left V' :=
    (isSqZeroExt_fstHom (R := K) (M := K)).landsIn_of_comp (by
      change LandsIn (Spec.map ψK ≫ y.left) V'
      rw [hred]
      exact h₀')
  refine ⟨y, hy, fun V' h₀' s ↦ ?_⟩
  -- the complex family and its jet in the direction `w`
  let φ : (X → ℂ) → (Spec (of ℂ) ⟶ A.left) := fun w ↦ atGeneric U.expMap w ≫ p.left
  let b : Spec (of ℂ) ⟶ Spec (of K) := specMap (algebraMap K ℂ)
  have hφzero : φ 0 = b ≫ zero := exp_zero_comp U h
  have hbase (w : X → ℂ) : φ w ≫ A.hom = b := by
    change ((U.expMap w).left ≫ p.left) ≫ A.hom = b
    rw [Category.assoc, Over.w p]
    change (U.expMap w).left ≫ A'.hom ≫ b = b
    rw [← Category.assoc, Over.w (U.expMap w)]
    exact Category.id_comp _
  have hφ0 : LandsIn (φ 0) V := landsIn_exp_zero_comp U h h₀
  have hφ0' : LandsIn (φ 0) V' := landsIn_exp_zero_comp U h h₀'
  obtain ⟨h_hol, -⟩ := U.isHolomorphicImmersionAt_of_isPullback h.isPullback 0
  obtain ⟨τ, hτ⟩ := h_hol.exists_isJet (M := ℂ) (LinearMap.applyₗ w)
  let cst : Spec (of (TrivSqZeroExt ℂ ℂ)) ⟶ Spec (of ℂ) :=
    specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ))
  let ψ : of (TrivSqZeroExt ℂ ℂ) ⟶ of ℂ := ofHom (fstHom ℂ ℂ ℂ).toRingHom
  let χ : of (TrivSqZeroExt K K) ⟶ of (TrivSqZeroExt ℂ ℂ) := ofHom (dualMap (algebraMap K ℂ))
  have hτb : τ ≫ A.hom = cst ≫ b := hτ.comp_base_eq hbase
  have hψc : Spec.map ψ ≫ cst = 𝟙 _ := by
    change Spec.map ψ ≫ Spec.map (ofHom (algebraMap ℂ (TrivSqZeroExt ℂ ℂ))) = _
    rw [← Spec.map_comp, ← Spec.map_id]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
    simp [ψ]
  have hχt : Spec.map χ ≫ tK = cst ≫ b := by
    change Spec.map χ ≫ Spec.map (ofHom (inlHom K K)) =
      Spec.map (ofHom (algebraMap ℂ (TrivSqZeroExt ℂ ℂ))) ≫ Spec.map (ofHom (algebraMap K ℂ))
    rw [← Spec.map_comp, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
    simp [χ, dualMap, algebraMap_eq_inl]
  have hχψ : Spec.map ψ ≫ Spec.map χ = b ≫ Spec.map ψK := by
    change _ = Spec.map (ofHom (algebraMap K ℂ)) ≫ Spec.map ψK
    rw [← Spec.map_comp, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
    simp [χ, ψ, ψK, dualMap]
  have hx : φ 0 ≫ A.hom = Spec.map ψ ≫ cst ≫ b := by
    rw [← Category.assoc, hψc, Category.id_comp, hbase]
  -- the coordinates of the zero section
  have hz0 (i : ι) : ofSection (z i) (of ℂ) (φ 0) = algebraMap K ℂ (ofSection (z i) (of K) zero) := by
    rw [hφzero]
    exact isRegularOn_ofSection (z i) (ofHom (algebraMap K ℂ)) zero h₀
  have hzK (i : ι) : ofSection (z i) _ y.left =
      inl (ofSection (z i) (of K) zero) + inr (u i) := by
    have h1 : tangentCoords z y i = inr (u i) := congrFun hyc i
    have h2 : ofSection (z i) _ (0 : Over.mk tK ⟶ A).left = inl (ofSection (z i) (of K) zero) := by
      rw [zero_left_eq]
      exact isRegularOn_ofSection (z i) (ofHom (inlHom K K)) zero h₀
    change ofSection (z i) _ y.left - ofSection (z i) _ (0 : Over.mk tK ⟶ A).left = _ at h1
    rw [h2] at h1
    rw [← h1]
    ring
  obtain ⟨y', -, huniq⟩ := hz (ψ := ψ) (t := cst ≫ b) (φ 0)
    (fun i ↦ inl (ofSection (z i) (of ℂ) (φ 0)) + inr (algebraMap K ℂ (u i))) hφ0 hx
    (by funext i; simp [ψ])
  have h1 := huniq (Over.homMk τ hτb) ⟨hτ.fst_comp, funext fun i ↦ by
    change ofSection (z i) _ τ = _
    rw [hτ.ofSection_eq hφ0 (z i)]
    change inl _ + inr (fderiv ℂ (fun w ↦ ofSection (z i) (of ℂ) (φ w)) 0 w) = _
    rw [hu i]⟩
  have h2 := huniq (Over.homMk (Spec.map χ ≫ y.left) (by
      change (Spec.map χ ≫ y.left) ≫ A.hom = cst ≫ b
      rw [Category.assoc, Over.w y]
      exact hχt)) ⟨by
        change Spec.map ψ ≫ Spec.map χ ≫ y.left = φ 0
        rw [← Category.assoc, hχψ, Category.assoc, hred, hφzero], funext fun i ↦ by
    have h3 := isRegularOn_ofSection (z i) χ y.left (hyV h₀)
    change ofSection (z i) _ (Spec.map χ ≫ y.left) = _
    rw [h3, hzK i, hz0 i]
    simp [χ, dualMap]⟩
  have hτeq : τ = Spec.map χ ≫ y.left := congrArg CommaMorphism.left (h1.trans h2.symm)
  -- the value of `s` on the two sides
  have h3 := isRegularOn_ofSection s χ y.left (hyV h₀')
  have h4 := hτ.ofSection_eq hφ0' s
  rw [hτeq, h3] at h4
  have h5 := congrArg TrivSqZeroExt.snd h4
  rw [deriv_ofSection_exp_smul U h h₀' s w]
  have h6 : (χ (ofSection s _ y.left)).snd = algebraMap K ℂ (ofSection s _ y.left).snd := by
    change (dualMap (algebraMap K ℂ) (ofSection s _ y.left)).snd = _
    simp only [dualMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, snd_add, snd_inl,
      snd_inr, zero_add]
  rw [← h6, h5]
  simp

/-- **The rational chart of the exponential from rational Lie vectors.** Let `z` be étale
coordinates of `A` at the zero section, as many as the dimension of the uniformisation. If the
scaled coordinate directions `t s • e_s` are rational Lie vectors, the coordinates `z` along
`w ↦ exp (t * w)` are power series over `K` without constant term, with linearly independent
linear terms. -/
theorem exists_map_eq_rationalChartSeries_of_isRationalLieVector [Countable K] [DecidableEq X]
    (h : IsGroupBaseChange (R := ℤ) (specMap (algebraMap K ℂ)) p)
    (hV : IsAffineOpen V) (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left V)
    (hcard : Fintype.card ι = Fintype.card X) (t : X → ℂ) (ht : ∀ s, t s ≠ 0)
    (hv : ∀ s, IsRationalLieVector U p (Pi.single s (t s)))
    {x : Spec (of (MvPowerSeries X ℂ)) ⟶ A'.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x) :
    ∃ T : ι → MvPowerSeries X K,
      (∀ i, (T i).map (algebraMap K ℂ) = rationalChartSeries z p x i) ∧
      (∀ i, constantCoeff (T i) = 0) ∧
      ∀ a : ι → K, (∀ s : X, ∑ k, a k * coeff (Finsupp.single s 1) (T k) = 0) → a = 0 := by
  have hhol : HolomorphicAt (fun w : X → ℂ ↦ atGeneric U.expMap ((1 : X → ℂ) * w)) 0 := by
    have hfam : (fun w : X → ℂ ↦ atGeneric U.expMap ((1 : X → ℂ) * w)) =
        fun w ↦ atGeneric U.expMap w := funext fun w ↦ by rw [one_mul]
    rw [hfam]
    exact (U.immersive 0).1
  obtain ⟨x₁, hx₁⟩ := exists_isTaylorPoint _ hhol
  obtain ⟨-, -, hrows⟩ := linear_rationalChartSeries_invertible U h hz h₀ hcard hx₁
  have hlinear (i : ι) (s : X) := coeff_single_rationalChartSeries U t h h₀ hx₁ hx (z := z) i s
  have hlin : ∀ i s, coeff (Finsupp.single s 1) (rationalChartSeries z p x i) ∈
      (algebraMap K ℂ).range := by
    intro i s
    obtain ⟨v, -, hval⟩ := hv s
    refine ⟨(ofSection (z i) _ v.left).snd, ?_⟩
    rw [hval V h₀ (z i), deriv_ofSection_exp_smul U h h₀ (z i),
      ← sum_mul_coeff_single_rationalChartSeries U h h₀ hx₁ i, hlinear,
      Finset.sum_eq_single s (fun s' _ hs' ↦ by simp [Pi.single_eq_of_ne hs'])
        (fun hs ↦ absurd (Finset.mem_univ s) hs), Pi.single_eq_same]
  have hJ : ∀ a : ι → K, (∀ s : X, ∑ k, algebraMap K ℂ (a k) *
      coeff (Finsupp.single s 1) (rationalChartSeries z p x k) = 0) → a = 0 := by
    intro a ha
    have h1 := hrows (fun k ↦ algebraMap K ℂ (a k)) fun s ↦ by
      have h2 := ha s
      simp only [hlinear] at h2
      have h3 : ∑ k, algebraMap K ℂ (a k) *
          (t s * coeff (Finsupp.single s 1) (rationalChartSeries z p x₁ k)) =
          t s * ∑ k, algebraMap K ℂ (a k) *
            coeff (Finsupp.single s 1) (rationalChartSeries z p x₁ k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h3] at h2
      exact (mul_eq_zero.1 h2).resolve_left (ht s)
    funext k
    exact (algebraMap K ℂ).injective ((congrFun h1 k).trans (map_zero _).symm)
  obtain ⟨T, hT, hT0⟩ := exists_map_eq_rationalChartSeries U t h hV hz h₀ hx hlin hJ
  refine ⟨T, hT, hT0, fun a ha ↦ hJ a fun s ↦ ?_⟩
  have h1 := congrArg (algebraMap K ℂ) (ha s)
  rw [map_sum, map_zero] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, ← hT k, coeff_map]

/-- **Scales with rational Lie vectors from complex multiplications.** Let `z` be étale
coordinates of `A` at the zero section, as many as the dimension of the uniformisation, and let
`r a` be endomorphisms of `A` fixing the zero section, lying under endomorphisms `r' a` of the
complex fibre that act on the Lie coordinates by multipliers `χ a s` in `K` separating the
coordinates. Then there are non-zero scales `t` such that every scaled coordinate direction
`t s • e_s` is a rational Lie vector of `A`. -/
theorem exists_scale_isRationalLieVector [Countable K] [DecidableEq X] {𝒜 : Type*}
    (h : IsGroupBaseChange (R := ℤ) (specMap (algebraMap K ℂ)) p)
    (hV : IsAffineOpen V) (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left V)
    (hcard : Fintype.card ι = Fintype.card X)
    (χ : 𝒜 → X → K) (r : 𝒜 → (A ⟶ A)) (r' : 𝒜 → (A' ⟶ A'))
    (hr : ∀ a (v : X → ℂ),
      U.expMap ((fun s ↦ algebraMap K ℂ (χ a s)) * v) = U.expMap v ≫ r' a)
    (hrr : ∀ a, (r' a).left ≫ p.left = p.left ≫ (r a).left)
    (hr0 : ∀ a, (0 : 𝟙_ (Over (Spec (of K))) ⟶ A) ≫ r a = 0)
    (hsep : ∀ s s', s ≠ s' → ∃ a, χ a s ≠ χ a s') :
    ∃ t : X → ℂ, (∀ s, t s ≠ 0) ∧ ∀ s, IsRationalLieVector U p (Pi.single s (t s)) := by
  have hhol : HolomorphicAt (fun w : X → ℂ ↦ atGeneric U.expMap ((1 : X → ℂ) * w)) 0 := by
    have hfam : (fun w : X → ℂ ↦ atGeneric U.expMap ((1 : X → ℂ) * w)) =
        fun w ↦ atGeneric U.expMap w := funext fun w ↦ by rw [one_mul]
    rw [hfam]
    exact (U.immersive 0).1
  obtain ⟨x₁, hx₁⟩ := exists_isTaylorPoint _ hhol
  choose M hM using fun a ↦ exists_matrix_linear_rationalChartSeries U 1 h hV hz h₀ hx₁
    (fun s ↦ algebraMap K ℂ (χ a s)) (r a) (r' a) (hr a) (hrr a) (hr0 a)
  obtain ⟨hspan, hindep, -⟩ := linear_rationalChartSeries_invertible U h hz h₀ hcard hx₁
  obtain ⟨t, ht, hK⟩ := exists_scale_rational_frame
    (fun i s ↦ coeff (Finsupp.single s 1) (rationalChartSeries z p x₁ i)) hspan hindep M χ
    (fun a i s ↦ hM a i s) hsep
  refine ⟨t, ht, fun s ↦ ?_⟩
  choose u hu using fun i ↦ hK i s
  refine isRationalLieVector_of_coords U h hz h₀ _ u fun i ↦ ?_
  rw [← sum_mul_coeff_single_rationalChartSeries U h h₀ hx₁ i, hu i,
    Finset.sum_eq_single s (fun s' _ hs' ↦ by simp [Pi.single_eq_of_ne hs'])
      (fun hs ↦ absurd (Finset.mem_univ s) hs), Pi.single_eq_same]

end New.MarkedFrame
