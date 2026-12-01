import Lib.CM.Colmez.LieLatticeSmooth

/-! # Reduction of a primitive integral Lie vector -/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat TrivSqZeroExt NumberField
open scoped Classical

namespace New.Arakelov

variable {K : Type} [Field K] [NumberField K]

/-- A nonzero prime ideal admits a fraction with a pole only at that
prime, of at most first order. -/
private theorem exists_pole (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ∃ c : K, ¬ IsIntegral ℤ c ∧ ∀ a ∈ w.asIdeal, ∃ b : 𝓞 K, (b : K) = c * a := by
  let I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K := w.asIdeal
  have ne : I ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr w.ne_bot
  have nle : ¬ I⁻¹ ≤ 1 := by
    intro h
    have eq : I = 1 := le_antisymm FractionalIdeal.coeIdeal_le_one (by
      calc
        1 = I⁻¹ * I := (inv_mul_cancel₀ ne).symm
        _ ≤ 1 * I := mul_le_mul_left h I
        _ = I := one_mul _)
    exact w.isPrime.ne_top (by simpa only [Ideal.one_eq_top] using FractionalIdeal.coeIdeal_eq_one.mp eq)
  obtain ⟨c,hc,hn⟩ := IsConcreteLE.not_le_iff_exists.mp nle
  refine ⟨c,fun h ↦ hn ((FractionalIdeal.mem_one_iff _).2 ⟨⟨c,h⟩,rfl⟩),fun a ha ↦ ?_⟩
  obtain ⟨b,_,hb⟩ := (FractionalIdeal.mem_inv_iff ne).1 hc _ ⟨a,ha,rfl⟩
  exact ⟨b,hb⟩

omit [NumberField K] in
/-- If the reduction of a coefficient vanishes, a simple pole can be
absorbed in that coefficient on the same principal chart. -/
private theorem pole_mul_mem_away (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {c : K}
    (pole : ∀ a ∈ w.asIdeal, ∃ b : 𝓞 K, (b : K) = c * a)
    {F : Type} [Field F] (χ : 𝓞 K →+* F) (ker : ∀ a, χ a = 0 ↔ a ∈ w.asIdeal)
    (g : 𝓞 K) (ρ : Localization.Away g →+* K)
    (comp : ρ.comp (algebraMap (𝓞 K) (Localization.Away g)) = algebraMap (𝓞 K) K)
    (u : Localization.Away g)
    (zero : ∀ h : IsUnit (χ g), IsLocalization.Away.lift g h u = 0) :
    c * ρ u ∈ Set.range ρ := by
  have alg (a : 𝓞 K) : ρ (algebraMap (𝓞 K) (Localization.Away g) a) = (a : K) :=
    DFunLike.congr_fun comp a
  let G := algebraMap (𝓞 K) (Localization.Away g) g
  have unitG : IsUnit G := IsLocalization.Away.algebraMap_isUnit g
  let v := unitG.unit⁻¹.val
  have cancel : ρ v * (g : K) = 1 := by
    rw [← alg g, ← map_mul]
    exact (congrArg ρ unitG.val_inv_mul).trans (map_one _)
  by_cases hg : g ∈ w.asIdeal
  · obtain ⟨b,hb⟩ := pole g hg
    refine ⟨algebraMap (𝓞 K) _ b * v * u,?_⟩
    simp only [map_mul,alg,hb]
    rw [mul_assoc c, mul_comm (g : K), cancel, mul_one]
  · have hg' : IsUnit (χ g) := IsUnit.mk0 _ (fun h ↦ hg ((ker _).1 h))
    let φ : Localization.Away g →+* F := IsLocalization.Away.lift g hg'
    have ϕ (a : 𝓞 K) : φ (algebraMap (𝓞 K) _ a) = χ a :=
      DFunLike.congr_fun (IsLocalization.Away.lift_comp g hg') a
    obtain ⟨n,a,eq⟩ := IsLocalization.Away.surj g u
    have h := congrArg φ eq
    simp only [map_mul,map_pow,ϕ,show φ u = 0 from zero hg',zero_mul] at h
    obtain ⟨b,hb⟩ := pole a ((ker a).1 (by simpa [eq_comm] using h))
    have hh := congrArg ρ eq
    simp only [map_mul,map_pow,alg] at hh
    refine ⟨algebraMap (𝓞 K) _ b * v ^ n,?_⟩
    simp only [map_mul,map_pow,alg,hb]
    have mulpow : ρ v ^ n * (g : K) ^ n = 1 := by rw [← mul_pow,cancel,one_pow]
    rw [← hh]
    linear_combination (norm := ring) c * ρ u * mulpow

variable {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {O : Type} [Ring O] [ModuleObj O A]

/-- On every residue fibre, a globally primitive coordinate axis gives a
nonzero tangent. The coordinate chart which defines primitivity may be
defined only at the generic origin. -/
theorem primitive_tangent_reduction_ne_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} {z : ι → Γ(A.left,V)} {m : O → Matrix ι ι (of K)}
    (hz : IsLieChart A (genericBase K) V z m) {n : ℕ} (sm : SmoothOfRelativeDimension n A.hom)
    (i : ι) (prim : ∀ c : K, c • Pi.single i (1 : K) ∈ lieLattice A z → IsIntegral ℤ c)
    {y : Over.mk (intDualBase K) ⟶ A} (hy : IsIntegralTangent A y)
    (axis : lieCoords A z y = Pi.single i 1)
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {F : Type} [Field F] (χ : 𝓞 K →+* F) (ker : ∀ a, χ a = 0 ↔ a ∈ w.asIdeal) :
    dualRestrict χ rfl y ≠ 0 := by
  classical
  intro vanish
  obtain ⟨c,nint,pole⟩ := exists_pole w
  apply nint
  apply prim
  obtain ⟨J,_,g,ρ,W,u,m',hc⟩ := exists_isChartCover (O := O) sm
  rw [mem_lieLattice_iff_of_isChartCover hc hz]
  intro j l
  let S := Localization.Away (g j)
  let ιj := algebraMap (𝓞 K) S
  let yj := dualRestrict ιj (rfl : _ = algDualBase K S) y
  have hj := isInfinitesimal_dualRestrict ιj (rfl : _ = algDualBase K S) hy
  have compare {T : Type} [CommRing T] (φ : S →+* T) {ψ : 𝓞 K →+* T}
      (comp : φ.comp ιj = ψ) :
      dualRestrict φ (show Spec.map (ofHom (dualMap φ)) ≫ algDualBase K S =
        Spec.map (ofHom (dualMap ψ)) ≫ intDualBase K by
        rw [algDualBase,← Spec.map_comp_assoc,← ofHom_comp,← dualMap_comp,comp]) yj =
      dualRestrict ψ rfl y := by
    subst ψ
    exact dualRestrict_dualRestrict ιj φ rfl _ rfl y
  have co_g := compare (ρ j) (hc.comp_algebraMap j)
  have co_y : dualRestrict (ρ j) (hc.algDualBase_comp j) yj = genericTangent A y := by
    apply Over.OverMorphism.ext
    exact congrArg CommaMorphism.left co_g
  let a := (tangentCoords (u j) yj l).snd
  have reg := congrFun (tangentCoords_dualRestrict (z := u j) (ρ j)
    (hc.algDualBase_comp j) (hc.zero_landsIn j) hj) l
  have read : lieCoords A (u j) y l = ρ j a := by
    rw [co_y] at reg
    exact (congrArg snd reg).trans (snd_dualMap _ _)
  rw [chartChange_smul _ hz (hc.isLieChart j),← axis,← lieCoords_eq_chartChange _ hz hy,
    Pi.smul_apply,smul_eq_mul,read]
  apply pole_mul_mem_away w pole χ ker _ _ (hc.comp_algebraMap j) a
  intro hg
  let φ : S →+* F := IsLocalization.Away.lift (g j) hg
  have eq := compare φ (IsLocalization.Away.lift_comp (g j) hg)
  rw [vanish] at eq
  have comm : Spec.map (ofHom (dualMap φ)) ≫ algDualBase K S =
      Spec.map (ofHom (dualMap χ)) ≫ intDualBase K := by
    rw [algDualBase,← Spec.map_comp_assoc,← ofHom_comp,← dualMap_comp,
      show φ.comp ιj = χ from IsLocalization.Away.lift_comp (g j) hg]
  have h := congrFun (tangentCoords_dualRestrict (z := u j) φ comm (hc.zero_landsIn j) hj) l
  rw [eq,tangentCoords_zero] at h
  exact (snd_dualMap φ _).symm.trans (congrArg snd h.symm)

omit [NumberField K] in
/-- A nonzero reduction has a nonzero differential coordinate on any
étale chart containing the integral origin. -/
theorem exists_tangentCoord_residue_ne_zero {R F : Type} [CommRing R] [Field F]
    {t : Spec (of (TrivSqZeroExt R R)) ⟶ Spec (of (𝓞 K))}
    {x : Over.mk t ⟶ A} (hx : IsInfinitesimal (dualFst R) x)
    {ι : Type} {V : A.left.Opens} {z : ι → Γ(A.left,V)} (chart : IsEtaleChart A.hom V z)
    (zero : LandsIn (0 : Over.mk t ⟶ A).left V) (φ : R →+* F)
    {t' : Spec (of (TrivSqZeroExt F F)) ⟶ Spec (of (𝓞 K))}
    (h : Spec.map (ofHom (dualMap φ)) ≫ t = t') (nz : dualRestrict φ h x ≠ 0) :
    ∃ j, φ (tangentCoords z x j).snd ≠ 0 := by
  by_contra! all
  apply nz
  let x' := dualRestrict φ h x
  have inf := isInfinitesimal_dualRestrict φ h hx
  have chart0 := zero_landsIn_of_dualMap φ h zero
  apply (chart.existsUnique_tangentCoords_eq chart0 (isSqZeroExt_fstHom (R := F) (M := F))
    0 (fun _ ↦ map_zero _)).unique _ ⟨by unfold IsInfinitesimal; exact comp_zero _,tangentCoords_zero⟩
  refine ⟨inf,funext fun j ↦ ?_⟩
  apply TrivSqZeroExt.ext
  · exact IsEtaleChart.map_tangentCoords_eq_zero (z := z) chart0 inf j
  · change (tangentCoords z x' j).snd = 0
    rw [show tangentCoords z x' = _ from tangentCoords_dualRestrict φ h zero hx]
    exact (snd_dualMap _ _).trans (all j)

end New.Arakelov
