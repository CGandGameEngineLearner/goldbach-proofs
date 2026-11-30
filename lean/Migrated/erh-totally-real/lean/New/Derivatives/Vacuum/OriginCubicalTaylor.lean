import New.Derivatives.Vacuum.MarkedDivisionTaylorArc

/-! # Determining the origin basis from its quadratic coefficient

Along a parameter ray, doubling multiplies degree `n` by `2 ^ n`, whereas the
cubical fourth power multiplies the first differing coefficient by four. The
same algebraic frame on the conjugate origin arcs therefore leaves just one
coefficient to compare.
-/

noncomputable section
open New NumberField CategoryTheory AlgebraicGeometry
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

private theorem doubling_ext {f g H : PowerSeries ℂ}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1)
    (hH : PowerSeries.constantCoeff H = 1)
    (h₁ : PowerSeries.rescale 2 f = f ^ 4 * H)
    (h₂ : PowerSeries.rescale 2 g = g ^ 4 * H)
    (hq : PowerSeries.coeff 2 f = PowerSeries.coeff 2 g) : f = g := by
  let D := f - g
  let T := (f ^ 3 + f ^ 2 * g + f * g ^ 2 + g ^ 3) * H
  have ht : PowerSeries.coeff 0 T = 4 := by
    simp [T, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, hg, hH]
    norm_num
  have eqn : PowerSeries.rescale 2 D = D * T := by
    dsimp only [D, T]
    rw [map_sub, h₁, h₂]
    ring
  have hz (n : ℕ) : PowerSeries.coeff n D = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases h : n = 2
      · subst n
        simpa only [D, map_sub, sub_eq_zero] using hq
      have hprod : PowerSeries.coeff n (D * T) = PowerSeries.coeff n D * 4 := by
        rw [PowerSeries.coeff_mul, ← ht]
        apply Finset.sum_eq_single (n, 0)
        · rintro ⟨i,j⟩ hij hne
          have he : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
          have hi : i < n := by
            by_contra! hn
            obtain rfl : i = n := by omega
            obtain rfl : j = 0 := by omega
            exact hne rfl
          simp [ih i hi]
        · simp
      have hc := congrArg (PowerSeries.coeff n) eqn
      rw [PowerSeries.coeff_rescale, hprod] at hc
      have hpow : (2 : ℂ) ^ n ≠ 4 := mod_cast (Nat.pow_right_injective le_rfl).ne h
      exact (mul_eq_zero.mp (show ((2 : ℂ) ^ n - 4) * PowerSeries.coeff n D = 0 by
        linear_combination hc)).resolve_left (sub_ne_zero.mpr hpow)
  ext n
  exact sub_eq_zero.mp (by simpa only [D, map_sub] using hz n)

variable {L E E' : Type} [Field L] [Field E] [CMType E] [WeilData E]
  [Field E'] [CMType E'] [WeilData E'] {ι : L →+* ℂ}
  {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
local notation "V" => InfinitePlace E × Unit → ℂ

private theorem SignedCharts.basisTaylor_rescale (C : SignedCharts ι M E)
    {k : M.chart} (hk : LandsIn (C.point 0) (M.line.opens k))
    {w : ℂ → V} (hw : AnalyticAt ℂ w 0) (hw0 : w 0 = 0)
    (hlin : ∀ z, w (2 * z) = 2 • w z) {t} (ht : IsTaylorArc (fun x ↦ C.point (w x)) t) :
    PowerSeries.rescale 2 (C.basisTaylor k w) = C.basisTaylor k w ^ 4 *
      (PowerSeries.C (M.frame 2 (fun _ ↦ k,k) _ (C.point 0))⁻¹ *
        M.frame 2 (fun _ ↦ k,k) _ t) := by
  rw [← C.basisTaylor_double k hk hw hw0 ht, SignedCharts.basisTaylor, SignedCharts.basisTaylor,
    ← taylorAtZero_comp_mul]
  simp only [hlin]

/-- When the two unshifted scheme arcs are conjugate, the normalized basis
series are conjugate as soon as their quadratic coefficients agree. -/
theorem SignedCharts.map_basisTaylor_of_quadratic (C : SignedCharts ι M E) (τ : ℂ →+* ℂ)
    (C' : SignedCharts (τ.comp ι) M E') {k : M.chart}
    (hk : LandsIn (C.point 0) (M.line.opens k))
    {w : ℂ → V} {v : ℂ → (InfinitePlace E' × Unit → ℂ)}
    (hw : AnalyticAt ℂ w 0) (hv : AnalyticAt ℂ v 0) (hw0 : w 0 = 0) (hv0 : v 0 = 0)
    (hw₂ : ∀ z, w (2 * z) = 2 • w z) (hv₂ : ∀ z, v (2 * z) = 2 • v z)
    {t} (ht : IsTaylorArc (fun x ↦ C.point (w x)) t)
    (ht' : IsTaylorArc (fun x ↦ C'.point (v x)) (specMap (PowerSeries.map τ) ≫ t))
    (hq : τ (PowerSeries.coeff 2 (C.basisTaylor k w)) = PowerSeries.coeff 2 (C'.basisTaylor k v)) :
    PowerSeries.map τ (C.basisTaylor k w) = C'.basisTaylor k v := by
  let F := PowerSeries.map τ
  let W := M.frame 2 (fun _ ↦ k,k)
  have origin : specMap τ ≫ C.point 0 = C'.point 0 := by
    have base : specMap τ ≫ complexBase ι = complexBase (τ.comp ι) := (Spec.map_comp _ _).symm
    have hpz {F : Type} [Field F] [CMType F] [WeilData F] {η : L →+* ℂ}
        (X : SignedCharts η M F) : X.point 0 = complexBase η ≫ M.origin := by
      let q : Over.mk (complexBase η) ⟶ Over.mk (𝟙 _) := Over.homMk (complexBase η)
      have h : q ≫ (0 : Over.mk (𝟙 _) ⟶ M.group) = 0 := by simp
      change (X.expMap 0).left = (q ≫ (0 : Over.mk (𝟙 _) ⟶ M.group)).left
      rw [map_zero, h]
    rw [hpz C, hpz C', ← Category.assoc, base]
  have hk' : LandsIn (C'.point 0) (M.line.opens k) := origin ▸ hk.comp _
  have hj := C.frame_lands (N := 2) hk (by simpa only [nsmul_zero] using hk)
  have rW := (M.cubical 2).1.1 (fun _ ↦ k,k)
  have htW := (ht _ W rW (by simpa only [hw0] using hj)).1
  have hT : W _ (specMap F ≫ t) = F (W _ t) := rW (CommRingCat.ofHom F) t htW
  have hZ : W _ (C'.point 0) = τ (W _ (C.point 0)) := origin ▸ rW (CommRingCat.ofHom τ) _ hj
  have h₁ := congrArg F (C.basisTaylor_rescale hk hw hw0 hw₂ ht)
  have h₂ := C'.basisTaylor_rescale hk' hv hv0 hv₂ ht'
  change _ = _ * (PowerSeries.C (W _ (C'.point 0))⁻¹ * W _ (specMap F ≫ t)) at h₂
  rw [hT, hZ] at h₂
  have rescale (s : PowerSeries ℂ) : F (PowerSeries.rescale 2 s) = PowerSeries.rescale 2 (F s) := by
    ext n
    simp only [F, PowerSeries.coeff_map, PowerSeries.coeff_rescale, map_mul, map_pow, map_ofNat]
  rw [rescale] at h₁
  simp only [F, map_mul, map_pow, PowerSeries.map_C, map_inv₀] at h₁
  apply doubling_ext (H := PowerSeries.C (τ (W _ (C.point 0)))⁻¹ * F (W _ t)) _ _ _ h₁ h₂ hq
  · change τ (PowerSeries.constantCoeff (C.basisTaylor k w)) = 1
    simp [SignedCharts.basisTaylor, constantCoeff_taylorAtZero, hw0, C.nonzero _ _ hk]
  · simp [SignedCharts.basisTaylor, constantCoeff_taylorAtZero, hv0, C'.nonzero _ _ hk']
  · have ct : PowerSeries.constantCoeff (W _ t) = W _ (C.point 0) := by
      rw [(ht _ W rW (by simpa only [hw0] using hj)).2, constantCoeff_taylorAtZero]
      exact congrArg (fun z ↦ W _ (C.point z)) hw0
    have nz := (map_ne_zero τ).2 (((M.cubical 2).2 _ _ _ hj).ne_zero)
    rw [map_mul, PowerSeries.constantCoeff_C]
    change _ * τ (PowerSeries.constantCoeff (W _ t)) = 1
    rw [ct, inv_mul_cancel₀ nz]

end ERH.VacuumDescent.CubicalFibreModel
