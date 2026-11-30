import New.Derivatives.Vacuum.MarkedThetaSymmetry

/-! # Constructing the marked frame from an ordinary theta coordinate -/

noncomputable section

set_option maxHeartbeats 200000
namespace New.MarkedFrame

open scoped Pointwise
open CategoryTheory AlgebraicGeometry NumberField MvPowerSeries Space Variety ERH.VacuumDescent

variable {p : ℕ} [Fact p.Prime] [PadicPlace p] {E n O κ ι Y : Type}
    [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    {U : Uniformisation A (InfinitePlace E × n → ℂ)} {L : LineBundle A.left κ} {N : LineBundle A.left ι}
    {W : Space E n 1} [W.IsStd] {φ : 𝒮 W} {q : ℕ} {t : InfinitePlace E → ℂ}
    {χ : (InfinitePlace E × n → ℂ) → ℂ} {θ : (InfinitePlace E × n → ℂ) → ι → ℂ}

private theorem exists_coordinate_vector (H : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (hΛ : U.lattice = realLattice E n) (hq : q ≠ 0)
    (hχ : ∀ γ ∈ idealLattice E n, χ (realImage γ) = (stdLattice.semichar (finiteImage (q • γ)))⁻¹)
    (i : ι) : ∃ ψ ∈ W.finitePart, ∀ z, Space.entireTheta ψ (q • z) = θ z i := by
  let g (z : InfinitePlace E × n → ℂ) := θ ((q : ℂ)⁻¹ • z) i
  have hinv (z : InfinitePlace E × n → ℂ) : (q : ℂ)⁻¹ • (q • z) = z := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hq)]
  have hmul (z : InfinitePlace E × n → ℂ) : q • ((q : ℂ)⁻¹ • z) = z := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.mpr hq)]
  have hg : IsThetaFunction (star (q : E) • idealLattice E n) g := by
    refine isThetaFunction_iff_ahMultiplier.mpr ⟨(H.mem_thetaSpace i).1.comp (by fun_prop), ?_⟩
    rintro _ ⟨γ,hγ,rfl⟩ z
    change g (z + realImage (star (q : E) • γ)) = ahMultiplier (star (q : E) • γ) z * g z
    rw [star_natCast, Nat.cast_smul_eq_nsmul]
    have hl : realImage γ ∈ U.lattice := hΛ ▸ mem_realLattice.mpr ⟨γ,hγ,rfl⟩
    have hreal : realImage (q • γ) = q • realImage γ := map_nsmul realImageHom _ _
    dsimp only [g, ahMultiplier]
    rw [hreal, smul_add, hinv]
    have h := (H.mem_thetaSpace i).2 _ hl ((q : ℂ)⁻¹ • z)
    change θ _ i = χ _ * Complex.exp (fockForm _ (q • realImage γ) (q • ((q : ℂ)⁻¹ • z)) +
      fockForm _ (q • realImage γ) (q • realImage γ) / 2) * θ _ i at h
    rw [hmul, hχ _ hγ] at h
    exact h
  obtain ⟨ψ,hψ,he⟩ := W.exists_entireTheta_eq_of_isThetaFunction (δ := (q : E))
    (coe_mem_Ô (q : 𝓞 E)) (pow_ne_zero 2 hq) (by simp [sq]) hg
  exact ⟨ψ,hψ,fun z ↦ by rw [he]; exact congrArg (fun u ↦ θ u i) (hinv z)⟩

/-- A single nonvanishing coordinate of the presentation has an actual Weil
vector. Its jet at the marked axes gives the frame; the regular change of
trivialization is the identity. -/
theorem exists_clearedThetaChart [Fintype Y] (H : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (hΛ : U.lattice = realLattice E n) (hq : q ≠ 0)
    (hpull : N.picClass = (L.pull (q • 𝟙 A).left).picClass)
    (hsec : (fun z ↦ Space.entireTheta φ (q • z)) ∈ LinearMap.range (thetaEval H))
    (hφ : IsThetaFunction (idealLattice E n) (Space.entireTheta φ)) (hφ0 : Space.entireTheta φ ≠ 0)
    (M : MatchedFormalPoint (atGeneric U.expMap) (fun z ↦ t z.1) p Y)
    (i : ι) (hi : θ 0 i ≠ 0) (hc : LandsIn M.complexPoint (N.opens i))
    (hr : LandsIn M.integralPoint (N.opens i)) :
    ∃ (G : (MvPowerSeries (InfinitePlace E × n) ℂ)ˣ)
        (C : ClearedThetaChart W φ U L q t (Units.map (MvPowerSeries.map ιₚ).toMonoidHom G) ι Y),
      C.point = M ∧ C.line = N ∧ constantCoeff (G : MvPowerSeries (InfinitePlace E × n) ℂ) = θ 0 i ∧
      ∀ v, alongLine v (G : MvPowerSeries (InfinitePlace E × n) ℂ) =
        taylorAtZero (fun c : ℂ ↦ θ (c • ((fun j ↦ (q : ℂ)⁻¹ * t j.1) * v)) i) := by
  have hχ := char_realImage_of_vacuumSection H hsec hΛ hq hφ hφ0
  obtain ⟨ψ,hψ,hθ⟩ := exists_coordinate_vector (W := W) H hΛ hq hχ i
  let F := W.jetSeriesPi t ψ
  have hzero : constantCoeff F = θ 0 i := by
    have h := congrArg PowerSeries.constantCoeff (show alongLine 0 F = _ from
      (alongLine_eq_subst 0 F).trans (Space.taylor_line_eq_subst_jetSeriesPi hψ t 0).symm)
    simp [alongLine] at h
    have hz : Space.entireTheta ψ (0 : InfinitePlace E × n → ℂ) = θ 0 i := by simpa only [smul_zero] using hθ 0
    exact (constantCoeff_C _).symm.trans (h.trans hz)
  let G := (isUnit_iff_constantCoeff.mpr (hzero ▸ hi.isUnit)).unit
  let S := rescale (fun _ : InfinitePlace E × n ↦ (q : ℂ)) F
  have hS (v) : alongLine v S = taylorAtZero (fun c : ℂ ↦ θ (c • ((fun x ↦ t x.1) * v)) i) := by
    rw [show S = W.jetSeriesPi (fun τ ↦ (q : ℂ) * t τ) ψ from (W.jetSeriesPi_mul_eq_rescale (fun _ ↦ (q : ℂ)) t ψ).symm,
      alongLine_eq_subst, ← Space.taylor_line_eq_subst_jetSeriesPi hψ]
    congr 1
    funext c
    rw [← hθ]
    congr 1
    ext j
    simp [nsmul_eq_mul, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm]
  refine ⟨G,⟨N,χ,θ,H,hpull,?_,hsec,M,i,hi,hc,hr,S,hS,1,?_⟩,rfl,rfl,hzero,?_⟩
  · intro l hl
    obtain ⟨γ,hγ,rfl⟩ := mem_realLattice.mp (hΛ ▸ hl)
    rw [hχ γ hγ]
    obtain ⟨m,hm,he⟩ := (stdLattice.isOfFinOrder_semichar (finiteImage (q • γ))).exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,by rw [inv_pow, he, inv_one]⟩
  · change (MvPowerSeries.map ιₚ) (rescale _ F) = _ * _
    rw [map_rescale]
    simp [G, F, Function.comp_def]
  · intro v
    change alongLine v (W.jetSeriesPi t ψ) = _
    rw [alongLine_eq_subst, ← Space.taylor_line_eq_subst_jetSeriesPi hψ t v]
    congr 1
    funext c
    rw [← hθ]
    congr 1
    ext j
    change t j.1 * (c * v j) = q • (c * (((q : ℂ)⁻¹ * t j.1) * v j))
    rw [nsmul_eq_mul]
    field_simp

end New.MarkedFrame
