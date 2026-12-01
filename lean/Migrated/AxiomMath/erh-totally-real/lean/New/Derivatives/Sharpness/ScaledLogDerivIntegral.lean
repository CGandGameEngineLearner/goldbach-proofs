import New.Derivatives.Sharpness.H1CubicalCharacterBridge
import Lib.GroupScheme.Tate.LogDerivativeIntegralOfFreeRows
import Lib.GroupScheme.Tate.LogDerivativeIntegral

/-!
# Integrality of the scaled logarithmic derivative at an unramified prime, without the unit input

`ERH.GeometricSuppliers.isLeastDegUnit_logDerivative_of_unramified_eigenbases` builds, from
eigenbasis-level data at an unramified prime, the hypotheses of
`Tate.LogDerivativeUnitOfCube.isLeastDegUnit_logDerivative_of_cubicalFrame` and so obtains the
integrality of the series `C c' * rescale tL (Lg j - C (constantCoeff (Lg j)))` together with its
least-degree unit. Its application to a theta model,
`ERH.GeometricSuppliers.exists_scaledLogDeriv_isLeastDegUnit_of_unramified_eigenbases`, covers the
directions `j` which are partners of a place of `D.bPlaces` and takes the integrality in the other
directions as the hypothesis `h_other_int`.

This file does the same for the integrality clause alone, through
`Tate.LogDerivativeIntegralOfFreeRows.norm_coeff_logDerivative_le_one_of_freeRows`. The side of
the first prime, the division tower above its first level and the pairing are not needed, and the
direction is the column `j` of the Jacobian of the exponential itself.

## Main results

* `ERH.GeometricSuppliers.norm_coeff_logDerivative_le_one_of_unramified_eigenbases`: over a normed
  field, the same construction steps as in `isLeastDegUnit_logDerivative_of_unramified_eigenbases`
  (the diagonalising chart, the exponential limit, the adjoint comparison, the Jacobian of
  multiplication by `p`, the linear parts, the scalar `cj`), ending in the integrality theorem.
* `ERH.GeometricSuppliers.UnramifiedTateFreeRowsData`: the bundle of data and hypotheses on a theta
  model which that theorem needs for a direction `j`. It is to be supplied by the model side.
* `ERH.GeometricSuppliers.norm_coeff_scaledLogDeriv_le_one_of_unramified_freeRows`: integrality of
  `scaledLogDeriv` at the canonical scales `actualVarpi`, `actualKappa` in the direction `j`.
* `ERH.GeometricSuppliers.h_other_int_of_freeRowsData`: the hypothesis `h_other_int` of
  `exists_scaledLogDeriv_isLeastDegUnit_of_unramified_eigenbases` from such bundles.
* `ERH.GeometricSuppliers.UnramifiedTateEtaleCycleData`: the bundle for a direction `j` whose
  Frobenius cycle lies entirely in the CM type. The conjugate factor is then étale, the limit
  endomorphism of the conjugate prime is `0`, and no rows, charts or kernel points are needed.
* `ERH.GeometricSuppliers.norm_coeff_scaledLogDeriv_le_one_of_etaleCycle`: integrality of
  `scaledLogDeriv` at the canonical scales in such a direction, through
  `Tate.LogDerivativeIntegral.norm_coeff_logDerivative_le_one_of_zero_endomorphism`.
* `ERH.GeometricSuppliers.h_other_int_of_rowData`: the hypothesis `h_other_int` when every other
  direction carries one of the two bundles.
-/

noncomputable section

open MvPowerSeries

namespace ERH.GeometricSuppliers

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : New.Parameters kBase}

open Matrix Tate
open Tate.FormalInverse Tate.MarkedParameters Tate.DiagonalCommutant Tate.Evaluation
  Tate.LeadingCoefficient Tate.CarryWeightMinimum Tate.ScaledMulPi Tate.OccupiedRows
  Tate.MarkedCharacterValuation Tate.ParamsJacobian Tate.PartialEvaluation
  Tate.LogDerivativeUnitOfCube Tate.AdjointComparison Tate.ExponentialLimit
  Tate.DiagonalisingChart Tate.MulSeriesJacobian Tate.LogDerivativeIntegralOfFreeRows

/-- **Integrality of the scaled logarithmic derivative at an unramified prime, from the eigenbasis
of the conjugate prime.** The integrality clause of
`isLeastDegUnit_logDerivative_of_unramified_eigenbases`, for a direction `j` and a stretch of
`dd ≥ 1` free rows after the occupied row `s₀`. The hypotheses are those of that theorem without
the eigenbasis package of the first prime, the division tower, the pairing and the row relation;
the kernel point of the conjugate prime is a plain point `η`, and the adjoint eigen-relation
`hSb'_eig` is stated for the column `j` of the Jacobian of `Xe`. The duality `hdual` is kept: it
gives `dbar r ≤ 1` (for the linear parts of the chart) and the norm of `c'`, which is stated with
the radius of `d` as in the original. -/
theorem norm_coeff_logDerivative_le_one_of_unramified_eigenbases {p h : ℕ} {d dbar : ℕ → ℕ}
    {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    [hp : Fact p.Prime] (hh : 0 < h) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    -- Cubical frame over the unit ball + unit-det Jacobian of `Xe`
    {R : Subring K} (hR : ∀ a : K, a ∈ R ↔ ‖a‖ ≤ 1)
    {θ : MvPowerSeries ι K} {Xe : ι → MvPowerSeries ι K} (H : Cubical.CubicalFrame R θ Xe)
    (hX_int : ∀ i j, ‖jac Xe i j‖ ≤ 1) (hX_det : ‖(jac Xe).det‖ = 1)
    -- Multiplication by `p`
    {Sp : ι → MvPowerSeries ι K}
    (hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1) (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hXp : ∀ i, (Sp i).subst Xe = rescale (fun _ : ι ↦ (p : K)) (Xe i))
    -- (Y) Eigenbasis package for the conjugate prime
    {Sεy Sπy : ι → MvPowerSeries ι K}
    (hSεy : ∀ i a, ‖coeff a (Sεy i)‖ ≤ 1) (hSεy0 : ∀ i, constantCoeff (Sεy i) = 0)
    (hSπy : ∀ i a, ‖coeff a (Sπy i)‖ ≤ 1) (hSπy0 : ∀ i, constantCoeff (Sπy i) = 0)
    (hεqy : Tate.LimitEndomorphism.iter Sεy (p ^ h) = Sεy)
    (hπεy : ∀ i, (Sπy i).subst Sεy = (Sεy i).subst Sπy)
    (hpεy : ∀ i, (Sp i).subst Sεy = (Sεy i).subst Sp)
    (hpπy : ∀ i, (Sp i).subst Sπy = (Sπy i).subst Sp)
    {ζy : K} (hζy : IsPrimitiveRoot ζy (p ^ h - 1))
    {hgeny : Fin h → MvPowerSeries ι K} (hgeny1 : ∀ s a, ‖coeff a (hgeny s)‖ ≤ 1)
    (hgeny0 : ∀ s, constantCoeff (hgeny s) = 0)
    (hhomy : ∀ s : Fin h, (hgeny s).subst Sεy = C (ζy ^ p ^ (s : ℕ)) * hgeny s)
    {κy : Type*} [Fintype κy] [DecidableEq κy] {Vy : Matrix ι κy K} {Wy : Matrix κy ι K}
    (hVWy : Vy * Wy = 1) (hWVy : Wy * Vy = 1) {laby : κy → Option (Fin h)} {ϑy : κy → K}
    (hεVy : jac Sεy * Vy =
      Vy * Matrix.diagonal (EigenbasisFacts.eig ζy (fun s : Fin h ↦ p ^ (s : ℕ)) laby))
    (hπVy : jac Sπy * Vy = Vy * Matrix.diagonal ϑy)
    (hcardy : ∀ s : Fin h, (Finset.univ.filter fun k ↦ laby k = some s).card = dbar s)
    (hθy : ∀ k, laby k ≠ none → ‖ϑy k‖ = ‖(p : K)‖)
    {𝒩y : Set (Matrix ι ι K)}
    (hK1y : ∀ ℓ : ι → K, (∀ z, ‖ℓ z‖ ≤ 1) → ∃ c : Fin h → K, (∀ s, ‖c s‖ ≤ 1) ∧
      ∃ (m : ℕ) (n : Fin m → Matrix ι ι K) (ℓs : Fin m → ι → K), (∀ j, n j ∈ 𝒩y) ∧
        (∀ j z, ‖ℓs j z‖ ≤ 1) ∧ ℓ = ∑ s, c s • grad (hgeny s) + ∑ j, ℓs j ᵥ* n j)
    (hK2y : ∀ n ∈ 𝒩y, ∀ s : Fin h, ∃ B : Matrix ι ι K, (∀ i j, ‖B i j‖ ≤ 1) ∧
      n * CyclicBasis.proj (jac Sεy) ζy (p ^ h) (p ^ (s : ℕ)) =
        B * CyclicBasis.proj (jac Sεy) ζy (p ^ h) (p ^ (s : ℕ)) * jac Sπy)
    -- the kernel point of the conjugate prime
    {η : ι → K} (hη : ∀ z, ‖η z‖ < 1)
    (hyπ : ∀ i, eval η (Sπy i) = 0)
    (hyε : ∀ i, eval η (Tate.LimitEndomorphism.iter Sεy (p ^ h - 1) i) = η i)
    (hys : ∀ s : Fin h, 0 < dbar s → ‖eval η (hgeny s)‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar 1) (s : ℕ) : ℚ) : ℝ)))
    -- Single endomorphism `Sb` & Rosati adjoint `Sb'` generating `Sεy`
    {Sb Sb' : ι → MvPowerSeries ι K}
    (hSb_int : ∀ i a, ‖coeff a (Sb i)‖ ≤ 1) (hSb0 : ∀ i, constantCoeff (Sb i) = 0)
    (hSb'0 : ∀ i, constantCoeff (Sb' i) = 0)
    {c_lim : ℝ} (hc0 : 0 ≤ c_lim) (hc1 : c_lim < 1) (q_lim : ℕ)
    (hlim_Sb : ∀ N m, ∃ n₀, ∀ n ≥ n₀, ∀ i,
      Tate.LimitEndomorphism.CongrBelow (c_lim ^ N) m (Sεy i)
        (Tate.LimitEndomorphism.iter Sb (q_lim ^ n) i))
    {w₀ : ι → K} (hw₀ : ∀ x, ‖w₀ x‖ ≤ 1)
    (hXSb : ∀ i, (Sb i).subst Xe = rescale w₀ (Xe i))
    {emb : Coord h dbar → ι} (hemb : Function.Injective emb) {ev : ι → K}
    (hev1 : ∀ x, ev (emb x) = ζy ^ p ^ (x.1 : ℕ))
    (hev0 : ∀ i, i ∉ Set.range emb → ev i = 0)
    (hw_lim : ∀ N, ∃ n₀, ∀ n ≥ n₀, ∀ x, ‖ev x - w₀ x ^ q_lim ^ n‖ ≤ c_lim ^ N)
    {u₀ : K} (hu₀ : ‖u₀‖ ≤ 1) (j : ι)
    (hSb'_eig : Matrix.mulVec (jac Sb') (fun z ↦ jac Xe z j) = u₀ • (fun z ↦ jac Xe z j))
    {s₀ : Occ h dbar} {dd : ℕ} (hdd : 1 ≤ dd)
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → dbar (((s₀.1 : ℕ) + n) % h) = 0)
    (hu_lim : ∀ N, ∃ n₀, ∀ n ≥ n₀, ‖ζy ^ p ^ (((s₀.1 : ℕ) + dd) % h) - u₀ ^ q_lim ^ n‖ ≤ c_lim ^ N)
    (hAdjUnit : ∀ P Vu : MvPowerSeries (ι ⊕ ι) K, IsPoincare p θ Xe Sp P Vu →
      ∃ Wu : MvPowerSeries (ι ⊕ ι) K, (∀ e, ‖coeff e Wu‖ ≤ 1) ∧
        Wu * P.subst (Sum.elim (fun x ↦ rename Sum.inl (Sb' x)) fun y ↦ X (Sum.inr y)) =
          P.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (Sb y)))
    -- Duality, scales, and logarithmic derivatives
    (hdual : ∀ r < h, d r + dbar r = 1)
    {t : ℕ → K} (ht : ∀ r < h, 0 < dbar r →
      ‖t r‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar 1) r : ℚ) : ℝ)))
    {tL : ι → K} (htlam : ∀ x, ‖tL (emb x)‖ = ‖lam t (p : K) x‖)
    (hXt : ∀ i a, ‖coeff a (rescale tL (Xe i))‖ ≤ 1)
    {c' : K} (hc' : ‖c'‖ =
      (p : ℝ) ^ (-(1 - 1 / ((p : ℝ) - 1)) -
        (New.CarryWeight.radius p h (rowCost d 1) (((s₀.1 : ℕ) + dd) % h) : ℝ)))
    {Lg : ι → MvPowerSeries ι K} (hLg : ∀ j, Lg j * θ = pderiv j θ) :
    ∀ a, ‖coeff a (C c' * rescale tL (Lg j - C (constantCoeff (Lg j))))‖ ≤ 1 := by
  -- 1. Unramified `π0 = p` and `hSplin` from `MulSeriesJacobian`
  have hπ : ‖(p : K)‖ = (p : ℝ) ^ (-(1 / ((1 : ℕ) : ℝ))) := by
    rw [hpK, Nat.cast_one, div_one, Real.rpow_neg_one]
  have hdet_u : IsUnit (jac Xe).det := by
    refine isUnit_iff_ne_zero.2 fun h0 ↦ ?_
    rw [h0, norm_zero] at hX_det
    exact zero_ne_one hX_det
  have hSplin : ∀ i j, coeff (Finsupp.single j 1) (Sp i) = if j = i then (p : K) else 0 :=
    coeff_single_of_subst_eq_rescale H.x_zero hSp0 hXp hdet_u
  -- 2. `hXε` from `ExponentialLimit`
  have hXε : ∀ i, (Sεy i).subst Xe = rescale ev (Xe i) :=
    subst_limit_iter_eq_rescale H.x_zero hc0 hc1 q_lim hSb0 hw₀ hXSb hlim_Sb hw_lim
  -- 3. `hg` from `AdjointComparison`, for the column `j` of the Jacobian of `Xe`
  have hVk : ∀ z, ‖jac Xe z j‖ ≤ 1 := fun z ↦ hX_int z j
  have hg : ∀ P Vu : MvPowerSeries (ι ⊕ ι) K, IsPoincare p θ Xe Sp P Vu →
      ∀ a, ‖coeff a ((PoincareDefect.hy P fun z ↦ jac Xe z j).subst Sεy -
        C (ζy ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * PoincareDefect.hy P fun z ↦ jac Xe z j)‖ ≤ 1 := by
    intro P Vu hPoin a
    obtain ⟨Wu, hWu, hW⟩ := hAdjUnit P Vu hPoin
    have hPsym : swap P = P := by rw [swap_eq_rename, hPoin.2.1]
    exact norm_coeff_hy_subst_limit_sub_le hPsym hPoin.2.2.1 hSb0 hSb'0 hW hSb'_eig hWu hVk
      hSb_int hu₀ hc0 hc1 q_lim hSεy hSεy0 hlim_Sb hu_lim a
  -- 4. Diagonalising chart `(r, Φ, Ψ)` from `DiagonalisingChart` + automatic `hlinM`, `hm`
  obtain ⟨r, Φ, Ψ, hΦ, hΦ0, hΨ, hΨ0, hΦΨ, hΨΦ, hJ, hE, hshiftΦ, hjrow, hjrow0, -, -, -⟩ :=
    exists_diagonalising_chart_of_eigenbasis hh one_pos hpK hπ hSεy hSεy0 hSπy hSπy0 hεqy hπεy
      hζy hgeny1 hgeny0 hhomy hVWy hWVy hεVy hπVy hcardy hθy hK1y hK2y hη hyπ hyε hys
  have hdbar_le : ∀ r < h, dbar r ≤ 1 := fun r hr ↦ by have := hdual r hr; omega
  obtain ⟨m, hm, hlinM⟩ := exists_linearPart_single_unit_of_diagonalising_unramified hh hdbar_le
    H.x_zero hSεy0 hX_int hX_det hζy hΦ hΦ0 hΨ hΨ0 hΨΦ hJ hE hev1 hev0 hXε
  -- 5. Exact canonical `cj` norm identities via `carryWeight_unramified_firstExit_identities`
  obtain ⟨hpow_rad, hrad_lt1, hsum_rad⟩ :=
    carryWeight_unramified_firstExit_identities (p := p) hh hdual s₀ hdd hfree
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp.out.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hlam_top : ‖lam t (p : K) (top s₀)‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar 1) (s₀.1 : ℕ) : ℚ) : ℝ)) := by
    simp only [lam, top, pow_zero, mul_one]
    exact ht s₀.1 s₀.1.2 s₀.2
  have hlam_ne : lam t (p : K) (top s₀) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlam_top
    exact (Real.rpow_pos_of_pos hp_pos _).ne hlam_top
  let cj : K := (lam t (p : K) (top s₀))⁻¹ ^ (p ^ dd)
  have hcj : ‖cj‖ * ‖lam t (p : K) (top s₀)‖ ^ p ^ dd = 1 := by
    dsimp only [cj]
    rw [norm_pow, norm_inv, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 hlam_ne))]
  have hnorm_cj : ‖cj‖ =
      (p : ℝ) ^ (New.CarryWeight.radius p h (rowCost dbar 1) (((s₀.1 : ℕ) + dd) % h) : ℝ) := by
    dsimp only [cj]
    rw [norm_pow, norm_inv, hlam_top, ← Real.rpow_neg hp_pos.le, neg_neg, ← Real.rpow_natCast,
      ← Real.rpow_mul hp_pos.le, mul_comm, Nat.cast_pow, hpow_rad]
  have hnorm_cjp : ‖cj * (p : K)‖ =
      (p : ℝ) ^ ((New.CarryWeight.radius p h (rowCost dbar 1) (((s₀.1 : ℕ) + dd) % h) : ℝ) - 1) := by
    rw [norm_mul, hnorm_cj, hpK, ← Real.rpow_neg_one, ← Real.rpow_add hp_pos, sub_eq_add_neg]
  have hcjp : ‖cj * (p : K)‖ < 1 := by
    rw [hnorm_cjp]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hc'_eq : ‖c'‖ = ‖cj * (p : K)‖ := by
    rw [hc', hnorm_cjp]
    congr 1
    linarith
  exact norm_coeff_logDerivative_le_one_of_freeRows hh one_pos hpK hπ hR H hSp hSp0 hSplin
    hSεy0 hSπy hSπy0 hπεy hpεy hpπy hζy hΦ hΦ0 hΨ hΨ0 hΦΨ hΨΦ hJ hE hshiftΦ hjrow hjrow0
    ht hdd hfree hcj hcjp j hVk hg hXp hemb hev1 hev0 hXε hm hlinM htlam hXt hc'_eq hLg

/-- Unramified Tate–Raynaud eigenbasis and Rosati-adjoint package of the conjugate prime for the
integrality of the scaled logarithmic derivative of the theta model `TM` in a direction `j`.

This is an explicit bundle of data and hypotheses, to be supplied by the model side, exactly like
`UnramifiedTateFirstExitData`: nothing in it is proved here. It consists of the fields of that
structure which `norm_coeff_logDerivative_le_one_of_unramified_eigenbases` needs, with a general
stretch of `dd ≥ 1` free rows after the occupied row `s₀`, a plain kernel point `η` of the
conjugate prime in place of the division tower, and the adjoint eigen-relation `hSb'_eig` and the
radius identity `hrad_eq` stated for the direction `j`. -/
structure UnramifiedTateFreeRowsData {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d) (j : D.Φ) where
  /-- The residue degree. -/
  h : ℕ
  hh : 0 < h
  /-- The marks of the first prime. -/
  d : ℕ → ℕ
  /-- The marks of the conjugate prime. -/
  dbar : ℕ → ℕ
  hdual : ∀ r < h, d r + dbar r = 1
  /-- The series of multiplication by `p`. -/
  Sp : D.Φ → MvPowerSeries D.Φ ℂ_[p]
  hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1
  hSp0 : ∀ i, constantCoeff (Sp i) = 0
  hXp : ∀ i, (Sp i).subst (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) =
    rescale (fun _ : D.Φ ↦ (p : ℂ_[p])) ((TM.X i).map (New.ιₚ.comp TM.K.val.toRingHom))
  -- (Y) Eigenbasis package for the conjugate prime
  /-- The limit endomorphism of the conjugate prime. -/
  Sεy : D.Φ → MvPowerSeries D.Φ ℂ_[p]
  /-- The uniformiser endomorphism of the conjugate prime. -/
  Sπy : D.Φ → MvPowerSeries D.Φ ℂ_[p]
  hSεy : ∀ i a, ‖coeff a (Sεy i)‖ ≤ 1
  hSεy0 : ∀ i, constantCoeff (Sεy i) = 0
  hSπy : ∀ i a, ‖coeff a (Sπy i)‖ ≤ 1
  hSπy0 : ∀ i, constantCoeff (Sπy i) = 0
  hεqy : Tate.LimitEndomorphism.iter Sεy (p ^ h) = Sεy
  hπεy : ∀ i, (Sπy i).subst Sεy = (Sεy i).subst Sπy
  hpεy : ∀ i, (Sp i).subst Sεy = (Sεy i).subst Sp
  hpπy : ∀ i, (Sp i).subst Sπy = (Sπy i).subst Sp
  /-- The root of unity of the conjugate prime. -/
  ζy : ℂ_[p]
  hζy : IsPrimitiveRoot ζy (p ^ h - 1)
  /-- The homogeneous generators of the conjugate prime. -/
  hgeny : Fin h → MvPowerSeries D.Φ ℂ_[p]
  hgeny1 : ∀ s' a, ‖coeff a (hgeny s')‖ ≤ 1
  hgeny0 : ∀ s', constantCoeff (hgeny s') = 0
  hhomy : ∀ s' : Fin h, (hgeny s').subst Sεy = C (ζy ^ p ^ (s' : ℕ)) * hgeny s'
  /-- The index type of the eigenbasis. -/
  κy : Type
  [fintype_κy : Fintype κy]
  [decEq_κy : DecidableEq κy]
  /-- The eigenbasis of the tangent space. -/
  Vy : Matrix D.Φ κy ℂ_[p]
  /-- The inverse of the eigenbasis. -/
  Wy : Matrix κy D.Φ ℂ_[p]
  hVWy : Vy * Wy = 1
  hWVy : Wy * Vy = 1
  /-- The rows of the eigenvectors. -/
  laby : κy → Option (Fin h)
  /-- The eigenvalues of the uniformiser endomorphism. -/
  ϑy : κy → ℂ_[p]
  hεVy : jac Sεy * Vy =
    Vy * Matrix.diagonal (EigenbasisFacts.eig ζy (fun s' : Fin h ↦ p ^ (s' : ℕ)) laby)
  hπVy : jac Sπy * Vy = Vy * Matrix.diagonal ϑy
  hcardy : ∀ s' : Fin h, (Finset.univ.filter fun k' ↦ laby k' = some s').card = dbar s'
  hθy : ∀ k', laby k' ≠ none → ‖ϑy k'‖ = ‖(p : ℂ_[p])‖
  /-- The matrices of the cotangent presentation of the kernel. -/
  𝒩y : Set (Matrix D.Φ D.Φ ℂ_[p])
  hK1y : ∀ ℓ : D.Φ → ℂ_[p], (∀ z, ‖ℓ z‖ ≤ 1) → ∃ c : Fin h → ℂ_[p], (∀ s', ‖c s'‖ ≤ 1) ∧
    ∃ (m : ℕ) (n : Fin m → Matrix D.Φ D.Φ ℂ_[p]) (ℓs : Fin m → D.Φ → ℂ_[p]),
      (∀ i', n i' ∈ 𝒩y) ∧ (∀ i' z, ‖ℓs i' z‖ ≤ 1) ∧
      ℓ = ∑ s', c s' • grad (hgeny s') + ∑ i', ℓs i' ᵥ* n i'
  hK2y : ∀ n ∈ 𝒩y, ∀ s' : Fin h, ∃ B : Matrix D.Φ D.Φ ℂ_[p], (∀ i' j', ‖B i' j'‖ ≤ 1) ∧
    n * CyclicBasis.proj (jac Sεy) ζy (p ^ h) (p ^ (s' : ℕ)) =
      B * CyclicBasis.proj (jac Sεy) ζy (p ^ h) (p ^ (s' : ℕ)) * jac Sπy
  /-- The kernel point of the conjugate prime. -/
  η : D.Φ → ℂ_[p]
  hη : ∀ z, ‖η z‖ < 1
  hyπ : ∀ i, eval η (Sπy i) = 0
  hyε : ∀ i, eval η (Tate.LimitEndomorphism.iter Sεy (p ^ h - 1) i) = η i
  hys : ∀ s' : Fin h, 0 < dbar s' → ‖eval η (hgeny s')‖ =
    (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar 1) (s' : ℕ) : ℚ) : ℝ))
  -- Single endomorphism `Sb` & Rosati adjoint `Sb'`
  /-- The endomorphism whose iterates converge to `Sεy`. -/
  Sb : D.Φ → MvPowerSeries D.Φ ℂ_[p]
  /-- The Rosati adjoint of `Sb`. -/
  Sb' : D.Φ → MvPowerSeries D.Φ ℂ_[p]
  hSb_int : ∀ i a, ‖coeff a (Sb i)‖ ≤ 1
  hSb0 : ∀ i, constantCoeff (Sb i) = 0
  hSb'0 : ∀ i, constantCoeff (Sb' i) = 0
  /-- The rate of the convergence. -/
  c_lim : ℝ
  hc0 : 0 ≤ c_lim
  hc1 : c_lim < 1
  /-- The base of the exponents of the convergence. -/
  q_lim : ℕ
  hlim_Sb : ∀ N m, ∃ n₀, ∀ n ≥ n₀, ∀ i,
    Tate.LimitEndomorphism.CongrBelow (c_lim ^ N) m (Sεy i)
      (Tate.LimitEndomorphism.iter Sb (q_lim ^ n) i)
  /-- The weights of `Sb` on the Lie variables. -/
  w₀ : D.Φ → ℂ_[p]
  hw₀ : ∀ x, ‖w₀ x‖ ≤ 1
  hXSb : ∀ i, (Sb i).subst (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) =
    rescale w₀ ((TM.X i).map (New.ιₚ.comp TM.K.val.toRingHom))
  /-- The Lie variables of the marked coordinates. -/
  emb : Coord h dbar → D.Φ
  hemb : Function.Injective emb
  /-- The occupied row. -/
  s₀ : Occ h dbar
  /-- The weights of `Sεy` on the Lie variables. -/
  ev : D.Φ → ℂ_[p]
  hev1 : ∀ x, ev (emb x) = ζy ^ p ^ (x.1 : ℕ)
  hev0 : ∀ i, i ∉ Set.range emb → ev i = 0
  hw_lim : ∀ N, ∃ n₀, ∀ n ≥ n₀, ∀ x, ‖ev x - w₀ x ^ q_lim ^ n‖ ≤ c_lim ^ N
  /-- The eigenvalue of the adjoint on the direction `j`. -/
  u₀ : ℂ_[p]
  hu₀ : ‖u₀‖ ≤ 1
  hSb'_eig : Matrix.mulVec (jac Sb')
      (fun z ↦ jac (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) z j) =
    u₀ • (fun z ↦ jac (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) z j)
  /-- The number of free rows after the occupied row. -/
  dd : ℕ
  hdd : 1 ≤ dd
  hfree : ∀ n, 1 ≤ n → n ≤ dd → dbar (((s₀.1 : ℕ) + n) % h) = 0
  hu_lim : ∀ N, ∃ n₀, ∀ n ≥ n₀, ‖ζy ^ p ^ (((s₀.1 : ℕ) + dd) % h) - u₀ ^ q_lim ^ n‖ ≤ c_lim ^ N
  hAdjUnit : ∀ P' Vu : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p],
    IsPoincare p
      (C (constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))⁻¹ *
        TM.U.map (New.ιₚ.comp TM.K.val.toRingHom))
      (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) Sp P' Vu →
    ∃ Wu : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p], (∀ e, ‖coeff e Wu‖ ≤ 1) ∧
      Wu * P'.subst (Sum.elim (fun x ↦ rename Sum.inl (Sb' x)) fun y ↦ X (Sum.inr y)) =
        P'.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (Sb y))
  /-- The scales of the rows. -/
  t : ℕ → ℂ_[p]
  ht : ∀ r < h, 0 < dbar r →
    ‖t r‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar 1) r : ℚ) : ℝ))
  htlam : ∀ x, ‖actualVarpi D p hcop hp_d (emb x)‖ = ‖lam t (p : ℂ_[p]) x‖
  hXt : ∀ i a, ‖coeff a (rescale (actualVarpi D p hcop hp_d)
    ((TM.X i).map (New.ιₚ.comp TM.K.val.toRingHom)))‖ ≤ 1
  hrad_eq : (ERH.cmFieldWord D.E p).radius p ((ERH.cmFieldWord_markEquiv D.E p).symm j) =
    (New.CarryWeight.radius p h (rowCost d 1) (((s₀.1 : ℕ) + dd) % h) : ℝ)

attribute [instance] UnramifiedTateFreeRowsData.fintype_κy UnramifiedTateFreeRowsData.decEq_κy

/-- **Integrality of the scaled logarithmic derivative of a theta model at the canonical scales,
in a direction `j` with free rows.** From `HasCubicalFrameAt TM p`, the integral unit-determinant
Jacobian of the coordinates and an `UnramifiedTateFreeRowsData` for the direction `j`, the series
`scaledLogDeriv TM hU0 (actualVarpi D p hcop hp_d) (actualKappa p) j` is integral. -/
theorem norm_coeff_scaledLogDeriv_le_one_of_unramified_freeRows
    {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp) {p : ℕ}
    [hp : Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (H : HasCubicalFrameAt TM p)
    (hX_int : ∀ τ τ' : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))‖ ≤ 1)
    (hX_det : ‖(Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))).det‖ = 1)
    (j : D.Φ) (E : UnramifiedTateFreeRowsData TM p hcop hp_d j) :
    ∀ a, ‖coeff a (scaledLogDeriv TM hU0 (actualVarpi D p hcop hp_d) (actualKappa p) j)‖ ≤ 1 := by
  have hc' : ‖(actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j‖ =
      (p : ℝ) ^ (-(1 - 1 / ((p : ℝ) - 1)) -
        (New.CarryWeight.radius p E.h (rowCost E.d 1) (((E.s₀.1 : ℕ) + E.dd) % E.h) : ℝ)) := by
    rw [norm_mul, norm_inv, norm_actualKappa p, norm_actualVarpi D p hcop hp_d,
      ← Real.rpow_neg (Nat.cast_nonneg p), ← Real.rpow_add (Nat.cast_pos.2 hp.out.pos),
      E.hrad_eq, ← sub_eq_add_neg]
  have hres := norm_coeff_logDerivative_le_one_of_unramified_eigenbases E.hh New.norm_p_eq_inv
    (fun _ ↦ Iff.rfl) H hX_int hX_det E.hSp E.hSp0 E.hXp E.hSεy E.hSεy0 E.hSπy E.hSπy0 E.hεqy
    E.hπεy E.hpεy E.hpπy E.hζy E.hgeny1 E.hgeny0 E.hhomy E.hVWy E.hWVy E.hεVy E.hπVy E.hcardy
    E.hθy E.hK1y E.hK2y E.hη E.hyπ E.hyε E.hys E.hSb_int E.hSb0 E.hSb'0 E.hc0 E.hc1 E.q_lim
    E.hlim_Sb E.hw₀ E.hXSb E.hemb E.hev1 E.hev0 E.hw_lim E.hu₀ j E.hSb'_eig E.hdd E.hfree
    E.hu_lim E.hAdjUnit E.hdual E.ht E.htlam E.hXt hc' (canonicalLogDeriv_mul_normalized TM hU0)
  simpa only [scaledLogDeriv] using hres

/-- **The hypothesis `h_other_int` of
`exists_scaledLogDeriv_isLeastDegUnit_of_unramified_eigenbases` from integrality data.** If every
direction `j` which is not the partner of a place of `D.bPlaces` carries an
`UnramifiedTateFreeRowsData`, then the scaled logarithmic derivative at the canonical scales is
integral in each of these directions. -/
theorem h_other_int_of_freeRowsData
    {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp) {p : ℕ}
    [hp : Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (H : HasCubicalFrameAt TM p)
    (hX_int : ∀ τ τ' : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))‖ ≤ 1)
    (hX_det : ‖(Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))).det‖ = 1)
    (hE : ∀ j : D.Φ, (∀ τ ∈ D.bPlaces, P.partner D.towerExp p 1 τ ≠ j) →
      Nonempty (UnramifiedTateFreeRowsData TM p hcop hp_d j)) :
    ∀ j : D.Φ, (∀ τ ∈ D.bPlaces, P.partner D.towerExp p 1 τ ≠ j) →
      ∀ a, ‖coeff a (scaledLogDeriv TM hU0 (actualVarpi D p hcop hp_d) (actualKappa p) j)‖ ≤ 1 := by
  intro j hj
  obtain ⟨E⟩ := hE j hj
  exact norm_coeff_scaledLogDeriv_le_one_of_unramified_freeRows TM hcop hp_d hU0 H hX_int hX_det
    j E

/-- Unramified Rosati-adjoint package of the conjugate prime for the integrality of the scaled
logarithmic derivative of the theta model `TM` in a direction `j` whose Frobenius cycle lies
entirely in the CM type.

This is an explicit bundle of data and hypotheses, to be supplied by the model side, exactly like
`UnramifiedTateFreeRowsData`: nothing in it is proved here. For such a direction the conjugate
factor is étale, so the limit endomorphism of the conjugate prime is `0`: the fields are those of
`UnramifiedTateFreeRowsData` with `Sεy` replaced by the zero family (`hlim_Sb`), the powers of the
eigenvalue `u₀` of the adjoint converging to a scalar `ζ` of norm one (`hu_lim`), and everything
about rows, charts and kernel points removed. -/
structure UnramifiedTateEtaleCycleData {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d) (j : D.Φ) where
  /-- The series of multiplication by `p`. -/
  Sp : D.Φ → MvPowerSeries D.Φ ℂ_[p]
  hSp0 : ∀ i, constantCoeff (Sp i) = 0
  hXp : ∀ i, (Sp i).subst (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) =
    rescale (fun _ : D.Φ ↦ (p : ℂ_[p])) ((TM.X i).map (New.ιₚ.comp TM.K.val.toRingHom))
  /-- The endomorphism whose iterates converge to `0`. -/
  Sb : D.Φ → MvPowerSeries D.Φ ℂ_[p]
  /-- The Rosati adjoint of `Sb`. -/
  Sb' : D.Φ → MvPowerSeries D.Φ ℂ_[p]
  hSb_int : ∀ i a, ‖coeff a (Sb i)‖ ≤ 1
  hSb0 : ∀ i, constantCoeff (Sb i) = 0
  hSb'0 : ∀ i, constantCoeff (Sb' i) = 0
  /-- The rate of the convergence. -/
  c_lim : ℝ
  hc0 : 0 ≤ c_lim
  hc1 : c_lim < 1
  /-- The base of the exponents of the convergence. -/
  q_lim : ℕ
  hlim_Sb : ∀ N m, ∃ n₀, ∀ n ≥ n₀, ∀ i,
    Tate.LimitEndomorphism.CongrBelow (c_lim ^ N) m (0 : MvPowerSeries D.Φ ℂ_[p])
      (Tate.LimitEndomorphism.iter Sb (q_lim ^ n) i)
  /-- The eigenvalue of the adjoint on the direction `j`. -/
  u₀ : ℂ_[p]
  hu₀ : ‖u₀‖ ≤ 1
  hSb'_eig : Matrix.mulVec (jac Sb')
      (fun z ↦ jac (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) z j) =
    u₀ • (fun z ↦ jac (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) z j)
  /-- The limit of the powers of the eigenvalue of the adjoint. -/
  ζ : ℂ_[p]
  hζ : ‖ζ‖ = 1
  hu_lim : ∀ N, ∃ n₀, ∀ n ≥ n₀, ‖ζ - u₀ ^ q_lim ^ n‖ ≤ c_lim ^ N
  hAdjUnit : ∀ P' Vu : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p],
    IsPoincare p
      (C (constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))⁻¹ *
        TM.U.map (New.ιₚ.comp TM.K.val.toRingHom))
      (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) Sp P' Vu →
    ∃ Wu : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p], (∀ e, ‖coeff e Wu‖ ≤ 1) ∧
      Wu * P'.subst (Sum.elim (fun x ↦ rename Sum.inl (Sb' x)) fun y ↦ X (Sum.inr y)) =
        P'.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (Sb y))
  hXt : ∀ i a, ‖coeff a (rescale (actualVarpi D p hcop hp_d)
    ((TM.X i).map (New.ιₚ.comp TM.K.val.toRingHom)))‖ ≤ 1

/-- **Integrality of the scaled logarithmic derivative of a theta model at the canonical scales,
in a direction `j` whose cycle is entirely in the CM type.** From `HasCubicalFrameAt TM p`, the
integral Jacobian of the coordinates and an `UnramifiedTateEtaleCycleData` for the direction `j`,
the series `scaledLogDeriv TM hU0 (actualVarpi D p hcop hp_d) (actualKappa p) j` is integral: the
adjoint comparison holds for the zero endomorphism and the scalar `E.ζ` of norm one, and the
prefactor `(actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j` has norm `≤ 1` for every prime `p`. -/
theorem norm_coeff_scaledLogDeriv_le_one_of_etaleCycle
    {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp) {p : ℕ}
    [hp : Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (H : HasCubicalFrameAt TM p)
    (hX_int : ∀ τ τ' : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))‖ ≤ 1)
    (j : D.Φ) (E : UnramifiedTateEtaleCycleData TM p hcop hp_d j) :
    ∀ a, ‖coeff a (scaledLogDeriv TM hU0 (actualVarpi D p hcop hp_d) (actualKappa p) j)‖ ≤ 1 := by
  -- the prefactor has norm `≤ 1`
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_lt.le
  have hp2 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
    linarith
  have hinv_le : 1 / ((p : ℝ) - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hp2
  have hrad_nn : 0 ≤ (ERH.cmFieldWord D.E p).radius p ((ERH.cmFieldWord_markEquiv D.E p).symm j) :=
    (ERH.cmFieldWord D.E p).radius_nonneg p _
  have hc' : ‖(actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j‖ ≤ 1 := by
    rw [norm_mul, norm_inv, norm_actualKappa p, norm_actualVarpi D p hcop hp_d j,
      ← Real.rpow_neg (Nat.cast_nonneg p), ← Real.rpow_add (Nat.cast_pos.2 hp.out.pos)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
  -- the adjoint comparison for the zero endomorphism
  have hVk : ∀ z, ‖jac (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) z j‖ ≤ 1 :=
    fun z ↦ hX_int z j
  have hg : ∀ P' Vu : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p],
      IsPoincare p
        (C (constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))⁻¹ *
          TM.U.map (New.ιₚ.comp TM.K.val.toRingHom))
        (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) E.Sp P' Vu →
      ∀ a, ‖coeff a ((PoincareDefect.hy P' fun z ↦
            jac (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) z j).subst
          (fun _ : D.Φ ↦ (0 : MvPowerSeries D.Φ ℂ_[p])) -
        C E.ζ * PoincareDefect.hy P' fun z ↦
          jac (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) z j)‖ ≤ 1 := by
    intro P' Vu hPoin a
    obtain ⟨Wu, hWu, hW⟩ := E.hAdjUnit P' Vu hPoin
    have hPsym : swap P' = P' := by rw [swap_eq_rename, hPoin.2.1]
    exact norm_coeff_hy_subst_limit_sub_le hPsym hPoin.2.2.1 E.hSb0 E.hSb'0 hW E.hSb'_eig hWu hVk
      E.hSb_int E.hu₀ E.hc0 E.hc1 E.q_lim
      (E := fun _ : D.Φ ↦ (0 : MvPowerSeries D.Φ ℂ_[p]))
      (fun _ a ↦ by rw [map_zero, norm_zero]; exact zero_le_one) (fun _ ↦ map_zero _)
      E.hlim_Sb E.hu_lim a
  have hres := Tate.LogDerivativeIntegral.norm_coeff_logDerivative_le_one_of_zero_endomorphism
    (fun _ ↦ Iff.rfl) H E.hSp0 E.hXp E.hXt hc' (canonicalLogDeriv_mul_normalized TM hU0) j E.hζ hg
  simpa only [scaledLogDeriv] using hres

/-- **The hypothesis `h_other_int` of
`exists_scaledLogDeriv_isLeastDegUnit_of_unramified_eigenbases` from row data.** If every
direction `j` which is not the partner of a place of `D.bPlaces` carries an
`UnramifiedTateFreeRowsData` or an `UnramifiedTateEtaleCycleData`, then the scaled logarithmic
derivative at the canonical scales is integral in each of these directions. -/
theorem h_other_int_of_rowData
    {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp) {p : ℕ}
    [hp : Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (H : HasCubicalFrameAt TM p)
    (hX_int : ∀ τ τ' : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))‖ ≤ 1)
    (hX_det : ‖(Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))).det‖ = 1)
    (hE : ∀ j : D.Φ, (∀ τ ∈ D.bPlaces, P.partner D.towerExp p 1 τ ≠ j) →
      Nonempty (UnramifiedTateFreeRowsData TM p hcop hp_d j) ∨
        Nonempty (UnramifiedTateEtaleCycleData TM p hcop hp_d j)) :
    ∀ j : D.Φ, (∀ τ ∈ D.bPlaces, P.partner D.towerExp p 1 τ ≠ j) →
      ∀ a, ‖coeff a (scaledLogDeriv TM hU0 (actualVarpi D p hcop hp_d) (actualKappa p) j)‖ ≤ 1 := by
  intro j hj
  rcases hE j hj with ⟨⟨E⟩⟩ | ⟨⟨E⟩⟩
  · exact norm_coeff_scaledLogDeriv_le_one_of_unramified_freeRows TM hcop hp_d hU0 H hX_int
      hX_det j E
  · exact norm_coeff_scaledLogDeriv_le_one_of_etaleCycle TM hcop hp_d hU0 H hX_int j E

end ERH.GeometricSuppliers
