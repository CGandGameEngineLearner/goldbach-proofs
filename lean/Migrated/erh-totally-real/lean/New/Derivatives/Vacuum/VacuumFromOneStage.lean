import Lib.Weil.Construction.VacuumContent
import New.Derivatives.Vacuum.GeneralThetaModel

/-!
# `P.HasIntegralVacuum` from the integral readings of ONE stage, with no primitivity hypothesis

`New.Parameters.hasIntegralVacuum_of_oneStage_torsionReadings`: for every totally real field `k` and
every `P : Parameters k`, if at ONE stage `s₀` some nonzero multiple of the vacuum theta function of
rank one has readings at the rational points that are integral at every prime and every `p`-adic
place, then `P.HasIntegralVacuum`: at EVERY stage there is a primitive scale (integral values, a unit
value at every prime and place) with conjugates bounded by `exp (C q₁ ²)`, `C` independent of the
stage.

No unit reading is assumed at any stage. Compare
`New.Parameters.hasIntegralVacuum_of_primitive_torsionReadings` (`GeneralThetaModel.lean`), which
takes a scalar with integral AND primitive readings at every stage, and
`New.Parameters.hasIntegralVacuum_of_thetaModel` (`StageConjugateBound.lean`), which takes a theta
model at every stage and its unit readings `h_prim`.

Proof. The integral readings of the stage `s₀` give a scaled host section with integral readings
and bounded conjugates (`ERH.hasScaledHostSection_of_torsionReadings`, on
`New.Space.exists_norm_ringHom_ratShift_le`), hence at every stage `s` a scalar `c₀` with integral
values and conjugates bounded by `exp (C₀ q₁ ²)` (`exists_integral_bounded_vacuum_of_hostSection`).
An integral scale gives a primitive one (`New.Space.exists_primitive_scale_of_integral`,
`Lib/Weil/Construction/VacuumContent.lean`: the content of the vacuum is attained on a fixed finite
set of points of order two or three, and the content ideal is made principal), and
`exists_primitive_vacuumScale_of_finset` balances it against `c₀`.

`ERH.ThetaModel.hasIntegralVacuum`: in particular ONE theta model at ONE stage gives
`P.HasIntegralVacuum`, through its field `torsion_readings` alone.

`New.Parameters.hasIntegralVacuum_of_oneStage_isAlgebraic`: the same conclusion from the
ALGEBRAICITY of the readings of one stage (for one nonzero scalar), with no integrality: the values
of every multiple of the vacuum are bounded at every `p`-adic place
(`New.Space.exists_forall_norm_iota_mul_vacElem_le`), and a primitive scale is then made from
finitely many algebraic values (`New.Space.exists_finset_primitive_scale`).
-/

open NumberField ComplexConjugate

noncomputable section

namespace New

open Complex Space WeilData ThetaTori stdLattice NNReal

/-- The valuation `z ↦ ‖ιₚ z‖₊` of `ℂ` given by a `p`-adic place. -/
private def placeValuation (p : ℕ) [Fact p.Prime] [PadicPlace p] : Valuation ℂ ℝ≥0 where
  toFun z := ‖ιₚ z‖₊
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by simp [map_mul]
  map_add_le_max' x y := by
    change (‖ιₚ (x + y)‖₊ : ℝ) ≤ max (‖ιₚ x‖₊ : ℝ) (‖ιₚ y‖₊ : ℝ)
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max (ιₚ x) (ιₚ y)

/-- **The values of every multiple of the vacuum are bounded at every `p`-adic place**, with no
hypothesis on the scalar: the sizes of a theta function of ample type at the points of finite order
are bounded for every valuation of `ℂ` (`New.ThetaTori.bddAbove_of_mem_sizes`). -/
theorem Space.exists_forall_norm_iota_mul_vacElem_le {E : Type} [Field E] [CMType E] [WeilData E]
    (a : ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ∃ B : ℝ, ∀ x : Unit → 𝔸f E, ‖ιₚ (a * (stdSpace E Unit).vacElem (finVec x))‖ ≤ B := by
  let V : Space E Unit 1 := stdSpace E Unit
  let b : (InfinitePlace E × Unit → ℂ) →L[ℂ] InfinitePlace E × Unit → ℂ :=
    .pi fun x ↦ conj (Φ x.1 (traceOne : E)) • .proj x
  have hb (u : InfinitePlace E × Unit → ℂ) (x : InfinitePlace E × Unit) :
      b u x = conj (Φ x.1 (traceOne : E)) * u x := rfl
  let B₀ : LatticeForm (realLattice E Unit) := fockForm (InfinitePlace E × Unit)
  have h_mem : a • entireTheta V.vacElem ∈ B₀.thetaSpace (canonicalMultiplier B₀ b) :=
    (mem_thetaSpace_iff_isThetaFunction hb).2 (V.isThetaFunction_iff.2 ⟨a, rfl⟩)
  obtain ⟨C, hC⟩ := bddAbove_of_mem_sizes
    (LatticeForm.sizes.of_mem_thetaSpace (v := placeValuation p) (isAmpleType_realLattice hb) h_mem)
  refine ⟨C, fun x ↦ ?_⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Unit → E, ratShift γ (a • V.entireTheta V.vacElem) 0 =
      a * V.vacElem (finVec x) :=
    (Space.range_mul_vacElem_eq_range_ratShift a).subset ⟨x, rfl⟩
  change ‖ιₚ (a * V.vacElem (finVec x))‖ ≤ C
  rw [← hγ]
  exact NNReal.coe_le_coe.2 (hC ⟨⟨realImage γ, realImage_mem_torsionPoints γ⟩, rfl⟩)

end New

namespace ERH.VacuumDescent.CubicalFibreModel

open New New.Space NumberField

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}

/-- **`P.HasIntegralVacuum` for every totally real `k` from the integral readings of ONE stage**:
if for one stage `s₀` and one scalar `a₀ ≠ 0` the readings of
`a₀ • entireTheta vacElem` at the rational points are integral at every prime and `p`-adic place,
then `P.HasIntegralVacuum`. No unit reading (primitivity) is assumed at any stage, and no
archimedean bound. -/
theorem _root_.New.Parameters.hasIntegralVacuum_of_oneStage_torsionReadings {s₀ : ℕ} {a₀ : ℂ}
    (ha₀ : a₀ ≠ 0)
    (h_tor : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s₀),
      ‖ιₚ (ratShift γ (a₀ • (stdSpace (P.E s₀) Unit).entireTheta
        (stdSpace (P.E s₀) Unit).vacElem) 0)‖ ≤ 1) :
    P.HasIntegralVacuum := by
  classical
  obtain ⟨b₀, S, ρ, M_host, hb₀, hρ, h_int, h_arch⟩ :=
    ERH.hasScaledHostSection_of_torsionReadings (P := P) (s₀ := s₀) ha₀ h_tor
  set B₀ : ℝ := max M_host 1 with hB₀_def
  have hB₀ : 1 ≤ B₀ := le_max_right _ _
  set L : ℕ := (NumberField.discr k).natAbs * b₀ with hL_def
  have hL : 0 < L :=
    Nat.pos_of_ne_zero (mul_ne_zero (Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero k)) hb₀)
  set C₀ : ℕ := ⌈4 * Real.log B₀⌉₊ + 2 * L * Module.finrank ℚ k with hC₀_def
  refine ⟨C₀ + 1, fun s ↦ ?_⟩
  obtain ⟨c₀, hc₀_ne, hc₀_int, hc₀_arch⟩ :=
    Parameters.exists_integral_bounded_vacuum_of_hostSection S hb₀ ρ hρ
      h_int (fun σ y ↦ (h_arch σ y).trans (le_max_left _ _)) s
  let V₁ : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  have hq1 : (1 : ℝ) ≤ (P.q₁ s : ℝ) := Nat.one_le_cast.2 (NeZero.pos (P.q₁ s))
  have hc₀_arch' : ∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f (P.E s)),
      ‖σ (c₀ * V₁.vacElem (finVec x))‖ ≤ Real.exp (C₀ * P.q₁ s ^ 2) := by
    intro σ x
    have h_pow : B₀ ^ (4 * P.q₁ s) ≤ Real.exp ((⌈4 * Real.log B₀⌉₊ : ℝ) * (P.q₁ s : ℝ) ^ 2) := by
      have h1 : B₀ ^ (4 * P.q₁ s) = Real.exp (((4 * P.q₁ s : ℕ) : ℝ) * Real.log B₀) := by
        rw [Real.exp_nat_mul, Real.exp_log (lt_of_lt_of_le one_pos hB₀)]
      rw [h1]
      refine Real.exp_le_exp.2 ?_
      have h2 : 4 * Real.log B₀ ≤ (⌈4 * Real.log B₀⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (0 : ℝ) ≤ (⌈4 * Real.log B₀⌉₊ : ℝ) := Nat.cast_nonneg _
      have hq2 : (P.q₁ s : ℝ) ≤ (P.q₁ s : ℝ) ^ 2 := by nlinarith
      rw [Nat.cast_mul, Nat.cast_ofNat]
      calc 4 * (P.q₁ s : ℝ) * Real.log B₀ = 4 * Real.log B₀ * (P.q₁ s : ℝ) := by ring
        _ ≤ (⌈4 * Real.log B₀⌉₊ : ℝ) * (P.q₁ s : ℝ) :=
            mul_le_mul_of_nonneg_right h2 (le_trans zero_le_one hq1)
        _ ≤ (⌈4 * Real.log B₀⌉₊ : ℝ) * (P.q₁ s : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hq2 h3
    calc ‖σ (c₀ * V₁.vacElem (finVec x))‖
        ≤ ((((L * P.q₁ s) ^ 2) ^ Fintype.card (InfinitePlace (P.E s) × Unit) : ℕ) : ℝ) *
            B₀ ^ (4 * P.q₁ s) := hc₀_arch σ x
      _ ≤ Real.exp (L * P.q₁ s) ^ (2 * Module.finrank ℚ k * P.q₁ s) *
            Real.exp ((⌈4 * Real.log B₀⌉₊ : ℝ) * (P.q₁ s : ℝ) ^ 2) :=
          mul_le_mul (Parameters.sq_mul_q₁_pow_card_infinitePlace_le P s L hL) h_pow
            (pow_nonneg (le_trans zero_le_one hB₀) _) (pow_nonneg (Real.exp_pos _).le _)
      _ = Real.exp (C₀ * P.q₁ s ^ 2) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          push_cast [hC₀_def]
          ring
  have h3_dvd : 3 ∣ P.q₁ s := P.three_dvd_q₀.mul_right (towerDeg s)
  have hζ3 : IsPrimitiveRoot ((P.ζ s) ^ (P.q₁ s / 3)) 3 := by
    have hq₁_eq : P.q₁ s / 3 * 3 = P.q₁ s := Nat.div_mul_cancel h3_dvd
    have hdvd : P.q₁ s / 3 ∣ P.q₁ s := ⟨3, hq₁_eq.symm⟩
    have hne : P.q₁ s / 3 ≠ 0 :=
      Nat.div_ne_zero_iff.2 ⟨by norm_num, Nat.le_of_dvd (NeZero.pos _) h3_dvd⟩
    have hprim := (P.isPrimitiveRoot_zeta (s := s)).pow_of_dvd hne hdvd
    rwa [Nat.div_div_self h3_dvd (NeZero.ne (P.q₁ s))] at hprim
  obtain ⟨c, -, hc_int, hc_unit⟩ :=
    Space.exists_primitive_scale_of_integral (E := P.E s) hζ3 hc₀_ne hc₀_int
  refine Parameters.exists_primitive_vacuumScale_of_finset hc₀_ne hc₀_int hc₀_arch' {c} ?_ ?_
  · intro c' hc' p _ _ x
    rw [Finset.mem_singleton.1 hc']
    exact hc_int p x
  · intro p _ _
    obtain ⟨x, hx⟩ := hc_unit p
    exact ⟨c, Finset.mem_singleton_self _, x, hx⟩

/-- **`P.HasIntegralVacuum` for every totally real `k` from the ALGEBRAICITY of the readings of ONE
stage**: if for one stage `s₀` and one scalar `a₀ ≠ 0` the readings of `a₀ • entireTheta vacElem`
at the rational points are algebraic numbers, then `P.HasIntegralVacuum`. No integrality, no unit
reading and no archimedean bound is assumed: the values are bounded at every `p`-adic place
(`New.Space.exists_forall_norm_iota_mul_vacElem_le`), so a primitive scale of the stage `s₀` exists
(`New.Space.exists_finset_primitive_scale`; only the values at a fixed finite set of points enter),
and `hasIntegralVacuum_of_oneStage_torsionReadings` applies to it. -/
theorem _root_.New.Parameters.hasIntegralVacuum_of_oneStage_isAlgebraic {s₀ : ℕ} {a₀ : ℂ}
    (ha₀ : a₀ ≠ 0)
    (h_alg : ∀ γ : Unit → P.E s₀,
      IsAlgebraic ℚ (ratShift γ (a₀ • (stdSpace (P.E s₀) Unit).entireTheta
        (stdSpace (P.E s₀) Unit).vacElem) 0)) :
    P.HasIntegralVacuum := by
  have h3_dvd : 3 ∣ P.q₁ s₀ := P.three_dvd_q₀.mul_right (towerDeg s₀)
  have hζ3 : IsPrimitiveRoot ((P.ζ s₀) ^ (P.q₁ s₀ / 3)) 3 := by
    have hq₁_eq : P.q₁ s₀ / 3 * 3 = P.q₁ s₀ := Nat.div_mul_cancel h3_dvd
    have hdvd : P.q₁ s₀ / 3 ∣ P.q₁ s₀ := ⟨3, hq₁_eq.symm⟩
    have hne : P.q₁ s₀ / 3 ≠ 0 :=
      Nat.div_ne_zero_iff.2 ⟨by norm_num, Nat.le_of_dvd (NeZero.pos _) h3_dvd⟩
    have hprim := (P.isPrimitiveRoot_zeta (s := s₀)).pow_of_dvd hne hdvd
    rwa [Nat.div_div_self h3_dvd (NeZero.ne (P.q₁ s₀))] at hprim
  obtain ⟨T, hT⟩ := Space.exists_finset_primitive_scale (E := P.E s₀) hζ3
  obtain ⟨c, hc_ne, hc_int, -⟩ := hT a₀ ha₀
    (fun y _ ↦ by
      obtain ⟨γ, hγ⟩ := (Space.range_mul_vacElem_eq_range_ratShift a₀).subset ⟨y, rfl⟩
      dsimp only at hγ
      rw [← hγ]
      exact h_alg γ)
    (fun p _ _ ↦ Space.exists_forall_norm_iota_mul_vacElem_le a₀ p)
  refine New.Parameters.hasIntegralVacuum_of_oneStage_torsionReadings (s₀ := s₀) hc_ne
    fun p _ _ γ ↦ ?_
  obtain ⟨x, hx⟩ := (Space.range_mul_vacElem_eq_range_ratShift c).symm.subset ⟨γ, rfl⟩
  dsimp only at hx
  rw [← hx]
  exact hc_int p x

/-- **ONE theta model at ONE stage gives `P.HasIntegralVacuum`**, through its field
`torsion_readings` alone: no unit reading `h_prim`, no other stage. -/
theorem _root_.ERH.ThetaModel.hasIntegralVacuum {s₀ : ℕ} (M : ERH.ThetaModel P s₀) :
    P.HasIntegralVacuum :=
  New.Parameters.hasIntegralVacuum_of_oneStage_torsionReadings M.ha_ne M.torsion_readings

end ERH.VacuumDescent.CubicalFibreModel

end
