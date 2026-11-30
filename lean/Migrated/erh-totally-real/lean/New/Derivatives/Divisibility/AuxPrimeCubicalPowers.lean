import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import New.Derivatives.Vacuum.CubicalFibreEvaluation
import New.Derivatives.Divisibility.AuxPrimePhysicalFrame

/-! # Cubical powers of translated rank-one sections on the marked disk -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space New.stdLattice

namespace ERH.VacuumDescent.CubicalFibreModel

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C : SignedCharts σ M E)

local notation "V₁" => InfinitePlace E × Unit → ℂ

/-- The cubical comparison constant for the signed coordinate is a unit at every
finite reading. Its choice works for every complex argument simultaneously. -/
theorem SignedCharts.exists_unit_power_basis {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (m p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ∃ c : ℂ, ‖ιₚ c‖ = 1 ∧ ∀ (z : V₁) i j, LandsIn (C.point z) (M.line.opens i) →
      LandsIn (C.point (m • z)) (M.line.opens j) →
      C.basis z i ^ (m ^ 2) * M.frame m (fun _ ↦ i, j) _ (C.point z) = c * C.basis (m • z) j := by
  obtain ⟨c, hc⟩ := C.power_basis m
  refine ⟨c, ?_, hc⟩
  let T := C.torsionCharts hS
  apply T.norm_comparison_constant m _ p
  intro γ i j hi hj
  have hreal : realImage ((m : E) • γ) = m • realImage γ := by
    rw [← cmDiag_realImage]
    ext x
    simp [nsmul_eq_mul]
  change LandsIn (C.point (realImage ((m : E) • γ))) _ at hj
  change _ = c * C.basis (realImage ((m : E) • γ)) j
  rw [hreal] at hj ⊢
  exact hc (realImage γ) i j hi hj

/-- Raising the analytic translation to the clearing power cancels its Gaussian
against exactly one signed period. The section may vanish at the translated point. -/
private theorem ratShift_pow_mul_period (m : ℕ) (γ : Unit → E) (z : V₁) (F : V₁ → ℂ) :
    ratShift γ F z ^ (m ^ 2) * ahMultiplier ((m : E) • γ) (m • z) =
      (stdLattice.semichar (finiteImage ((m : E) • γ)))⁻¹ * F (z + realImage γ) ^ (m ^ 2) := by
  have ha : (m : E) * star (m : E) = ((m ^ 2 : ℕ) : E) := by simp [pow_two]
  have hdiag : cmDiag (m : E) z = m • z := by ext x; simp [nsmul_eq_mul]
  rw [← hdiag, ahMultiplier_smul_cmDiag_eq_pow ha, semichar_finiteImage_smul_eq_pow ha]
  simp only [ratShift, thetaShift_apply_apply, ahMultiplier, mul_pow, inv_pow]
  rw [← mul_pow]
  simp only [Complex.exp_neg]
  field_simp
  rw [← mul_pow, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]

/-- On the chart of the integral torsion point, the clearing power of the physical
section is the base-frame power times the translated regular section and a quotient
of two integral cubical frames. The cross-multiplied identity holds at zeros. -/
theorem SignedCharts.ratShift_power_frame (S : M.chart → PointFn M.X) (hS : M.line.IsSection S)
    (m p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → E)
    (hl : (m : E) • γ ∈ idealLattice E Unit) :
    ∃ c : ℂ, ‖ιₚ c‖ = 1 ∧ ∀ (z : V₁) (i j k : M.chart),
      let w := m • z + realImage γ
      LandsIn (C.point z) (M.line.opens i) → LandsIn (C.point w) (M.line.opens j) →
      LandsIn (C.point ((m ^ 2) • z)) (M.line.opens k) →
      (ratShift γ (C.sectionFunction S) (m • z)) ^ (m ^ 2) *
        M.frame m (fun _ ↦ j, k) _ (C.point w) =
      c * (C.basis z i ^ (m ^ 2) * S j _ (C.point w)) ^ (m ^ 2) *
        M.frame (m ^ 2) (fun _ ↦ i, k) _ (C.point z) := by
  obtain ⟨a, ha, hm⟩ := C.exists_unit_power_basis hS m p
  obtain ⟨b, hb, hsq⟩ := C.exists_unit_power_basis hS (m ^ 2) p
  let l := (m : E) • γ
  let ζ := stdLattice.semichar (finiteImage l)
  have hζ : ‖ιₚ ζ‖ = 1 := (ιₚ.isOfFinOrder (isOfFinOrder_semichar _)).norm_eq_one
  refine ⟨ζ⁻¹ * a / b, by rw [map_div₀, map_mul, map_inv₀, norm_div, norm_mul, norm_inv, hζ, ha, hb]; norm_num, ?_⟩
  intro z i j k w hi hj hk
  have hreal : realImage l = m • realImage γ := by
    rw [← cmDiag_realImage]
    ext x
    simp [nsmul_eq_mul]
  have hw : m • w = (m ^ 2) • z + realImage l := by rw [hreal, sq, mul_smul, ← nsmul_add]
  have hpoint : C.point (m • w) = C.point ((m ^ 2) • z) := by
    simp [hw, point, map_add, C.period l hl]
  have h₁ := hm w j k hj (hpoint ▸ hk)
  rw [hw, C.automorphy l hl _ k hk] at h₁
  have h₂ := hsq z i k hi hk
  have h₃ := ratShift_pow_mul_period m γ (m • z) (C.sectionFunction S)
  rw [C.sectionFunction_eq hS hj] at h₃
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  have hA : ahMultiplier l ((m ^ 2) • z) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hb0]
  apply mul_right_cancel₀ hA
  rw [← mul_smul, ← sq] at h₃
  rw [mul_pow] at h₃ ⊢
  dsimp only [ζ, l] at *
  linear_combination (norm := ring_nf)
    (b * M.frame m (fun _ ↦ j, k) _ (C.point w)) * h₃ +
    ((stdLattice.semichar (finiteImage ((m : E) • γ)))⁻¹ *
      (S j _ (C.point w)) ^ (m ^ 2)) * (b * h₁ - a * ahMultiplier ((m : E) • γ) ((m ^ 2) • z) * h₂)

end ERH.VacuumDescent.CubicalFibreModel

namespace ERH

open MvPowerSeries

variable {p m : ℕ} [hp : Fact p.Prime] {X : Type}

/-- Every unit of the integral marked power series ring has a root of
prime-to-residue-characteristic order. -/
private theorem exists_integral_root (hm : p.Coprime m)
    (U : (MvPowerSeries X (valRingCp p))ˣ) :
    ∃ V : MvPowerSeries X (valRingCp p), V ^ m = U := by
  let c := Units.map (constantCoeff (σ := X) (R := valRingCp p)).toMonoidHom U
  have hm0 : m ≠ 0 := fun h ↦ hp.out.ne_one (by simpa [h] using hm)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((c : valRingCp p) : ℂ_[p]) (Nat.pos_of_ne_zero hm0)
  have hrn : ‖r‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm0).mp
    ((norm_pow _ _).symm.trans ((congrArg norm hr).trans (isUnit_integer_iff_norm_eq_one.mp c.isUnit)))
  let r' : valRingCp p := ⟨r, hrn.le⟩
  have hr' : r' ^ m = (c : valRingCp p) := Subtype.ext hr
  obtain ⟨B, ⟨b, rfl⟩, -, hb⟩ := exists_pow_eq_one_add_X (p := p) hm
  have hpow : b ^ m = 1 + PowerSeries.X := by
    have hmap : seriesToCp (b ^ m) = seriesToCp (1 + PowerSeries.X) := by
      rw [map_pow, map_add, map_one]
      change _ = 1 + MvPowerSeries.map (valRingCp p).subtype (MvPowerSeries.X ())
      rw [map_X]
      exact hb
    exact funext (fun d ↦ Subtype.ext (congrFun hmap d))
  let T : MvPowerSeries X (valRingCp p) := C (↑c⁻¹ : valRingCp p) * (U : MvPowerSeries X (valRingCp p)) - 1
  have hT : constantCoeff T = 0 := by
    change constantCoeff (C (↑c⁻¹ : valRingCp p) * (U : MvPowerSeries X (valRingCp p)) - 1) = 0
    simp only [map_sub, map_one, map_mul, constantCoeff_C]
    change (↑c⁻¹ : valRingCp p) * c - 1 = 0
    simp
  have hs : PowerSeries.HasSubst T := .of_constantCoeff_zero hT
  refine ⟨C r' * PowerSeries.subst T b, ?_⟩
  rw [mul_pow, ← map_pow, hr', ← PowerSeries.subst_pow hs, hpow,
    ← PowerSeries.coe_substAlgHom hs, map_add, map_one, PowerSeries.substAlgHom_X]
  rw [show 1 + T = C (↑c⁻¹ : valRingCp p) * (U : MvPowerSeries X (valRingCp p)) by dsimp [T]; abel,
    ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

/-- A powered cubical comparison descends to the original section. The regular
coordinate `S` may have zero constant coefficient, including the identically
zero section. -/
theorem exists_integral_factor_of_cubical_power (hm : p.Coprime m)
    {F A : MvPowerSeries X ℂ_[p]} (S : MvPowerSeries X (valRingCp p))
    (U : (MvPowerSeries X (valRingCp p))ˣ)
    (h : F ^ m = (A * seriesToCp S) ^ m * seriesToCp (↑U)) :
    ∃ H : MvPowerSeries X (valRingCp p), F = A * seriesToCp H := by
  classical
  have hm0 : m ≠ 0 := fun h ↦ hp.out.ne_one (by simpa [h] using hm)
  let : NeZero m := ⟨hm0⟩
  obtain ⟨V, hV⟩ := exists_integral_root hm U
  let G := A * seriesToCp (S * V)
  have hFG : F ^ m = G ^ m := by simp only [G, map_mul, ← mul_assoc, mul_pow, ← map_pow, hV, h]
  let : IsDomain (MvPowerSeries X ℂ_[p]) := NoZeroDivisors.to_isDomain _
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] m
  have hζ' : IsPrimitiveRoot (C ζ : MvPowerSeries X ℂ_[p]) m :=
    hζ.map_of_injective (MvPowerSeries.C_injective (σ := X))
  have hprod := hζ'.pow_sub_pow_eq_prod_sub_mul F G (Nat.pos_of_ne_zero hm0)
  rw [hFG, sub_self, eq_comm, Finset.prod_eq_zero_iff] at hprod
  obtain ⟨ξ, hξ, hzero⟩ := hprod
  obtain ⟨i, -, hi⟩ := hζ'.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hm0) 1).mp hξ)
  have hn : ‖ζ ^ i‖ = 1 := by
    rw [norm_pow, (isOfFinOrder_iff_pow_eq_one.2 ⟨m, Nat.pos_of_ne_zero hm0, hζ.pow_eq_one⟩).norm_eq_one, one_pow]
  refine ⟨C (⟨ζ ^ i, hn.le⟩ : valRingCp p) * (S * V), ?_⟩
  rw [sub_eq_zero.mp hzero, ← hi, ← map_pow, map_mul, show seriesToCp (C (⟨ζ ^ i, hn.le⟩ : valRingCp p)) =
    (C (ζ ^ i) : MvPowerSeries X ℂ_[p]) from map_C _ _]
  dsimp only [G]
  ring

/-- The two regular cubical frames read as units on the two formal disks.
Dividing by the source unit takes place in the valuation-ring series. -/
theorem exists_integral_factor_of_chart_units [PadicPlace p] {n : ℕ} (hm : p.Coprime n)
    (J B : MvPowerSeries X ℂ) (S : MvPowerSeries X (embValRing (p := p)))
    (U V : (MvPowerSeries X (embValRing (p := p)))ˣ)
    (c : ℂ) (hc : ‖ιₚ c‖ = 1)
    (heq : J ^ n * (U : MvPowerSeries X _).map embValRing.subtype =
      C c * (B * S.map embValRing.subtype) ^ n * (V : MvPowerSeries X _).map embValRing.subtype) :
    ∃ H : MvPowerSeries X (valRingCp p), J.map ιₚ = B.map ιₚ * seriesToCp H := by
  let e : embValRing →+* valRingCp p :=
    (ιₚ.comp embValRing.subtype).codRestrict _ (fun d ↦ d.property)
  let cp := MvPowerSeries.map (σ := X) e
  let c' : valRingCp p := ⟨ιₚ c, hc.le⟩
  let v := Units.map cp.toMonoidHom V
  let w := Units.map cp.toMonoidHom U
  let a := Units.map (MvPowerSeries.C (σ := X)).toMonoidHom
    (isUnit_integer_iff_norm_eq_one.mpr (show ‖(c' : ℂ_[p])‖ = 1 from hc)).unit
  apply ERH.exists_integral_factor_of_cubical_power hm (cp S) (a * v * w⁻¹)
  have he := congrArg (MvPowerSeries.map (σ := X) ιₚ) heq
  simp only [map_mul, map_pow, map_C] at he
  have hcomp (f : MvPowerSeries X embValRing) : (f.map embValRing.subtype).map ιₚ = seriesToCp (cp f) := rfl
  simp only [hcomp] at he
  let w' := Units.map (seriesToCp (p := p) (σ := X)).toMonoidHom w
  have haux : J.map ιₚ ^ n * (w' : MvPowerSeries X ℂ_[p]) =
      MvPowerSeries.C (ιₚ c) * (B.map ιₚ * seriesToCp (cp S)) ^ n *
      seriesToCp (v : MvPowerSeries X (valRingCp p)) := he
  have ha : seriesToCp (a : MvPowerSeries X (valRingCp p)) = MvPowerSeries.C (ιₚ c) :=
    map_C _ _
  have hvw : seriesToCp ((a * v * w⁻¹ : (MvPowerSeries X (valRingCp p))ˣ) : MvPowerSeries X (valRingCp p)) =
      MvPowerSeries.C (ιₚ c) * seriesToCp (v : MvPowerSeries X (valRingCp p)) * (↑w'⁻¹ : MvPowerSeries X ℂ_[p]) := by
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, ha]
    rfl
  have hcanc := congrArg (fun y : MvPowerSeries X ℂ_[p] ↦ y * (↑w'⁻¹ : MvPowerSeries X ℂ_[p])) haux
  rw [mul_assoc, Units.mul_inv, mul_one] at hcanc
  rw [hvw, hcanc]
  ac_rfl

end ERH
