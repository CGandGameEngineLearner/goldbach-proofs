import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.KhuriMakdisi
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskSeries
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.PadicIntegrals
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindCore
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindCerts
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindPairing

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Foundation 6d: Canonical Bidifferential Double Integral and Tangent Identification

Constructs the bivariate canonical bidifferential `bidiffBivPS` on every disjoint pair of residue
disks `Q₂ ≠ Q₁`, proves symmetry of `doubleIntBidiff`, proves analyticity of
`m ↦ pairThirdKindAll Q₁ m 0 Q₂ hne n₁ n₀`, and establishes the exact tangent-cubic to
bidifferential identification `tangent_quot_eq_bidiff` via Step A and Step B.
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology

/-! ## Section 3: Canonical Bidifferential Double Integral and EXACT Reciprocity -/

/-- Decidable selector picking a nonvanishing minor chart (`0 = XY, 1 = YZ, 2 = ZX`) mod `7`
  for any pair of distinct residue disks `Q₁, Q₂`. -/
def minorChartMod7 (Q₁ Q₂ : Disk11) : Fin 3 :=
  let P1 := diskMod7Coords Q₁
  let P2 := diskMod7Coords Q₂
  if P1.1 * P2.2.1 - P1.2.1 * P2.1 ≠ 0 then 0
  else if P1.2.1 * P2.2.2 - P1.2.2 * P2.2.1 ≠ 0 then 1
  else 2

theorem minorChartMod7_symm (Q₁ Q₂ : Disk11) : minorChartMod7 Q₁ Q₂ = minorChartMod7 Q₂ Q₁ := by
  cases Q₁ <;> cases Q₂ <;> decide

/-- Canonical ring hom embedding `PowerSeries ℤ_[7]` as variable `T₁` into `PowerSeries (PowerSeries ℤ_[7])`. -/
noncomputable def liftT1 : PowerSeries ℤ_[7] →+* PowerSeries (PowerSeries ℤ_[7]) :=
  PowerSeries.C

/-- Canonical ring hom embedding `PowerSeries ℤ_[7]` as variable `T₂` into `PowerSeries (PowerSeries ℤ_[7])`. -/
noncomputable def liftT2 : PowerSeries ℤ_[7] →+* PowerSeries (PowerSeries ℤ_[7]) :=
  PowerSeries.map PowerSeries.C

theorem isUnit_selectedMinor_biv (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁) :
    let S₁ := diskSpec Q₁; let S₂ := diskSpec Q₂
    let x1 := liftT1 S₁.xPS; let y1 := liftT1 S₁.yPS; let z1 := liftT1 S₁.zPS
    let x2 := liftT2 S₂.xPS; let y2 := liftT2 S₂.yPS; let z2 := liftT2 S₂.zPS
    let m := match minorChartMod7 Q₁ Q₂ with
      | 0 => x1 * y2 - y1 * x2
      | 1 => y1 * z2 - z1 * y2
      | 2 => z1 * x2 - x1 * z2
    IsUnit (m ^ 2) := by
  dsimp only
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_toZMod_ne_zero]
  rcases (diskSpec Q₁).coeff0_coords with ⟨hx1, hy1, hz1⟩
  rcases (diskSpec Q₂).coeff0_coords with ⟨hx2, hy2, hz2⟩
  rcases toZMod_diskSpec_coords Q₁ with ⟨hx1m, hy1m, hz1m⟩
  rcases toZMod_diskSpec_coords Q₂ with ⟨hx2m, hy2m, hz2m⟩
  have h1 : ∀ f : PowerSeries ℤ_[7],
      PowerSeries.constantCoeff (PowerSeries.constantCoeff (liftT1 f)) = PowerSeries.coeff 0 f := fun f => by
    simp [liftT1, PowerSeries.coeff_zero_eq_constantCoeff]
  have h2 : ∀ f : PowerSeries ℤ_[7],
      PowerSeries.constantCoeff (PowerSeries.constantCoeff (liftT2 f)) = PowerSeries.coeff 0 f := fun f => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      liftT2, PowerSeries.coeff_map, PowerSeries.coeff_C]
    simp
  generalize hc : minorChartMod7 Q₁ Q₂ = c
  fin_cases c
  · simp only [map_pow, map_sub, map_mul, h1, h2, hx1, hy1, hx2, hy2, hx1m, hy1m, hx2m, hy2m]
    cases Q₁ <;> cases Q₂ <;>
      first
      | exact absurd rfl hne
      | (revert hc; decide)
  · simp only [map_pow, map_sub, map_mul, h1, h2, hy1, hz1, hy2, hz2, hy1m, hz1m, hy2m, hz2m]
    cases Q₁ <;> cases Q₂ <;>
      first
      | exact absurd rfl hne
      | (revert hc; decide)
  · simp only [map_pow, map_sub, map_mul, h1, h2, hz1, hx1, hz2, hx2, hz1m, hx1m, hz2m, hx2m]
    cases Q₁ <;> cases Q₂ <;>
      first
      | exact absurd rfl hne
      | (revert hc; decide)

/-- Canonical `W`-normalized bidifferential `B^{(W)}(diskParam Q₁ T₁, diskParam Q₂ T₂)` as an element of
  `PowerSeries (PowerSeries ℤ_[7])` (outer variable `T₂`, inner variable `T₁`). -/
noncomputable def bidiffBivPS (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁) : PowerSeries (PowerSeries ℤ_[7]) :=
  let S₁ := diskSpec Q₁; let S₂ := diskSpec Q₂
  let x1 := liftT1 S₁.xPS; let y1 := liftT1 S₁.yPS; let z1 := liftT1 S₁.zPS
  let x2 := liftT2 S₂.xPS; let y2 := liftT2 S₂.yPS; let z2 := liftT2 S₂.zPS
  let φ : ℤ_[7] →+* PowerSeries (PowerSeries ℤ_[7]) := liftT1.comp PowerSeries.C
  let num := match minorChartMod7 Q₁ Q₂ with
    | 0 => phiWXY_hom φ x1 y1 z1 x2 y2 z2
    | 1 => phiWYZ_hom φ x1 y1 z1 x2 y2 z2
    | 2 => phiWZX_hom φ x1 y1 z1 x2 y2 z2
  let invM2 := (isUnit_selectedMinor_biv Q₁ Q₂ hne).unit⁻¹.1
  num * invM2 * liftT1 (PowerSeries.C S₁.sign * S₁.invDQPS) * liftT2 (PowerSeries.C S₂.sign * S₂.invDQPS)

/-- `(i, j)`-th Taylor coefficient of `B^{(W)}(diskParam Q₁ T₁, diskParam Q₂ T₂)` (`T₁^i T₂^j`). -/
noncomputable def bidiffCoeff (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (i j : ℕ) : ℤ_[7] :=
  PowerSeries.coeff i (PowerSeries.coeff j (bidiffBivPS Q₁ Q₂ hne))

/-- Swap `(T₁, T₂)` in `PowerSeries (PowerSeries R)` is a ring automorphism! -/
private noncomputable def swapBiv {R : Type*} [CommRing R] :
    PowerSeries (PowerSeries R) →+* PowerSeries (PowerSeries R) where
  toFun F := PowerSeries.mk fun i => PowerSeries.mk fun j => PowerSeries.coeff i (PowerSeries.coeff j F)
  map_one' := by
    apply PowerSeries.ext; intro i; apply PowerSeries.ext; intro j
    simp [PowerSeries.coeff_one]; split_ifs <;> simp_all
  map_mul' F G := by
    apply PowerSeries.ext; intro i; apply PowerSeries.ext; intro j
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    have hL : PowerSeries.coeff i (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal j, PowerSeries.coeff ab.1 F * PowerSeries.coeff ab.2 G) =
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal j, ∑ cd ∈ Finset.HasAntidiagonal.antidiagonal i,
          PowerSeries.coeff cd.1 (PowerSeries.coeff ab.1 F) * PowerSeries.coeff cd.2 (PowerSeries.coeff ab.2 G) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun ab _ => PowerSeries.coeff_mul i _ _
    have hR : PowerSeries.coeff j (∑ cd ∈ Finset.HasAntidiagonal.antidiagonal i,
          (PowerSeries.mk fun k => PowerSeries.coeff cd.1 (PowerSeries.coeff k F)) *
          (PowerSeries.mk fun k => PowerSeries.coeff cd.2 (PowerSeries.coeff k G))) =
        ∑ cd ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal j,
          PowerSeries.coeff cd.1 (PowerSeries.coeff ab.1 F) * PowerSeries.coeff cd.2 (PowerSeries.coeff ab.2 G) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun cd _ => by
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun ab _ => by simp
    rw [hL, hR, Finset.sum_comm]
  map_zero' := by apply PowerSeries.ext; intro i; apply PowerSeries.ext; intro j; simp
  map_add' F G := by apply PowerSeries.ext; intro i; apply PowerSeries.ext; intro j; simp

private lemma swapBiv_liftT1 (f : PowerSeries ℤ_[7]) : swapBiv (liftT1 f) = liftT2 f := by
  apply PowerSeries.ext; intro i; apply PowerSeries.ext; intro j
  by_cases hj : j = 0 <;> simp [swapBiv, liftT1, liftT2, PowerSeries.coeff_C, PowerSeries.coeff_map, hj]

private lemma swapBiv_liftT2 (f : PowerSeries ℤ_[7]) : swapBiv (liftT2 f) = liftT1 f := by
  apply PowerSeries.ext; intro i; apply PowerSeries.ext; intro j
  by_cases hi : i = 0 <;> simp [swapBiv, liftT1, liftT2, PowerSeries.coeff_C, PowerSeries.coeff_map, hi]

/-- Exact symmetry `bidiffCoeff Q₁ Q₂ hne i j = bidiffCoeff Q₂ Q₁ hne.symm j i`! -/
theorem bidiffCoeff_symm (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (i j : ℕ) :
    bidiffCoeff Q₁ Q₂ hne i j = bidiffCoeff Q₂ Q₁ hne.symm j i := by
  have hswap : swapBiv (bidiffBivPS Q₁ Q₂ hne) = bidiffBivPS Q₂ Q₁ hne.symm := by
    have hch := minorChartMod7_symm Q₁ Q₂
    let S₁ := diskSpec Q₁; let S₂ := diskSpec Q₂
    let x1 := liftT1 S₂.xPS; let y1 := liftT1 S₂.yPS; let z1 := liftT1 S₂.zPS
    let x2 := liftT2 S₁.xPS; let y2 := liftT2 S₁.yPS; let z2 := liftT2 S₁.zPS
    have hmap_C : ∀ c : ℤ_[7], swapBiv ((liftT1.comp PowerSeries.C) c) = (liftT1.comp PowerSeries.C) c := fun c => by
      apply PowerSeries.ext; intro a; apply PowerSeries.ext; intro b
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
        simp [swapBiv, liftT1, PowerSeries.coeff_C, ha, hb]
    have hmap_phi : ∀ (c : Fin 3),
        swapBiv (match c with
          | 0 => phiWXY_hom (liftT1.comp PowerSeries.C) (liftT1 S₁.xPS) (liftT1 S₁.yPS) (liftT1 S₁.zPS)
              (liftT2 S₂.xPS) (liftT2 S₂.yPS) (liftT2 S₂.zPS)
          | 1 => phiWYZ_hom (liftT1.comp PowerSeries.C) (liftT1 S₁.xPS) (liftT1 S₁.yPS) (liftT1 S₁.zPS)
              (liftT2 S₂.xPS) (liftT2 S₂.yPS) (liftT2 S₂.zPS)
          | 2 => phiWZX_hom (liftT1.comp PowerSeries.C) (liftT1 S₁.xPS) (liftT1 S₁.yPS) (liftT1 S₁.zPS)
              (liftT2 S₂.xPS) (liftT2 S₂.yPS) (liftT2 S₂.zPS)) =
        (match c with
          | 0 => phiWXY_hom (liftT1.comp PowerSeries.C) x1 y1 z1 x2 y2 z2
          | 1 => phiWYZ_hom (liftT1.comp PowerSeries.C) x1 y1 z1 x2 y2 z2
          | 2 => phiWZX_hom (liftT1.comp PowerSeries.C) x1 y1 z1 x2 y2 z2) := fun c => by
      fin_cases c
      · simp only [phiWXY_hom, map_add, map_mul, map_pow, map_sub, hmap_C]
        have h0 : swapBiv (phi0XY (liftT1 S₁.xPS) (liftT1 S₁.yPS) (liftT1 S₁.zPS) (liftT2 S₂.xPS) (liftT2 S₂.yPS) (liftT2 S₂.zPS)) =
            phi0XY x2 y2 z2 x1 y1 z1 := by
          simp only [phi0XY, map_add, map_sub, map_mul, map_pow, map_ofNat, swapBiv_liftT1, swapBiv_liftT2]; rfl
        have hb : swapBiv (bilAWNum (liftT1 S₁.xPS) (liftT1 S₁.yPS) (liftT1 S₁.zPS) (liftT2 S₂.xPS) (liftT2 S₂.yPS) (liftT2 S₂.zPS)) =
            bilAWNum x2 y2 z2 x1 y1 z1 := by
          simp only [bilAWNum, map_add, map_sub, map_mul, map_neg, map_ofNat, swapBiv_liftT1, swapBiv_liftT2]; rfl
        rw [h0, hb, swapBiv_liftT1, swapBiv_liftT1, swapBiv_liftT2, swapBiv_liftT2,
          phi0XY_symm, bilAWNum_symm]
        dsimp only [x1, y1, z1, x2, y2, z2]
        ring
      · simp only [phiWYZ_hom, map_add, map_mul, map_pow, map_sub, hmap_C]
        have h0 : swapBiv (phi0YZ (liftT1 S₁.xPS) (liftT1 S₁.yPS) (liftT1 S₁.zPS) (liftT2 S₂.xPS) (liftT2 S₂.yPS) (liftT2 S₂.zPS)) =
            phi0YZ x2 y2 z2 x1 y1 z1 := by
          simp only [phi0YZ, map_add, map_sub, map_mul, map_pow, map_ofNat, swapBiv_liftT1, swapBiv_liftT2]; rfl
        have hb : swapBiv (bilAWNum (liftT1 S₁.xPS) (liftT1 S₁.yPS) (liftT1 S₁.zPS) (liftT2 S₂.xPS) (liftT2 S₂.yPS) (liftT2 S₂.zPS)) =
            bilAWNum x2 y2 z2 x1 y1 z1 := by
          simp only [bilAWNum, map_add, map_sub, map_mul, map_neg, map_ofNat, swapBiv_liftT1, swapBiv_liftT2]; rfl
        rw [h0, hb, swapBiv_liftT1, swapBiv_liftT1, swapBiv_liftT2, swapBiv_liftT2,
          phi0YZ_symm, bilAWNum_symm]
        dsimp only [x1, y1, z1, x2, y2, z2]
        ring
      · simp only [phiWZX_hom, map_add, map_mul, map_pow, map_sub, hmap_C]
        have h0 : swapBiv (phi0ZX (liftT1 S₁.xPS) (liftT1 S₁.yPS) (liftT1 S₁.zPS) (liftT2 S₂.xPS) (liftT2 S₂.yPS) (liftT2 S₂.zPS)) =
            phi0ZX x2 y2 z2 x1 y1 z1 := by
          simp only [phi0ZX, map_add, map_sub, map_mul, map_pow, map_ofNat, swapBiv_liftT1, swapBiv_liftT2]; rfl
        have hb : swapBiv (bilAWNum (liftT1 S₁.xPS) (liftT1 S₁.yPS) (liftT1 S₁.zPS) (liftT2 S₂.xPS) (liftT2 S₂.yPS) (liftT2 S₂.zPS)) =
            bilAWNum x2 y2 z2 x1 y1 z1 := by
          simp only [bilAWNum, map_add, map_sub, map_mul, map_neg, map_ofNat, swapBiv_liftT1, swapBiv_liftT2]; rfl
        rw [h0, hb, swapBiv_liftT1, swapBiv_liftT1, swapBiv_liftT2, swapBiv_liftT2,
          phi0ZX_symm, bilAWNum_symm]
        dsimp only [x1, y1, z1, x2, y2, z2]
        ring
    have hinv_eq :
        swapBiv (isUnit_selectedMinor_biv Q₁ Q₂ hne).unit⁻¹.1 =
          (isUnit_selectedMinor_biv Q₂ Q₁ hne.symm).unit⁻¹.1 := by
      have hm1 := congrArg swapBiv (isUnit_selectedMinor_biv Q₁ Q₂ hne).mul_val_inv
      rw [map_mul, map_one] at hm1
      have hminor_eq : swapBiv (match minorChartMod7 Q₁ Q₂ with
            | 0 => liftT1 S₁.xPS * liftT2 S₂.yPS - liftT1 S₁.yPS * liftT2 S₂.xPS
            | 1 => liftT1 S₁.yPS * liftT2 S₂.zPS - liftT1 S₁.zPS * liftT2 S₂.yPS
            | 2 => liftT1 S₁.zPS * liftT2 S₂.xPS - liftT1 S₁.xPS * liftT2 S₂.zPS) ^ 2 =
          (match minorChartMod7 Q₂ Q₁ with
            | 0 => x1 * y2 - y1 * x2
            | 1 => y1 * z2 - z1 * y2
            | 2 => z1 * x2 - x1 * z2) ^ 2 := by
        rw [← hch]
        generalize minorChartMod7 Q₁ Q₂ = c
        fin_cases c <;>
          (dsimp only [x1, y1, z1, x2, y2, z2];
           simp only [map_sub, map_mul, swapBiv_liftT1, swapBiv_liftT2]; ring)
      rw [map_pow, hminor_eq] at hm1
      have hm2 := (isUnit_selectedMinor_biv Q₂ Q₁ hne.symm).val_inv_mul
      calc swapBiv (isUnit_selectedMinor_biv Q₁ Q₂ hne).unit⁻¹.1
          = ((isUnit_selectedMinor_biv Q₂ Q₁ hne.symm).unit⁻¹.1 *
              (match minorChartMod7 Q₂ Q₁ with
                | 0 => x1 * y2 - y1 * x2
                | 1 => y1 * z2 - z1 * y2
                | 2 => z1 * x2 - x1 * z2) ^ 2) *
              swapBiv (isUnit_selectedMinor_biv Q₁ Q₂ hne).unit⁻¹.1 := by rw [hm2, one_mul]
        _ = (isUnit_selectedMinor_biv Q₂ Q₁ hne.symm).unit⁻¹.1 * 1 := by rw [mul_assoc, hm1]
        _ = (isUnit_selectedMinor_biv Q₂ Q₁ hne.symm).unit⁻¹.1 := mul_one _
    unfold bidiffBivPS
    dsimp only
    rw [map_mul, map_mul, map_mul, hmap_phi (minorChartMod7 Q₁ Q₂), hinv_eq, hch, swapBiv_liftT1, swapBiv_liftT2]
    dsimp only [x1, y1, z1, x2, y2, z2, S₁, S₂]
    ring
  have hcoeff := congrArg (fun F => PowerSeries.coeff j (PowerSeries.coeff i F)) hswap
  simpa [bidiffCoeff, swapBiv] using hcoeff

/-- Canonical symmetric double integral `∬ B^{(W)}(R, S)` over `[m₀, m₁] × [n₀, n₁]`. -/
noncomputable def doubleIntBidiff (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁)
    (m₁ m₀ n₁ n₀ : ℤ_[7]) : ℤ_[7] :=
  let gPS : PowerSeries ℤ_[7] :=
    PowerSeries.mk fun i =>
      intPS (PowerSeries.mk fun j => bidiffCoeff Q₁ Q₂ hne i j) n₁ -
      intPS (PowerSeries.mk fun j => bidiffCoeff Q₁ Q₂ hne i j) n₀
  intPS gPS m₁ - intPS gPS m₀

theorem doubleIntBidiff_add_left (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (m₁ m₂ m₃ n₁ n₀ : ℤ_[7]) :
    doubleIntBidiff Q₁ Q₂ hne m₁ m₃ n₁ n₀ =
      doubleIntBidiff Q₁ Q₂ hne m₁ m₂ n₁ n₀ + doubleIntBidiff Q₁ Q₂ hne m₂ m₃ n₁ n₀ := by
  unfold doubleIntBidiff; ring

private lemma scaleDiv7Pow_tsum (k : ℕ) (hk : 1 ≤ k) (g : ℕ → ℤ_[7]) (hg : Summable g) :
    Summable (fun j => scaleDiv7Pow k hk (g j)) ∧
    scaleDiv7Pow k hk (∑' j, g j) = ∑' j, scaleDiv7Pow k hk (g j) := by
  let φ : ℤ_[7] →+ ℤ_[7] :=
    { toFun := scaleDiv7Pow k hk, map_zero' := scaleDiv7Pow_zero k hk, map_add' := scaleDiv7Pow_add k hk }
  have hcont : Continuous φ := by
    refine LipschitzWith.continuous (K := 1) fun x y => ?_
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.coe_one, one_mul]
    exact ENNReal.ofReal_le_ofReal (by
      change ‖scaleDiv7Pow k hk x - scaleDiv7Pow k hk y‖ ≤ ‖x - y‖
      rw [show scaleDiv7Pow k hk x - scaleDiv7Pow k hk y = scaleDiv7Pow k hk (x - y) by
        apply PadicInt.coe_inj.mp; simp [coe_scaleDiv7Pow]; ring, norm_scaleDiv7Pow]
      have hle1 : (7 : ℝ) ^ (-(k - multiplicity 7 k : ℤ)) ≤ 1 := by
        have := multiplicity_seven_lt hk
        exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      calc ‖x - y‖ * (7 : ℝ) ^ (-(k - multiplicity 7 k : ℤ)) ≤ ‖x - y‖ * 1 :=
          mul_le_mul_of_nonneg_left hle1 (norm_nonneg _)
        _ = ‖x - y‖ := mul_one _)
  have hmap := hg.hasSum.map φ hcont
  exact ⟨hmap.summable, hmap.tsum_eq.symm⟩

private lemma scaleDiv7Pow_comm (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (x : ℤ_[7]) :
    scaleDiv7Pow a ha (scaleDiv7Pow b hb x) = scaleDiv7Pow b hb (scaleDiv7Pow a ha x) := by
  apply PadicInt.coe_inj.mp
  simp only [coe_scaleDiv7Pow]; ring

/-- Fubini symmetry of `doubleIntBidiff`: `doubleIntBidiff Q₁ Q₂ hne m₁ m₀ n₁ n₀ = doubleIntBidiff Q₂ Q₁ hne.symm n₁ n₀ m₁ m₀`! -/
theorem doubleIntBidiff_symm (Q₁ Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (m₁ m₀ n₁ n₀ : ℤ_[7]) :
    doubleIntBidiff Q₁ Q₂ hne m₁ m₀ n₁ n₀ = doubleIntBidiff Q₂ Q₁ hne.symm n₁ n₀ m₁ m₀ := by
  have hsingle : ∀ m n : ℤ_[7],
      intPS (PowerSeries.mk fun i => intPS (PowerSeries.mk fun j => bidiffCoeff Q₁ Q₂ hne i j) n) m =
      intPS (PowerSeries.mk fun j => intPS (PowerSeries.mk fun i => bidiffCoeff Q₂ Q₁ hne.symm j i) m) n := by
    intro m n
    let T : ℕ × ℕ → ℤ_[7] := fun p =>
      scaleDiv7Pow (p.1 + 1) (Nat.succ_pos p.1)
        (scaleDiv7Pow (p.2 + 1) (Nat.succ_pos p.2) (bidiffCoeff Q₁ Q₂ hne p.1 p.2)) *
        m ^ (p.1 + 1) * n ^ (p.2 + 1)
    have hT_norm : ∀ p : ℕ × ℕ,
        ‖T p‖ ≤ (((p.1 + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (p.1 + 1)) *
          (((p.2 + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (p.2 + 1)) := fun p => by
      dsimp only [T]
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_scaleDiv7Pow, norm_scaleDiv7Pow]
      have h1 : (7 : ℝ) ^ (-(p.1 + 1 - multiplicity 7 (p.1 + 1) : ℤ)) ≤ ((p.1 + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (p.1 + 1) := by
        simpa [norm_scaleDiv7Pow] using norm_scaleDiv7Pow_le_linear_geom (p.1 + 1) (Nat.succ_pos p.1) 1
      have h2 : (7 : ℝ) ^ (-(p.2 + 1 - multiplicity 7 (p.2 + 1) : ℤ)) ≤ ((p.2 + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (p.2 + 1) := by
        simpa [norm_scaleDiv7Pow] using norm_scaleDiv7Pow_le_linear_geom (p.2 + 1) (Nat.succ_pos p.2) 1
      calc ‖bidiffCoeff Q₁ Q₂ hne p.1 p.2‖ * (7 : ℝ) ^ (-(p.2 + 1 - multiplicity 7 (p.2 + 1) : ℤ)) *
            (7 : ℝ) ^ (-(p.1 + 1 - multiplicity 7 (p.1 + 1) : ℤ)) * ‖m‖ ^ (p.1 + 1) * ‖n‖ ^ (p.2 + 1)
          ≤ 1 * (((p.2 + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (p.2 + 1)) *
            (((p.1 + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (p.1 + 1)) * 1 * 1 := by
            gcongr
            · exact PadicInt.norm_le_one _
            · exact pow_le_one₀ (norm_nonneg m) (PadicInt.norm_le_one m)
            · exact pow_le_one₀ (norm_nonneg n) (PadicInt.norm_le_one n)
        _ = _ := by ring
    have hT_sum : Summable T :=
      Summable.of_norm_bounded (summable_nat_mul_geom_seven_inv.mul_of_nonneg summable_nat_mul_geom_seven_inv
        (fun _ => by positivity) (fun _ => by positivity)) hT_norm
    have hL : intPS (PowerSeries.mk fun i => intPS (PowerSeries.mk fun j => bidiffCoeff Q₁ Q₂ hne i j) n) m =
        ∑' i : ℕ, ∑' j : ℕ, T (i, j) := by
      let row := fun i => PowerSeries.mk fun j => bidiffCoeff Q₁ Q₂ hne i j
      rw [intPS, (summable_intPS_term (PowerSeries.mk fun i => intPS (row i) n) m).tsum_eq_zero_add,
        intPSCoeff_zero, zero_mul, zero_add]
      refine tsum_congr fun i => ?_
      simp only [intPSCoeff, PowerSeries.coeff_mk]
      have hsc := scaleDiv7Pow_tsum (i + 1) (Nat.succ_pos i) _ ((summable_nat_add_iff 1).mpr (summable_intPS_term (row i) n))
      rw [intPS, (summable_intPS_term (row i) n).tsum_eq_zero_add, intPSCoeff_zero, zero_mul, zero_add,
        hsc.2, ← hsc.1.tsum_mul_right]
      refine tsum_congr fun j => ?_
      simp only [intPSCoeff, row, PowerSeries.coeff_mk, T]
      rw [mul_comm (scaleDiv7Pow (j + 1) _ _) (n ^ (j + 1)), scaleDiv7Pow_mul_left]
      ring
    have hR : intPS (PowerSeries.mk fun j => intPS (PowerSeries.mk fun i => bidiffCoeff Q₂ Q₁ hne.symm j i) m) n =
        ∑' j : ℕ, ∑' i : ℕ, T (i, j) := by
      let col := fun j => PowerSeries.mk fun i => bidiffCoeff Q₂ Q₁ hne.symm j i
      rw [intPS, (summable_intPS_term (PowerSeries.mk fun j => intPS (col j) m) n).tsum_eq_zero_add,
        intPSCoeff_zero, zero_mul, zero_add]
      refine tsum_congr fun j => ?_
      simp only [intPSCoeff, PowerSeries.coeff_mk]
      have hsc := scaleDiv7Pow_tsum (j + 1) (Nat.succ_pos j) _ ((summable_nat_add_iff 1).mpr (summable_intPS_term (col j) m))
      rw [intPS, (summable_intPS_term (col j) m).tsum_eq_zero_add, intPSCoeff_zero, zero_mul, zero_add,
        hsc.2, ← hsc.1.tsum_mul_right]
      refine tsum_congr fun i => ?_
      simp only [intPSCoeff, col, PowerSeries.coeff_mk, T]
      rw [← bidiffCoeff_symm Q₁ Q₂ hne i j, mul_comm (scaleDiv7Pow (i + 1) _ _) (m ^ (i + 1)),
        scaleDiv7Pow_mul_left, scaleDiv7Pow_comm]
      ring
    rw [hL, hR]
    have hT_unc : Summable (Function.uncurry fun i j => T (i, j)) := hT_sum
    exact (hT_unc.tsum_comm' (fun i => hT_sum.comp_injective (fun _ _ h => (Prod.mk.inj h).2))
      (fun j => hT_sum.comp_injective (fun _ _ h => (Prod.mk.inj h).1))).symm
  unfold doubleIntBidiff
  dsimp only
  have hsub1 : (PowerSeries.mk fun i =>
      intPS (PowerSeries.mk fun j => bidiffCoeff Q₁ Q₂ hne i j) n₁ -
      intPS (PowerSeries.mk fun j => bidiffCoeff Q₁ Q₂ hne i j) n₀) =
      (PowerSeries.mk fun i => intPS (PowerSeries.mk fun j => bidiffCoeff Q₁ Q₂ hne i j) n₁) -
      (PowerSeries.mk fun i => intPS (PowerSeries.mk fun j => bidiffCoeff Q₁ Q₂ hne i j) n₀) := by
    apply PowerSeries.ext; intro i; simp
  have hsub2 : (PowerSeries.mk fun j =>
      intPS (PowerSeries.mk fun i => bidiffCoeff Q₂ Q₁ hne.symm j i) m₁ -
      intPS (PowerSeries.mk fun i => bidiffCoeff Q₂ Q₁ hne.symm j i) m₀) =
      (PowerSeries.mk fun j => intPS (PowerSeries.mk fun i => bidiffCoeff Q₂ Q₁ hne.symm j i) m₁) -
      (PowerSeries.mk fun j => intPS (PowerSeries.mk fun i => bidiffCoeff Q₂ Q₁ hne.symm j i) m₀) := by
    apply PowerSeries.ext; intro j; simp
  have hint_sub : ∀ (f g : PowerSeries ℤ_[7]) (x : ℤ_[7]), intPS (f - g) x = intPS f x - intPS g x := by
    intro f g x
    have h := intPS_add (f - g) g x
    rw [sub_add_cancel] at h
    linear_combination -h
  rw [hsub1, hsub2, hint_sub, hint_sub, hint_sub, hint_sub,
    hsingle m₁ n₁, hsingle m₁ n₀, hsingle m₀ n₁, hsingle m₀ n₀]
  ring

/-! ### Analytic Expansion of `m ↦ pairThirdKindAll Q₁ m 0 Q₂ hne n₁ n₀` and Derivative Matching -/

theorem intPS_evalT1_biv (P : PowerSeries (PowerSeries ℤ_[7])) (m n : ℤ_[7]) :
    intPS (PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) P) n =
      evalPS (7 * m) (dvd_mul_right 7 m)
        (PowerSeries.mk fun i => intPS (PowerSeries.mk fun j => PowerSeries.coeff i (PowerSeries.coeff j P)) n) := by
  let T : ℕ × ℕ → ℤ_[7] := fun p =>
    scaleDiv7Pow (p.2 + 1) (Nat.succ_pos p.2) (PowerSeries.coeff p.1 (PowerSeries.coeff p.2 P)) *
      (7 * m) ^ p.1 * n ^ (p.2 + 1)
  have hT_norm : ∀ p : ℕ × ℕ,
      ‖T p‖ ≤ ((7 : ℝ)⁻¹) ^ p.1 * (((p.2 + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (p.2 + 1)) := fun p => by
    dsimp only [T]
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have h7m : ‖7 * m‖ ≤ (7 : ℝ)⁻¹ :=
      (toZMod_eq_zero_iff_norm_le _).mp ((toZMod_eq_zero_iff_dvd_seven _).mpr (dvd_mul_right 7 m))
    calc ‖scaleDiv7Pow (p.2 + 1) (Nat.succ_pos p.2) _‖ * ‖7 * m‖ ^ p.1 * ‖n‖ ^ (p.2 + 1)
        ≤ (((p.2 + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (p.2 + 1)) * ((7 : ℝ)⁻¹) ^ p.1 * 1 := by
          gcongr
          · exact norm_scaleDiv7Pow_le_linear_geom (p.2 + 1) (Nat.succ_pos p.2) _
          · exact pow_le_one₀ (norm_nonneg n) (PadicInt.norm_le_one n)
      _ = _ := by ring
  have hT_sum : Summable T :=
    Summable.of_norm_bounded (summable_geom_seven_inv.mul_of_nonneg summable_nat_mul_geom_seven_inv
      (fun _ => by positivity) (fun _ => by positivity)) hT_norm
  have hL : intPS (PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) P) n =
      ∑' j : ℕ, ∑' i : ℕ, T (i, j) := by
    rw [intPS, (summable_intPS_term _ n).tsum_eq_zero_add, intPSCoeff_zero, zero_mul, zero_add]
    congr 1; funext j
    simp only [intPSCoeff, PowerSeries.coeff_map]
    change scaleDiv7Pow (j + 1) (Nat.succ_pos j) (∑' i, PowerSeries.coeff i (PowerSeries.coeff j P) * (7 * m) ^ i) * n ^ (j + 1) = _
    have hsc := scaleDiv7Pow_tsum (j + 1) (Nat.succ_pos j) _ (summable_powerSeries_term (PowerSeries.coeff j P) (dvd_mul_right 7 m))
    rw [hsc.2, ← hsc.1.tsum_mul_right]
    congr 1; funext i
    dsimp only [T]
    rw [mul_comm (PowerSeries.coeff i (PowerSeries.coeff j P)) ((7 * m) ^ i), scaleDiv7Pow_mul_left]
    ring
  have hR : evalPS (7 * m) (dvd_mul_right 7 m)
        (PowerSeries.mk fun i => intPS (PowerSeries.mk fun j => PowerSeries.coeff i (PowerSeries.coeff j P)) n) =
      ∑' i : ℕ, ∑' j : ℕ, T (i, j) := by
    change ∑' i : ℕ, PowerSeries.coeff i _ * (7 * m) ^ i = _
    congr 1; funext i
    simp only [PowerSeries.coeff_mk]
    have hsi := (summable_nat_add_iff 1).mpr (summable_intPS_term (PowerSeries.mk fun j => PowerSeries.coeff i (PowerSeries.coeff j P)) n)
    rw [intPS, (summable_intPS_term _ n).tsum_eq_zero_add, intPSCoeff_zero, zero_mul, zero_add, ← hsi.tsum_mul_right]
    congr 1; funext j
    simp only [intPSCoeff, PowerSeries.coeff_mk, T]; ring
  rw [hL, hR]
  have hT_unc : Summable (Function.uncurry fun i j => T (i, j)) := hT_sum
  exact hT_unc.tsum_comm' (fun i => hT_sum.comp_injective (fun _ _ h => (Prod.mk.inj h).2))
    (fun j => hT_sum.comp_injective (fun _ _ h => (Prod.mk.inj h).1))

/-- Analyticity of `m ↦ pairThirdKindAll Q₁ m 0 Q₂ hne n₁ n₀`: equals `evalPS (7*m) F_holo + ∑_j intEta(m) * ΔintOmega(j)`. -/
theorem pairThirdKindAll_zero_right_analytic (Q₁ : Disk11) (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (n₁ n₀ : ℤ_[7]) :
    ∃ F_holo : PowerSeries ℤ_[7], ∀ m : ℤ_[7],
      pairThirdKindAll Q₁ m 0 Q₂ hne n₁ n₀ =
        evalPS (7 * m) (dvd_mul_right 7 m) F_holo +
        ∑ j : Fin 3, intEta Q₁ j m * (intOmega Q₂ j n₁ - intOmega Q₂ j n₀) := by
  set S₁ := diskSpec Q₁; set S₂ := diskSpec Q₂
  let aPS : PowerSeries ℤ_[7] := slopeWPS S₁
  let v0 : ℤ_[7] := S₁.paramV 0
  let v1PS : PowerSeries ℤ_[7] := PowerSeries.C v0 + PowerSeries.X
  let bPS : PowerSeries ℤ_[7] := PowerSeries.C (S₁.paramW 0) - aPS * PowerSeries.C v0
  have ha_ev : ∀ m, evalPS (7 * m) (dvd_mul_right 7 m) aPS = secantA S₁ m 0 := fun m =>
    (slopeW_zero_right S₁ m).symm
  have hv1_ev : ∀ m, evalPS (7 * m) (dvd_mul_right 7 m) v1PS = S₁.paramV m := fun m => by
    simp only [v1PS, map_add, evalPS_C, evalPS_X, v0]
    cases hc : S₁.chart <;> simp [DiskSpec.paramV, hc]
  have hb_ev : ∀ m, evalPS (7 * m) (dvd_mul_right 7 m) bPS = secantB S₁ m 0 := fun m => by
    simp only [bPS, secantB, map_sub, map_mul, evalPS_C, ha_ev, v0]
  -- 1. Build `hInfPS j : PowerSeries ℤ_[7]` using `PowerSeries Ser2Z7`!
  let liftInf : PowerSeries ℤ_[7] →+* PowerSeries Ser2Z7 := PowerSeries.map Ser2Z7.ofZ7Hom
  let Q1 := chartDeg4 S₁.chart
  let dPS := (Deg4Form.mk (PowerSeries.C Q1.q4) (PowerSeries.C Q1.q3u) (PowerSeries.C Q1.q3v)
    (PowerSeries.C Q1.q22) (PowerSeries.C Q1.q21) (PowerSeries.C Q1.q20)
    (PowerSeries.C Q1.q13) (PowerSeries.C Q1.q12) (PowerSeries.C Q1.q11) (PowerSeries.C Q1.q10)
    (PowerSeries.C Q1.q04) (PowerSeries.C Q1.q03) (PowerSeries.C Q1.q02) (PowerSeries.C Q1.q01)
    (PowerSeries.C Q1.q00))
  let cRawPS : QuadForm2 (PowerSeries ℤ_[7]) := dPS.rawConic aPS bPS v1PS (PowerSeries.C v0)
  let scPS : PowerSeries ℤ_[7] := PowerSeries.C (-S₁.sign) * PowerSeries.X
  let cNormPS : QuadForm2 (PowerSeries ℤ_[7]) := ⟨scPS * cRawPS.c2, scPS * cRawPS.c1, scPS * cRawPS.c0⟩
  have hcNorm_ev : ∀ m,
      evalPS (7 * m) (dvd_mul_right 7 m) cNormPS.c2 = (normConic S₁ m 0).c2 ∧
      evalPS (7 * m) (dvd_mul_right 7 m) cNormPS.c1 = (normConic S₁ m 0).c1 ∧
      evalPS (7 * m) (dvd_mul_right 7 m) cNormPS.c0 = (normConic S₁ m 0).c0 := fun m => by
    have hsc : evalPS (7 * m) (dvd_mul_right 7 m) scPS = -S₁.sign * (7 * (m - 0)) := by
      simp [scPS, evalPS_C, evalPS_X]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [cNormPS, normConic, rawConic, cRawPS, Deg4Form.rawConic, Deg4Form.quarticOnLine,
        dPS, Q1, map_mul, map_add, map_sub, map_pow, map_ofNat, evalPS_C, ha_ev, hb_ev, hv1_ev, hsc, v0]
  let uvwInf := toUVW S₁.chart (PowerSeries.C xSer2Z7) (PowerSeries.C ySer2Z7) (PowerSeries.C zSer2Z7)
  let lInfPS : PowerSeries Ser2Z7 := uvwInf.2.2 - liftInf aPS * uvwInf.2.1 - liftInf bPS * uvwInf.1
  have hofZ7 : ∀ c : ℤ_[7], Ser2Z7.ofZ7Hom c = Ser2Z7.ofZ7 c := fun _ => rfl
  have hlInf_ev : ∀ m, evalSer2PS (7 * m) (dvd_mul_right 7 m) lInfPS =
      secantLineHom Ser2Z7.ofZ7Hom S₁ m 0 xSer2Z7 ySer2Z7 zSer2Z7 := fun m => by
    cases hc : S₁.chart <;>
      simp [lInfPS, uvwInf, secantLineHom, toUVW, hc, liftInf, evalSer2PS_C, evalSer2PS_map_ofZ7Hom,
        hofZ7, ha_ev, hb_ev]
  have hlInf_unit : IsUnit lInfPS := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have ha0 : PowerSeries.constantCoeff aPS = secantA S₁ 0 0 := by
      rw [← ha_ev 0]
      change PowerSeries.constantCoeff aPS = evalPSFun (7 * 0) aPS
      rw [mul_zero, evalPSFun_zero_arg]
    have hb0 : PowerSeries.constantCoeff bPS = secantB S₁ 0 0 := by
      rw [← hb_ev 0]
      change PowerSeries.constantCoeff bPS = evalPSFun (7 * 0) bPS
      rw [mul_zero, evalPSFun_zero_arg]
    have hcc_map : ∀ f : PowerSeries ℤ_[7],
        PowerSeries.constantCoeff (liftInf f) = Ser2Z7.ofZ7 (PowerSeries.constantCoeff f) := fun f => by
      dsimp only [liftInf]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.coeff_map, hofZ7]
    have hcc : PowerSeries.constantCoeff lInfPS = secantLineHom Ser2Z7.ofZ7Hom S₁ 0 0 xSer2Z7 ySer2Z7 zSer2Z7 := by
      cases hc : S₁.chart <;>
        simp [lInfPS, uvwInf, secantLineHom, toUVW, hc, hcc_map, ha0, hb0, hofZ7]
    rw [hcc]
    exact ⟨⟨_, Ser2Z7.inv _ (secantLine_inf_ne_zero Q₁ 0 0), Ser2Z7.mul_inv _ _, Ser2Z7.inv_mul _ _⟩, rfl⟩
  let invLInfPS : PowerSeries Ser2Z7 := hlInf_unit.unit⁻¹.1
  let wInfPS : PowerSeries Ser2Z7 :=
    cNormPS.eval liftInf uvwInf.1 uvwInf.2.1 * invLInfPS * PowerSeries.C invDQSer2Z7
  let hInfPS : Fin 3 → PowerSeries ℤ_[7] := fun j =>
    PowerSeries.mk fun n => cupInf2Z7 (PowerSeries.coeff n wInfPS) j
  have hhInf_ev : ∀ m j, evalPS (7 * m) (dvd_mul_right 7 m) (hInfPS j) = hInfCoeffs Q₁ m 0 j := by
    intro m j
    rw [← cupInf2Z7_evalSer2PS (7 * m) (dvd_mul_right 7 m) wInfPS j]
    have hinv_ev : evalSer2PS (7 * m) (dvd_mul_right 7 m) invLInfPS =
        Ser2Z7.inv (secantLineHom Ser2Z7.ofZ7Hom S₁ m 0 xSer2Z7 ySer2Z7 zSer2Z7) (secantLine_inf_ne_zero Q₁ m 0) := by
      have hm1 := congrArg (evalSer2PS (7 * m) (dvd_mul_right 7 m)) hlInf_unit.mul_val_inv
      rw [map_mul, map_one, hlInf_ev m] at hm1
      set L := secantLineHom Ser2Z7.ofZ7Hom S₁ m 0 xSer2Z7 ySer2Z7 zSer2Z7
      calc evalSer2PS (7 * m) (dvd_mul_right 7 m) invLInfPS
          = (Ser2Z7.inv L (secantLine_inf_ne_zero Q₁ m 0) * L) *
              evalSer2PS (7 * m) (dvd_mul_right 7 m) invLInfPS := by rw [Ser2Z7.inv_mul, one_mul]
        _ = Ser2Z7.inv L (secantLine_inf_ne_zero Q₁ m 0) * 1 := by rw [mul_assoc, hm1]
        _ = _ := mul_one _
    rcases hcNorm_ev m with ⟨hc2, hc1, hc0⟩
    have hc_ev : evalSer2PS (7 * m) (dvd_mul_right 7 m) (cNormPS.eval liftInf uvwInf.1 uvwInf.2.1) =
        (normConic S₁ m 0).eval Ser2Z7.ofZ7Hom (toUVW S₁.chart xSer2Z7 ySer2Z7 zSer2Z7).1
          (toUVW S₁.chart xSer2Z7 ySer2Z7 zSer2Z7).2.1 := by
      cases hc : S₁.chart <;>
        simp [QuadForm2.eval, uvwInf, toUVW, hc, liftInf, evalSer2PS_C, evalSer2PS_map_ofZ7Hom,
          hofZ7, hc2, hc1, hc0]
    unfold hInfCoeffs
    dsimp only [S₁] at hc_ev hinv_ev ⊢
    congr 1
    simp only [wInfPS, map_mul, hc_ev, hinv_ev, evalSer2PS_C]
  -- 2. Build `rawBivPS : PowerSeries (PowerSeries ℤ_[7])` for `rawThirdKindPullPS Q₁ m 0 Q₂ hne`!
  let uvw2 := toUVW S₁.chart (liftT2 S₂.xPS) (liftT2 S₂.yPS) (liftT2 S₂.zPS)
  let omU2 := liftT2 (PowerSeries.C S₂.sign * S₂.invDQPS)
  have hmap_liftT1 : ∀ m (f : PowerSeries ℤ_[7]),
      PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) (liftT1 f) =
        PowerSeries.C (evalPS (7 * m) (dvd_mul_right 7 m) f) := fun m f => by
    apply PowerSeries.ext; intro n
    by_cases hn : n = 0 <;> simp [liftT1, PowerSeries.coeff_C, hn]
  have hmap_liftT2 : ∀ m (f : PowerSeries ℤ_[7]),
      PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) (liftT2 f) = f := fun m f => by
    apply PowerSeries.ext; intro n; simp [liftT2, evalPS_C]
  have hcc_map_eval0 : ∀ P : PowerSeries (PowerSeries ℤ_[7]),
      PowerSeries.constantCoeff (PowerSeries.map (evalPS (7 * 0) (dvd_mul_right 7 0)) P) =
        PowerSeries.constantCoeff (PowerSeries.constantCoeff P) := fun P => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      ← PowerSeries.coeff_zero_eq_constantCoeff]
    change evalPSFun (7 * 0) (PowerSeries.coeff 0 P) = PowerSeries.coeff 0 (PowerSeries.coeff 0 P)
    rw [mul_zero, evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff]
  have hraw_biv : ∃ P : PowerSeries (PowerSeries ℤ_[7]), ∀ m : ℤ_[7],
      PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) P = rawThirdKindPullPS Q₁ m 0 Q₂ hne := by
    by_cases htan : tanLineNonzeroMod7 Q₁ Q₂ = true
    · let lBiv : PowerSeries (PowerSeries ℤ_[7]) := uvw2.2.2 - liftT1 aPS * uvw2.2.1 - liftT1 bPS * uvw2.1
      have hl_map : ∀ m, PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) lBiv =
          secantLineHom PowerSeries.C S₁ m 0 S₂.xPS S₂.yPS S₂.zPS := fun m => by
        cases hc : S₁.chart <;>
          simp [lBiv, uvw2, secantLineHom, toUVW, hc, hmap_liftT1, hmap_liftT2, ha_ev, hb_ev]
      have hl_unit : IsUnit lBiv := by
        rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff]
        have h0 := congrArg PowerSeries.constantCoeff (hl_map 0)
        rw [hcc_map_eval0] at h0
        rw [h0]
        exact PowerSeries.isUnit_iff_constantCoeff.mp (isUnit_secantLinePS_of_tanLineNonzero Q₁ Q₂ htan 0 0)
      refine ⟨cNormPS.eval liftT1 uvw2.1 uvw2.2.1 * hl_unit.unit⁻¹.1 * omU2, fun m => ?_⟩
      have hinv_m : PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) hl_unit.unit⁻¹.1 =
          (isUnit_secantLinePS_of_tanLineNonzero Q₁ Q₂ htan m 0).unit⁻¹.1 := by
        have hm1 := congrArg (PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m))) hl_unit.mul_val_inv
        rw [map_mul, map_one, hl_map m] at hm1
        have hm2 := (isUnit_secantLinePS_of_tanLineNonzero Q₁ Q₂ htan m 0).val_inv_mul
        calc PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) hl_unit.unit⁻¹.1
            = ((isUnit_secantLinePS_of_tanLineNonzero Q₁ Q₂ htan m 0).unit⁻¹.1 *
                secantLineHom PowerSeries.C S₁ m 0 S₂.xPS S₂.yPS S₂.zPS) *
                PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) hl_unit.unit⁻¹.1 := by rw [hm2, one_mul]
          _ = (isUnit_secantLinePS_of_tanLineNonzero Q₁ Q₂ htan m 0).unit⁻¹.1 * 1 := by rw [mul_assoc, hm1]
          _ = _ := mul_one _
      rcases hcNorm_ev m with ⟨hc2, hc1, hc0⟩
      have hQ : PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) (cNormPS.eval liftT1 uvw2.1 uvw2.2.1) =
          (normConic S₁ m 0).eval PowerSeries.C (toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS).1
            (toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS).2.1 := by
        cases hc : S₁.chart <;>
          simp [QuadForm2.eval, uvw2, toUVW, hc, hmap_liftT1, hmap_liftT2, hc2, hc1, hc0]
      unfold rawThirdKindPullPS
      dsimp only [S₁, S₂] at hinv_m hQ ⊢
      split_ifs
      simp only [map_mul, hQ, hinv_m, omU2, hmap_liftT2, S₂]
    · have htanF : tanLineNonzeroMod7 Q₁ Q₂ = false := Bool.eq_false_iff.mpr htan
      let bBiv : PowerSeries (PowerSeries ℤ_[7]) :=
        (uvw2.2.1 - liftT1 v1PS * uvw2.1) * (uvw2.2.1 - liftT1 (PowerSeries.C v0) * uvw2.1)
      have hb_map : ∀ m, PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) bBiv =
          ((toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS).2.1 - PowerSeries.C (S₁.paramV m) * (toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS).1) *
            ((toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS).2.1 - PowerSeries.C (S₁.paramV 0) * (toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS).1) := fun m => by
        cases hc : S₁.chart <;>
          simp [bBiv, uvw2, toUVW, hc, hmap_liftT1, hmap_liftT2, hv1_ev, evalPS_C, v0]
      have hb_unit : IsUnit bBiv := by
        rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff]
        have h0 := congrArg PowerSeries.constantCoeff (hb_map 0)
        rw [hcc_map_eval0] at h0
        rw [h0]
        exact PowerSeries.isUnit_iff_constantCoeff.mp (isUnit_BfactorPS_of_not_tanLineNonzero Q₁ Q₂ hne htanF 0 0)
      let scH : PowerSeries ℤ_[7] := PowerSeries.C S₁.sign * PowerSeries.X
      let hBiv : PowerSeries (PowerSeries ℤ_[7]) :=
        dPS.cubicH liftT1 aPS bPS uvw2.1 uvw2.2.1 uvw2.2.2
      refine ⟨liftT1 scH * hBiv * hb_unit.unit⁻¹.1 * omU2, fun m => ?_⟩
      have hinv_m : PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) hb_unit.unit⁻¹.1 =
          (isUnit_BfactorPS_of_not_tanLineNonzero Q₁ Q₂ hne htanF m 0).unit⁻¹.1 := by
        have hm1 := congrArg (PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m))) hb_unit.mul_val_inv
        rw [map_mul, map_one, hb_map m] at hm1
        have hm2 := (isUnit_BfactorPS_of_not_tanLineNonzero Q₁ Q₂ hne htanF m 0).val_inv_mul
        calc PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) hb_unit.unit⁻¹.1
            = ((isUnit_BfactorPS_of_not_tanLineNonzero Q₁ Q₂ hne htanF m 0).unit⁻¹.1 * _) *
                PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) hb_unit.unit⁻¹.1 := by rw [hm2, one_mul]
          _ = (isUnit_BfactorPS_of_not_tanLineNonzero Q₁ Q₂ hne htanF m 0).unit⁻¹.1 * 1 := by rw [mul_assoc, hm1]
          _ = _ := mul_one _
      have hh_m : PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) hBiv =
          (chartDeg4 S₁.chart).cubicH PowerSeries.C (secantA S₁ m 0) (secantB S₁ m 0)
            (toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS).1 (toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS).2.1
            (toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS).2.2 := by
        cases hc : S₁.chart <;>
          simp [hBiv, dPS, Q1, Deg4Form.cubicH, uvw2, toUVW, hc, hmap_liftT1, hmap_liftT2, ha_ev, hb_ev, evalPS_C]
      unfold rawThirdKindPullPS
      dsimp only [S₁, S₂] at hh_m hinv_m ⊢
      split_ifs
      simp only [map_mul, hmap_liftT1, hh_m, hinv_m, omU2, hmap_liftT2]
      simp [scH, S₁, S₂, evalPS_C, evalPS_X]
  rcases hraw_biv with ⟨P, hP⟩
  let rawIntPS : PowerSeries ℤ_[7] :=
    PowerSeries.mk fun i =>
      intPS (PowerSeries.mk fun j => PowerSeries.coeff i (PowerSeries.coeff j P)) n₁ -
      intPS (PowerSeries.mk fun j => PowerSeries.coeff i (PowerSeries.coeff j P)) n₀
  refine ⟨rawIntPS - ∑ j : Fin 3, PowerSeries.C (intOmega Q₂ j n₁ - intOmega Q₂ j n₀) * hInfPS j, fun m => ?_⟩
  have hint_sub : ∀ (f g : PowerSeries ℤ_[7]) (x : ℤ_[7]), intPS (f - g) x = intPS f x - intPS g x := by
    intro f g x; have h := intPS_add (f - g) g x; rw [sub_add_cancel] at h; linear_combination -h
  have hint_sum : ∀ (f : Fin 3 → PowerSeries ℤ_[7]) (x : ℤ_[7]),
      intPS (∑ j : Fin 3, f j) x = ∑ j : Fin 3, intPS (f j) x := fun f x => by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, intPS_add, intPS_add]
  have hraw_ev : intPS (rawThirdKindPullPS Q₁ m 0 Q₂ hne) n₁ - intPS (rawThirdKindPullPS Q₁ m 0 Q₂ hne) n₀ =
      evalPS (7 * m) (dvd_mul_right 7 m) rawIntPS := by
    rw [← hP m, intPS_evalT1_biv, intPS_evalT1_biv, ← map_sub]
    congr 1
  unfold pairThirdKindAll thirdKindPullPS
  rw [hint_sub, hint_sub, hint_sum, hint_sum]
  simp only [intPS_C_mul]
  have hom1 : ∀ j : Fin 3, intPS ((diskSpec Q₂).omegaPullPS j) n₁ = intOmega Q₂ j n₁ := fun _ => rfl
  have hom0 : ∀ j : Fin 3, intPS ((diskSpec Q₂).omegaPullPS j) n₀ = intOmega Q₂ j n₀ := fun _ => rfl
  simp only [hom1, hom0]
  have hrew : (intPS (rawThirdKindPullPS Q₁ m 0 Q₂ hne) n₁ - ∑ j : Fin 3, hCoeffs Q₁ m 0 j * intOmega Q₂ j n₁) -
      (intPS (rawThirdKindPullPS Q₁ m 0 Q₂ hne) n₀ - ∑ j : Fin 3, hCoeffs Q₁ m 0 j * intOmega Q₂ j n₀) =
      (intPS (rawThirdKindPullPS Q₁ m 0 Q₂ hne) n₁ - intPS (rawThirdKindPullPS Q₁ m 0 Q₂ hne) n₀) -
      ∑ j : Fin 3, hCoeffs Q₁ m 0 j * (intOmega Q₂ j n₁ - intOmega Q₂ j n₀) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]; ring
  rw [hrew, hraw_ev, map_sub, map_sum]
  simp only [map_mul, evalPS_C, hhInf_ev, hCoeffs, intEta_zero, sub_zero]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]; ring

/-- Exact Step A algebraic identity linking the tangent cubic `(chartDeg4 S.chart).cubicH` to `tangCubicZ/Y/X`. -/
theorem cubicH_diag_eq_tangCubic {R : Type*} [CommRing R] (φ : ℤ_[7] →+* R)
    (S : DiskSpec) (m : ℤ_[7]) (x y z : R) :
    let P := S.param m
    let uvw := toUVW S.chart x y z
    let H := (chartDeg4 S.chart).cubicH φ (secantA S m m) (secantB S m m) uvw.1 uvw.2.1 uvw.2.2
    match S.chart with
    | .chartXParamY =>
      (φ (qfDz P.1 P.2.1 P.2.2)) ^ 3 * H = tangCubicZ (φ P.1) (φ P.2.1) (φ P.2.2) x y z
    | .chartXParamZ =>
      (φ (qfDy P.1 P.2.1 P.2.2)) ^ 2 * H = tangCubicY (φ P.1) (φ P.2.1) (φ P.2.2) x y z
    | .chartYParamZ =>
      (φ (qfDx P.1 P.2.1 P.2.2)) ^ 2 * H = tangCubicX (φ P.1) (φ P.2.1) (φ P.2.2) x y z := by
  dsimp only
  set P := S.param m
  have ha_eq : secantA S m m = evalPS (7 * m) (dvd_mul_right 7 m) (derivPS S.implicitPS) := slopeW_diag S m
  have hrel0 := derivPS_implicitPS_eq S
  have heul := qfPoly_euler P.1 P.2.1 P.2.2
  rw [S.qfPoly_param m, mul_zero] at heul
  have hpx := S.toUVW_param m
  have hb_eq : secantB S m m = S.paramW m - secantA S m m * S.paramV m := rfl
  cases hc : S.chart <;> simp only [hc] at hrel0 hpx ⊢
  · have hrel := congrArg (evalPS (7 * m) (dvd_mul_right 7 m)) hrel0
    have h1 : P.1 = 1 ∧ P.2.1 = S.paramV m ∧ P.2.2 = S.paramW m := by
      simp only [P, toUVW, Prod.mk.injEq] at hpx ⊢; exact ⟨hpx.1, hpx.2.1, hpx.2.2⟩
    rw [map_add, map_mul, Stage2.map_qfDz, Stage2.map_qfDy, map_zero] at hrel
    change qfDz P.1 P.2.1 P.2.2 * evalPS (7 * m) (dvd_mul_right 7 m) (derivPS S.implicitPS) + qfDy P.1 P.2.1 P.2.2 = 0 at hrel
    rw [← ha_eq] at hrel
    have ha' : φ (qfDz P.1 P.2.1 P.2.2) * φ (secantA S m m) = -φ (qfDy P.1 P.2.1 P.2.2) := by
      have := congrArg φ hrel; simp only [map_add, map_mul, map_zero] at this; linear_combination this
    have hb' : φ (qfDz P.1 P.2.1 P.2.2) * φ (secantB S m m) = -φ (qfDx P.1 P.2.1 P.2.2) := by
      have hb0 : qfDz P.1 P.2.1 P.2.2 * secantB S m m + qfDx P.1 P.2.1 P.2.2 = 0 := by
        rw [hb_eq, ← h1.2.1, ← h1.2.2]
        have h1x : P.1 * qfDx P.1 P.2.1 P.2.2 = qfDx P.1 P.2.1 P.2.2 := by rw [h1.1, one_mul]
        linear_combination heul - h1x - P.2.1 * hrel
      have := congrArg φ hb0; simp only [map_add, map_mul, map_zero] at this; linear_combination this
    have hqx : φ (qfDx P.1 P.2.1 P.2.2) = qfDx (φ P.1) (φ P.2.1) (φ P.2.2) := Stage2.map_qfDx φ _ _ _
    have hqy : φ (qfDy P.1 P.2.1 P.2.2) = qfDy (φ P.1) (φ P.2.1) (φ P.2.2) := Stage2.map_qfDy φ _ _ _
    have hqz : φ (qfDz P.1 P.2.1 P.2.2) = qfDz (φ P.1) (φ P.2.1) (φ P.2.2) := Stage2.map_qfDz φ _ _ _
    unfold Deg4Form.cubicH chartDeg4 toUVW tangCubicZ
    simp only [map_one, map_zero, map_neg, map_ofNat]
    rw [← hqx, ← hqy, ← hqz]
    set qx := φ (qfDx P.1 P.2.1 P.2.2); set qy := φ (qfDy P.1 P.2.1 P.2.2); set qz := φ (qfDz P.1 P.2.1 P.2.2)
    set a := φ (secantA S m m); set b := φ (secantB S m m)
    have hr : qz * (a * y + b * x) = -qx * x - qy * y := by linear_combination y * ha' + x * hb'
    set r := a * y + b * x
    have hrew : qz ^ 3 * (1 * (z ^ 3 + r * z ^ 2 + r ^ 2 * z + r ^ 3) +
        (1 * x + -3 * y) * (z ^ 2 + r * z + r ^ 2) +
        (1 * y ^ 2 + 2 * x * y + -3 * x ^ 2) * (z + r) +
        (0 * y ^ 3 + 0 * x * y ^ 2 + 0 * x ^ 2 * y + 1 * x ^ 3)) =
        qz ^ 3 * z ^ 3 + qz ^ 2 * (qz * r) * z ^ 2 + qz * (qz * r) ^ 2 * z + (qz * r) ^ 3 +
        (x - 3 * y) * (qz ^ 3 * z ^ 2 + qz ^ 2 * (qz * r) * z + qz * (qz * r) ^ 2) +
        (y ^ 2 + 2 * x * y - 3 * x ^ 2) * (qz ^ 3 * z + qz ^ 2 * (qz * r)) + qz ^ 3 * x ^ 3 := by ring
    rw [hrew, hr]; ring
  · have hrel := congrArg (evalPS (7 * m) (dvd_mul_right 7 m)) hrel0
    have h1 : P.1 = 1 ∧ P.2.2 = S.paramV m ∧ P.2.1 = S.paramW m := by
      simp only [P, toUVW, Prod.mk.injEq] at hpx ⊢; exact ⟨hpx.1, hpx.2.1, hpx.2.2⟩
    rw [map_add, map_mul, Stage2.map_qfDy, Stage2.map_qfDz, map_zero] at hrel
    change qfDy P.1 P.2.1 P.2.2 * evalPS (7 * m) (dvd_mul_right 7 m) (derivPS S.implicitPS) + qfDz P.1 P.2.1 P.2.2 = 0 at hrel
    rw [← ha_eq] at hrel
    have ha' : φ (qfDy P.1 P.2.1 P.2.2) * φ (secantA S m m) = -φ (qfDz P.1 P.2.1 P.2.2) := by
      have := congrArg φ hrel; simp only [map_add, map_mul, map_zero] at this; linear_combination this
    have hb' : φ (qfDy P.1 P.2.1 P.2.2) * φ (secantB S m m) = -φ (qfDx P.1 P.2.1 P.2.2) := by
      have hb0 : qfDy P.1 P.2.1 P.2.2 * secantB S m m + qfDx P.1 P.2.1 P.2.2 = 0 := by
        rw [hb_eq, ← h1.2.1, ← h1.2.2]
        have h1x : P.1 * qfDx P.1 P.2.1 P.2.2 = qfDx P.1 P.2.1 P.2.2 := by rw [h1.1, one_mul]
        linear_combination heul - h1x - P.2.2 * hrel
      have := congrArg φ hb0; simp only [map_add, map_mul, map_zero] at this; linear_combination this
    have hqx : φ (qfDx P.1 P.2.1 P.2.2) = qfDx (φ P.1) (φ P.2.1) (φ P.2.2) := Stage2.map_qfDx φ _ _ _
    have hqy : φ (qfDy P.1 P.2.1 P.2.2) = qfDy (φ P.1) (φ P.2.1) (φ P.2.2) := Stage2.map_qfDy φ _ _ _
    have hqz : φ (qfDz P.1 P.2.1 P.2.2) = qfDz (φ P.1) (φ P.2.1) (φ P.2.2) := Stage2.map_qfDz φ _ _ _
    unfold Deg4Form.cubicH chartDeg4 toUVW tangCubicY
    simp only [map_one, map_zero, map_neg, map_ofNat]
    rw [← hqx, ← hqy, ← hqz]
    set qx := φ (qfDx P.1 P.2.1 P.2.2); set qy := φ (qfDy P.1 P.2.1 P.2.2); set qz := φ (qfDz P.1 P.2.1 P.2.2)
    set a := φ (secantA S m m); set b := φ (secantB S m m)
    have hr : qy * (a * z + b * x) = -qx * x - qz * z := by linear_combination z * ha' + x * hb'
    set r := a * z + b * x
    have hrew : qy ^ 2 * (0 * (y ^ 3 + r * y ^ 2 + r ^ 2 * y + r ^ 3) +
        (1 * x + 0 * z) * (y ^ 2 + r * y + r ^ 2) +
        (1 * z ^ 2 + 0 * x * z + -1 * x ^ 2) * (y + r) +
        (-3 * z ^ 3 + 2 * x * z ^ 2 + 0 * x ^ 2 * z + 0 * x ^ 3)) =
        x * (qy ^ 2 * y ^ 2 + qy * (qy * r) * y + (qy * r) ^ 2) +
        (z ^ 2 - x ^ 2) * (qy ^ 2 * y + qy * (qy * r)) + qy ^ 2 * (-3 * z ^ 3 + 2 * x * z ^ 2) := by ring
    rw [hrew, hr]; ring
  · have hrel := congrArg (evalPS (7 * m) (dvd_mul_right 7 m)) hrel0
    have h1 : P.2.1 = 1 ∧ P.2.2 = S.paramV m ∧ P.1 = S.paramW m := by
      simp only [P, toUVW, Prod.mk.injEq] at hpx ⊢; exact ⟨hpx.1, hpx.2.1, hpx.2.2⟩
    rw [map_add, map_mul, Stage2.map_qfDx, Stage2.map_qfDz, map_zero] at hrel
    change qfDx P.1 P.2.1 P.2.2 * evalPS (7 * m) (dvd_mul_right 7 m) (derivPS S.implicitPS) + qfDz P.1 P.2.1 P.2.2 = 0 at hrel
    rw [← ha_eq] at hrel
    have ha' : φ (qfDx P.1 P.2.1 P.2.2) * φ (secantA S m m) = -φ (qfDz P.1 P.2.1 P.2.2) := by
      have := congrArg φ hrel; simp only [map_add, map_mul, map_zero] at this; linear_combination this
    have hb' : φ (qfDx P.1 P.2.1 P.2.2) * φ (secantB S m m) = -φ (qfDy P.1 P.2.1 P.2.2) := by
      have hb0 : qfDx P.1 P.2.1 P.2.2 * secantB S m m + qfDy P.1 P.2.1 P.2.2 = 0 := by
        rw [hb_eq, ← h1.2.1, ← h1.2.2]
        have h1y : P.2.1 * qfDy P.1 P.2.1 P.2.2 = qfDy P.1 P.2.1 P.2.2 := by rw [h1.1, one_mul]
        linear_combination heul - h1y - P.2.2 * hrel
      have := congrArg φ hb0; simp only [map_add, map_mul, map_zero] at this; linear_combination this
    have hqx : φ (qfDx P.1 P.2.1 P.2.2) = qfDx (φ P.1) (φ P.2.1) (φ P.2.2) := Stage2.map_qfDx φ _ _ _
    have hqy : φ (qfDy P.1 P.2.1 P.2.2) = qfDy (φ P.1) (φ P.2.1) (φ P.2.2) := Stage2.map_qfDy φ _ _ _
    have hqz : φ (qfDz P.1 P.2.1 P.2.2) = qfDz (φ P.1) (φ P.2.1) (φ P.2.2) := Stage2.map_qfDz φ _ _ _
    unfold Deg4Form.cubicH chartDeg4 toUVW tangCubicX
    simp only [map_one, map_zero, map_neg, map_ofNat]
    rw [← hqx, ← hqy, ← hqz]
    set qx := φ (qfDx P.1 P.2.1 P.2.2); set qy := φ (qfDy P.1 P.2.1 P.2.2); set qz := φ (qfDz P.1 P.2.1 P.2.2)
    set a := φ (secantA S m m); set b := φ (secantB S m m)
    have hr : qx * (a * z + b * y) = -qy * y - qz * z := by linear_combination z * ha' + y * hb'
    set r := a * z + b * y
    have hrew : qx ^ 2 * (0 * (x ^ 3 + r * x ^ 2 + r ^ 2 * x + r ^ 3) +
        (0 * y + 1 * z) * (x ^ 2 + r * x + r ^ 2) +
        (-3 * z ^ 2 + 0 * y * z + -1 * y ^ 2) * (x + r) +
        (1 * z ^ 3 + 2 * y * z ^ 2 + 0 * y ^ 2 * z + 1 * y ^ 3)) =
        z * (qx ^ 2 * x ^ 2 + qx * (qx * r) * x + (qx * r) ^ 2) +
        (-3 * z ^ 2 - y ^ 2) * (qx ^ 2 * x + qx * (qx * r)) + qx ^ 2 * (z ^ 3 + 2 * y * z ^ 2 + y ^ 3) := by ring
    rw [hrew, hr]; ring

private noncomputable def tangInvDQ (Q₁ : Disk11) (m : ℤ_[7]) : ℤ_[7] :=
  evalPS (7 * m) (dvd_mul_right 7 m) (diskSpec Q₁).invDQPS

private lemma tangInvDQ_mul (Q₁ : Disk11) (m : ℤ_[7]) :
    let S₁ := diskSpec Q₁; let P := S₁.param m
    S₁.dQImp P.1 P.2.1 P.2.2 * tangInvDQ Q₁ m = 1 := by
  dsimp only
  set S₁ := diskSpec Q₁; set P := S₁.param m
  have hm1 := congrArg (evalPS (7 * m) (dvd_mul_right 7 m)) S₁.invDQPS_mul
  rw [map_mul, map_one] at hm1
  have hdq_ev : evalPS (7 * m) (dvd_mul_right 7 m) (S₁.dQImpPS S₁.xPS S₁.yPS S₁.zPS) = S₁.dQImp P.1 P.2.1 P.2.2 := by
    cases hc : S₁.chart <;>
      simp [DiskSpec.dQImpPS, DiskSpec.dQImp, hc, Stage2.map_qfDz, Stage2.map_qfDy, Stage2.map_qfDx, P, DiskSpec.param]
  rw [hdq_ev, mul_comm] at hm1
  exact hm1

private noncomputable def tangHolo (Q₁ : Disk11) (m : ℤ_[7]) (j : Fin 3) : ℤ_[7] :=
  let S₁ := diskSpec Q₁; let P := S₁.param m; let invDQP := tangInvDQ Q₁ m
  let qA : ℤ_[7] := match S₁.chart with
    | .chartXParamY => S₁.sign * invDQP ^ 3 * (match j with | 0 => stepA_Z_q0 P.1 P.2.1 P.2.2 | 1 => stepA_Z_q1 P.1 P.2.1 P.2.2 | 2 => stepA_Z_q2 P.1 P.2.1 P.2.2)
    | .chartXParamZ => S₁.sign * invDQP ^ 2 * (match j with | 0 => stepA_Y_q0 P.1 P.2.1 P.2.2 | 1 => stepA_Y_q1 P.1 P.2.1 P.2.2 | 2 => stepA_Y_q2 P.1 P.2.1 P.2.2)
    | .chartYParamZ => S₁.sign * invDQP ^ 2 * (match j with | 0 => stepA_X_q0 P.1 P.2.1 P.2.2 | 1 => stepA_X_q1 P.1 P.2.1 P.2.2 | 2 => stepA_X_q2 P.1 P.2.1 P.2.2)
  let bA : ℤ_[7] := match j with
    | 0 => DiskSpec.invEtaDenZ7 * (-117576 * P.1 - 1489814 * P.2.1 + 101042 * P.2.2)
    | 1 => DiskSpec.invEtaDenZ7 * (-1489814 * P.1 + 1058958 * P.2.1 - 3571296 * P.2.2)
    | 2 => DiskSpec.invEtaDenZ7 * (101042 * P.1 - 3571296 * P.2.1 - 2004450 * P.2.2)
  qA - S₁.sign * invDQP * bA

private lemma tang_stepA_univ (Q₁ : Disk11) (m : ℤ_[7]) {R : Type} [CommRing R] (φ : ℤ_[7] →+* R) (x y z : R) :
    let S₁ := diskSpec Q₁; let P := S₁.param m; let invDQP := tangInvDQ Q₁ m
    let uvwR := toUVW S₁.chart x y z
    let H := (chartDeg4 S₁.chart).cubicH φ (secantA S₁ m m) (secantB S₁ m m) uvwR.1 uvwR.2.1 uvwR.2.2
    let mChart := uvwR.2.1 - φ (S₁.paramV m) * uvwR.1
    let phiChart := match S₁.chart with
      | .chartXParamY => phiWXY_hom φ (φ P.1) (φ P.2.1) (φ P.2.2) x y z
      | .chartXParamZ => phiWZX_hom φ (φ P.1) (φ P.2.1) (φ P.2.2) x y z
      | .chartYParamZ => phiWYZ_hom φ (φ P.1) (φ P.2.1) (φ P.2.2) x y z
    φ S₁.sign * H - φ (S₁.sign * invDQP) * phiChart =
      (φ (tangHolo Q₁ m 0) * x + φ (tangHolo Q₁ m 1) * y + φ (tangHolo Q₁ m 2) * z) * mChart ^ 2 := by
  dsimp only
  set S₁ := diskSpec Q₁; set P := S₁.param m; set invDQP := tangInvDQ Q₁ m
  have hQP : qfPoly P.1 P.2.1 P.2.2 = 0 := S₁.qfPoly_param m
  have hinvDQP_mul : S₁.dQImp P.1 P.2.1 P.2.2 * invDQP = 1 := tangInvDQ_mul Q₁ m
  have hQφ : qfPoly (φ P.1) (φ P.2.1) (φ P.2.2) = 0 := by
    rw [← Stage2.map_qfPoly φ, hQP, map_zero]
  have hbil_split : φ DiskSpec.invEtaDenZ7 * bilAWNum (φ P.1) (φ P.2.1) (φ P.2.2) x y z =
      φ (DiskSpec.invEtaDenZ7 * (-117576 * P.1 - 1489814 * P.2.1 + 101042 * P.2.2)) * x +
      φ (DiskSpec.invEtaDenZ7 * (-1489814 * P.1 + 1058958 * P.2.1 - 3571296 * P.2.2)) * y +
      φ (DiskSpec.invEtaDenZ7 * (101042 * P.1 - 3571296 * P.2.1 - 2004450 * P.2.2)) * z := by
    unfold bilAWNum; simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]; ring
  have hpx := S₁.toUVW_param m
  have hcub := cubicH_diag_eq_tangCubic φ S₁ m x y z
  cases hc : S₁.chart <;> simp only [hc] at hpx hcub ⊢
  · have h1 : P.1 = 1 ∧ P.2.1 = S₁.paramV m := ⟨by simpa [P, toUVW, hc] using congrArg Prod.fst hpx,
      by simpa [P, toUVW, hc] using congrArg (fun t => t.2.1) hpx⟩
    have hm_eq : (toUVW .chartXParamY x y z).2.1 - φ (S₁.paramV m) * (toUVW .chartXParamY x y z).1 =
        φ P.1 * y - φ P.2.1 * x := by simp [toUVW, h1.1, h1.2]
    have hdz : φ (qfDz P.1 P.2.1 P.2.2) * φ invDQP = 1 := by
      rw [← map_mul]; simpa [DiskSpec.dQImp, hc] using congrArg φ hinvDQP_mul
    set qz := φ (qfDz P.1 P.2.1 P.2.2); set iz := φ invDQP
    set H := (chartDeg4 .chartXParamY).cubicH φ (secantA S₁ m m) (secantB S₁ m m) x y z
    have hA := stepA_chartZ hQφ x y z
    have hcub' : qz ^ 3 * H = tangCubicZ (φ P.1) (φ P.2.1) (φ P.2.2) x y z := by
      simpa only [toUVW, qz, H, P] using hcub
    rw [← hcub', ← Stage2.map_qfDz φ] at hA
    have hq0 : stepA_Z_q0 (φ P.1) (φ P.2.1) (φ P.2.2) = φ (stepA_Z_q0 P.1 P.2.1 P.2.2) := by
      simp only [stepA_Z_q0, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
    have hq1 : stepA_Z_q1 (φ P.1) (φ P.2.1) (φ P.2.2) = φ (stepA_Z_q1 P.1 P.2.1 P.2.2) := by
      simp only [stepA_Z_q1, map_add, map_sub, map_mul, map_pow, map_ofNat]
    have hq2 : stepA_Z_q2 (φ P.1) (φ P.2.1) (φ P.2.2) = φ (stepA_Z_q2 P.1 P.2.1 P.2.2) := by
      simp only [stepA_Z_q2, map_add, map_sub, map_mul, map_pow, map_ofNat]
    rw [hq0, hq1, hq2] at hA
    rw [hm_eq, phiWXY_hom, hbil_split]
    simp only [tangHolo, S₁, P, invDQP, hc, map_sub, map_mul, map_pow, toUVW]
    have hH : H - iz * phi0XY (φ P.1) (φ P.2.1) (φ P.2.2) x y z =
        iz ^ 3 * ((φ (stepA_Z_q0 P.1 P.2.1 P.2.2) * x + φ (stepA_Z_q1 P.1 P.2.1 P.2.2) * y +
          φ (stepA_Z_q2 P.1 P.2.1 P.2.2) * z) * (φ P.1 * y - φ P.2.1 * x) ^ 2) := by
      have h3 : qz ^ 3 * iz ^ 3 = 1 := by rw [← mul_pow, hdz, one_pow]
      have h2 : qz ^ 2 * iz ^ 3 = iz := by
        calc qz ^ 2 * iz ^ 3 = (qz * iz) ^ 2 * iz := by ring
          _ = iz := by rw [hdz, one_pow, one_mul]
      calc H - iz * phi0XY (φ P.1) (φ P.2.1) (φ P.2.2) x y z
          = (qz ^ 3 * iz ^ 3) * H - (qz ^ 2 * iz ^ 3) * phi0XY (φ P.1) (φ P.2.1) (φ P.2.2) x y z := by rw [h3, h2, one_mul]
        _ = iz ^ 3 * (qz ^ 3 * H - qz ^ 2 * phi0XY (φ P.1) (φ P.2.1) (φ P.2.2) x y z) := by ring
        _ = _ := by rw [hA]
    linear_combination φ S₁.sign * hH
  · have h1 : P.1 = 1 ∧ P.2.2 = S₁.paramV m := ⟨by simpa [P, toUVW, hc] using congrArg Prod.fst hpx,
      by simpa [P, toUVW, hc] using congrArg (fun t => t.2.1) hpx⟩
    have hm_eq : ((toUVW .chartXParamZ x y z).2.1 - φ (S₁.paramV m) * (toUVW .chartXParamZ x y z).1) ^ 2 =
        (φ P.2.2 * x - φ P.1 * z) ^ 2 := by simp [toUVW, h1.1, h1.2]; ring
    have hdy : φ (qfDy P.1 P.2.1 P.2.2) * φ invDQP = 1 := by
      rw [← map_mul]; simpa [DiskSpec.dQImp, hc] using congrArg φ hinvDQP_mul
    set qy := φ (qfDy P.1 P.2.1 P.2.2); set iy := φ invDQP
    set H := (chartDeg4 .chartXParamZ).cubicH φ (secantA S₁ m m) (secantB S₁ m m) x z y
    have hA := stepA_chartY hQφ x y z
    have hcub' : qy ^ 2 * H = tangCubicY (φ P.1) (φ P.2.1) (φ P.2.2) x y z := by
      simpa only [toUVW, qy, H, P] using hcub
    have hx1sq : (φ P.1) ^ 2 = 1 := by rw [h1.1, map_one, one_pow]
    rw [hx1sq, one_mul, ← hcub', ← Stage2.map_qfDy φ] at hA
    have hq0 : stepA_Y_q0 (φ P.1) (φ P.2.1) (φ P.2.2) = φ (stepA_Y_q0 P.1 P.2.1 P.2.2) := by
      simp only [stepA_Y_q0, map_add, map_sub, map_mul, map_pow, map_ofNat]
    have hq1 : stepA_Y_q1 (φ P.1) (φ P.2.1) (φ P.2.2) = φ (stepA_Y_q1 P.1 P.2.1 P.2.2) := by
      simp only [stepA_Y_q1, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
    have hq2 : stepA_Y_q2 (φ P.1) (φ P.2.1) (φ P.2.2) = φ (stepA_Y_q2 P.1 P.2.1 P.2.2) := by
      simp only [stepA_Y_q2, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
    rw [hq0, hq1, hq2] at hA
    rw [hm_eq, phiWZX_hom, hbil_split]
    simp only [tangHolo, S₁, P, invDQP, hc, map_sub, map_mul, map_pow, toUVW]
    have hH : H - iy * phi0ZX (φ P.1) (φ P.2.1) (φ P.2.2) x y z =
        iy ^ 2 * ((φ (stepA_Y_q0 P.1 P.2.1 P.2.2) * x + φ (stepA_Y_q1 P.1 P.2.1 P.2.2) * y +
          φ (stepA_Y_q2 P.1 P.2.1 P.2.2) * z) * (φ P.2.2 * x - φ P.1 * z) ^ 2) := by
      have h2 : qy ^ 2 * iy ^ 2 = 1 := by rw [← mul_pow, hdy, one_pow]
      have h1' : qy * iy ^ 2 = iy := by calc qy * iy ^ 2 = (qy * iy) * iy := by ring
        _ = iy := by rw [hdy, one_mul]
      calc H - iy * phi0ZX (φ P.1) (φ P.2.1) (φ P.2.2) x y z
          = (qy ^ 2 * iy ^ 2) * H - (qy * iy ^ 2) * phi0ZX (φ P.1) (φ P.2.1) (φ P.2.2) x y z := by rw [h2, h1', one_mul]
        _ = iy ^ 2 * (qy ^ 2 * H - qy * phi0ZX (φ P.1) (φ P.2.1) (φ P.2.2) x y z) := by ring
        _ = _ := by rw [hA]
    linear_combination φ S₁.sign * hH
  · have h1 : P.2.1 = 1 ∧ P.2.2 = S₁.paramV m := ⟨by simpa [P, toUVW, hc] using congrArg Prod.fst hpx,
      by simpa [P, toUVW, hc] using congrArg (fun t => t.2.1) hpx⟩
    have hm_eq : ((toUVW .chartYParamZ x y z).2.1 - φ (S₁.paramV m) * (toUVW .chartYParamZ x y z).1) ^ 2 =
        (φ P.2.1 * z - φ P.2.2 * y) ^ 2 := by simp [toUVW, h1.1, h1.2]
    have hdx : φ (qfDx P.1 P.2.1 P.2.2) * φ invDQP = 1 := by
      rw [← map_mul]; simpa [DiskSpec.dQImp, hc] using congrArg φ hinvDQP_mul
    set qx := φ (qfDx P.1 P.2.1 P.2.2); set ix := φ invDQP
    set H := (chartDeg4 .chartYParamZ).cubicH φ (secantA S₁ m m) (secantB S₁ m m) y z x
    have hA := stepA_chartX hQφ x y z
    have hcub' : qx ^ 2 * H = tangCubicX (φ P.1) (φ P.2.1) (φ P.2.2) x y z := by
      simpa only [toUVW, qx, H, P] using hcub
    have hy1sq : (φ P.2.1) ^ 2 = 1 := by rw [h1.1, map_one, one_pow]
    rw [hy1sq, one_mul, ← hcub', ← Stage2.map_qfDx φ] at hA
    have hq0 : stepA_X_q0 (φ P.1) (φ P.2.1) (φ P.2.2) = φ (stepA_X_q0 P.1 P.2.1 P.2.2) := by
      simp only [stepA_X_q0, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
    have hq1 : stepA_X_q1 (φ P.1) (φ P.2.1) (φ P.2.2) = φ (stepA_X_q1 P.1 P.2.1 P.2.2) := by
      simp only [stepA_X_q1, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
    have hq2 : stepA_X_q2 (φ P.1) (φ P.2.1) (φ P.2.2) = φ (stepA_X_q2 P.1 P.2.1 P.2.2) := by
      simp only [stepA_X_q2, map_add, map_sub, map_mul, map_pow, map_ofNat]
    rw [hq0, hq1, hq2] at hA
    rw [hm_eq, phiWYZ_hom, hbil_split]
    simp only [tangHolo, S₁, P, invDQP, hc, map_sub, map_mul, map_pow, toUVW]
    have hH : H - ix * phi0YZ (φ P.1) (φ P.2.1) (φ P.2.2) x y z =
        ix ^ 2 * ((φ (stepA_X_q0 P.1 P.2.1 P.2.2) * x + φ (stepA_X_q1 P.1 P.2.1 P.2.2) * y +
          φ (stepA_X_q2 P.1 P.2.1 P.2.2) * z) * (φ P.2.1 * z - φ P.2.2 * y) ^ 2) := by
      have h2 : qx ^ 2 * ix ^ 2 = 1 := by rw [← mul_pow, hdx, one_pow]
      have h1' : qx * ix ^ 2 = ix := by calc qx * ix ^ 2 = (qx * ix) * ix := by ring
        _ = ix := by rw [hdx, one_mul]
      calc H - ix * phi0YZ (φ P.1) (φ P.2.1) (φ P.2.2) x y z
          = (qx ^ 2 * ix ^ 2) * H - (qx * ix ^ 2) * phi0YZ (φ P.1) (φ P.2.1) (φ P.2.2) x y z := by rw [h2, h1', one_mul]
        _ = ix ^ 2 * (qx ^ 2 * H - qx * phi0YZ (φ P.1) (φ P.2.1) (φ P.2.2) x y z) := by ring
        _ = _ := by rw [hA]
    linear_combination φ S₁.sign * hH

private lemma omegaSer2Z7_zero_eq : omegaSer2Z7 0 = xSer2Z7 * invDQSer2Z7 := by
  apply Ser2Z7.coeQ7_injective
  change Ser2Z7.coeHom (omegaSer2Z7 0) = Ser2Z7.coeHom (xSer2Z7 * invDQSer2Z7)
  rw [map_mul]
  apply Ser2Q7.ext <;>
    simp [Ser2Z7.coeHom, Ser2Z7.coeQ7, omegaSer2Z7, omegaSerZ7, xSer2Z7, xSerZ7, invDQSer2Z7, invDQSerZ7,
      ofSer5Z7, Ser5Z7.toSer2, omegaSer, coeQ7_ofAInfZ7, Ser5.mul_s0, Ser5.mul_s1,
      Ser2Q7.mul_s0, Ser2Q7.mul_s1, map_add, map_mul]

private lemma omegaSer2Z7_one_eq : omegaSer2Z7 1 = ySer2Z7 * invDQSer2Z7 := by
  apply Ser2Z7.coeQ7_injective
  change Ser2Z7.coeHom (omegaSer2Z7 1) = Ser2Z7.coeHom (ySer2Z7 * invDQSer2Z7)
  rw [map_mul]
  apply Ser2Q7.ext <;>
    simp [Ser2Z7.coeHom, Ser2Z7.coeQ7, omegaSer2Z7, omegaSerZ7, ySer2Z7, ySerZ7, invDQSer2Z7, invDQSerZ7,
      ofSer5Z7, Ser5Z7.toSer2, omegaSer, coeQ7_ofAInfZ7, Ser5.mul_s0, Ser5.mul_s1,
      Ser2Q7.mul_s0, Ser2Q7.mul_s1, map_add, map_mul]

private lemma omegaSer2Z7_two_eq : omegaSer2Z7 2 = zSer2Z7 * invDQSer2Z7 := by
  apply Ser2Z7.coeQ7_injective
  change Ser2Z7.coeHom (omegaSer2Z7 2) = Ser2Z7.coeHom (zSer2Z7 * invDQSer2Z7)
  rw [map_mul]
  apply Ser2Q7.ext <;>
    simp [Ser2Z7.coeHom, Ser2Z7.coeQ7, omegaSer2Z7, omegaSerZ7, zSer2Z7, zSerZ7, invDQSer2Z7, invDQSerZ7,
      ofSer5Z7, Ser5Z7.toSer2, omegaSer, coeQ7_ofAInfZ7, Ser5.mul_s0, Ser5.mul_s1,
      Ser2Q7.mul_s0, Ser2Q7.mul_s1, map_add, map_mul]

private lemma tang_mXY_ne_zero {x y z : ℤ_[7]} (hQP : qfPoly x y z = 0)
    (hL1_ne : PadicInt.toZMod (x + y + z) ≠ 0) (hG3_ne : PadicInt.toZMod (g3XY x y z) ≠ 0) :
    toAInfF7 ((Ser2Z7.ofZ7 x * ySer2Z7 - Ser2Z7.ofZ7 y * xSer2Z7) ^ 2).s0 ≠ ⟨0, 0, 0, 0⟩ := by
  have hmul := mul_adjXY_Z7 x y z
  rw [hQP, add_zero] at hmul
  intro h0
  have hs0 : ((Ser2Z7.ofZ7 x * ySer2Z7 - Ser2Z7.ofZ7 y * xSer2Z7) ^ 2).s0 = (⟨x, -y, 0, 0⟩ : AInfZ7) ^ 2 := by
    apply AInfZ7.coeQ7_injective
    rw [sq, sq, Ser2Z7.mul_s0, AInfZ7.coeQ7_mul, AInfZ7.coeQ7_mul]
    congr 1 <;>
      (rw [Ser2Z7.sub_s0, Ser2Z7.mul_s0, Ser2Z7.mul_s0, Ser2Z7.ofZ7_s0, Ser2Z7.ofZ7_s0,
        AInfZ7.coeQ7_sub, AInfZ7.coeQ7_mul, AInfZ7.coeQ7_mul]
       have hx0 : AInfZ7.coeQ7 xSer2Z7.s0 = AInfQ7.alpha := by
         change AInfZ7.coeQ7 (ofAInfZ7 xSer.s0 isZ7Integral_xSer.1) = _; rw [coeQ7_ofAInfZ7]
         apply AInfQ7.ext <;> simp [ofAInfQ7, xSer, uSer, AInfQ7.alpha]
       have hy0 : AInfZ7.coeQ7 ySer2Z7.s0 = 1 := by
         change AInfZ7.coeQ7 (ofAInfZ7 ySer.s0 isZ7Integral_ySer.1) = _; rw [coeQ7_ofAInfZ7]
         apply AInfQ7.ext <;> simp [ofAInfQ7, ySer]
       rw [hx0, hy0]
       apply AInfQ7.ext <;>
         simp [AInfZ7.coeQ7, AInfZ7.ofZ7, AInfQ7.alpha,
           AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3])
  have hsq : ((⟨x, -y, 0, 0⟩ : AInfZ7) * adjXY_Z7 x y) ^ 2 =
      ((Ser2Z7.ofZ7 x * ySer2Z7 - Ser2Z7.ofZ7 y * xSer2Z7) ^ 2).s0 * (adjXY_Z7 x y) ^ 2 := by
    rw [hs0]; ring
  rw [hmul] at hsq
  have hf := congrArg toAInfF7 hsq
  rw [toAInfF7_mul, h0] at hf
  have hf0 : (toAInfF7 (AInfZ7.ofZ7 ((x + y + z) * g3XY x y z) ^ 2)).c0 = 0 := by
    rw [hf]; simp [AInfF7.mul]
  have hsqZ : (AInfZ7.ofZ7 ((x + y + z) * g3XY x y z) ^ 2).c0 = ((x + y + z) * g3XY x y z) ^ 2 := by
    apply PadicInt.coe_inj.mp
    have hc := congrArg AInfQ7.c0 (AInfZ7.coeQ7_mul (AInfZ7.ofZ7 ((x + y + z) * g3XY x y z))
      (AInfZ7.ofZ7 ((x + y + z) * g3XY x y z)))
    simpa [sq, AInfZ7.coeQ7, AInfZ7.ofZ7, AInfQ7.mul_c0] using hc
  change PadicInt.toZMod (AInfZ7.ofZ7 ((x + y + z) * g3XY x y z) ^ 2).c0 = 0 at hf0
  rw [hsqZ, map_pow, map_mul] at hf0
  exact pow_ne_zero 2 (mul_ne_zero hL1_ne hG3_ne) hf0

private lemma tang_hInf_eq_holo (Q₁ : Disk11) (m : ℤ_[7]) (j : Fin 3) :
    let S₁ := diskSpec Q₁
    let uvwI := toUVW S₁.chart xSer2Z7 ySer2Z7 zSer2Z7
    let lSer := secantLineHom Ser2Z7.ofZ7Hom S₁ m m xSer2Z7 ySer2Z7 zSer2Z7
    cupInf2Z7 (Ser2Z7.ofZ7 (-S₁.sign) * (rawConic S₁ m m).eval Ser2Z7.ofZ7Hom uvwI.1 uvwI.2.1 *
      Ser2Z7.inv lSer (secantLine_inf_ne_zero Q₁ m m) * invDQSer2Z7) j - etaPull Q₁ j m =
      tangHolo Q₁ m j := by
  intro S₁ uvwI lSer
  let P := S₁.param m
  let invDQP := tangInvDQ Q₁ m
  have hQP : qfPoly P.1 P.2.1 P.2.2 = 0 := S₁.qfPoly_param m
  have hPmod := S₁.paramAt_toZMod (7 * m) (dvd_mul_right 7 m)
  rw [S₁.paramAt_seven_mul] at hPmod
  change PadicInt.toZMod P.1 = PadicInt.toZMod S₁.x0 ∧
    PadicInt.toZMod P.2.1 = PadicInt.toZMod S₁.y0 ∧
    PadicInt.toZMod P.2.2 = PadicInt.toZMod S₁.z0 at hPmod
  have hL1_ne : PadicInt.toZMod (P.1 + P.2.1 + P.2.2) ≠ 0 := by
    rw [map_add, map_add, hPmod.1, hPmod.2.1, hPmod.2.2, ← map_add, ← map_add]
    have hu := PowerSeries.isUnit_iff_constantCoeff.mp S₁.isUnit_L1PS
    rcases S₁.coeff0_coords with ⟨cx, cy, cz⟩
    rw [map_add, map_add, ← PowerSeries.coeff_zero_eq_constantCoeff, cx, cy, cz] at hu
    exact (isUnit_iff_toZMod_ne_zero _).mp hu
  have hG3_ne : PadicInt.toZMod (g3XY P.1 P.2.1 P.2.2) ≠ 0 := by
    have hmap : PadicInt.toZMod (g3XY P.1 P.2.1 P.2.2) =
        PadicInt.toZMod (g3XY S₁.x0 S₁.y0 S₁.z0) := by
      simp only [g3XY, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, hPmod.1, hPmod.2.1, hPmod.2.2]
    rw [hmap]; exact g3XY_diskSpec_ne_zero Q₁
  have hetaPull_eq : etaPull Q₁ j m =
      S₁.sign * invDQP * (pEtaNum j P.1 P.2.1 P.2.2 * DiskSpec.invEtaDenZ7 * (invOfToZModNeZero (P.1 + P.2.1 + P.2.2) hL1_ne) ^ 3) := by
    have hinvL1_ev : evalPS (7 * m) (dvd_mul_right 7 m) S₁.invL1PS = invOfToZModNeZero (P.1 + P.2.1 + P.2.2) hL1_ne := by
      have hm1 := congrArg (evalPS (7 * m) (dvd_mul_right 7 m)) S₁.invL1PS_mul
      rw [map_mul, map_add, map_add, map_one] at hm1
      change evalPS (7 * m) (dvd_mul_right 7 m) S₁.invL1PS * (P.1 + P.2.1 + P.2.2) = 1 at hm1
      have hm2 := mul_invOfToZModNeZero (P.1 + P.2.1 + P.2.2) hL1_ne
      calc evalPS (7 * m) (dvd_mul_right 7 m) S₁.invL1PS
          = evalPS (7 * m) (dvd_mul_right 7 m) S₁.invL1PS * ((P.1 + P.2.1 + P.2.2) * invOfToZModNeZero (P.1 + P.2.1 + P.2.2) hL1_ne) := by rw [hm2, mul_one]
        _ = (evalPS (7 * m) (dvd_mul_right 7 m) S₁.invL1PS * (P.1 + P.2.1 + P.2.2)) * invOfToZModNeZero (P.1 + P.2.1 + P.2.2) hL1_ne := by ring
        _ = _ := by rw [hm1, one_mul]
    have hpEta_ev : evalPS (7 * m) (dvd_mul_right 7 m) (pEtaNum j S₁.xPS S₁.yPS S₁.zPS) = pEtaNum j P.1 P.2.1 P.2.2 := by
      fin_cases j <;>
        simp [pEtaNum, pEtaNum0, pEtaNum1, pEtaNum2, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat,
          P, DiskSpec.param]
    unfold etaPull DiskSpec.etaPullPS
    rw [map_mul, map_mul, map_mul, map_pow, evalPS_C, hpEta_ev, hinvL1_ev]
    dsimp only [S₁, invDQP, tangInvDQ]
    ring
  have hB := stepB_cupInf2Z7 hQP hL1_ne hG3_ne j
  dsimp only at hB
  let mXY : Ser2Z7 := (Ser2Z7.ofZ7 P.1 * ySer2Z7 - Ser2Z7.ofZ7 P.2.1 * xSer2Z7) ^ 2
  let mCh : Ser2Z7 := (uvwI.2.1 - Ser2Z7.ofZ7Hom (S₁.paramV m) * uvwI.1) ^ 2
  have hmCh_ne : toAInfF7 mCh.s0 ≠ ⟨0, 0, 0, 0⟩ := by
    rcases toAInfF7_inf_coords with ⟨hx, hy, hz⟩
    have hofZ7 : ∀ c : ℤ_[7], Ser2Z7.ofZ7Hom c = Ser2Z7.ofZ7 c := fun _ => rfl
    have hof : ∀ c : ℤ_[7], toAInfF7 (Ser2Z7.ofZ7Hom c).s0 = ⟨PadicInt.toZMod c, 0, 0, 0⟩ := fun c => by
      simp [hofZ7, Ser2Z7.ofZ7, Ser2Z7.ofAInf, AInfZ7.ofZ7, toAInfF7]
    have hsub : ∀ a b : AInfZ7, toAInfF7 (a - b) =
        ⟨(toAInfF7 a).c0 - (toAInfF7 b).c0, (toAInfF7 a).c1 - (toAInfF7 b).c1,
         (toAInfF7 a).c2 - (toAInfF7 b).c2, (toAInfF7 a).c3 - (toAInfF7 b).c3⟩ := fun _ _ => by
      simp [toAInfF7]
    have hv := toZMod_paramV Q₁ m
    dsimp only [mCh, uvwI, S₁]
    rw [sq, Ser2Z7.mul_s0, toAInfF7_mul]
    simp only [Ser2Z7.sub_s0, Ser2Z7.mul_s0, hsub, toAInfF7_mul, hof, hv]
    cases Q₁ <;>
      simp only [diskSpec, toUVW, hx, hy, hz, diskMod7Coords] <;> decide
  let invMCh : Ser2Z7 := Ser2Z7.inv mCh hmCh_ne
  have hinvMCh : mCh * invMCh = 1 := Ser2Z7.mul_inv mCh hmCh_ne
  let invL : Ser2Z7 := Ser2Z7.inv lSer (secantLine_inf_ne_zero Q₁ m m)
  have hinvL : lSer * invL = 1 := Ser2Z7.mul_inv lSer (secantLine_inf_ne_zero Q₁ m m)
  have hqInf := qfPoly_eq_secant_mul_H_add_B_mul_C Ser2Z7.ofZ7Hom S₁ m m xSer2Z7 ySer2Z7 zSer2Z7
  rw [qfPoly_at_inf_Ser2Z7] at hqInf
  have hraw_eq_H :
      Ser2Z7.ofZ7 (-S₁.sign) * (rawConic S₁ m m).eval Ser2Z7.ofZ7Hom uvwI.1 uvwI.2.1 * invL =
      Ser2Z7.ofZ7 S₁.sign * (chartDeg4 S₁.chart).cubicH Ser2Z7.ofZ7Hom (secantA S₁ m m) (secantB S₁ m m) uvwI.1 uvwI.2.1 uvwI.2.2 * invMCh := by
    have hLH : lSer * (chartDeg4 S₁.chart).cubicH Ser2Z7.ofZ7Hom (secantA S₁ m m) (secantB S₁ m m) uvwI.1 uvwI.2.1 uvwI.2.2 =
        -(mCh * (rawConic S₁ m m).eval Ser2Z7.ofZ7Hom uvwI.1 uvwI.2.1) := by
      dsimp only [lSer, mCh, uvwI]; rw [sq]; linear_combination -hqInf
    have hof_neg : Ser2Z7.ofZ7 (-S₁.sign) = -Ser2Z7.ofZ7 S₁.sign := by
      apply Ser2Z7.ext <;> apply AInfZ7.ext <;> simp [Ser2Z7.ofZ7, Ser2Z7.ofAInf, AInfZ7.ofZ7]
    rw [hof_neg]
    calc (-Ser2Z7.ofZ7 S₁.sign) * (rawConic S₁ m m).eval Ser2Z7.ofZ7Hom uvwI.1 uvwI.2.1 * invL
        = (-Ser2Z7.ofZ7 S₁.sign) * (mCh * invMCh) * (rawConic S₁ m m).eval Ser2Z7.ofZ7Hom uvwI.1 uvwI.2.1 * invL := by rw [hinvMCh, mul_one]
      _ = Ser2Z7.ofZ7 S₁.sign * (-(mCh * (rawConic S₁ m m).eval Ser2Z7.ofZ7Hom uvwI.1 uvwI.2.1)) * invMCh * invL := by ring
      _ = Ser2Z7.ofZ7 S₁.sign * (lSer * (chartDeg4 S₁.chart).cubicH Ser2Z7.ofZ7Hom (secantA S₁ m m) (secantB S₁ m m) uvwI.1 uvwI.2.1 uvwI.2.2) * invMCh * invL := by rw [hLH]
      _ = Ser2Z7.ofZ7 S₁.sign * (chartDeg4 S₁.chart).cubicH Ser2Z7.ofZ7Hom (secantA S₁ m m) (secantB S₁ m m) uvwI.1 uvwI.2.1 uvwI.2.2 * invMCh * (lSer * invL) := by ring
      _ = _ := by rw [hinvL, mul_one]
  have hA_inf := tang_stepA_univ Q₁ m Ser2Z7.ofZ7Hom xSer2Z7 ySer2Z7 zSer2Z7
  have hQ1_inf : qfPoly (Ser2Z7.ofZ7Hom P.1) (Ser2Z7.ofZ7Hom P.2.1) (Ser2Z7.ofZ7Hom P.2.2) = 0 := by
    rw [← Stage2.map_qfPoly, hQP, map_zero]
  have hmXY_ne : toAInfF7 mXY.s0 ≠ ⟨0, 0, 0, 0⟩ := tang_mXY_ne_zero hQP hL1_ne hG3_ne
  let invMXY : Ser2Z7 := Ser2Z7.inv mXY hmXY_ne
  have hinvMXY : mXY * invMXY = 1 := Ser2Z7.mul_inv mXY hmXY_ne
  have hcompat :
      (match S₁.chart with
        | .chartXParamY => phiWXY_hom Ser2Z7.ofZ7Hom (Ser2Z7.ofZ7 P.1) (Ser2Z7.ofZ7 P.2.1) (Ser2Z7.ofZ7 P.2.2) xSer2Z7 ySer2Z7 zSer2Z7
        | .chartXParamZ => phiWZX_hom Ser2Z7.ofZ7Hom (Ser2Z7.ofZ7 P.1) (Ser2Z7.ofZ7 P.2.1) (Ser2Z7.ofZ7 P.2.2) xSer2Z7 ySer2Z7 zSer2Z7
        | .chartYParamZ => phiWYZ_hom Ser2Z7.ofZ7Hom (Ser2Z7.ofZ7 P.1) (Ser2Z7.ofZ7 P.2.1) (Ser2Z7.ofZ7 P.2.2) xSer2Z7 ySer2Z7 zSer2Z7) * invMCh =
      phiWXY_hom Ser2Z7.ofZ7Hom (Ser2Z7.ofZ7 P.1) (Ser2Z7.ofZ7 P.2.1) (Ser2Z7.ofZ7 P.2.2) xSer2Z7 ySer2Z7 zSer2Z7 * invMXY := by
    set AXY := phiWXY_hom Ser2Z7.ofZ7Hom (Ser2Z7.ofZ7 P.1) (Ser2Z7.ofZ7 P.2.1) (Ser2Z7.ofZ7 P.2.2) xSer2Z7 ySer2Z7 zSer2Z7
    set AZX := phiWZX_hom Ser2Z7.ofZ7Hom (Ser2Z7.ofZ7 P.1) (Ser2Z7.ofZ7 P.2.1) (Ser2Z7.ofZ7 P.2.2) xSer2Z7 ySer2Z7 zSer2Z7
    set AYZ := phiWYZ_hom Ser2Z7.ofZ7Hom (Ser2Z7.ofZ7 P.1) (Ser2Z7.ofZ7 P.2.1) (Ser2Z7.ofZ7 P.2.2) xSer2Z7 ySer2Z7 zSer2Z7
    have hof1 : Ser2Z7.ofZ7 1 = 1 := Ser2Z7.ofZ7Hom.map_one
    have hpx := S₁.toUVW_param m
    cases hc : S₁.chart <;> simp only [hc] at hpx ⊢
    · have h1 : P.1 = 1 ∧ P.2.1 = S₁.paramV m := ⟨by simpa [P, toUVW, hc] using congrArg Prod.fst hpx,
        by simpa [P, toUVW, hc] using congrArg (fun t => t.2.1) hpx⟩
      have hm_eq : mCh = mXY := by
        dsimp only [mCh, mXY, uvwI, toUVW]; rw [hc, h1.1, h1.2]
        change (ySer2Z7 - Ser2Z7.ofZ7 (S₁.paramV m) * xSer2Z7) ^ 2 = (Ser2Z7.ofZ7 1 * ySer2Z7 - Ser2Z7.ofZ7 (S₁.paramV m) * xSer2Z7) ^ 2
        rw [hof1, one_mul]
      have hi_eq : invMCh = invMXY := by
        calc invMCh = (invMXY * mXY) * invMCh := by rw [Ser2Z7.inv_mul, one_mul]
          _ = invMXY * (mCh * invMCh) := by rw [hm_eq]; ring
          _ = invMXY := by rw [hinvMCh, mul_one]
      rw [hi_eq]
    · have h1 : P.1 = 1 ∧ P.2.2 = S₁.paramV m := ⟨by simpa [P, toUVW, hc] using congrArg Prod.fst hpx,
        by simpa [P, toUVW, hc] using congrArg (fun t => t.2.1) hpx⟩
      have hm_eq : mCh = (Ser2Z7.ofZ7 P.2.2 * xSer2Z7 - Ser2Z7.ofZ7 P.1 * zSer2Z7) ^ 2 := by
        dsimp only [mCh, uvwI, toUVW]; rw [hc, h1.1, h1.2]
        change (zSer2Z7 - Ser2Z7.ofZ7 (S₁.paramV m) * xSer2Z7) ^ 2 = (Ser2Z7.ofZ7 (S₁.paramV m) * xSer2Z7 - Ser2Z7.ofZ7 1 * zSer2Z7) ^ 2
        rw [hof1, one_mul]; ring
      have hcomp : mCh * AXY = mXY * AZX := by
        rw [hm_eq]
        exact phiWXY_hom_compat_ZX Ser2Z7.ofZ7Hom hQ1_inf qfPoly_at_inf_Ser2Z7
      calc AZX * invMCh
          = (mXY * invMXY) * (AZX * invMCh) := by rw [hinvMXY, one_mul]
        _ = (mXY * AZX) * invMCh * invMXY := by ring
        _ = (mCh * AXY) * invMCh * invMXY := by rw [← hcomp]
        _ = (mCh * invMCh) * (AXY * invMXY) := by ring
        _ = AXY * invMXY := by rw [hinvMCh, one_mul]
    · have h1 : P.2.1 = 1 ∧ P.2.2 = S₁.paramV m := ⟨by simpa [P, toUVW, hc] using congrArg Prod.fst hpx,
        by simpa [P, toUVW, hc] using congrArg (fun t => t.2.1) hpx⟩
      have hm_eq : mCh = (Ser2Z7.ofZ7 P.2.1 * zSer2Z7 - Ser2Z7.ofZ7 P.2.2 * ySer2Z7) ^ 2 := by
        dsimp only [mCh, uvwI, toUVW]; rw [hc, h1.1, h1.2]
        change (zSer2Z7 - Ser2Z7.ofZ7 (S₁.paramV m) * ySer2Z7) ^ 2 = (Ser2Z7.ofZ7 1 * zSer2Z7 - Ser2Z7.ofZ7 (S₁.paramV m) * ySer2Z7) ^ 2
        rw [hof1, one_mul]
      have hcomp : mCh * AXY = mXY * AYZ := by
        rw [hm_eq]
        exact phiWXY_hom_compat_YZ Ser2Z7.ofZ7Hom hQ1_inf qfPoly_at_inf_Ser2Z7
      calc AYZ * invMCh
          = (mXY * invMXY) * (AYZ * invMCh) := by rw [hinvMXY, one_mul]
        _ = (mXY * AYZ) * invMCh * invMXY := by ring
        _ = (mCh * AXY) * invMCh * invMXY := by rw [← hcomp]
        _ = (mCh * invMCh) * (AXY * invMXY) := by ring
        _ = AXY * invMXY := by rw [hinvMCh, one_mul]
  have hser_eq :
      Ser2Z7.ofZ7 (-S₁.sign) * (rawConic S₁ m m).eval Ser2Z7.ofZ7Hom uvwI.1 uvwI.2.1 * invL * invDQSer2Z7 =
      Ser2Z7.ofZ7 (S₁.sign * invDQP) *
        (phiWXY_hom Ser2Z7.ofZ7Hom (Ser2Z7.ofZ7 P.1) (Ser2Z7.ofZ7 P.2.1) (Ser2Z7.ofZ7 P.2.2) xSer2Z7 ySer2Z7 zSer2Z7 *
          invMXY * invDQSer2Z7) +
      (Ser2Z7.ofZ7 (tangHolo Q₁ m 0) * omegaSer2Z7 0 + Ser2Z7.ofZ7 (tangHolo Q₁ m 1) * omegaSer2Z7 1 +
        Ser2Z7.ofZ7 (tangHolo Q₁ m 2) * omegaSer2Z7 2) := by
    rw [hraw_eq_H, omegaSer2Z7_zero_eq, omegaSer2Z7_one_eq, omegaSer2Z7_two_eq]
    have hA' : Ser2Z7.ofZ7 S₁.sign * (chartDeg4 S₁.chart).cubicH Ser2Z7.ofZ7Hom (secantA S₁ m m) (secantB S₁ m m) uvwI.1 uvwI.2.1 uvwI.2.2 * invMCh =
        Ser2Z7.ofZ7 (S₁.sign * invDQP) *
          ((match S₁.chart with
            | .chartXParamY => phiWXY_hom Ser2Z7.ofZ7Hom (Ser2Z7.ofZ7 P.1) (Ser2Z7.ofZ7 P.2.1) (Ser2Z7.ofZ7 P.2.2) xSer2Z7 ySer2Z7 zSer2Z7
            | .chartXParamZ => phiWZX_hom Ser2Z7.ofZ7Hom (Ser2Z7.ofZ7 P.1) (Ser2Z7.ofZ7 P.2.1) (Ser2Z7.ofZ7 P.2.2) xSer2Z7 ySer2Z7 zSer2Z7
            | .chartYParamZ => phiWYZ_hom Ser2Z7.ofZ7Hom (Ser2Z7.ofZ7 P.1) (Ser2Z7.ofZ7 P.2.1) (Ser2Z7.ofZ7 P.2.2) xSer2Z7 ySer2Z7 zSer2Z7) * invMCh) +
        (Ser2Z7.ofZ7 (tangHolo Q₁ m 0) * xSer2Z7 + Ser2Z7.ofZ7 (tangHolo Q₁ m 1) * ySer2Z7 + Ser2Z7.ofZ7 (tangHolo Q₁ m 2) * zSer2Z7) := by
      have hm := congrArg (fun z => z * invMCh) hA_inf
      change (Ser2Z7.ofZ7 S₁.sign * (chartDeg4 S₁.chart).cubicH Ser2Z7.ofZ7Hom (secantA S₁ m m) (secantB S₁ m m) uvwI.1 uvwI.2.1 uvwI.2.2 -
        Ser2Z7.ofZ7 (S₁.sign * invDQP) *
          (match S₁.chart with
            | .chartXParamY => phiWXY_hom Ser2Z7.ofZ7Hom (Ser2Z7.ofZ7 P.1) (Ser2Z7.ofZ7 P.2.1) (Ser2Z7.ofZ7 P.2.2) xSer2Z7 ySer2Z7 zSer2Z7
            | .chartXParamZ => phiWZX_hom Ser2Z7.ofZ7Hom (Ser2Z7.ofZ7 P.1) (Ser2Z7.ofZ7 P.2.1) (Ser2Z7.ofZ7 P.2.2) xSer2Z7 ySer2Z7 zSer2Z7
            | .chartYParamZ => phiWYZ_hom Ser2Z7.ofZ7Hom (Ser2Z7.ofZ7 P.1) (Ser2Z7.ofZ7 P.2.1) (Ser2Z7.ofZ7 P.2.2) xSer2Z7 ySer2Z7 zSer2Z7)) * invMCh =
        (Ser2Z7.ofZ7 (tangHolo Q₁ m 0) * xSer2Z7 + Ser2Z7.ofZ7 (tangHolo Q₁ m 1) * ySer2Z7 +
          Ser2Z7.ofZ7 (tangHolo Q₁ m 2) * zSer2Z7) * mCh * invMCh at hm
      rw [mul_assoc, hinvMCh, mul_one] at hm
      linear_combination hm
    rw [hA', hcompat]; ring
  have hcup := congrArg (fun w => cupInf2Z7 w j) hser_eq
  rw [cupInf2Z7_add, cupInf2Z7_add, cupInf2Z7_add,
    cupInf2Z7_ofZ7_mul, cupInf2Z7_ofZ7_mul, cupInf2Z7_ofZ7_mul, cupInf2Z7_ofZ7_mul,
    cupInf2Z7_omega_eta, cupInf2Z7_omega_eta, cupInf2Z7_omega_eta] at hcup
  rw [hB, ← hetaPull_eq] at hcup
  dsimp only [invL] at hcup
  fin_cases j <;> (simp [Fin.ext_iff] at hcup ⊢; linear_combination hcup)

/-- Exact diagonal identity matching the normalized tangent cubic `H_tan / minor^2 - ∑ h_inf_tan_j ω_j`
  with the canonical `W`-normalized bidifferential `B^{(W)}(diskParam Q₁ m, ·)` on `Q₂ ≠ Q₁`! -/
theorem tangent_quot_eq_bidiff (Q₁ : Disk11) (m : ℤ_[7]) (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) :
    let S₁ := diskSpec Q₁; let S₂ := diskSpec Q₂
    let uvw := toUVW S₁.chart S₂.xPS S₂.yPS S₂.zPS
    let omU := PowerSeries.C S₂.sign * S₂.invDQPS
    let rawQuot : PowerSeries ℤ_[7] :=
      if htan : tanLineNonzeroMod7 Q₁ Q₂ = true then
        let invL := (isUnit_secantLinePS_of_tanLineNonzero Q₁ Q₂ htan m m).unit⁻¹.1
        PowerSeries.C (-S₁.sign) * (rawConic S₁ m m).eval PowerSeries.C uvw.1 uvw.2.1 * invL * omU
      else
        let htanF : tanLineNonzeroMod7 Q₁ Q₂ = false := Bool.eq_false_iff.mpr htan
        let invB := (isUnit_BfactorPS_of_not_tanLineNonzero Q₁ Q₂ hne htanF m m).unit⁻¹.1
        PowerSeries.C S₁.sign *
          (chartDeg4 S₁.chart).cubicH PowerSeries.C (secantA S₁ m m) (secantB S₁ m m)
            uvw.1 uvw.2.1 uvw.2.2 * invB * omU
    let hInfQuot : Fin 3 → ℤ_[7] := fun j =>
      let uvwI := toUVW S₁.chart xSer2Z7 ySer2Z7 zSer2Z7
      let lSer := secantLineHom Ser2Z7.ofZ7Hom S₁ m m xSer2Z7 ySer2Z7 zSer2Z7
      cupInf2Z7 (Ser2Z7.ofZ7 (-S₁.sign) * (rawConic S₁ m m).eval Ser2Z7.ofZ7Hom uvwI.1 uvwI.2.1 *
        Ser2Z7.inv lSer (secantLine_inf_ne_zero Q₁ m m) * invDQSer2Z7) j
    rawQuot - ∑ j : Fin 3, PowerSeries.C (hInfQuot j - etaPull Q₁ j m) * S₂.omegaPullPS j =
      PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) (bidiffBivPS Q₁ Q₂ hne) := by
  intro S₁ S₂ uvw omU rawQuot hInfQuot
  set P := S₁.param m
  set invDQP := tangInvDQ Q₁ m
  have hinvDQP_eq : evalPS (7 * m) (dvd_mul_right 7 m) S₁.invDQPS = invDQP := rfl
  have hQP : qfPoly P.1 P.2.1 P.2.2 = 0 := S₁.qfPoly_param m
  set holo : Fin 3 → ℤ_[7] := tangHolo Q₁ m
  have hhInf_eq : ∀ j : Fin 3, hInfQuot j - etaPull Q₁ j m = holo j := tang_hInf_eq_holo Q₁ m
  have hStepA_univ : ∀ {R : Type} [CommRing R] (φ : ℤ_[7] →+* R) (x y z : R),
      let uvwR := toUVW S₁.chart x y z
      let H := (chartDeg4 S₁.chart).cubicH φ (secantA S₁ m m) (secantB S₁ m m) uvwR.1 uvwR.2.1 uvwR.2.2
      let mChart := uvwR.2.1 - φ (S₁.paramV m) * uvwR.1
      let phiChart := match S₁.chart with
        | .chartXParamY => phiWXY_hom φ (φ P.1) (φ P.2.1) (φ P.2.2) x y z
        | .chartXParamZ => phiWZX_hom φ (φ P.1) (φ P.2.1) (φ P.2.2) x y z
        | .chartYParamZ => phiWYZ_hom φ (φ P.1) (φ P.2.1) (φ P.2.2) x y z
      φ S₁.sign * H - φ (S₁.sign * invDQP) * phiChart =
        (φ (holo 0) * x + φ (holo 1) * y + φ (holo 2) * z) * mChart ^ 2 :=
    fun φ x y z => tang_stepA_univ Q₁ m φ x y z
  -- Step 2: match `rawQuot - ∑ holo_j ω_j` with `PowerSeries.map (evalPS (7*m)) (bidiffBivPS Q₁ Q₂ hne)` on `Q₂`!
  have hsum_holo : ∑ j : Fin 3, PowerSeries.C (hInfQuot j - etaPull Q₁ j m) * S₂.omegaPullPS j =
      (PowerSeries.C (holo 0) * S₂.xPS + PowerSeries.C (holo 1) * S₂.yPS + PowerSeries.C (holo 2) * S₂.zPS) * omU := by
    rw [Fin.sum_univ_three]
    simp only [hhInf_eq, DiskSpec.omegaPullPS, omU]
    ring
  rw [hsum_holo]
  -- Evaluate `bidiffBivPS` at `T₁ = 7*m`!
  have hmap_liftT1 : ∀ f : PowerSeries ℤ_[7],
      PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) (liftT1 f) =
        PowerSeries.C (evalPS (7 * m) (dvd_mul_right 7 m) f) := fun f => by
    apply PowerSeries.ext; intro n
    by_cases hn : n = 0 <;> simp [liftT1, PowerSeries.coeff_C, hn]
  have hmap_liftT2 : ∀ f : PowerSeries ℤ_[7],
      PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) (liftT2 f) = f := fun f => by
    apply PowerSeries.ext; intro n; simp [liftT2, evalPS_C]
  set B_ev : PowerSeries ℤ_[7] := PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) (bidiffBivPS Q₁ Q₂ hne)
  set mSel : PowerSeries ℤ_[7] := (match minorChartMod7 Q₁ Q₂ with
    | 0 => PowerSeries.C P.1 * S₂.yPS - PowerSeries.C P.2.1 * S₂.xPS
    | 1 => PowerSeries.C P.2.1 * S₂.zPS - PowerSeries.C P.2.2 * S₂.yPS
    | 2 => PowerSeries.C P.2.2 * S₂.xPS - PowerSeries.C P.1 * S₂.zPS) ^ 2
  have hmSel_unit : IsUnit mSel := by
    have hu := (isUnit_selectedMinor_biv Q₁ Q₂ hne).map (PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)))
    convert hu using 1
    dsimp only [mSel]
    generalize minorChartMod7 Q₁ Q₂ = c
    fin_cases c <;> simp [map_pow, map_sub, map_mul, hmap_liftT1, hmap_liftT2, P, DiskSpec.param, S₁, S₂]
  have hmSel_mul_B : mSel * B_ev =
      (match minorChartMod7 Q₁ Q₂ with
        | 0 => phiWXY_hom PowerSeries.C (PowerSeries.C P.1) (PowerSeries.C P.2.1) (PowerSeries.C P.2.2) S₂.xPS S₂.yPS S₂.zPS
        | 1 => phiWYZ_hom PowerSeries.C (PowerSeries.C P.1) (PowerSeries.C P.2.1) (PowerSeries.C P.2.2) S₂.xPS S₂.yPS S₂.zPS
        | 2 => phiWZX_hom PowerSeries.C (PowerSeries.C P.1) (PowerSeries.C P.2.1) (PowerSeries.C P.2.2) S₂.xPS S₂.yPS S₂.zPS) *
      PowerSeries.C (S₁.sign * invDQP) * omU := by
    have hmul_biv : (match minorChartMod7 Q₁ Q₂ with
          | 0 => liftT1 S₁.xPS * liftT2 S₂.yPS - liftT1 S₁.yPS * liftT2 S₂.xPS
          | 1 => liftT1 S₁.yPS * liftT2 S₂.zPS - liftT1 S₁.zPS * liftT2 S₂.yPS
          | 2 => liftT1 S₁.zPS * liftT2 S₂.xPS - liftT1 S₁.xPS * liftT2 S₂.zPS) ^ 2 * bidiffBivPS Q₁ Q₂ hne =
        (match minorChartMod7 Q₁ Q₂ with
          | 0 => phiWXY_hom (liftT1.comp PowerSeries.C) (liftT1 S₁.xPS) (liftT1 S₁.yPS) (liftT1 S₁.zPS) (liftT2 S₂.xPS) (liftT2 S₂.yPS) (liftT2 S₂.zPS)
          | 1 => phiWYZ_hom (liftT1.comp PowerSeries.C) (liftT1 S₁.xPS) (liftT1 S₁.yPS) (liftT1 S₁.zPS) (liftT2 S₂.xPS) (liftT2 S₂.yPS) (liftT2 S₂.zPS)
          | 2 => phiWZX_hom (liftT1.comp PowerSeries.C) (liftT1 S₁.xPS) (liftT1 S₁.yPS) (liftT1 S₁.zPS) (liftT2 S₂.xPS) (liftT2 S₂.yPS) (liftT2 S₂.zPS)) *
        liftT1 (PowerSeries.C S₁.sign * S₁.invDQPS) * liftT2 (PowerSeries.C S₂.sign * S₂.invDQPS) := by
      unfold bidiffBivPS
      dsimp only
      have hu := (isUnit_selectedMinor_biv Q₁ Q₂ hne).mul_val_inv
      set M2 := (match minorChartMod7 Q₁ Q₂ with
        | 0 => liftT1 S₁.xPS * liftT2 S₂.yPS - liftT1 S₁.yPS * liftT2 S₂.xPS
        | 1 => liftT1 S₁.yPS * liftT2 S₂.zPS - liftT1 S₁.zPS * liftT2 S₂.yPS
        | 2 => liftT1 S₁.zPS * liftT2 S₂.xPS - liftT1 S₁.xPS * liftT2 S₂.zPS) ^ 2
      set Num := match minorChartMod7 Q₁ Q₂ with
        | 0 => phiWXY_hom (liftT1.comp PowerSeries.C) (liftT1 S₁.xPS) (liftT1 S₁.yPS) (liftT1 S₁.zPS) (liftT2 S₂.xPS) (liftT2 S₂.yPS) (liftT2 S₂.zPS)
        | 1 => phiWYZ_hom (liftT1.comp PowerSeries.C) (liftT1 S₁.xPS) (liftT1 S₁.yPS) (liftT1 S₁.zPS) (liftT2 S₂.xPS) (liftT2 S₂.yPS) (liftT2 S₂.zPS)
        | 2 => phiWZX_hom (liftT1.comp PowerSeries.C) (liftT1 S₁.xPS) (liftT1 S₁.yPS) (liftT1 S₁.zPS) (liftT2 S₂.xPS) (liftT2 S₂.yPS) (liftT2 S₂.zPS)
      calc M2 * (Num * (isUnit_selectedMinor_biv Q₁ Q₂ hne).unit⁻¹.1 *
              liftT1 (PowerSeries.C S₁.sign * S₁.invDQPS) * liftT2 (PowerSeries.C S₂.sign * S₂.invDQPS))
          = (M2 * (isUnit_selectedMinor_biv Q₁ Q₂ hne).unit⁻¹.1) *
              (Num * liftT1 (PowerSeries.C S₁.sign * S₁.invDQPS) * liftT2 (PowerSeries.C S₂.sign * S₂.invDQPS)) := by ring
        _ = _ := by rw [hu, one_mul]
    have hmap := congrArg (PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m))) hmul_biv
    have hmap_comp : ∀ c : ℤ_[7], PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) ((liftT1.comp PowerSeries.C) c) =
        PowerSeries.C c := fun c => by simp [hmap_liftT1, evalPS_C]
    have hmap_s1 : PowerSeries.map (evalPS (7 * m) (dvd_mul_right 7 m)) (liftT1 (PowerSeries.C S₁.sign * S₁.invDQPS)) =
        PowerSeries.C (S₁.sign * invDQP) := by
      rw [hmap_liftT1, map_mul, evalPS_C, hinvDQP_eq]
    rw [map_mul, map_mul, map_mul, hmap_s1, hmap_liftT2] at hmap
    convert hmap using 1
    · congr 1
      dsimp only [mSel]
      generalize minorChartMod7 Q₁ Q₂ = c
      fin_cases c <;> simp [map_pow, map_sub, map_mul, hmap_liftT1, hmap_liftT2, P, DiskSpec.param, S₁, S₂]
    · congr 1; congr 1
      generalize minorChartMod7 Q₁ Q₂ = c
      fin_cases c
      · simp only [phiWXY_hom, phi0XY, bilAWNum, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
          hmap_comp, hmap_liftT1, hmap_liftT2]; rfl
      · simp only [phiWYZ_hom, phi0YZ, bilAWNum, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
          hmap_comp, hmap_liftT1, hmap_liftT2]; rfl
      · simp only [phiWZX_hom, phi0ZX, bilAWNum, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
          hmap_comp, hmap_liftT1, hmap_liftT2]; rfl
  -- Now cancel `L_sec * mSel` (BOTH nonzero in `PowerSeries ℤ_[7]`!)!
  set lSer2 : PowerSeries ℤ_[7] := secantLineHom PowerSeries.C S₁ m m S₂.xPS S₂.yPS S₂.zPS
  have hL2_ne : lSer2 ≠ 0 := secantLinePS_ne_zero Q₁ Q₂ hne m m
  have hmSel_ne : mSel ≠ 0 := hmSel_unit.ne_zero
  set mCh2 : PowerSeries ℤ_[7] := (uvw.2.1 - PowerSeries.C (S₁.paramV m) * uvw.1) ^ 2
  have hraw_mul_B : mCh2 * rawQuot =
      PowerSeries.C S₁.sign * (chartDeg4 S₁.chart).cubicH PowerSeries.C (secantA S₁ m m) (secantB S₁ m m) uvw.1 uvw.2.1 uvw.2.2 * omU := by
    apply mul_left_cancel₀ hL2_ne
    have hq2 := qfPoly_eq_secant_mul_H_add_B_mul_C PowerSeries.C S₁ m m S₂.xPS S₂.yPS S₂.zPS
    rw [S₂.qfPoly_PS] at hq2
    have hLH2 : lSer2 * (chartDeg4 S₁.chart).cubicH PowerSeries.C (secantA S₁ m m) (secantB S₁ m m) uvw.1 uvw.2.1 uvw.2.2 =
        -(mCh2 * (rawConic S₁ m m).eval PowerSeries.C uvw.1 uvw.2.1) := by
      dsimp only [lSer2, mCh2, uvw]; rw [sq]; linear_combination -hq2
    dsimp only [rawQuot]
    split_ifs with htan
    · have hu := (isUnit_secantLinePS_of_tanLineNonzero Q₁ Q₂ htan m m).mul_val_inv
      calc lSer2 * (mCh2 * (PowerSeries.C (-S₁.sign) * (rawConic S₁ m m).eval PowerSeries.C uvw.1 uvw.2.1 *
              (isUnit_secantLinePS_of_tanLineNonzero Q₁ Q₂ htan m m).unit⁻¹.1 * omU))
          = (lSer2 * (isUnit_secantLinePS_of_tanLineNonzero Q₁ Q₂ htan m m).unit⁻¹.1) *
              PowerSeries.C (-S₁.sign) * (mCh2 * (rawConic S₁ m m).eval PowerSeries.C uvw.1 uvw.2.1) * omU := by ring
        _ = PowerSeries.C (-S₁.sign) * (mCh2 * (rawConic S₁ m m).eval PowerSeries.C uvw.1 uvw.2.1) * omU := by rw [hu, one_mul]
        _ = PowerSeries.C S₁.sign * (-(mCh2 * (rawConic S₁ m m).eval PowerSeries.C uvw.1 uvw.2.1)) * omU := by rw [map_neg]; ring
        _ = lSer2 * (PowerSeries.C S₁.sign * (chartDeg4 S₁.chart).cubicH PowerSeries.C (secantA S₁ m m) (secantB S₁ m m) uvw.1 uvw.2.1 uvw.2.2 * omU) := by rw [← hLH2]; ring
    · have htanF : tanLineNonzeroMod7 Q₁ Q₂ = false := Bool.eq_false_iff.mpr htan
      have hu := (isUnit_BfactorPS_of_not_tanLineNonzero Q₁ Q₂ hne htanF m m).mul_val_inv
      have hsq : mCh2 * (isUnit_BfactorPS_of_not_tanLineNonzero Q₁ Q₂ hne htanF m m).unit⁻¹.1 = 1 := by
        dsimp only [mCh2, uvw]; rw [sq]; exact hu
      calc lSer2 * (mCh2 * (PowerSeries.C S₁.sign * (chartDeg4 S₁.chart).cubicH PowerSeries.C (secantA S₁ m m) (secantB S₁ m m) uvw.1 uvw.2.1 uvw.2.2 *
              (isUnit_BfactorPS_of_not_tanLineNonzero Q₁ Q₂ hne htanF m m).unit⁻¹.1 * omU))
          = lSer2 * ((mCh2 * (isUnit_BfactorPS_of_not_tanLineNonzero Q₁ Q₂ hne htanF m m).unit⁻¹.1) *
              (PowerSeries.C S₁.sign * (chartDeg4 S₁.chart).cubicH PowerSeries.C (secantA S₁ m m) (secantB S₁ m m) uvw.1 uvw.2.1 uvw.2.2 * omU)) := by ring
        _ = _ := by rw [hsq, one_mul]
  -- Also check `mCh2 ≠ 0` in `PowerSeries ℤ_[7]`!
  have hmCh2_ne : mCh2 ≠ 0 := by
    intro h0
    have hlin0 : uvw.2.1 - PowerSeries.C (S₁.paramV m) * uvw.1 = 0 := by
      dsimp only [mCh2] at h0; rw [sq] at h0; exact mul_self_eq_zero.mp h0
    -- If `mCh2 = 0` identically, then `v2 = v1 * u2` identically on `Q₂`, impossible since `c0, c1, c2` mod 7 cannot all vanish!
    have hc2 := congrArg (PowerSeries.coeff 2) hlin0
    rw [map_sub, PowerSeries.coeff_C_mul, map_zero] at hc2
    have hc1 := congrArg (PowerSeries.coeff 1) hlin0
    rw [map_sub, PowerSeries.coeff_C_mul, map_zero] at hc1
    have hc0 := congrArg (PowerSeries.coeff 0) hlin0
    rw [map_sub, PowerSeries.coeff_C_mul, map_zero] at hc0
    have hm0 := congrArg PadicInt.toZMod hc0
    have hm1 := congrArg PadicInt.toZMod hc1
    have hm2 := congrArg PadicInt.toZMod hc2
    rw [map_sub, map_mul, map_zero] at hm0 hm1 hm2
    rcases toModSer5_coords Q₂ with ⟨hx5, hy5, hz5⟩
    have hx0 : PadicInt.toZMod (PowerSeries.coeff 0 S₂.xPS) = (diskMod7Coords Q₂).1 := by
      rw [← toZMod_comp_toZModPow 5 (by norm_num)]
      change ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7) (toModSer5 (diskSpec Q₂).xPS).c0 = _; rw [hx5]; rfl
    have hy0 : PadicInt.toZMod (PowerSeries.coeff 0 S₂.yPS) = (diskMod7Coords Q₂).2.1 := by
      rw [← toZMod_comp_toZModPow 5 (by norm_num)]
      change ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7) (toModSer5 (diskSpec Q₂).yPS).c0 = _; rw [hy5]; rfl
    have hz0 : PadicInt.toZMod (PowerSeries.coeff 0 S₂.zPS) = (diskMod7Coords Q₂).2.2 := by
      rw [← toZMod_comp_toZModPow 5 (by norm_num)]
      change ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7) (toModSer5 (diskSpec Q₂).zPS).c0 = _; rw [hz5]; rfl
    have hx1 : PadicInt.toZMod (PowerSeries.coeff 1 S₂.xPS) = ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7) (diskX5 Q₂).c1 := by
      rw [← toZMod_comp_toZModPow 5 (by norm_num)]
      change ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7) (toModSer5 (diskSpec Q₂).xPS).c1 = _; rw [hx5]
    have hy1 : PadicInt.toZMod (PowerSeries.coeff 1 S₂.yPS) = ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7) (diskY5 Q₂).c1 := by
      rw [← toZMod_comp_toZModPow 5 (by norm_num)]
      change ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7) (toModSer5 (diskSpec Q₂).yPS).c1 = _; rw [hy5]
    have hz1 : PadicInt.toZMod (PowerSeries.coeff 1 S₂.zPS) = ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7) (diskZ5 Q₂).c1 := by
      rw [← toZMod_comp_toZModPow 5 (by norm_num)]
      change ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7) (toModSer5 (diskSpec Q₂).zPS).c1 = _; rw [hz5]
    have hx2 : PadicInt.toZMod (PowerSeries.coeff 2 S₂.xPS) = ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7) (diskX5 Q₂).c2 := by
      rw [← toZMod_comp_toZModPow 5 (by norm_num)]
      change ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7) (toModSer5 (diskSpec Q₂).xPS).c2 = _; rw [hx5]
    have hy2 : PadicInt.toZMod (PowerSeries.coeff 2 S₂.yPS) = ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7) (diskY5 Q₂).c2 := by
      rw [← toZMod_comp_toZModPow 5 (by norm_num)]
      change ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7) (toModSer5 (diskSpec Q₂).yPS).c2 = _; rw [hy5]
    have hz2 : PadicInt.toZMod (PowerSeries.coeff 2 S₂.zPS) = ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7) (diskZ5 Q₂).c2 := by
      rw [← toZMod_comp_toZModPow 5 (by norm_num)]
      change ZMod.castHom (show 7 ∣ 7 ^ 5 by decide) (ZMod 7) (toModSer5 (diskSpec Q₂).zPS).c2 = _; rw [hz5]
    have hv := toZMod_paramV Q₁ m
    have hcQ1 : (diskSpec Q₁).chart = match Q₁ with
      | .P1 => .chartYParamZ
      | .P6 => .chartXParamZ
      | _ => .chartXParamY := by cases Q₁ <;> rfl
    dsimp only [uvw, S₁] at hm0 hm1 hm2
    rw [hv, hcQ1] at hm0 hm1 hm2
    cases Q₁ <;>
      (simp only [toUVW, hx0, hy0, hz0, hx1, hy1, hz1, hx2, hy2, hz2] at hm0 hm1 hm2;
       cases Q₂ <;> first | exact absurd rfl hne | (revert hm0 hm1 hm2; decide))
  have hQ1_C : qfPoly (PowerSeries.C P.1) (PowerSeries.C P.2.1) (PowerSeries.C P.2.2) = 0 := by
    rw [← Stage2.map_qfPoly, hQP, map_zero]
  have hcompat2 :
      mSel * (match S₁.chart with
        | .chartXParamY => phiWXY_hom PowerSeries.C (PowerSeries.C P.1) (PowerSeries.C P.2.1) (PowerSeries.C P.2.2) S₂.xPS S₂.yPS S₂.zPS
        | .chartXParamZ => phiWZX_hom PowerSeries.C (PowerSeries.C P.1) (PowerSeries.C P.2.1) (PowerSeries.C P.2.2) S₂.xPS S₂.yPS S₂.zPS
        | .chartYParamZ => phiWYZ_hom PowerSeries.C (PowerSeries.C P.1) (PowerSeries.C P.2.1) (PowerSeries.C P.2.2) S₂.xPS S₂.yPS S₂.zPS) =
      mCh2 * (match minorChartMod7 Q₁ Q₂ with
        | 0 => phiWXY_hom PowerSeries.C (PowerSeries.C P.1) (PowerSeries.C P.2.1) (PowerSeries.C P.2.2) S₂.xPS S₂.yPS S₂.zPS
        | 1 => phiWYZ_hom PowerSeries.C (PowerSeries.C P.1) (PowerSeries.C P.2.1) (PowerSeries.C P.2.2) S₂.xPS S₂.yPS S₂.zPS
        | 2 => phiWZX_hom PowerSeries.C (PowerSeries.C P.1) (PowerSeries.C P.2.1) (PowerSeries.C P.2.2) S₂.xPS S₂.yPS S₂.zPS) := by
    have hpx := S₁.toUVW_param m
    have hmCh2_eq : mCh2 = match S₁.chart with
      | .chartXParamY => (PowerSeries.C P.1 * S₂.yPS - PowerSeries.C P.2.1 * S₂.xPS) ^ 2
      | .chartXParamZ => (PowerSeries.C P.2.2 * S₂.xPS - PowerSeries.C P.1 * S₂.zPS) ^ 2
      | .chartYParamZ => (PowerSeries.C P.2.1 * S₂.zPS - PowerSeries.C P.2.2 * S₂.yPS) ^ 2 := by
      cases hc : S₁.chart <;> simp only [hc] at hpx ⊢
      · have h1 : P.1 = 1 ∧ P.2.1 = S₁.paramV m := ⟨by simpa [P, toUVW, hc] using congrArg Prod.fst hpx,
          by simpa [P, toUVW, hc] using congrArg (fun t => t.2.1) hpx⟩
        simp [mCh2, uvw, toUVW, hc, h1.1, h1.2]
      · have h1 : P.1 = 1 ∧ P.2.2 = S₁.paramV m := ⟨by simpa [P, toUVW, hc] using congrArg Prod.fst hpx,
          by simpa [P, toUVW, hc] using congrArg (fun t => t.2.1) hpx⟩
        simp [mCh2, uvw, toUVW, hc, h1.1, h1.2]; ring
      · have h1 : P.2.1 = 1 ∧ P.2.2 = S₁.paramV m := ⟨by simpa [P, toUVW, hc] using congrArg Prod.fst hpx,
          by simpa [P, toUVW, hc] using congrArg (fun t => t.2.1) hpx⟩
        simp [mCh2, uvw, toUVW, hc, h1.1, h1.2]
    rw [hmCh2_eq]
    dsimp only [mSel]
    generalize minorChartMod7 Q₁ Q₂ = c
    cases hc1 : S₁.chart <;> fin_cases c
    · rfl
    · exact phiWXY_hom_compat_YZ PowerSeries.C hQ1_C S₂.qfPoly_PS
    · exact phiWXY_hom_compat_ZX PowerSeries.C hQ1_C S₂.qfPoly_PS
    · exact (phiWXY_hom_compat_ZX PowerSeries.C hQ1_C S₂.qfPoly_PS).symm
    · exact (phiWYZ_hom_compat_ZX PowerSeries.C hQ1_C S₂.qfPoly_PS).symm
    · rfl
    · exact (phiWXY_hom_compat_YZ PowerSeries.C hQ1_C S₂.qfPoly_PS).symm
    · rfl
    · exact phiWYZ_hom_compat_ZX PowerSeries.C hQ1_C S₂.qfPoly_PS
  have hA2 := hStepA_univ PowerSeries.C S₂.xPS S₂.yPS S₂.zPS
  apply mul_left_cancel₀ (mul_ne_zero hmSel_ne hmCh2_ne)
  calc (mSel * mCh2) * (rawQuot - (PowerSeries.C (holo 0) * S₂.xPS + PowerSeries.C (holo 1) * S₂.yPS + PowerSeries.C (holo 2) * S₂.zPS) * omU)
      = mSel * (mCh2 * rawQuot - (PowerSeries.C (holo 0) * S₂.xPS + PowerSeries.C (holo 1) * S₂.yPS + PowerSeries.C (holo 2) * S₂.zPS) * mCh2 * omU) := by ring
    _ = mSel * ((PowerSeries.C S₁.sign * (chartDeg4 S₁.chart).cubicH PowerSeries.C (secantA S₁ m m) (secantB S₁ m m) uvw.1 uvw.2.1 uvw.2.2 -
          (PowerSeries.C (holo 0) * S₂.xPS + PowerSeries.C (holo 1) * S₂.yPS + PowerSeries.C (holo 2) * S₂.zPS) * mCh2) * omU) := by rw [hraw_mul_B]; ring
    _ = mSel * (PowerSeries.C (S₁.sign * invDQP) *
          (match S₁.chart with
            | .chartXParamY => phiWXY_hom PowerSeries.C (PowerSeries.C P.1) (PowerSeries.C P.2.1) (PowerSeries.C P.2.2) S₂.xPS S₂.yPS S₂.zPS
            | .chartXParamZ => phiWZX_hom PowerSeries.C (PowerSeries.C P.1) (PowerSeries.C P.2.1) (PowerSeries.C P.2.2) S₂.xPS S₂.yPS S₂.zPS
            | .chartYParamZ => phiWYZ_hom PowerSeries.C (PowerSeries.C P.1) (PowerSeries.C P.2.1) (PowerSeries.C P.2.2) S₂.xPS S₂.yPS S₂.zPS) * omU) := by
          congr 1; congr 1; dsimp only [mCh2, uvw]; linear_combination hA2
    _ = (mSel * (match S₁.chart with
            | .chartXParamY => phiWXY_hom PowerSeries.C (PowerSeries.C P.1) (PowerSeries.C P.2.1) (PowerSeries.C P.2.2) S₂.xPS S₂.yPS S₂.zPS
            | .chartXParamZ => phiWZX_hom PowerSeries.C (PowerSeries.C P.1) (PowerSeries.C P.2.1) (PowerSeries.C P.2.2) S₂.xPS S₂.yPS S₂.zPS
            | .chartYParamZ => phiWYZ_hom PowerSeries.C (PowerSeries.C P.1) (PowerSeries.C P.2.1) (PowerSeries.C P.2.2) S₂.xPS S₂.yPS S₂.zPS)) *
          PowerSeries.C (S₁.sign * invDQP) * omU := by ring
    _ = mCh2 * (mSel * B_ev) := by rw [hcompat2, hmSel_mul_B]; ring
    _ = (mSel * mCh2) * B_ev := by ring

end BdmtvSplitCartan13.Stage4
