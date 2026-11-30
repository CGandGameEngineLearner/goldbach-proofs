import New.Congruences.BrumerStark.HilbertCentralHecke
import Lib.ClassField.Global.AlbertBrauerHasseNoether

/-! # Central scalars on the normalized Hilbert vector

A real scalar changes the weight factor by the sign of the product of
the scalar entries to the parallel weight. At finite places, an open
subgroup containing positive principal ideles and almost every prime
uniformizer is the entire group of finite ideles.
-/

noncomputable section

open New New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField Matrix Filter UpperHalfPlane
open scoped Classical Topology

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F]

/-- Good prime ideles generate every finite quotient of the narrow idele
class group even after omitting finitely many primes. -/
theorem hilbert_idele_subgroup_eq_top {W : Subgroup (𝔸f F)ˣ} (ho : W.IsOpen)
    (hp : ∀ r : Fˣ, IsTotallyPositive r.val → principalIdele r ∈ W)
    (hgood : ∀ᶠ w : FinPlace F in cofinite, hilbertPrimeIdele w ∈ W) : W = ⊤ := by
  have : W.FiniteIndex := finiteIndex_idele_subgroup_of_isOpen W ho hp
  let Q := Additive ((𝔸f F)ˣ ⧸ W)
  let : Fintype Q := Fintype.ofFinite _
  apply top_unique
  intro t _
  apply (QuotientGroup.eq_one_iff t).mp
  change Additive.ofMul (QuotientGroup.mk (s := W) t) = (0 : Q)
  apply AddChar.forall_apply_eq_zero.mp
  intro χ
  by_contra hχ
  have hne : χ ≠ 0 := by rintro rfl; exact hχ rfl
  obtain ⟨m, hmean⟩ := exists_hasPrimeDensity_addChar_uniformizer ho hp χ
  have hle := (hasPrimeDensity_const (K := F) 1).re_le_re hmean
  have h : (1 : ℝ) ≤ -(m : ℝ) := by
    simpa [hne] using hle (hgood.mono fun w hw _ ↦ by
      change (1 : ℂ).re ≤ (χ (Additive.ofMul (QuotientGroup.mk (s := W) (hilbertPrimeIdele w)))).re
      rw [(QuotientGroup.eq_one_iff _).mpr hw]
      simp)
  linarith [Nat.cast_nonneg (α := ℝ) m]

variable [IsTotallyReal F] {K : Type*} [NormedField K] {ι : K →+* ℂ}
  {p k : ℕ} {N : Ideal (𝓞 F)} {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "GL₂" => GL (Fin 2)
local notation "sc" => GeneralLinearGroup.scalar (Fin 2)

private theorem scalar_formulas (b : ℝˣ) (x : GL₂ ℝ) :
    ((x * sc b).det.val = x.det.val * b.val^2) ∧
    denom (x * sc b) Complex.I = b.val * denom x Complex.I ∧
    num (x * sc b) Complex.I / denom (x * sc b) Complex.I = num x Complex.I / denom x Complex.I := by
  have hd : denom (x * sc b) Complex.I = b.val * denom x Complex.I := by
    simp [denom, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hn : num (x * sc b) Complex.I = b.val * num x Complex.I := by
    simp [num, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  refine ⟨?_, hd, ?_⟩
  · simp [GeneralLinearGroup.val_det_apply]
  · rw [hd, hn, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr b.ne_zero)]

/-- On every sign component the archimedean center acts by the sign
of its norm to the parallel weight. -/
theorem hilbertFullGroupValue_real_scalar (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (b : V → ℝˣ) (x : V → GL₂ ℝ) (g : GL₂ (𝔸f F)) :
    hilbertFullGroupValue H hN (fun v ↦ x v * sc (b v)) g =
      (((|∏ v, (b v).val| / ∏ v, (b v).val : ℝ) : ℂ)^k) * hilbertFullGroupValue H hN x g := by
  obtain ⟨γ,hγ⟩ := hilbert_exists_positive_translate x
  let X := hilbertRealTranslate γ x
  let g' := GeneralLinearGroup.map (algebraMap F (𝔸f F)) γ * g
  have hshift : (fun v ↦ GeneralLinearGroup.map (realEmb F v) γ * (x v * sc (b v))) =
      fun v ↦ X v * sc (b v) := funext fun _ ↦ (mul_assoc ..).symm
  have hpos (v : V) : 0 < ((X v * sc (b v)).det).val := by
    rw [(scalar_formulas (b v) (X v)).1]
    exact mul_pos (hγ v) (sq_pos_of_ne_zero (b v).ne_zero)
  rw [← hilbertFullGroupValue_rational H hN γ (fun v ↦ x v * sc (b v)) g,
    ← hilbertFullGroupValue_rational H hN γ x g, hshift]
  change hilbertFullGroupValue H hN (fun v ↦ X v * sc (b v)) g' = _ * hilbertFullGroupValue H hN X g'
  rw [hilbertFullGroupValue_positive H hN _ hpos, hilbertFullGroupValue_positive H hN _ hγ]
  let B := ∏ v, (b v).val
  let D := (∏ v, (X v).det.val) * finIdeleAbs g'.det
  have hD : 0 ≤ D := mul_nonneg (Finset.prod_nonneg fun v _ ↦ (hγ v).le) ideleAbs_pos.le
  have hM : ((∏ v, ((X v * sc (b v)).det).val) * finIdeleAbs g'.det) ^ ((k : ℝ)/2) =
      D^((k : ℝ)/2) * |B|^k := by
    have hdet := Finset.prod_congr (s₁ := Finset.univ) rfl (fun v _ ↦ (scalar_formulas (b v) (X v)).1)
    rw [hdet, Finset.prod_mul_distrib, Finset.prod_pow, mul_right_comm]
    change (D * B^2)^((k : ℝ)/2) = D^((k : ℝ)/2) * |B|^k
    rw [Real.mul_rpow hD (sq_nonneg _), ← sq_abs B, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat, show 2 * ((k : ℝ)/2) = k by ring,
      Real.rpow_natCast]
  have hp := funext fun v ↦ (scalar_formulas (b v) (X v)).2.2
  have hd : (∏ v, denom (X v * sc (b v)) Complex.I) = (B : ℂ) * ∏ v, denom (X v) Complex.I := by
    rw [Finset.prod_congr (s₁ := Finset.univ) rfl (fun v _ ↦ (scalar_formulas (b v) (X v)).2.1),
      Finset.prod_mul_distrib, Complex.ofReal_prod]
  change ((((∏ v, (X v * sc (b v)).det.val) * finIdeleAbs g'.det) ^ ((k : ℝ)/2) : ℝ) : ℂ) *
    (∏ v, denom (X v * sc (b v)) Complex.I) ^ (-(k : ℤ)) *
    hilbertOrdinaryAdelicForm H hN g' (fun v ↦ num (X v * sc (b v)) Complex.I / denom (X v * sc (b v)) Complex.I) =
    ((|B| / B : ℝ) : ℂ)^k * (((D^((k : ℝ)/2) : ℝ) : ℂ) * (∏ v, denom (X v) Complex.I) ^ (-(k : ℤ)) *
      hilbertOrdinaryAdelicForm H hN g' (fun v ↦ num (X v) Complex.I / denom (X v) Complex.I))
  rw [hp, hd, hM]
  simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow,
    _root_.zpow_neg, zpow_natCast, div_eq_mul_inv]
  ring

/-- The full diagonal principal scalar fixes the normalized vector on the right. -/
theorem hilbertFullGroupValue_principal_scalar (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (r : Fˣ) (X : V → GL₂ ℝ) (g : GL₂ (𝔸f F)) :
    hilbertFullGroupValue H hN (fun v ↦ X v * sc (Units.map (realEmb F v).toMonoidHom r))
      (g * sc (principalIdele r)) = hilbertFullGroupValue H hN X g := by
  have h := hilbertFullGroupValue_rational H hN (sc r) X g
  change hilbertFullGroupValue H hN (fun v ↦ GeneralLinearGroup.map (realEmb F v) (sc r) * X v)
    (GeneralLinearGroup.map (algebraMap F (𝔸f F)) (sc r) * g) = _ at h
  simp only [GeneralLinearGroup.map_scalar, GeneralLinearGroup.scalar_commute] at h
  exact h

end ERH.DKRibet
