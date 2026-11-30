import New.Colmez.LocalWeilUnipotent

/-!
# The diagonal subgroup of `SL₂` in the Weil representation of `GL₂`, in coordinates

For `m(a) = diag(a, a⁻¹)`:

* finite place (`WeilDatum.simRepGL_sl2M_apply`):
  `r(m(a)) Φ(x, u) = χ(a) |a|^m Φ(a x, u)`;
* real place (`RealWeilDatum.simRepGL_sl2M_apply`): `r(m(a)) Φ(x, u) = a^m Φ(a x, u)`, for `u` of
  either sign.

Yuan–Zhang §6.1 (YZZ §2.1.3): `r(m(a)) φ(x, u) = χ_V(a) |a|^{dim V / 2} φ(a x, u)`.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField Matrix Complex

namespace WeilDatum

variable {K : Type*} [Field K] [NumberField K] {w : FinPlace K} {n : Type*} [Fintype n]
  (D : WeilDatum K w n)

/-- **`r(m(a)) Φ(x, u) = χ(a) |a|^m Φ(a x, u)`** at a finite place. -/
theorem simRepGL_sl2M_apply (a : (LocField w)ˣ) (Φ : simSpace K w n)
    (p : (n → LocField w) × (LocField w)ˣ) :
    (D.simRepGL (SpecialLinearGroup.toGL (sl2M a)) Φ : (n → LocField w) × (LocField w)ˣ → ℂ) p =
      D.chiC a * modC (K := K) a ^ D.m *
        (Φ : (n → LocField w) × (LocField w)ˣ → ℂ) (fun i ↦ (a : LocField w) * p.1 i, p.2) := by
  rw [simRepGL_toGL]
  change ((D.scale p.2).weilRep (sl2M a) (simSlice Φ p.2) : (n → LocField w) → ℂ) p.1 = _
  rw [weilRep_sl2M, scale_rM]
  rfl

end WeilDatum

namespace RealWeilDatum

variable {ι : Type*} [Fintype ι] (D : RealWeilDatum ι)

/-- **`r(m(a)) Φ(x, u) = a^m Φ(a x, u)`** at a real place, for `u` of either sign. -/
theorem simRepGL_sl2M_apply (a : ℝˣ) (Φ : D.simSpace) (p : (ι → ℝ) × ℝˣ) :
    (D.simRepGL (SpecialLinearGroup.toGL (sl2M a)) Φ : (ι → ℝ) × ℝˣ → ℂ) p =
      (((a : ℝ) : ℂ)) ^ D.m * (Φ : (ι → ℝ) × ℝˣ → ℂ) (fun i ↦ (a : ℝ) * p.1 i, p.2) := by
  rw [simRepGL_toGL]
  obtain ⟨x, u⟩ := p
  set t : ℝ := ((absU u : ℝˣ) : ℝ) with ht
  have htpos : 0 < t := absU_pos u
  change (D.realScaleRep u (sl2M a) (D.slice Φ u) : (ι → ℝ) → ℂ) x = _
  have h1 : D.realScaleRep u (sl2M a) =
      D.rDil t htpos * D.rM a * D.rDil t⁻¹ (inv_pos.2 htpos) := by
    change D.rDil t htpos * D.weilRep (sl2ConjD (sgnU u) (sl2M a)) * D.rDil t⁻¹ _ = _
    rw [sl2ConjD_sl2M, weilRep_sl2M]
  rw [h1]
  change (((a : ℝ) : ℂ)) ^ D.m * (Φ : (ι → ℝ) × ℝˣ → ℂ)
    ((fun i ↦ Real.sqrt t⁻¹ * ((a : ℝ) * (Real.sqrt t * x i))), u) = _
  have hx : (fun i ↦ Real.sqrt t⁻¹ * ((a : ℝ) * (Real.sqrt t * x i))) =
      fun i ↦ (a : ℝ) * x i := by
    funext i
    have h2 : Real.sqrt t⁻¹ * Real.sqrt t = 1 := by
      rw [← Real.sqrt_mul (inv_pos.2 htpos).le, inv_mul_cancel₀ htpos.ne', Real.sqrt_one]
    linear_combination ((a : ℝ) * x i) * h2
  rw [hx]

end RealWeilDatum

end ERH.Colmez
