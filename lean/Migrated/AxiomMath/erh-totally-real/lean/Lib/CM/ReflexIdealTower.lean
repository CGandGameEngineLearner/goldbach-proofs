import Lib.CM.ReflexIdeals
import Lib.CM.ReflexNormTower

/-! # The ideal formula for the geometric Frobenius comparison

The divisor of the norm of a finite idele agrees with the usual relative
norm of ideals. Consequently the reflex norm takes the relative norm of
each prime of the normal closure to the product of the marked prime norms
appearing in the Shimura–Taniyama factorization. -/

noncomputable section
open NumberField IsDedekindDomain FractionalIdeal
open scoped Classical nonZeroDivisors

namespace New.CMType
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]

/-- The relative norm on fractional ideals induced by the ordinary idele norm. -/
def relativeDivisorNorm (i : F →+* K) : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  (ideleDivisor K).liftOfSurjective (ideleDivisor_surjective K) ⟨
    (ideleDivisor F).comp (Units.map (finiteNormAlong i)), by
      intro a ha
      change a.map (finiteNormAlong i) ∈ (ideleDivisor F).ker
      rw [ideleDivisor_ker] at ha ⊢
      let _ := i.toAlgebra
      exact mem_idelesUnitOff.mpr fun w _ ↦ v_adeleNorm_eq_one ha w⟩

theorem relativeDivisorNorm_divisor (i : F →+* K) (a : (𝔸f K)ˣ) :
    relativeDivisorNorm i (ideleDivisor K a) = ideleDivisor F (a.map (finiteNormAlong i)) :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

private theorem principal_mk0 (β : 𝓞 K) (hβ : β ≠ 0) {I : (Ideal (𝓞 K))⁰}
    (h : I.val = Ideal.span {β}) :
    FractionalIdeal.mk0 K I = toPrincipalIdeal _ _ (Units.mk0 (β : K) (by exact_mod_cast hβ)) := by
  apply Units.ext
  rw [FractionalIdeal.coe_mk0, h, coeIdeal_span_singleton]
  rfl

theorem relativeDivisorNorm_principal (i : F →+* K) (t : Kˣ) :
    relativeDivisorNorm i (toPrincipalIdeal _ _ t) = toPrincipalIdeal _ _ (t.map (fieldNormAlong i)) := by
  rw [← ideleDivisor_principal, relativeDivisorNorm_divisor]
  have he : (principalIdele t).map (finiteNormAlong i) = principalIdele (t.map (fieldNormAlong i)) :=
    Units.ext (finiteNormAlong_diagonal i _)
  rw [he, ideleDivisor_principal]

/-- On every integral ideal the idelic construction agrees with the algebraic ideal norm.
The class number clears the ideal class, and prime exponents cancel that power. -/
theorem relativeDivisorNorm_integral (i : F →+* K) (I : (Ideal (𝓞 K))⁰) :
    (relativeDivisorNorm i (FractionalIdeal.mk0 K I)).val =
      (idealNormAlong i I.val : FractionalIdeal (𝓞 F)⁰ F) := by
  let _ := i.toAlgebra
  let J : (Ideal (𝓞 F))⁰ := ⟨idealNormAlong i I.val, mem_nonZeroDivisors_of_ne_zero
    (fun hz ↦ (nonZeroDivisors.coe_ne_zero I) ((Ideal.relNorm_eq_bot_iff (R := 𝓞 F)).mp hz))⟩
  let h := classNumber K
  have hc : (I ^ h).val.IsPrincipal := (ClassGroup.mk0_eq_one_iff (I ^ h).prop).mp (by
    rw [map_pow]; exact pow_card_eq_one)
  obtain ⟨β,hβ⟩ := hc
  have hb : β ≠ 0 := fun hz ↦ (nonZeroDivisors.coe_ne_zero (I ^ h)) (by simpa [hz] using hβ)
  have hj : (J ^ h).val = Ideal.span {intNormAlong i β} := by
    change idealNormAlong i I.val ^ h = _
    rw [← map_pow, show I.val ^ h = Ideal.span {β} from hβ, idealNormAlong_principal]
  have hn : intNormAlong i β ≠ 0 := fun hz ↦ (nonZeroDivisors.coe_ne_zero (J ^ h)) (by simpa [hz] using hj)
  have he : relativeDivisorNorm i (FractionalIdeal.mk0 K I) ^ h = FractionalIdeal.mk0 F J ^ h := by
    rw [← map_pow, ← map_pow, ← map_pow, principal_mk0 β hb hβ, principal_mk0 _ hn hj,
      relativeDivisorNorm_principal]
    congr 1
    exact Units.ext (intNormAlong_coe i β).symm
  suffices hh : relativeDivisorNorm i (FractionalIdeal.mk0 K I) = FractionalIdeal.mk0 F J by
    rw [hh, FractionalIdeal.coe_mk0]
  apply fractionalIdeal_count_ext
  intro w
  have hw := congrArg (fun A : (FractionalIdeal (𝓞 F)⁰ F)ˣ ↦ count F w A.val) he
  simp only [Units.val_pow_eq_pow_val, count_pow] at hw
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (classNumber_ne_zero K)) hw

variable (E : Type) [Field E] [CMType E] (baseEmb : E →ₐ[ℚ] galoisClosureC E)
local notation "L" => galoisClosureC E
local notation "R" => reflexField E

/-- The ideal of a good Frobenius on the splitting field side and the
reflex norm at the reflex field agree on every nonzero integral ideal. -/
theorem reflexIdealNorm_relativeNorm (I : (Ideal (𝓞 L))⁰) :
    (reflexIdealNorm E baseEmb (relativeDivisorNorm (algebraMap R L) (FractionalIdeal.mk0 L I))).val =
      (splittingIdealNorm E I.val : FractionalIdeal (𝓞 E)⁰ E) := by
  obtain ⟨a,ha⟩ := ideleDivisor_surjective L (FractionalIdeal.mk0 L I)
  rw [← ha, relativeDivisorNorm_divisor, reflexIdealNorm_divisor]
  have he : (a.map (finiteNormAlong (algebraMap R L))).map (reflexFiniteNorm E baseEmb) =
      ∏ v : InfinitePlace E, a.map (finiteNormAlong (normalMark E v)) := by
    apply Units.ext
    simpa [finiteNormAlong, toAlgebra_algebraMap, splittingFiniteNorm, MonoidHom.finsetProd_apply] using reflexFiniteNorm_adeleNorm E baseEmb a.val
  rw [he, map_prod, splittingIdealNorm, MonoidHom.finsetProd_apply]
  change Units.coeHom _ _ = FractionalIdeal.coeIdealHom _ E _
  rw [map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro v _
  rw [← relativeDivisorNorm_divisor, ha]
  exact relativeDivisorNorm_integral _ I

end New.CMType
