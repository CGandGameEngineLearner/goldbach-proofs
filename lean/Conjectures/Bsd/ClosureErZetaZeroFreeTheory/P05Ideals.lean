import Mathlib
import Conjectures.Bsd.ClosureExportErUpperMegaB
import Conjectures.Bsd.ClosureErZetaZeroFreeTheory.P03Hartley

/-!
Ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
OAI/NumberTheory/RankCircuits/Analytic/Zeta/Ideals
Adapted to the definitions exported by ClosureExportErUpperMegaB.
-/

noncomputable section

/-! The discrete coordinate in the theta-integral, nonzero fractional ideals. -/

namespace Conjectures.Bsd.ErUpperMegaB.Zeta

open NumberField Module Real
open scoped nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]


variable {K}


lemma absNorm_pos (J : FI K) : 0 < (FractionalIdeal.absNorm J.val : ℝ) :=
  Rat.cast_pos.mpr (lt_of_le_of_ne' (FractionalIdeal.absNorm_nonneg _)
    (fun h ↦ J.ne_zero (FractionalIdeal.absNorm_eq_zero_iff.mp h)))

lemma mass_mul (J I : FI K) : mass K (J * I) = mass K J + mass K I := by
  rw [mass, Units.val_mul, map_mul, Rat.cast_mul,
    log_mul (absNorm_pos J).ne' (absNorm_pos I).ne']
  rfl

lemma mass_inv (J : FI K) : mass K J⁻¹ = -mass K J := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mass_mul, inv_mul_cancel, mass, Units.val_one, map_one, Rat.cast_one, log_one]

lemma dual_dual (J : FI K) : dual K (dual K J) = J :=
  Units.ext (FractionalIdeal.dual_dual ..)

lemma dual_mul (J I : FI K) : dual K (J * I) = dual K J * I⁻¹ := by
  apply Units.ext
  simp only [dual, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [FractionalIdeal.dual_eq_mul_inv _ _ (J.val * I.val),
    FractionalIdeal.dual_eq_mul_inv _ _ J.val, mul_inv, ← mul_assoc]

lemma mass_dual (J : FI K) :
    mass K (dual K J) = -(finrank ℚ K * rdLog K) - mass K J := by
  have hd : (dual K (1 : FI K))⁻¹.val = ↑(differentIdeal ℤ (𝓞 K)) :=
    (coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)).symm
  have h : mass K ((dual K (1 : FI K))⁻¹) = finrank ℚ K * rdLog K := by
    rw [mass, hd, FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal K]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, ← exp_rdLog, log_exp]
  rw [mass_inv] at h
  have d := dual_mul 1 J
  rw [one_mul] at d
  rw [d, mass_mul, mass_inv, ← h]
  ring

omit [NumberField K] in
lemma norm_place_pos (w : InfinitePlace K) (x : Kˣ) : 0 < w x :=
  w.val.pos x.ne_zero

lemma mass_prin (x : Kˣ) :
    mass K (prin K x) = ∑ w, w.mult * archLog K x w := by
  change log ↑(FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K))) = _
  rw [FractionalIdeal.absNorm_span_singleton, ← InfinitePlace.prod_eq_abs_norm,
    log_prod (fun w _ ↦ (pow_pos (norm_place_pos w x) _).ne')]
  simp_rw [log_pow]
  rfl

lemma prin_le (x : Kˣ) (J : FI K) : prin K x ≤ J ↔ (x : K) ∈ J.val :=
  FractionalIdeal.spanSingleton_le_iff_mem

lemma one_le_div (J I : FI K) : 1 ≤ J / I ↔ I ≤ J := by
  change (1 : FractionalIdeal (𝓞 K)⁰ K) ≤ (J / I).val ↔ I.val ≤ J.val
  rw [Units.val_div_eq_div_val, FractionalIdeal.le_div_iff_mul_le I.ne_zero, one_mul]

lemma one_le_inv (J : FI K) : 1 ≤ J⁻¹ ↔ J ≤ 1 := by rw [← one_div, one_le_div]

/-- Identify one-le FI with nonzero integral ideals. -/
def entire : II K ≃ {J : FI K // 1 ≤ J} :=
  Equiv.ofBijective (fun I ↦ ⟨(fromII K I)⁻¹, (one_le_inv _).mpr FractionalIdeal.coeIdeal_le_one⟩)
    (by
      constructor
      · intro I J h
        exact Subtype.ext (FractionalIdeal.coeIdeal_injective (K := K)
          (congrArg Units.val (inv_inj.mp (congrArg Subtype.val h))))
      · rintro ⟨J,hJ⟩
        have h : J⁻¹ ≤ 1 := (one_le_inv _).mp (by rwa [inv_inv])
        obtain ⟨I,hI⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp h
        have hn : I ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mp (hI.symm ▸ J⁻¹.ne_zero)
        exact ⟨⟨I,mem_nonZeroDivisors_of_ne_zero hn⟩,
          Subtype.ext (inv_eq_iff_eq_inv.mpr (Units.ext hI))⟩)

lemma entire_mass (I : II K) : mass K (entire I).val = -log (Ideal.absNorm I.val) := by
  change mass K (fromII K I)⁻¹ = _
  rw [mass_inv]
  change -log ↑(FractionalIdeal.absNorm (I.val : FractionalIdeal (𝓞 K)⁰ K)) = _
  rw [FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]


def latBasis (J : FI K) : Basis (Arch K) ℤ (Node K J) :=
  (fractionalIdealBasis K J.val).reindex (HR.archIdx (basisOfFractionalIdeal K J))

lemma countable_field (K : Type*) [Field K] [NumberField K] : Countable K :=
  (integralBasis K).equivFun.injective.countable

lemma countable_fi (K : Type*) [Field K] [NumberField K] : Countable (FI K) := by
  have := countable_field K
  let f (J : FI K) (i) := ((latBasis J) i).val
  have mono (J I) (h : f J = f I) : J ≤ I := by
    intro x hx
    let z : Node K J := ⟨x,hx⟩
    let a := (latBasis J).repr z
    have e : (∑ i, a i • f J i) = x := by
      simpa [f, a, z, -Basis.sum_repr] using congrArg Subtype.val ((latBasis J).sum_repr z)
    rw [← e, h]
    exact I.val.val.sum_mem (fun i _ ↦ zsmul_mem ((latBasis I) i).property _)
  exact Function.Injective.countable (f := f) fun _ _ h ↦ le_antisymm (mono _ _ h) (mono _ _ h.symm)

lemma countable_ii (K : Type*) [Field K] [NumberField K] : Countable (II K) := by
  have := countable_fi K
  exact entire.injective.countable

end Conjectures.Bsd.ErUpperMegaB.Zeta
