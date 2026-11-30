import Lib.GroupScheme.Tate.Evaluation
import Lib.GroupScheme.Raynaud.TameChartAction

/-! # Integral evaluation on the open p-adic unit polydisc -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField New New.Space New.Raynaud MvPowerSeries
open CartesianMonoidalCategory CartierTorsionTower MonoidalCategory
open scoped Classical

namespace Tate.Evaluation

variable {p : ℕ} [Fact p.Prime]

local notation "𝒟" => valRingCp p

private theorem coeff_bounded {ι : Type} (G : MvPowerSeries ι 𝒟) (a : ι →₀ ℕ) :
    ‖coeff a (G.map (valRingCp p).subtype)‖ ≤ 1 := by rw [coeff_map]; exact (coeff a G).property

/-- Convergent evaluation on the open unit polydisc with values in its
valuation ring. This also evaluates simultaneous tuples on a product chart. -/
def integralPolydiscEvaluation {ι : Type} [Finite ι] (x : ι → ℂ_[p]) (small : ∀ i, ‖x i‖ < 1) :
    MvPowerSeries ι 𝒟 →ₐ[𝒟] 𝒟 where
  toRingHom := by
    let f : MvPowerSeries ι 𝒟 →+* ℂ_[p] :=
      { toFun := fun F ↦ eval x (F.map (valRingCp p).subtype)
        map_add' := fun F G ↦ by rw [map_add,eval_add (coeff_bounded F) (coeff_bounded G) small]
        map_mul' := fun F G ↦ by rw [map_mul,eval_mul (coeff_bounded F) (coeff_bounded G) small]
        map_zero' := by rw [map_zero,eval_zero]
        map_one' := by rw [map_one,eval_one] }
    exact f.codRestrict (valRingCp p) fun F ↦ norm_eval_le_one (coeff_bounded F) small
  commutes' a := by
    apply Subtype.ext
    change eval x (((MvPowerSeries.C a : MvPowerSeries ι 𝒟)).map (valRingCp p).subtype) = (a : ℂ_[p])
    rw [MvPowerSeries.map_C,eval_C]
    rfl

/-- Every valuation-ring algebra evaluation is determined by its values on the parameters. -/
theorem integralPolydiscEvaluation_eq {ι : Type} [Finite ι]
    (e : MvPowerSeries ι 𝒟 →ₐ[𝒟] 𝒟) {x : ι → ℂ_[p]} (small : ∀ i, ‖x i‖ < 1)
    (coord : ∀ i, (e (MvPowerSeries.X i) : ℂ_[p]) = x i) :
    integralPolydiscEvaluation x small = e := by
  ext1 F
  apply Subtype.ext
  apply Tate.Evaluation.eval_eq_of_hasSum
  have radical (i : ι) : e (MvPowerSeries.X i) ∈ (Ideal.span {(p : 𝒟)}).radical := by
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) :
      0 < ‖(p : ℂ_[p])‖) (small i)
    refine ⟨n,Ideal.mem_span_singleton.mpr ((valRingCp.dvd_iff_norm_le _ _).mpr ?_)⟩
    simpa [coord] using hn.le
  have h := hasSum_of_integralEvaluation e.toRingHom radical F
  apply h.congr_fun
  intro d
  simp only [Tate.Evaluation.term,coeff_map]
  change _ = (e (MvPowerSeries.C (coeff d F)) : ℂ_[p]) * d.prod (fun i n ↦ (e (MvPowerSeries.X i) : ℂ_[p]) ^ n)
  simp_rw [coord]
  exact congrArg (fun a : 𝒟 ↦ (a : ℂ_[p]) * _) (e.commutes (coeff d F)).symm

end Tate.Evaluation
