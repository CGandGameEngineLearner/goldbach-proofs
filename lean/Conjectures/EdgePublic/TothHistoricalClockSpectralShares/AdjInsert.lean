import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.AdjMass

noncomputable section
namespace HC10.Adj
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology Finset Air495
open scoped Classical ENNReal
variable {d l m : ℕ} {β : ℝ} {q : E d l × ℝ → Fin m}
variable {f g : Air495.Y → ℝ}

lemma restrict_eq {A : Type} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
    (q : A → Fin m) (j : Fin m) (h : A → Prop) (hh : ∀ᵐ x ∂ν, h x) :
    ∀ᵐ x ∂atom ν q j, h x := by
  unfold atom
  split
  · exact hh
  · exact Measure.ae_smul_measure (ae_restrict_of_ae hh) _

lemma comp_eq (hb : 0 < β) (w : Z d l) (hw : valid w)
    (q : E d l × ℝ → Fin m) (j : Fin m) (hj : block q w j = [])
    (f : Air495.Y → ℝ) [IsProbabilityMeasure (Air495.mark d l β)] :
    (∫ y, liftF f (Function.update (block q w) j [y]) ∂atom (Air495.mark d l β) q j) =
      ∫ y, f (score (y::w)) ∂atom (Air495.mark d l β) q j := by
  apply integral_congr_ae
  filter_upwards [restrict_eq (Air495.mark d l β) q j _ (palmValidCons d l hb hw)] with y hy
  exact congrArg f (scorePerm (y::w) _ ((flat_insert _ j hj y).trans
    (List.Perm.cons y (flat_perm q w))).symm hy).symm

lemma insert_cell (hd : 3 ≤ d) (hb : 0 < β) (q : E d l × ℝ → Fin m) (j : Fin m)
    (bf : ∀ y, |f y| ≤ 1) (w : Z d l) (hw : valid w) :
    let ν := Air495.mark d l β
    let D := vol d l β
    let v := mass ν D q j
    |up (cells ν D q) [] (liftF f) j (block q w) -
       v*(∫ y, f (score (y::w)) ∂atom ν q j)| ≤
      2*v^2 + 2*v*mark [] j (block q w) := by
  intro ν D v
  let _ : IsProbabilityMeasure ν := markProb d l hd hb
  have hp := markVolPos d l hd hb
  have hv : 0 ≤ v := mass_nonneg ν D q hp j
  by_cases hj : block q w j = []
  · rw [← comp_eq hb w hw q j hj f]
    have hm : Measurable (fun x => liftF f (Function.update (block q w) j x)) :=
      (lift_meas d l m f).comp (by fun_prop)
    have h := cell_approx (atom ν q j) hv hm (fun _ => bf _)
    rw [show mark [] j (block q w) = 0 by simp [mark,flag,hj],mul_zero,add_zero]
    simp only [up,av,mark,Function.update_self]
    exact h
  · have h₁ := up_le (cells ν D q) empty_meas
      (F:=liftF f) (fun _ => bf _) j (block q w)
    have h₂ : |∫ y, f (score (y::w)) ∂atom ν q j| ≤ 1 := by
      simpa using norm_integral_le_of_norm_le_const (μ:=atom ν q j)
        (f:=fun y => f (score (y::w))) (C:=1) (ae_of_all _ fun y => by simpa using bf _)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hv,mark,flag,ite_eq_right hj,mul_one]
    have h₃ : occ (cells ν D q) [] j ≤ v := (occ_mass ν D q hp j).1
    nlinarith only [h₁,h₃,mul_le_of_le_one_right hv h₂,sq_nonneg v]

end HC10.Adj
end
