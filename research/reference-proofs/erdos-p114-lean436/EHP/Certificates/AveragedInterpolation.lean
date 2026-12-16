module

public import EHP.Certificates.AveragedInterpolationEnclosures
public import EHP.FiniteInterpolationLowDerivative
public import EHP.FiniteCriticalCoefficientCriterion

@[expose] public section
noncomputable section
open Complex Polynomial Finset Set Metric MeasureTheory

namespace EHP.Certificates.AveragedInterpolationRow

private theorem validBlocks_sound (M j : ℕ) (ls : List ℕ)
    (h : validBlocks M j ls=true) : admissibleInterpolationBlocks M j ls := by
  induction ls generalizing j with
  | nil => trivial
  | cons l ls ih =>
    simp only [validBlocks,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,h.1.2,ih _ h.2⟩

private theorem tail_cast (w : AveragedInterpolationRow) (j : ℕ) :
    (w.tail j:ℝ)=higherCoefficientTail w.k j (w.H:ℝ) (fun i => (w.low i:ℝ)) := by
  simp [tail,higherCoefficientTail,←Nat.choose_eq_fast_choose]

/-- Angular averaging, followed by block interpolation and recovery at two
heights, bounds every coefficient needed for the critical-value test. -/
theorem coefficient_bounds (w : AveragedInterpolationRow) (n : ℕ) (hw : w.validBounds n)
    (F : ℂ[X]) (hF : F.Monic) (hc : IsCentered F) (hd : F.natDegree=n)
    (hδ : lineDeficit F≤4/5) :
    ∀ j, 0<j → j<n → ‖F.coeff j‖≤w.coeffBound n j := by
  let G := monicIteratedDerivative F w.k
  obtain ⟨ξ,hξ⟩ := exists_root_enumeration G
  obtain ⟨hcent,_,hS,h₂,hg⟩ := w.rootData n hw F hF hc hd ξ hξ hδ
  obtain ⟨θ,E,hsub,hvol,hcnt⟩ := w.parallel_counts n hw F hF hd ξ hξ hS hδ
  have hrow := hw
  obtain ⟨_,hk,hkn,_,hs,hH,hγ,_,_,_,hB,_,_,_,_,_,_,_,hblocks,hrec⟩ := hrow
  have hm : G.natDegree=n-w.k := by
    dsimp only [G]
    rw [monicIteratedDerivative_natDegree F hF w.k (by omega),hd]
  have hdisk := w.derivative_disk_bound n hw G (monicIteratedDerivative_monic F hF w.k (by omega))
    hm ξ hξ hcent hS h₂ (fun i hi => (hg i hi).1)
  have hT (i : ℕ) (hi : i≤F.natDegree-w.k) :
      ‖(polynomialHighPart F w.k).coeff (F.natDegree-i)‖≤w.high n i := by
    rw [hd] at hi ⊢
    exact (hg i hi).2
  have hlow := finite_low_coefficients_from_many_slices F w.k w.M (by omega) (by omega) θ
    w.s w.H ((w.γ:ℝ)*w.H) w.B (by exact_mod_cast hs.le)
    (mul_pos (by exact_mod_cast hγ) (by exact_mod_cast hH))
    (by exact_mod_cast hB) hdisk
    (fun i => (w.high n i:ℝ)) (fun j => (w.sliceBound n j:ℝ)) (fun j => (w.low j:ℝ))
    hT E hsub hvol hcnt (by
      intro j hj
      have ⟨hne,hsum,hok⟩ := hblocks (⟨j,hj⟩ : Fin w.k)
      change w.blocks j≠[] at hne
      change j+(w.blocks j).sum=w.k at hsum
      change validBlocks w.M j (w.blocks j)=true at hok
      rcases he : w.blocks j with _|⟨l,bs⟩
      · exact False.elim (hne he)
      · rw [he] at hsum hok
        refine ⟨l,bs,?_,validBlocks_sound _ _ _ hok,?_⟩
        · simpa only [List.sum_cons] using hsum
        · simp [sliceBound,he,hd,←Nat.choose_eq_fast_choose,Function.comp_def]
    ) (by
      intro j hj
      have hh := Rat.cast_le (K:=ℝ) |>.mpr (hrec (⟨j,by omega⟩ : Fin (w.k-1)))
      push_cast [tail_cast] at hh
      simpa only [Nat.cast_succ] using hh)
  intro j hj hjn
  by_cases hjk : j<w.k
  · have hh := hlow j hj hjk
    simpa only [coeffBound,ite_eq_left hjk,coeff_sub,polynomialHighPart_coeff F w.k j (by omega),
      ite_eq_right (by omega : ¬ w.k≤j),sub_zero] using hh
  · have hh := (hg (n-j) (by omega)).2
    rw [show n-(n-j)=j by omega,polynomialHighPart_coeff _ _ _ (by omega),ite_eq_left (by omega)] at hh
    simpa only [coeffBound,ite_eq_right hjk] using hh

/-- Soundness of a certificate using domination by the leading term of the
derivative. The conclusion applies uniformly to every centered polynomial
with the prescribed degree and critical-value diameter. -/
theorem line_deficit (w : AveragedInterpolationRow) (n : ℕ) (hw : w.validBounds n)
    (hdom : w.leadingDominates n) (hval : w.valueSumSmall n)
    (F : ℂ[X]) (hF : F.Monic) (hd : F.natDegree=n) (hc : IsCentered F)
    (hD : diam (criticalValues F)=2) : 4/5<lineDeficit F := by
  by_contra! hδ
  have hcoef := w.coefficient_bounds n hw F hF hc hd hδ
  have hn := hw.1
  obtain ⟨_,_,_,_,_,_,_,_,hr,_⟩ := hw
  unfold leadingDominates at hdom
  unfold valueSumSmall at hval
  have hdomR := Rat.cast_lt (K:=ℝ) |>.mpr hdom
  have hvalR := Rat.cast_lt (K:=ℝ) |>.mpr hval
  push_cast at hdomR hvalR
  apply (ne_of_lt (critical_value_diameter_of_coefficient_sums F n (by omega) hF hd _
    hcoef w.r (by exact_mod_cast hr) ?_ ?_)) hD
  · simpa only [Nat.cast_succ] using hdomR
  · simpa only [Nat.cast_succ] using hvalR

end EHP.Certificates.AveragedInterpolationRow
