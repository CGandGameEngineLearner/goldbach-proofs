import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.SChoose
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PPhys

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783

variable {d l r m k p : ℕ}
open Hide801
variable {β δ I : ℝ} {W : Type} [MeasurableSpace W]
  {ρ : Measure W} [IsProbabilityMeasure ρ] {g : W → ℝ} {D : E d l → ℝ}
  {S : W → Perm (X d l)} {F : Perm (X d l) → ℝ}

lemma one_half (hs : Law β ρ S) (hg : TestBound g) (hD : Prob D)
    (hsh : Shift ρ S g D δ) (hf : ∀ σ, |F σ| ≤ 2) :
    |weigh ρ S g F - weigh ρ S g (halfPhys D 1 F)| ≤ δ := by
  let G (σ) := F σ / 2
  have hG (σ) : |G σ| ≤ 1 := by
    rw [show G σ = F σ / 2 from rfl,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hf σ]
  let J (σ : Perm (X d l)) := ∑ i, D i * G (σ * step d l i)
  have hJ : ∀ σ, |J σ| ≤ 1 := mix_bound hD.1 hD.2 hG
  have he : (fun σ => F σ - halfPhys D 1 F σ) = (fun σ => G σ - J σ) := by
    funext σ
    rw [halfPhys_succ,halfPhys_zero,phys_one]
    unfold J G
    simp_rw [← mul_div_assoc]
    rw [← sum_div]
    ring
  have hh : weigh ρ S g (fun σ => F σ - halfPhys D 1 F σ) =
      weigh ρ S g F - weigh ρ S g (halfPhys D 1 F) := by
    simp only [weigh,mul_sub]
    exact integral_sub (weigh_int hs hg hf) (weigh_int hs hg (halfPhys_le hD hf 1))
  rw [← hh,he,weigh_sub hs hg hG hJ]
  exact hsh G hG

lemma many_half (hs : Law β ρ S) (hg : TestBound g) (hD : Prob D)
    (hsh : Shift ρ S g D δ) (hf : ∀ σ, |F σ| ≤ 2) (h : ℕ) :
    |weigh ρ S g F - weigh ρ S g (halfPhys D h F)| ≤ h*δ := by
  induction h with
  | zero => simp [halfPhys_zero]
  | succ h ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    refine (abs_sub_le _ _ _).trans (add_le_add ih ?_)
    rw [show halfPhys D (h+1) F = halfPhys D 1 (halfPhys D h F) by
      funext σ;rw [halfPhys_succ,halfPhys_succ D 0,halfPhys_zero]]
    exact one_half hs hg hD hsh (halfPhys_le hD hf h)

lemma errBound {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ} (hf : ∀ x y, |f x y| ≤ 1)
    (hI : |I| ≤ 1) (v : Fin r → X d l) (s : ℕ) (a b : Fin m → Fin r)
    (τ : Perm (Fin m)) (σ : Perm (X d l)) :
    |err v s a b τ f I σ| ≤ 2 := by
  simpa only [obs,one_mul] using
    (obs_le (root:=v) (s:=s) (a:=a) (b:=b) (τ:=τ) (g:=fun _ => 1)
      hf hI (by simp) σ)

lemma diff_cut {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ} (hf : ∀ x y, |f x y| ≤ 1)
    (hI : |I| ≤ 1) (v : Fin r → X d l) (c a : ℕ) (u w : Fin m → Fin r)
    (τ : Perm (Fin m)) (hs : Law β ρ S) (hg : TestBound g) :
    |weigh ρ S g (err v c u w τ f I) - weigh ρ S g (err v a u w τ f I)| ≤
      8 * avg d l β (med v (min c a) (c+a)) := by
  let R := med v (min c a) (c+a)
  let T (j : ℕ) := err v j u w τ f I
  have hd (j : ℕ) (hj : min c a ≤ j) (hj' : j ≤ c+a) (σ) :
      |T j σ - T (min c a) σ| ≤ 4 * R σ := by
    simpa only [obs,one_mul] using obs_diff (root:=v) (a:=u) (b:=w) (τ:=τ)
      (g:=fun _ => 1) hf hI (by simp) hj hj' σ
  have he (σ) : |T c σ - T a σ| ≤ 8 * R σ := by
    rw [show (8:ℝ) = 4+4 by norm_num,add_mul]
    refine (abs_sub_le _ _ _).trans (add_le_add (hd c (min_le_left _ _) (by omega) σ) ?_)
    rw [abs_sub_comm]
    exact hd a (min_le_right _ _) (by omega) σ
  unfold weigh
  rw [← integral_sub (weigh_int hs hg (errBound hf hI v c u w τ))
    (weigh_int hs hg (errBound hf hI v a u w τ)),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((med_int hs v (min c a) (c+a)).const_mul (8:ℝ))
    (ae_of_all _ fun y => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs,← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg.2 y)).trans (he _)
  rw [integral_const_mul,(hs (med v (min c a) (c+a))).2]

end
end Mask847
