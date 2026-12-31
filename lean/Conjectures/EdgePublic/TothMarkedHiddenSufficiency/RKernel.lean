import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.RSafe

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783 CyclicFourierFejer

variable {d l r m k p : ℕ}

variable {T : Fin k → X d l}

lemma lift_embed (hT : Function.Injective T) (ι : Fin p ↪ Fin k) (ρ : Perm (Fin p)) :
    liftPerm T hT (embedPerm ι ρ) = liftPerm (T ∘ ι) (hT.comp ι.injective) ρ := by
  apply Equiv.ext
  intro x
  by_cases h : ∃ i, T i = x
  · obtain ⟨i,rfl⟩ := h
    rw [liftPerm_apply_mem]
    by_cases hi : ∃ j, ι j = i
    · obtain ⟨j,rfl⟩ := hi
      rw [embedPerm_apply_mem]
      exact (liftPerm_apply_mem (hT.comp ι.injective) ρ j).symm
    push Not at hi
    rw [embedPerm_apply_not_mem ι ρ hi]
    exact (liftPerm_apply_not_mem (hT.comp ι.injective) ρ (fun j e => hi j (hT e))).symm
  push Not at h
  rw [liftPerm_apply_not_mem hT _ h,liftPerm_apply_not_mem (hT.comp ι.injective) ρ
    (fun j => h (ι j))]

def rpool (ι : Fin p ↪ Fin k) (F : Perm (Fin k) → ℝ) (π : Perm (Fin k)) : ℝ :=
  unifK p (fun ρ => F (π * embedPerm ι ρ))

lemma rpool_lift (hT : Function.Injective T) (ι : Fin p ↪ Fin k)
    (F : Perm (X d l) → ℝ) (σ : Perm (X d l)) (π : Perm (Fin k)) :
    rpool ι (fun q => F (σ * liftPerm T hT q)) π =
      unifK p (fun ρ => F ((σ * liftPerm T hT π) *
        liftPerm (T ∘ ι) (hT.comp ι.injective) ρ)) := by
  unfold rpool
  simp only [liftPerm_mul,lift_embed,mul_assoc]

lemma H_as_rpool (p : ℕ) (F : Perm (Fin k) → ℝ) (π : Perm (Fin k)) :
    H_m k p F π = 1 / (Fintype.card (Fin p ↪ Fin k):ℝ) *
      ∑ ι : Fin p ↪ Fin k, rpool ι F π := by
  unfold H_m rpool unifK
  rw [← mul_sum,← mul_assoc]
  congr 1
  rw [one_div,one_div,one_div,mul_inv]

lemma H_square_le (hk : p ≤ k) (F : Perm (Fin k) → ℝ)
    (hF : ∀ π, |F π| ≤ 2) {c : ℝ}
    (hc : ∀ ι : Fin p ↪ Fin k, unifK k (fun π => |rpool ι F π|) ≤ c) :
    unifK k (fun π => H_m k p F π ^ 2) ≤ 2 * c := by
  have hpos : (0:ℝ) < Fintype.card (Fin p ↪ Fin k) :=
    Nat.cast_pos.mpr (card_fin_embedding_pos hk)
  let D := (Fintype.card (Fin p ↪ Fin k):ℝ)
  have havg (r : ℝ) : (1/D) * ∑ _ : Fin p ↪ Fin k, r = r := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    dsimp only [D]
    field_simp
  have hu (π : Perm (Fin k)) : |H_m k p F π| ≤
      (1/D) * ∑ ι : Fin p ↪ Fin k, |rpool ι F π| := by
    rw [H_as_rpool,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / (Fintype.card (Fin p ↪ Fin k):ℝ))]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have hu2 (π : Perm (Fin k)) : |H_m k p F π| ≤ 2 := by
    refine (hu π).trans ((mul_le_mul_of_nonneg_left
      (sum_le_sum (s:=univ) (fun ι => fun _ => show |rpool ι F π| ≤ 2 from
        unif_le_two _ (fun ρ => hF _))) (by dsimp only [D]; positivity)).trans (havg 2).le)
  have he (π : Perm (Fin k)) : H_m k p F π ^ 2 ≤
      2 * ((1/D) * ∑ ι : Fin p ↪ Fin k, |rpool ι F π|) := by
    rw [← sq_abs,sq]
    exact mul_le_mul (hu2 π) (hu π) (abs_nonneg _) (by norm_num)
  refine (unifK_mono he).trans ?_
  rw [unifK_smul,unifK_smul,unifK_sum]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hc i))
    (by dsimp only [D]; positivity)).trans (havg c).le) (by norm_num)

end
end Mask847
