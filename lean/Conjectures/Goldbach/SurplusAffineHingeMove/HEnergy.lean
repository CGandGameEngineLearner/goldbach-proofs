import Conjectures.Goldbach.SurplusAffineHingeMove.HFourier
/- Parseval gives a limit of finite positive-frequency sums.
   Include both signs in each term to allow the translated function.
   The dyadic truncation can subsequently be summed over every finite set of w. -/
namespace NianAffineMove.Frame
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology

def energy (f : ℝ → ℝ) (m : ℤ) : ℝ :=
  ‖fourierCoeffOn (zero_lt_one : (0:ℝ)<1) (fun x => (f x:ℂ)) m‖ ^ 2
def joined (f : ℝ → ℝ) (k : ℕ) : ℝ := energy f (k:ℤ) + energy f (-(k:ℤ))
def packet (f : ℝ → ℝ) (J : ℕ) := Real.sqrt (∑ k ∈ Finset.range (2^J), joined f k)
def full (f : ℝ → ℝ) := Real.sqrt (∫ x in (0:ℝ)..1, (f x)^2)

lemma energy_nn (f : ℝ → ℝ) (m : ℤ) : 0 ≤ energy f m := sq_nonneg _

lemma packet_limit {f : ℝ → ℝ} (hf : Continuous f) (hz : energy f 0 = 0) :
    Tendsto (packet f) atTop (𝓝 (full f)) := by
  let g : ℝ → ℂ := fun x => (f x:ℂ)
  have hg : Continuous g := Complex.continuous_ofReal.comp hf
  have hmem : MemLp g 2 (volume.restrict (Set.Ioc (0:ℝ) 1)) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0:ℝ) 1)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hg.continuousOn
    refine MemLp.of_bound hg.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z h
    exact hC z ⟨h.1.le,h.2⟩
  have h := hasSum_sq_fourierCoeffOn zero_lt_one hmem
  have hsum : Summable (energy f) := h.summable
  have hI : (∑' m : ℤ, energy f m) = ∫ x in (0:ℝ)..1, (f x)^2 := by
    have ht := h.tsum_eq
    simp only [sub_zero,inv_one,one_smul] at ht
    refine ht.trans ?_
    refine intervalIntegral.integral_congr fun x _ => ?_
    dsimp only [g]
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hpos : Summable (fun k : ℕ => energy f (k:ℤ)) := hsum.comp_injective Nat.cast_injective
  have hneg : Summable (fun k : ℕ => energy f (-(k:ℤ))) :=
    hsum.comp_injective (fun a b h => by omega)
  have hn : Summable (fun k : ℕ => energy f (-(k+1:ℤ))) :=
    hsum.comp_injective (fun a b h => by omega)
  have hlim : HasSum (joined f) (∫ x in (0:ℝ)..1, (f x)^2) := by
    rw [← hI,tsum_of_nat_of_neg_add_one hpos hn]
    have he : (∑' k : ℕ, energy f (-(k:ℤ))) = ∑' k : ℕ, energy f (-(k+1:ℤ)) := by
      have ht := hneg.tsum_eq_zero_add
      simp only [Nat.cast_zero,neg_zero,hz,zero_add,Nat.cast_add,Nat.cast_one] at ht
      exact ht
    rw [← he]
    exact hpos.hasSum.add hneg.hasSum
  exact (hlim.tendsto_sum_nat.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))).sqrt

lemma l1_le_full {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in (0:ℝ)..1, |f x|) ≤ full f := by
  exact (le_abs_self _).trans (by
    simpa only [Real.sqrt_sq_eq_abs,full] using Real.sqrt_le_sqrt (sq_integral_abs_le_integral_sq hf))

lemma packet_bound {f : ℝ → ℝ} (hz : energy f 0 = 0) (J : ℕ) (B : ℕ → ℝ)
    (hB : ∀ j, 0 ≤ B j)
    (hb : ∀ j : ℕ, ∑ k ∈ Ico (2^j) (2^(j+1)), joined f k ≤ (B j)^2) :
    packet f J ≤ ∑ j ∈ range J, B j := by
  have hM : 1 ≤ 2 ^ J := Nat.one_le_pow J 2 (by norm_num)
  have he : range (2^J) = insert 0 (Ico 1 (2^J)) := by
    ext k
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  have h0 : joined f 0 = 0 := by simp [joined,hz]
  unfold packet
  rw [he,sum_insert (by simp), h0, zero_add,sum_Ico_one_two_pow]
  have hu : ∑ j ∈ range J, (B j)^2 ≤ (∑ j ∈ range J, B j)^2 := by
    rw [sq,Finset.sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => hB i) hj) (hB j)
  have hl := Real.sqrt_le_sqrt ((sum_le_sum (s:=range J) (fun j _ => hb j)).trans hu)
  rwa [Real.sqrt_sq (sum_nonneg (fun j _ => hB j))] at hl

end
end NianAffineMove.Frame
