import Conjectures.Bsd.ClosureDotPort02.EcSeedPlaceHeight

-- Actual numerator and denominator, with the original bound in
-- Place/API 98598fb9f3c303880522fbded145650246b21c6d and scalar matrix
-- in Grid/Adelic 7b44ae27fe932a467422bc9158b0fd1865c93a5a.
-- OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
-- Uses the accepted SeedPlace approximation, not a new PlaceAPI.
noncomputable section

namespace Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux

open Conjectures.Bsd.SeedPlace NumberField Real
open Divisor

variable {K : Type*} [Field K] [NumberField K]

private theorem scalar_cost_arch_iff {r : ℝ} {x : K} :
    Cost (arch r) x ↔ IsIntegral ℤ x ∧ ∀ σ : Arch K, ‖σ x‖ ≤ exp r := by
  constructor
  · intro h
    exact ⟨integral_of_fin (fun p v => by simpa using h (.fin ⟨p,v⟩)),fun σ => h (.arch σ)⟩
  · rintro ⟨hx,h⟩ (σ|v)
    · exact h σ
    · change ‖v.2 x‖ ≤ Real.exp ((arch (K := K) r) (.fin v))
      rw [arch_fin,Real.exp_zero]
      exact finEmb_norm_le_one v.2 (⟨x,hx⟩ : 𝓞 K)

theorem scalar_adelicCost_nonneg (K : Type*) [Field K] [NumberField K] :
    0 ≤ adelicCost K := by
  have hD : (1:ℝ) ≤ |(discr K:ℝ)| := by
    have hn := discr_ne_zero K
    rcases lt_or_gt_of_ne hn with h|h
    · rw [abs_of_neg (by exact_mod_cast h : (discr K:ℝ)<0)]
      exact_mod_cast (show (1:ℤ) ≤ -discr K from by omega)
    · rw [abs_of_pos (by exact_mod_cast h : (0:ℝ)<(discr K:ℝ))]
      exact_mod_cast (show (1:ℤ) ≤ discr K from by omega)
  have hr : 0 ≤ rdLog K := div_nonneg (Real.log_nonneg hD) (by positivity)
  unfold adelicCost
  exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hr

theorem scalar_num_den (x : K) :
    ∃ a b : 𝓞 K, b ≠ 0 ∧ (a:K) = (b:K)*x ∧
      (∀ σ : Arch K, ‖σ a‖ ≤ exp (ht x+adelicCost K)) ∧
      ∀ σ : Arch K, ‖σ b‖ ≤ exp (ht x+adelicCost K) := by
  let r := ht x+adelicCost K
  have hh : adelicCost K ≤ (arch r-bill x).deg := by
    rw [deg_sub,deg_arch,←ht_eq]
    dsimp [r]
    linarith
  obtain ⟨b,hb,h⟩ := Divisor.small (arch r-bill x) hh
  have hbx := h.mul (cost_bill x)
  rw [sub_add_cancel] at hbx
  have ha := scalar_cost_arch_iff.mp hbx
  have hb' := scalar_cost_arch_iff.mp (h.mono (sub_le_self _ (bill_nonneg x)))
  refine ⟨⟨_,ha.1⟩,⟨_,hb'.1⟩,?_,rfl,ha.2,hb'.2⟩
  exact fun h0 => hb (congrArg Subtype.val h0)

theorem scalar_matrix_clear {I : Type*} [Fintype I] [DecidableEq I] (x : K) :
    let R := ht x+adelicCost K
    ∃ b : K, b ≠ 0 ∧ IsIntegral ℤ b ∧ 0 ≤ R ∧
      (∀ i j : I, IsIntegral ℤ (b*((x • (1 : Matrix I I K)) i j))) ∧
      (∀ σ : Arch K, ‖σ b‖ ≤ exp R) ∧
      ∀ (σ : Arch K) (i : I),
        (∑ j : I, ‖σ (b*((x • (1 : Matrix I I K)) i j))‖ ≤ exp R) ∧
        (∑ j : I, ‖σ (b*((x • (1 : Matrix I I K)) j i))‖ ≤ exp R) := by
  intro R
  obtain ⟨a,b,hb,hab,ha,hB⟩ := scalar_num_den x
  have hbK : (b:K) ≠ 0 := fun h => hb (Subtype.ext h)
  have hR : 0 ≤ R := add_nonneg (ht_nonneg x) (scalar_adelicCost_nonneg K)
  have he (i j : I) : (b:K)*((x • (1:Matrix I I K)) i j) =
      if i=j then (a:K) else 0 := by
    by_cases h : i=j <;> simp [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,h,hab]
  refine ⟨(b:K),hbK,b.property,hR,?_,hB,?_⟩
  · intro i j
    rw [he]
    split
    · exact a.property
    · exact isIntegral_zero
  · intro σ i
    have hrow : ∑ j : I, ‖σ ((b:K)*((x • (1:Matrix I I K)) i j))‖ = ‖σ a‖ := by
      simp_rw [he]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    have hcol : ∑ j : I, ‖σ ((b:K)*((x • (1:Matrix I I K)) j i))‖ = ‖σ a‖ := by
      simp_rw [he]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    exact ⟨hrow.trans_le (ha σ),hcol.trans_le (ha σ)⟩

end Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux
