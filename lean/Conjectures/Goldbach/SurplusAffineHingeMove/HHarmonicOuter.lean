import Conjectures.Goldbach.SurplusAffineHingeMove.HInvWeights
import Conjectures.Goldbach.SurplusAffineHingeMove.HPDefs
namespace NianAffineMove
open Finset Filter
noncomputable section

theorem harmonic_fixed (hinv : InvInput) (t : ℕ) (ht : t ≤ 16) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → 1 ≤ Real.log N →
    ∀ A : Finset ℕ, (∀ w ∈ A, 1 ≤ w ∧ w ≤ N) →
    (∑ w ∈ A, oddEuler w/(w:ℝ) * (t:ℝ)^w.primeFactors.card) ≤ C*(Real.log N)^t := by
  obtain ⟨D,hD,hi⟩ := inv_all hinv
  refine ⟨harmonicCap*Real.exp (t*D),mul_pos harmonicCap_pos (Real.exp_pos _),?_⟩
  intro N hn hl A hA
  have he := finite_euler (N:=N) (f:=fun _ => (t:ℝ)) (by omega) hA
    (fun _ _ => ⟨Nat.cast_nonneg _, by exact_mod_cast ht⟩)
  have hcost : (∑ p ∈ (Icc 1 N).filter Nat.Prime, (t:ℝ)/(p:ℝ)) ≤ t*(Real.log (Real.log N)+D) := by
    have hs := mul_le_mul_of_nonneg_left (hi _ hn hl) (Nat.cast_nonneg t : (0:ℝ) ≤ t)
    simpa only [mul_sum,mul_one_div] using hs
  simp only [wtProd,prod_const] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcost) harmonicCap_pos.le).trans ?_)
  rw [mul_add, Real.exp_add,Real.exp_nat_mul,Real.exp_log (by linarith : 0 < Real.log N)]
  exact le_of_eq (by ring)

private def tilt (N p : ℕ) : ℝ :=
    if Real.log p ≤ Real.sqrt (Real.log N) then
      1+3*Real.log p/Real.sqrt (Real.log N) else 1

private lemma tilt_bd (N p : ℕ) (hl : 1 ≤ Real.log N) :
    0 ≤ tilt N p ∧ tilt N p ≤ 16 := by
  have hp := Real.log_natCast_nonneg p
  have ht : 0 < Real.sqrt (Real.log N) := Real.sqrt_pos.mpr (by linarith)
  unfold tilt
  split_ifs with h
  · have k : 3*Real.log p/Real.sqrt (Real.log N) ≤ 3 :=
      (div_le_iff₀ ht).mpr (by linarith)
    exact ⟨by positivity, by linarith⟩
  · norm_num

private lemma tilt_cost (N : ℕ) (_hn : 2 ≤ N) (hl : 1 ≤ Real.log N) :
    (∑ p ∈ (Icc 1 N).filter Nat.Prime, tilt N p/(p:ℝ)) ≤
    (∑ p ∈ (Icc 1 N).filter Nat.Prime, 1/(p:ℝ)) + 6 := by
  let r := Real.sqrt (Real.log N)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  let S := (Icc 1 N).filter Nat.Prime
  let T := S.filter (fun p : ℕ => Real.log p ≤ r)
  have hsub : T ⊆ (Icc 1 ⌊Real.exp r⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp,hpr⟩ := mem_filter.mp hp
    obtain ⟨hu,hp'⟩ := mem_filter.mp hp
    have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr hp'.pos
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hu).1,Nat.le_floor
      ((Real.log_le_iff_le_exp hp0).mp hpr)⟩,hp'⟩
  have hsum : (∑ p ∈ T, Real.log (p:ℝ)/p) ≤ 2*r := by
    have h := sum_log_div_prime_le_real (Real.exp r) (Real.one_le_exp hr.le)
    rw [Real.log_exp] at h
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
      div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _))).trans h
  calc
    _ = (∑ p ∈ S, 1/(p:ℝ)) + 3/r * ∑ p ∈ T, Real.log (p:ℝ)/p := by
      unfold T
      rw [sum_filter (p:=fun p : ℕ => Real.log p ≤ r),mul_sum,←sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      by_cases h : Real.log p ≤ r
      · simp only [tilt,show Real.sqrt (Real.log N)=r from rfl,ite_eq_left h]
        ring
      · simp only [tilt,show Real.sqrt (Real.log N)=r from rfl,ite_eq_right h,mul_zero,add_zero]
    _ ≤ _ := add_le_add le_rfl ((mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ 3/r)).trans
      (le_of_eq (by field_simp;ring)))

private lemma tilt_lower {N m : ℕ} (hl : 1 ≤ Real.log N) (_hm : 1 ≤ m) :
    Real.exp (Real.log (tiny N m) / Real.sqrt (Real.log N)) ≤ wtProd (tilt N) m := by
  let r := Real.sqrt (Real.log N)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  let S := m.primeFactors.filter (fun p : ℕ => Real.log p ≤ r)
  have hp (p : ℕ) (h : p ∈ S) : (0:ℝ) < p :=
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).pos
  have hlog : Real.log (tiny N m) = ∑ p ∈ S, Real.log p := by
    unfold tiny
    rw [Nat.cast_prod,Real.log_prod (fun p h => (hp p h).ne')]
  rw [hlog,div_eq_mul_inv,Finset.sum_mul,Real.exp_sum]
  have hsub : wtProd (tilt N) m = ∏ p ∈ S, tilt N p := by
    symm
    exact prod_subset (filter_subset _ _) (fun p hp hs =>
      ite_eq_right (fun h => hs (mem_filter.mpr ⟨hp,h⟩)))
  rw [hsub]
  refine prod_le_prod₀ (fun p _ => (Real.exp_pos _).le) ?_
  intro p h
  have hv := (mem_filter.mp h).2
  have h0 : 0 ≤ Real.log p/r := div_nonneg (Real.log_natCast_nonneg p) hr.le
  have h1 : Real.log p/r ≤ 1 := (div_le_one hr).mpr hv
  rw [←div_eq_mul_inv]
  change Real.exp (Real.log p / r) ≤ _
  unfold tilt
  rw [ite_eq_left hv]
  have hb : Real.exp (Real.log p/r) ≤ 3 :=
    (Real.exp_le_exp.mpr h1).trans (by linarith only [Real.exp_one_lt_d9])
  have hl' := Real.add_one_le_exp (-(Real.log p/r))
  rw [Real.exp_neg] at hl'
  have hv' := (le_div_iff₀ (Real.exp_pos (Real.log p/r))).mp
    (show -(Real.log p/r)+1 ≤ 1/Real.exp (Real.log p/r) by rwa [one_div])
  change _ ≤ 1 + 3 * Real.log p/r
  rw [mul_div_assoc]
  linarith only [hv', mul_le_mul_of_nonneg_right hb h0]

end
end NianAffineMove

namespace NianAffineMove
open Finset Filter
noncomputable section

theorem tilt_moment (hinv : InvInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (A : Finset ℕ), 2 ≤ N → 1 ≤ Real.log N →
      (∀ w ∈ A, 1 ≤ w ∧ w ≤ N) →
      (∑ w ∈ A, Real.exp (Real.log (tiny N w)/Real.sqrt (Real.log N)) / (w:ℝ))
        ≤ K*Real.log N := by
  obtain ⟨D,hD,hi⟩ := inv_all hinv
  refine ⟨harmonicCap*Real.exp (D+6),mul_pos harmonicCap_pos (Real.exp_pos _),?_⟩
  intro N A hn hl hA
  have he := finite_euler (N:=N) (f:=tilt N) (by omega) hA (fun p _ => tilt_bd N p hl)
  have hcost := (tilt_cost N hn hl).trans (add_le_add (hi N hn hl) le_rfl)
  have hcost' : (∑ p ∈ (Icc 1 N).filter Nat.Prime, tilt N p/(p:ℝ)) ≤
      D + 6 + Real.log (Real.log N) := by linarith only [hcost]
  refine le_trans ?_ (he.trans ((mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr hcost') harmonicCap_pos.le).trans ?_))
  · refine sum_le_sum fun w hw => ?_
    have hlw := tilt_lower hl (hA w hw).1
    have hpos := (Real.exp_pos _).le.trans hlw
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hlw.trans (le_mul_of_one_le_left hpos (oddEuler_ge_one w))) (Nat.cast_nonneg _)
  · rw [Real.exp_add,Real.exp_log (by linarith : 0 < Real.log N),mul_assoc]
end
end NianAffineMove
