import Conjectures.EdgePublic.FerroHalfCircleClockTail.Spin
import Conjectures.EdgePublic.FerroHalfCircleClockTail.Claim
import Conjectures.EdgePublic.FerroHalfCircleClockTail.Tilt

noncomputable section
namespace FTOD.HC.FinishCost
open Finset Filter
open scoped Classical Topology

variable {l D : ℕ} {β t ε d r q : ℝ}

lemma tilted_size (a : X l → ℝ) (ha : ∀ x, |a x| ≤ 1) (hq : 0 < q)
    (p : Path l D) :
    Real.exp (-(q*V l)) ≤ Tilt a q p ∧ Tilt a q p ≤ Real.exp (q*V l) := by
  have h : |∑ x, a x * miss x (seen p)| ≤ V l := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h (x : X l) : |a x * miss x (seen p)| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (miss_unit _ _).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (miss_unit _ _).2).trans (ha x)
    simpa only [sum_const,card_univ,volume_card,nsmul_eq_mul,mul_one] using
      sum_le_sum (s:=univ) fun x _ => h x
  rw [Tilt,Real.exp_le_exp,Real.exp_le_exp,← mul_neg]
  exact ⟨mul_le_mul_of_nonneg_left (abs_le.mp h).1 hq.le,
    mul_le_mul_of_nonneg_left (abs_le.mp h).2 hq.le⟩

lemma tangent {B Y W C : ℝ} (hl : Real.exp (-B) ≤ W) (hh : W ≤ Real.exp B)
    (hc : 2*B ≤ r*C) :
    r * (W * (Y - 2*C)) ≤
      Real.exp (-B-r*C) * Real.exp (r*Y) - Real.exp (-B) := by
  have hw := (Real.exp_pos _).trans_le hl
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r*(Y-2*C))) hw.le
  have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_pos (r*(Y-2*C))).le
  rw [← Real.exp_add] at hh'
  rw [← Real.exp_add]
  have he : Real.exp (B+r*(Y-2*C)) ≤ Real.exp (-B-r*C + r*Y) :=
    Real.exp_le_exp.mpr (by linarith only [hc])
  linarith only [ht,hl,hh',he]

lemma use_spin (hD : 0 < D) (hb : 0 < β) (hr : 0 < r) (hq : 0 < q)
    (hqr : 8*q ≤ r*ε) (a : X l → ℝ) (ha : ∀ x, |a x| ≤ 1)
    (hc : ∑ u, Spin.freq l D β t u * Real.exp (r*ideal (small β D) a (center l β t D) u) ≤
      Real.exp (ε/4*r*V l)) :
    expect D β t (fun p u => Tilt a q p * (ideal (small β D) a (center l β t D) u - ε/2*V l)) ≤ 0 := by
  let B := q*V l
  let C := ε/4*V l
  have hc' : expect D β t (fun (_ : Path l D) u => Real.exp (r*ideal (small β D) a (center l β t D) u)) ≤
      part l β t * Real.exp (r*C) := by
    unfold expect
    rw [sum_comm]
    simp only [Spin.freq,div_mul_eq_mul_div,← Finset.sum_div] at hc
    rw [div_le_iff₀ (part_pos l hb t)] at hc
    simp only [← sum_mul]
    rwa [show r*C = ε*r*V l/4 by unfold C;ring,mul_comm (part l β t)]
  have tx (p : Path l D) (u : Spins l D) :
      r * (Tilt a q p * (ideal (small β D) a (center l β t D) u - ε/2*V l)) ≤
      Real.exp (-B-r*C) * Real.exp (r*ideal (small β D) a (center l β t D) u) - Real.exp (-B) := by
    have hm := tilted_size a ha hq p
    rw [show ε/2*V l = 2*C by unfold C;ring]
    exact tangent hm.1 hm.2 (by unfold C; linarith only
      [mul_le_mul_of_nonneg_right hqr (volume_pos l).le])
  have h := exp_mono (t:=t) hb tx
  rw [exp_mul,← expect_sub,exp_mul,exp_const hD] at h
  have h1 := mul_le_mul_of_nonneg_left hc' (Real.exp_pos (-B-r*C)).le
  rw [mul_left_comm _ (part l β t),← Real.exp_add,sub_add_cancel,mul_comm (part l β t)] at h1
  exact nonpos_of_mul_nonpos_right (by linarith only [h,h1]) hr

lemma actual_hi (hD : 0 < D) (hb : 0 < β) (hs : small β D ≤ 1) (hq : 0 < q)
    (hq' : q ≤ 1) (herr : 4 * error β D + 3*q ≤ ε/2)
    (a c : X l → ℝ) (ha : ∀ x, |a x| ≤ 1)
    (hp : expect D β t (fun p u => Tilt a q p * (ideal (small β D) a c u - ε/2*V l)) ≤ 0) :
    expect D β t (fun p _ => Tilt a q p * (actual a c (seen p) - ε*V l)) ≤ 0 := by
  have hg := sum_gap hb hD hs a c ha hq hq' t
  have hw := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right herr (volume_pos l).le) (fee_nonneg hb t q D a)
  simp only [mul_sub,mul_comm (Tilt a q _) (ε * _),mul_comm (Tilt a q _) (ε/2 * _)] at hp ⊢
  rw [← expect_sub,exp_mul (ε/2*V l)] at hp
  rw [← expect_sub,exp_mul (ε*V l)]
  unfold fee at hg hw
  linarith only [hp,hg,hw]

lemma back {X C B : ℝ} (q : ℝ) :
    Real.exp (q*X) - Real.exp (q*B) ≤
    (q * Real.exp (-(q*C))) * (Real.exp (q*(X+C)) * (X-B)) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (q*B-q*X)) (Real.exp_pos (q*X)).le
  rw [← Real.exp_add,add_sub_cancel] at h
  rw [mul_assoc q,← mul_assoc (Real.exp _),← Real.exp_add,
    show -(q*C)+q*(X+C)=q*X by ring]
  linarith only [h]

lemma apply_tilt (hD : 0 < D) (hb : 0 < β) (hq : 0 < q)
    (a c : X l → ℝ)
    (hh : expect D β t (fun p _ => Tilt a q p * (actual a c (seen p) - ε*V l)) ≤ 0) :
    slab l β t (fun A => Real.exp (q * actual a c A)) ≤
      part l β t * Real.exp (ε*q*V l) := by
  let C := ∑ x, a x * c x
  have h (p : Path l D) (_ : Spins l D) :
      Real.exp (q * actual a c (seen p)) - Real.exp (ε*q*V l) ≤
        (q * Real.exp (-(q*C))) * (Tilt a q p * (actual a c (seen p) - ε*V l)) := by
    rw [show ε*q*V l = q*(ε*V l) by ring,Tilt]
    have he : ∑ x, a x * miss x (seen p) = actual a c (seen p) + C := by
      simp only [actual,C,mul_sub,sum_sub_distrib,sub_add_cancel]
    rw [he]
    exact back q
  have hi := exp_mono (t:=t) hb h
  rw [← expect_sub,exp_const hD,exp_mul] at hi
  have h₁ := hi.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh)
  rw [expect_plain,mul_comm (Real.exp _),sub_nonpos] at h₁
  rw [← sum_slab hD]
  exact h₁

theorem choose_cut {β ε : ℝ} (hb : 0 < β) (he : 0 < ε) :
    ∃ D : ℕ, 0 < D ∧ small β D ≤ 1 ∧ 4 * error β D ≤ ε/4 := by
  obtain ⟨D,hD⟩ := exists_nat_gt (max (β/4) (1000000*β^2/ε))
  have hh := (max_lt_iff.mp hD)
  have hd : 0 < (D:ℝ) := (by positivity : (0:ℝ)<β/4).trans hh.1
  refine ⟨D,by exact_mod_cast hd, (div_le_one hd).mpr hh.1.le,?_⟩
  have eq : 4 * error β D = (1000000*β^2) / (4*D) := by
    unfold error small
    field_simp
  rw [eq,div_le_iff₀ (by positivity : (0:ℝ) < 4*D)]
  linarith only [(div_lt_iff₀ he).mp hh.2]

end FTOD.HC.FinishCost

namespace FTOD.HC
open FinishCost Finset

theorem cost_done : Cost := by
  intro β ε hb he
  obtain ⟨D,hD,hs,herr⟩ := choose_cut hb he
  obtain ⟨r,hr,hspin⟩ := spin_cost hD hb (show 0 < ε/4 by positivity)
  let d := min (min 1 (ε/12)) (r*ε/8)
  have hd : 0 < d := by unfold d;positivity
  refine ⟨d,hd,?_⟩
  intro t ht ht' l
  refine ⟨center l β t D,?_⟩
  intro a ha
  have hq := mul_pos hd ht
  have h₁ := (mul_le_of_le_one_right hd.le ht').trans
    (show d ≤ min 1 (ε/12) from min_le_left _ _)
  have h₂ : 8*(d*t) ≤ (r*t)*ε := by
    linarith only [mul_le_mul_of_nonneg_right (show d ≤ r*ε/8 from min_le_right _ _) ht.le]
  apply apply_tilt hD hb hq
  apply actual_hi hD hb hs hq (h₁.trans (min_le_left _ _)) _ a _ ha
  · exact use_spin hD hb (mul_pos hr ht) hq h₂ a ha (hspin l t ht ht' a ha)
  linarith only [herr,h₁.trans (min_le_right _ _)]

end FTOD.HC
