import Conjectures.EdgePublic.FerroFixedLengthConcentration.Disorder
import Conjectures.EdgePublic.FerroFixedLengthConcentration.Transfer
import Conjectures.EdgePublic.FerroFixedLengthConcentration.Color

noncomputable section
namespace FTOD.FLC
open Finset Equiv FixedClock
open scoped Classical
variable {l D : ℕ} {β δ q ε t : ℝ}

lemma combined (hb : 0 < β) (hs : dt β D ≤ 1) (t : ℝ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (P : FixedClock.Path l D → ℝ) (hp : SafeTilt δ P) (k : ℕ) (a c : X l → ℝ)
    (ha : ∀ x, |a x| ≤ 1) :
    expect D β t (fun p _ => P p * actual k a c (net p)) -
      expect D β t (fun p u => P p * ideal (localMean (dt β D) k) a c u) ≤
        price k D * ((dt β D)^2+δ) * V l * fee β t P := by
  have h1 := errors hb hs t hd hd' P hp k a ha
  have h2 := replace_all hb hs t hd hd' P hp (fun b => score k a (sorted b))
    (show 0 < 100*((k:ℝ)+1) by positivity) (fun z b c h =>
      (score_flip k a ha b c z h).trans (by linarith))
  simp only [price_local] at h2
  refine le_trans (le_of_eq ?_) ((add_le_add h1 h2).trans (sum_estimate k _ _ (pay_nn hb t hp.1) hd))
  rw [expect_sub]
  simp only [expect,← sum_add_distrib,← mul_add,sub_add_sub_cancel]
  exact sum_congr rfl fun p _ => sum_congr rfl fun u _ => by
    simp only [actual,ideal,score,mul_sub,sum_sub_distrib]
    ring

lemma actual_hi (hb : 0 < β) (hs : dt β D ≤ 1) (k : ℕ) (hq : 0 < q)
    (hq' : rate k q ≤ 1) (hcost : price k D * ((dt β D)^2+rate k q) ≤ ε/2)
    (a c : X l → ℝ) (ha : ∀ x, |a x| ≤ 1)
    (hp : expect D β t (fun p u => tilt k a q p *
      (ideal (localMean (dt β D) k) a c u - ε/2*V l)) ≤ 0) :
    expect D β t (fun p _ => tilt k a q p * (actual k a c (net p) - ε*V l)) ≤ 0 := by
  have h := safe (D:=D) k hq hq' a ha
  have hg := combined hb hs t (by unfold rate; positivity) hq' _ h k a c ha
  have hw := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcost (volume_pos l).le) (pay_nn hb t h.1)
  simp only [mul_sub,mul_comm (tilt k a q _) (ε * _),mul_comm (tilt k a q _) (ε/2 * _)] at hp ⊢
  rw [← expect_sub,exp_mul (ε/2*V l)] at hp
  rw [← expect_sub,exp_mul (ε*V l)]
  unfold fee at hg hw
  linarith only [hp,hg,hw]

theorem cost_done (k : ℕ) : Cost k := by
  intro β ε hb he
  obtain ⟨D,hs,herr⟩ := choices k hb he
  obtain ⟨B,hB⟩ := finite_window D k
  obtain ⟨r,hr,hspin⟩ := spin_cost D hb (show 0 < ε/4 by positivity) B
  obtain ⟨d,hd,hcut⟩ := rate_exists k D hr he
  refine ⟨d,hd,?_⟩
  intro t ht ht' l
  let f : Spins l D → X l → ℝ := localMean (dt β D) k
  obtain ⟨hq,hq',hc⟩ := hcut t ht ht'
  refine ⟨avgSpin β t f,?_⟩
  intro a ha
  apply apply_tilt (D:=D) k hb (mul_pos hd ht)
  apply actual_hi hb hs k (mul_pos hd ht) hq' _ a _ ha
  · exact use_spin f _ k hb (mul_pos hr ht) (mul_pos hd ht) hq a ha
      (hspin l t ht ht' f (local_bound (gap_nn hb D) k) (hB l _) a ha)
  rw [mul_add]
  linarith only [hc,herr]

end FTOD.FLC
