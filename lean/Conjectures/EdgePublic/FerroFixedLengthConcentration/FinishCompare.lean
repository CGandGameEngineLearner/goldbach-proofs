import Conjectures.EdgePublic.FerroFixedLengthConcentration.FinishClaim

noncomputable section
namespace FTOD.FLC
open Finset Equiv Filter Press FixedClock.Final
open scoped Classical Topology
namespace Closing

variable {l : ℕ} {k : ℕ} {β ε d t b : ℝ}

def lin (k : ℕ) (a c : X l → ℝ) (σ : Perm (X l)) := ∑ x, a x*(long k σ x - c x)

open EndWindow in
lemma comparison {r : ℝ} (hb : 0 < β) (hp : 0 < b)
    (hq : 0 ≤ quota t k) (hd : 0 < d) (ε : ℝ) (g : Perm (X l) → ℝ) :
    total l β (fun σ => weight 0 σ * flag (ε*V l) (g σ)) ≤
      Real.exp ((-quota t k * r - d*ε)*V l) *
        total l β (fun σ => weight t σ * Real.exp (d*g σ)) +
        Real.exp (b*r*V l) * total l β (fun σ => weight 0 σ * bias b k σ) := by
  simp only [total,FSM.tot_eq,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun σ _ => ?_
  refine (mul_le_mul_of_nonneg_right (compare_point (r:=r) hp hq hd ε (g σ) σ)
    (FSM.ww_nonneg _ (half_pos hb).le _)).trans_eq ?_
  ring

lemma flag_both (hb : 0 < β) (z : ℝ) (g : Perm (X l) → ℝ) :
    av l β (fun σ => flag z |g σ|) ≤
      av l β (fun σ => flag z (g σ)) + av l β (fun σ => flag z (-g σ)) := by
  simp only [av_eq,← sum_add_distrib,← mul_add]
  exact sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
    (by simpa only [one_mul] using abs_flag z (g σ)) (mass_nonneg l hb σ)

theorem limit_tail (cost : Cost k) (hb : 0 < β) (he : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ l in atTop, ∃ c : X l → ℝ,
      ∀ a : X l → ℝ, (∀ x, |a x| ≤ 1) →
      av l β (fun σ => flag (3*ε*V l) |lin k a c σ|) ≤ 4 * decay u l := by
  obtain ⟨d,hd,hcost⟩ := cost hb he
  obtain ⟨t,r,n,ht,ht1,hq,hr,hp⟩ := small_tilt hb (mul_pos hd he)
  obtain ⟨g,b,hb',hg,hcut⟩ := quota_cut hb n hr
  let u := min (d*t*ε) g
  have hu : 0 < u := lt_min (by positivity) hg
  refine ⟨u,hu,?_⟩
  filter_upwards [hp,hcut] with l hl hc
  obtain ⟨c,hc'⟩ := hcost t ht ht1 l
  have one (a : X l → ℝ) (ha : ∀ x, |a x| ≤ 1) :
      av l β (fun σ => flag (3*ε*V l) (lin k a c σ)) ≤ 2*decay u l := by
    have hm : press β t l - press β 0 l ≤ quota t n * r + d*t*ε := by
      linarith only [hl]
    have h0 := comparison (r:=r) hb hb' hq (mul_pos hd ht) (3*ε) (lin k a c)
    have h1 := cost_part hb hm
    have hz := (part_zero l hb).le
    have h2 := mul_le_mul_of_nonneg_left (decay_le (min_le_left (d*t*ε) g) l) hz
    have h3 := mul_le_mul_of_nonneg_left (decay_le (min_le_right (d*t*ε) g) l) hz
    have h4 := (mul_le_mul_of_nonneg_left (hc' a ha)
      (Real.exp_pos ((-quota t n * r - d*t*(3*ε))*V l)).le).trans (h1.trans h2)
    rw [av,div_le_iff₀ (part_zero l hb)]
    refine h0.trans ((add_le_add h4 (hc.trans h3)).trans_eq ?_)
    unfold u
    ring
  refine ⟨c,?_⟩
  intro a ha
  have hn : ∀ x, |(-a) x| ≤ 1 := fun x => by simpa using ha x
  have neg (σ : Perm (X l)) : -lin k a c σ = lin k (-a) c σ := by
    simp only [lin,Pi.neg_apply,neg_mul,sum_neg_distrib]
  refine (flag_both hb _ _).trans ?_
  simp_rw [neg]
  exact (add_le_add (one a ha) (one (-a) hn)).trans_eq (by ring)

end Closing

end FTOD.FLC
