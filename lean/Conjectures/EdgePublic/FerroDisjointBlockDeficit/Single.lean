import Conjectures.EdgePublic.FerroDisjointBlockDeficit.Omit
import Conjectures.EdgePublic.FerroDisjointBlockDeficit.Charge

noncomputable section
namespace FTOD.EndWindow
open Finset Matrix Equiv Axis Patch
open scoped Classical

variable {l q n : ℕ} {a β t : ℝ} {B G : Finset (X l)}

def radius (B : Finset (X l)) (β a : ℝ) (k q : ℕ) :=
  ∑ σ, law l β a k σ * trace (casimir B ^ q * FSM.T σ)

lemma radius_move (B : Finset (X l)) (β a : ℝ) (k q : ℕ) (x : X l) :
    radius (slide B x) β a k q = radius B β a k q := by
  rw [radius,law_shift β a k x,radius]
  let ρ : Perm (X l) := Equiv.addRight x
  have h : SemiconjBy (FSM.T ρ) (casimir B ^ q) (casimir (slide B x) ^ q) := by
    apply SemiconjBy.pow_right
    rw [SemiconjBy,casimir,casimir,slide,card_map,Matrix.smul_mul,Matrix.mul_smul,
      (spinK_covariant ρ B).eq]
  refine sum_congr rfl fun σ _ => ?_
  change law l β a k σ * trace (casimir (slide B x) ^ q * FSM.T (ρ * σ * ρ⁻¹)) = _
  rw [← FSM.T_mul,← FSM.T_mul,← mul_assoc,← mul_assoc,← h.eq,
    mul_assoc (FSM.T ρ),trace_mul_cycle,FSM.T_mul,inv_mul_cancel]
  have hone : FSM.T (1 : Perm (X l)) = 1 := by ext u v; simp [FSM.T,Matrix.one_apply,eq_comm]
  rw [hone,one_mul]

private def prior (β t : ℝ) (F : Perm (X l) → ℝ) (x : Perm (X l)) :=
  ∑ y, FSM.ww (tau l) (β/2-t) y * F (y*x)

private theorem join_prior (β t : ℝ) (F : Perm (X l) → ℝ) :
    FSM.totf (tau l) t (prior β t F) = total l β F := by
  have hh := Clock.sum_add (tau l) (β/2-t) t F
  rw [sub_add_cancel] at hh
  rw [total,FSM.tot_eq,FSM.tot_eq]
  unfold prior
  exact (sum_congr rfl fun _ _ => mul_comm _ _).trans
    (hh.symm.trans (sum_congr rfl fun _ _ => mul_comm _ _))

private lemma prior_bound (P : Expansion B G q 1 n) (j : G)
    (k : ℕ) (ha : 0 ≤ a) (ht : t ≤ β/2) (x : Perm (X l)) :
    (∑ i ∈ P.terms j, P.coeff j i * entryWeight l β t a k (x * P.perm j i)) ≤
      prior β t (obs (slide B j.val) q k a) x +
      drift n k a * prior β t (marked univ (-a) k) x := by
  simp only [entryWeight,prior,Finset.mul_sum,←sum_add_distrib]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  convert mul_le_mul_of_nonneg_left (charge_bound P j k ha (y*x))
    (FSM.ww_nonneg (tau l) (sub_nonneg.mpr ht) y) using 1
  · rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by rw [mul_left_comm,mul_assoc y]
  · ring

private lemma prior_cost (hB : 0 < (B.card:ℝ)) (q k : ℕ) (ha : a ≤ 1) (ha' : 0 ≤ a)
    (ht : t ≤ β/2) (i : Bonds l) (u v : Perm (X l)) :
    -(2^q * price 1 k) * prior β t (marked univ (-a) k) (u*v) ≤
      prior β t (obs B q k a) (u * tau l i * v) := by
  rw [prior,Finset.mul_sum,prior]
  refine sum_le_sum fun y _ => ?_
  rw [mul_left_comm,←mul_assoc y,←mul_assoc y,←mul_assoc y]
  refine mul_le_mul_of_nonneg_left ?_ (FSM.ww_nonneg _ (sub_nonneg.mpr ht) _)
  let z := y * u * tau l i * v
  have h := charged_swap (fun _ : X l => a) zero_le_one
    (fun _ => (abs_of_nonneg ha').le.trans ha) k (y*u) v i.1 (FSM.tip i)
  rw [charged_const] at h
  have he := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^q)
  have hs := mul_le_mul_of_nonneg_left
    (abs_le.mp (Clock.casimir_word_bound B hB q z)).1 (bias_pos a k z).le
  change 2^q * (weight 0 z * bias a k z) ≤ _ at he
  change _ ≤ bias a k z * _
  linarith only [he,hs]

def tax (r q k : ℕ) := 2^q * price 1 k * (6 * (V r:ℝ))

theorem one_slot {r : ℕ} (hr : r ≤ l)
    (P : Expansion (boxSites r l) G q 1 n) (j : G) (k : ℕ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (ht : 0 ≤ t) (hb : t ≤ β/2) (hβ : 0 < β) :
    singleTerm P β t a k j / base l β a k ≤
      radius (boxSites r l) β a k q + (drift n k a + t * tax r q k) := by
  let B := boxSites r l
  let J := free B G {j}
  have hj : 0 < ((slide B j.val).card:ℝ) := by
    rw [slide,card_map,show B.card = V r from boxSites_card hr]
    exact volume_pos _
  have hn (x : Perm (X l)) : 0 ≤ prior β t (marked univ (-a) k) x := by
    exact sum_nonneg fun y _ => mul_nonneg (FSM.ww_nonneg _ (sub_nonneg.mpr hb) _)
      (marked_nonneg _ _ _ _)
  have hp : 0 ≤ price 1 k := by unfold price; positivity
  have hh := omit_total J hn (prior_bound P j k ha hb) (drift_nn _ _ ha)
    (by positivity) (prior_cost hj q k ha' ha hb) ht
  rw [join_prior,join_prior] at hh
  have he : (Jᶜ.card:ℝ) ≤ 6 * (V r:ℝ) := by
    have hm : Jᶜ = touch (slide B j.val) := by
      ext e; simp [J,free]
    rw [hm]
    have hu := touch_le (slide B j.val)
    rw [slide,card_map,show B.card = V r from boxSites_card hr] at hu
    exact_mod_cast hu
  rw [← radius_move _ _ _ _ _ j.val,radius,law_total]
  apply (div_le_div_of_nonneg_right hh (base_pos _ hβ a k).le).trans
  rw [add_div,mul_div_assoc,show total l β (marked univ (-a) k) = base l β a k from rfl,
    div_self (base_pos l hβ a k).ne',mul_one]
  refine add_le_add le_rfl (add_le_add le_rfl ?_)
  unfold tax
  rw [mul_assoc t]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) ht

end FTOD.EndWindow
