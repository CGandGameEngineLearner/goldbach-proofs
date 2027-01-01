import Conjectures.EdgePublic.FerroFixedLengthConcentration.ClockSpinInduct

noncomputable section
namespace FTOD.FixedClock.Spin
open Finset CD
open scoped Classical Topology

open Filter
variable {Ω J I : Type} [Fintype Ω] [Fintype J] [Fintype I]
  {w : Ω → ℝ} {t ε d : ℝ}

lemma calm_add {P Q : Ω → J → ℝ} (hw : ∀ u, 0 ≤ w u)
    (hP : Calm w P (ε/2) (2*d)) (hQ : Calm w Q (ε/2) (2*d)) :
    Calm w (fun u j => P u j + Q u j) ε d := by
  intro c hc
  let f (P : Ω → J → ℝ) (u : Ω) := ∑ j, c j * (P u j - mu w P j)
  have ht (u : Ω) :
      w u * Real.exp (d * ∑ j, c j * (P u j + Q u j -
        mu w (fun v i => P v i + Q v i) j)) ≤
        (w u * Real.exp (2*d * f P u) + w u * Real.exp (2*d * f Q u))/2 := by
    rw [← mul_add, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (hw u)
    have he : (∑ j, c j * (P u j + Q u j - mu w (fun v i => P v i + Q v i) j)) =
        f P u + f Q u := by
      unfold f mu
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [mul_add,sum_add_distrib]
      ring
    have h := convexOn_exp.2 (Set.mem_univ (2*d*f P u)) (Set.mem_univ (2*d*f Q u))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul] at h
    rw [he,show d*(f P u+f Q u) = 1/2*(2*d*f P u)+1/2*(2*d*f Q u) by ring]
    linarith only [h]
  refine (sum_le_sum fun u _ => ht u).trans ?_
  rw [← sum_div,sum_add_distrib]
  have hu := hP c hc
  have hv := hQ c hc
  rw [show ε/2*(2*d) = ε*d by ring] at hu hv
  unfold f
  linarith only [hu,hv]

lemma cheap_add {P Q : (I → Bool) → ℝ} (hP : Cheap I P) (hQ : Cheap I Q) :
    Cheap I (fun b => P b + Q b) := by
  intro ε he
  obtain ⟨d,hd,hu,hv⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
    ((hP _ (half_pos he)).and (hQ _ (half_pos he)))).exists
  refine Price.below ?_ (half_pos hd)
  intro Ω J io ij w y t h
  apply calm_add (show Good w (fun u (p : J × I) => y u p.1 p.2) t from h).nn
  · rw [show 2*(d/2*t)=d*t by ring];exact hu h
  · rw [show 2*(d/2*t)=d*t by ring];exact hv h

lemma cheap_sum {A : Type} (S : Finset A) (F : A → (I → Bool) → ℝ)
    (hf : ∀ i, Cheap I (F i)) : Cheap I (fun b => ∑ i ∈ S, F i b) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ε he
    refine Price.below ?_ one_pos
    intro Ω J io ij w y t h c _
    unfold Window at h
    simp only [sum_empty,mu,mul_zero,sum_const_zero,sub_zero,Real.exp_zero,mul_one,h.sum]
    have := h.ht
    apply Real.one_le_exp_iff.mpr
    positivity
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact cheap_add (hf i) ih

lemma cheap_multiple {P : (I → Bool) → ℝ} (hP : Cheap I P) {r : ℝ} (hr : |r| ≤ 1) :
    Cheap I (fun b => r * P b) := by
  intro ε he
  refine (hP _ he).mono ?_
  intro d hd Ω J io ij w y t h c hc
  have hu := hd h (fun j => c j * r) fun j => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hr).trans (hc j)
  refine le_trans (le_of_eq ?_) hu
  refine sum_congr rfl fun u _ => ?_
  congr 3
  refine sum_congr rfl fun j _ => ?_
  simp only [mu,mul_left_comm (w _) r,← Finset.mul_sum]
  ring

lemma cheap_up (A : Finset I) : Cheap I (up A) := by
  intro ε he
  exact (all_up _ A (Fintype.card_coe A).le ε he).mono fun _ ha => Price.restrict A ha

end FTOD.FixedClock.Spin
