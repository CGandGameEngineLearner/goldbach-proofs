import Conjectures.EdgePublic.FerroHalfCircleClockTail.PulseBase

noncomputable section
namespace FTOD.HalfPulse.Scalar
open Finset
open scoped Classical ComplexConjugate

variable {Ω J I : Type} [Fintype Ω] [Fintype J] [Fintype I]
  {w : Ω → ℝ} {f : Ω → J → ℝ} {ε d p : ℝ}

lemma exp_avg {V : Type} [Fintype V] {g : V → ℝ} (hg : ∀ u, 0 ≤ g u)
    (hs : ∑ u, g u = 1) (a : V → ℝ) :
    Real.exp (∑ u, g u * a u) ≤ ∑ u, g u * Real.exp (a u) := by
  let m := ∑ u, g u * a u
  have h (u : V) : g u * (a u - m + 1) ≤ g u * Real.exp (a u - m) :=
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (hg u)
  have e := sum_le_sum (s:=univ) fun u _ => h u
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,mul_one,
    ← sum_mul,hs,Real.exp_sub,← mul_div_assoc,← sum_div] at e
  rw [show ∑ u, g u * a u = m from rfl] at e
  simpa using (le_div_iff₀ (Real.exp_pos m)).mp e

lemma shrink (hw : ∀ u, 0 ≤ w u) (hs : ∑ u, w u = 1)
    (h : Calm w f ε d) (hd : 0 < d) (hp : 0 < p) (hp' : p ≤ d) : Calm w f ε p := by
  intro c hc
  have ht := h c hc
  let F (u : Ω) := ∑ j, c j*(f u j - mu w f j) - ε*(Fintype.card J:ℝ)
  have shift (v : ℝ) :
      ∑ u, w u * Real.exp (v * F u) =
        (∑ u, w u * Real.exp (v * ∑ j, c j * (f u j - mu w f j))) /
          Real.exp (ε*v*(Fintype.card J:ℝ)) := by
    rw [sum_div]
    apply sum_congr rfl
    intro u _
    rw [show v*F u = v * ∑ j, c j * (f u j - mu w f j) - ε*v*(Fintype.card J:ℝ) by
      unfold F; ring,Real.exp_sub,mul_div_assoc]
  have hu : ∑ u, w u * Real.exp (d*F u) ≤ 1 := by
    rw [shift]
    exact (div_le_one (Real.exp_pos _)).mpr ht
  rw [← div_le_one (Real.exp_pos _),← shift]
  let r := p / d
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : 0 ≤ 1-r := sub_nonneg.mpr ((div_le_one hd).mpr hp')
  have hv (u : Ω) : w u * Real.exp (p * F u) ≤
      r * (w u * Real.exp (d * F u)) + (1-r)*w u := by
    have hi := convexOn_exp.2 (Set.mem_univ (d * F u)) (Set.mem_univ (0:ℝ))
      hr hr' (show r + (1-r) = 1 by ring)
    simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at hi
    rw [show r * (d*F u) = p*F u by unfold r;field_simp] at hi
    linarith only [mul_le_mul_of_nonneg_left hi (hw u)]
  refine (sum_le_sum fun u _ => hv u).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,hs]
  linarith only [mul_le_mul_of_nonneg_left hu hr]

def tall (I : Type) [Fintype I] : ℝ := Fintype.card (Finset I)

theorem tall_pos (I : Type) [Fintype I] : 0 < tall I := by
  unfold tall
  positivity

def under (w : Ω → ℝ) (y : Ω → J → I → Bool) (u : Ω) (j : J) (A : Finset I) :=
  if A = univ then 0 else up A (y u j) - mu w (fun v i => up A (y v i)) j

def Strict (w : Ω → ℝ) (y : Ω → J → I → Bool) (ε d : ℝ) : Prop :=
  ∀ A : Finset I, A ≠ univ → Calm w (fun u j => up A (y u j)) ε d

def goodRate (I : Type) [Fintype I] (p d : ℝ) := 4 * tall I * p ≤ d

theorem changes (hw : ∀ u, 0 ≤ w u) (hs : ∑ u, w u = 1) (he : 0 < ε)
    (hd : 0 < d) (hp : 0 < p) (hpd : goodRate I p d)
    {y : Ω → J → I → Bool} (h : Strict w y ε d)
    (c : J → Finset I → ℝ) (hc : ∀ j A, |c j A| ≤ 4) :
    ∑ u, w u * Real.exp (p * ∑ j, ∑ A, c j A * under w y u j A) ≤
      Real.exp (ε * (4*tall I*p) * (Fintype.card J:ℝ)) := by
  let r := 4*tall I*p
  have hi := tall_pos I
  have ht : 0 < r := by unfold r; positivity
  let g := fun _ : Finset I => (tall I)⁻¹
  have hg (A : Finset I) : 0 ≤ g A := (inv_pos.mpr hi).le
  have hgs : ∑ A, g A = 1 := by
    simp only [g,sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ hi.ne'
  let F (u : Ω) (A : Finset I) := r * ∑ j, c j A / 4 * under w y u j A
  have hav (u : Ω) : p * ∑ j, ∑ A, c j A * under w y u j A = ∑ A, g A * F u A := by
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun A _ => ?_
    simp only [F,g,r,mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    field_simp
  have hb (A : Finset I) : ∑ u, w u * Real.exp (F u A) ≤
      Real.exp (ε*r*(Fintype.card J:ℝ)) := by
    by_cases hu : A = univ
    · simp only [F,under,hu,ite_true,mul_zero,sum_const_zero,Real.exp_zero,mul_one,hs]
      exact Real.one_le_exp_iff.mpr (by positivity)
    have hh := shrink hw hs (h A hu) hd ht hpd (fun j => c j A/4)
      (fun j => by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
                   exact (div_le_one (by norm_num : (0:ℝ) < 4)).mpr (hc j A))
    simpa only [F,under,ite_eq_right hu] using hh
  simp_rw [hav]
  refine (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (exp_avg hg hgs (F u)) (hw u)).trans ?_
  simp only [mul_sum,mul_left_comm (w _) (g _)]
  rw [sum_comm]
  apply le_trans (b:=∑ A, g A * Real.exp (ε*r*(Fintype.card J:ℝ)) )
  · refine sum_le_sum fun A _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hb A) (hg A)
  · rw [← sum_mul,hgs,one_mul]

end FTOD.HalfPulse.Scalar
