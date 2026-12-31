import Conjectures.TriangleLogSaving.Eg05.Period

open Finset Conjectures.Goldbach.Ogp07.Peluse OGPLongProof.High
open scoped Classical BigOperators
noncomputable section
namespace EG05.Uniform

def length3 (H : ℕ) := 6*H*(6*H*(2*H))

lemma long_pad {H M D d : ℕ} (h : 1 ≤ H) (e : M = D*H)
    (g : 100 ≤ D) (r : d ≤ D) :
    2*M^3+1+2*d*(2*length3 H+1) < 8*M^3 := by
  have hp : 1 ≤ H^3 := one_le_pow₀ h
  have ht : 1 ≤ D*H^3 := Nat.mul_pos (by omega) hp
  have hl : 10000*(D*H^3) ≤ M^3 := by
    rw [e,mul_pow,←mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right D
      (Nat.pow_le_pow_left g 2)).trans_eq (by ring))
  have hu : 2*d*(2*length3 H+1) ≤ 2*D*(145*H^3) := by
    apply Nat.mul_le_mul (by omega)
    rw [show 2*length3 H = 144*H^3 by unfold length3; ring]
    omega
  rw [show 2*D*(145*H^3) = 290*(D*H^3) by ring] at hu
  omega

variable {M D H d E N : ℕ} [NeZero N] {f : ℤ → ℝ}

lemma long_gowers (hf : Limited (2*M^3) f) (hn : N = 8*M^3) (h : 1 ≤ H)
    (e : M = D*H) (g : 100 ≤ D) (r : d ≤ D) (hd : 2 ≤ d)
    (hb : ‖cube d (restrict N f)‖ ≤ ((D:ℝ)^(E+3*d+1))⁻¹) :
    normBox N (length3 H) (fun _ : Fin d => 1) (cf f) ≤ ((D:ℝ)^E)⁻¹ := by
  have h₀ := hf.period_box hd ((long_pad h e g r).trans_eq hn.symm)
  have hu : (N:ℝ)/(↑(2*length3 H+1:ℕ):ℝ) ≤ (D:ℝ)^3 := by
    rw [div_le_iff₀ (by positivity)]
    have hl : N ≤ D^3*(2*length3 H+1) := by
      rw [hn,e,mul_pow,←mul_assoc,mul_comm 8,mul_assoc]
      apply Nat.mul_le_mul_left
      rw [show 2*length3 H = 144*H^3 by unfold length3; ring]
      omega
    exact_mod_cast hl
  have gp : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have g0 : 0 < (D:ℝ) := by linarith
  have hg := hb.trans (inv_anti₀ (by positivity)
    (pow_le_pow_right₀ gp (show E+3*d ≤ E+3*d+1 by omega)))
  apply h₀.trans ((mul_le_mul (pow_le_pow_left₀ (by positivity) hu d) hg
    (by positivity) (by positivity)).trans ?_)
  rw [←pow_mul,pow_add,mul_inv]
  exact le_of_eq (by field_simp)

lemma decay {T : ℕ} {x : ℝ}
    (ht : 100 ≤ T) (hb : linBoxC 3 * 4 + linBoxD 3 * 5 ≤ T)
    (h : 1 ≤ H) (e : M = D*H) (g : D = T^18)
    (hx : x^16 ≤ linBoxC 3 * (4*(D:ℝ)⁻¹) +
      linBoxD 3 * (↑(2*(2*H)+1:ℕ)/(M:ℝ))) :
    x ≤ (T:ℝ)⁻¹ := by
  have ht0 : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have ht1 : 1 ≤ (T:ℝ) := by linarith [show (100:ℝ) ≤ T by exact_mod_cast ht]
  have hd0 : 0 < (D:ℝ) := by rw [g]; positivity
  have hg : (↑(2*(2*H)+1:ℕ)/(M:ℝ)) ≤ 5*(D:ℝ)⁻¹ := by
    rw [e,Nat.cast_mul,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) hd0]
    exact_mod_cast (show (2*(2*H)+1)*D ≤ 5*(D*H) from (Nat.mul_le_mul_right D
      (show 2*(2*H)+1 ≤ 5*H by omega)).trans_eq (by ring))
  apply le_of_pow_le_pow_left₀ (show (16:ℕ) ≠ 0 by decide) (by positivity)
  refine hx.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hg
    (linBoxD_pos 3).le) _).trans ?_)
  rw [← mul_assoc,← mul_assoc,← add_mul,g,Nat.cast_pow,inv_pow]
  apply (mul_le_mul_of_nonneg_right (hb.trans (Nat.cast_le.mpr (Nat.le_pow
    (show 0 < 2 by decide)))) (by positivity)).trans
  rw [Nat.cast_pow]
  exact le_of_eq (by field_simp)

def oct (M : ℕ) (f : ℤ → ℝ) (u : ℤ) :=
  𝔼 t ∈ sym M, 𝔼 r ∈ sym M, 𝔼 y ∈ sym M, 𝔼 x ∈ sym M,
    test M f (quad x y r t) u ^ 2

lemma oct_nonneg (M : ℕ) (f : ℤ → ℝ) (u : ℤ) : 0 ≤ oct M f u :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    expect_nonneg fun _ _ => sq_nonneg _

def ScoreRule (d C R : ℕ) :=
  ∀ {T M N : ℕ} [NeZero N], R ≤ T → T^C ≤ M → T^18 ∣ M → N = 8*M^3 →
  ∀ {f : ℤ → ℝ}, Limited (2*M^3) f →
    ‖cube d (restrict N f)‖ ≤ ((T:ℝ)^C)⁻¹ →
    (∑ u ∈ sym (M^3), oct M f u) ≤ (N:ℝ) * (T:ℝ)⁻¹

lemma oct_score (M N : ℕ) (f : ℤ → ℝ) :
    (N:ℝ)⁻¹ * ∑ u ∈ sym (M^3), oct M f u =
      𝔼 t ∈ sym M, 𝔼 r ∈ sym M, 𝔼 y ∈ sym M, 𝔼 x ∈ sym M,
        score N M f (quad x y r t) := by
  simp only [oct,score,expect_eq_sum_div_card,←sum_div,←mul_sum]
  simp only [sum_comm (s:=sym (M^3)),sum_div,mul_sum,mul_div_assoc']

theorem score_rule : ∃ d C R : ℕ, 2 ≤ d ∧ 1 ≤ C ∧ 100 ≤ R ∧ ScoreRule d C R := by
  obtain ⟨d,E,t,hd,he,ht,hu⟩ := plane 4 (by decide)
  obtain ⟨r,hr⟩ := exists_nat_gt (linBoxC 3*4 + linBoxD 3*5)
  refine ⟨d,18*(E+3*d+1),100+d+t+r,by omega,by omega,by omega,?_⟩
  intro T M N _ hT hm hm' hn f hf hg
  let D := T^18
  obtain ⟨H,hH⟩ := hm'
  have hD : T ≤ D := Nat.le_pow (by decide)
  have hp : 1 ≤ D := by omega
  have hh : D^E ≤ H := by
    apply Nat.le_of_mul_le_mul_left _ hp
    change M = D*H at hH
    rw [← hH,←pow_succ']
    rw [pow_mul] at hm
    exact (Nat.pow_le_pow_right hp (show E+1 ≤ E+3*d+1 by omega)).trans hm
  have h : 1 ≤ H := (one_le_pow₀ hp).trans hh
  have hl : 2*(2*H)+1 ≤ M := by
    apply le_trans (show 2*(2*H)+1 ≤ 5*H by omega)
    exact (Nat.mul_le_mul_right H (show 5 ≤ D by omega)).trans_eq hH.symm
  have hm0 : 1 ≤ M := by omega
  have hn' : 2*M^3+1 ≤ N := by have := one_le_pow₀ (n:=3) hm0; omega
  have hb := long_gowers (E:=E) hf hn h (show M = D*H from hH)
    (by omega) (by omega : d ≤ D) (by omega)
    (by rw [show D = T^18 by rfl,Nat.cast_pow,←pow_mul]; exact hg)
  have hs := hu.score hm0 hn' hl (by omega : t ≤ D) hh (le_refl _)
    (hf.triple (by omega)) hb
  rw [← inv_mul_le_iff₀ (by exact_mod_cast NeZero.pos N : (0:ℝ) < N), oct_score]
  exact expect_le sym_ne fun b _ => expect_le sym_ne fun a _ =>
    decay (by omega) (hr.le.trans (by exact_mod_cast (show r ≤ T by omega)))
      h hH rfl (hs a b)

end EG05.Uniform
end
