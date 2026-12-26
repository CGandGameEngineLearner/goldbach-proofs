import Conjectures.Goldbach.Ogp06ModelDivisor.Joint.Congruence

noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

lemma log_power (hl : 0 < log H) (E : ℝ) :
    log H ^ E = exp (E*center H) := by rw [Real.rpow_def_of_pos hl,center,mul_comm]

lemma rate_exp (hl : 0 < log H) (E : ℝ) : rate H E = H * exp (E*center H) := by
  rw [rate,log_power hl]

lemma center_top {γ : ℝ} (h : 0 < γ) (C : ℝ) :
    ∀ᶠ H : ℕ in atTop, C ≤ γ*center H :=
  (centers.const_mul_atTop h).eventually_ge_atTop _

lemma squeeze_exp {a b c x y : ℝ} (hx : 0 ≤ x) (hb : b ≤ a+2*y) (hc : c ≤ a)
    (hy : 2 ≤ y) :
    exp (2*y)*(x * exp b)+x*exp c + x*exp c ≤ x*exp (a+6*y) := by
  have h₁ := Real.exp_le_exp.mpr (show 2*y+b ≤ a+4*y by linarith)
  have h₂ := Real.exp_le_exp.mpr (show c ≤ a+4*y by linarith)
  have h₃ : 3*exp (a+4*y) ≤ exp (a+6*y) := by
    have ht : 3 ≤ exp (2*y) := by linarith only [hy,Real.add_one_le_exp (2*y)]
    exact (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1;ring)
  rw [mul_left_comm,← Real.exp_add,← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂,h₃]) hx

theorem joint_sieve (hh : h ≠ 0) (hu : Rising U) (M : ℕ) (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ A B : ℕ → ℕ → ℝ, Under A U → Under B (poly M) →
      jointSum h H (prodAt A) (prodAt B) ≤ H * exp (loadSum A B (primes H)+δ*center H) := by
  let γ := δ/6
  have hγ : 0 < γ := by unfold γ;positivity
  obtain ⟨C,hC,hc⟩ := small_joint hh hu M (-4-2*γ)
  filter_upwards [hc,transfer_outer h hu M hγ (-4),load_nontrivial,center_top hγ C,
    center_top hγ 2,outer_mass 2 (by norm_num) hγ,horizon_zoom.cap,logs.eventually_gt_atTop 0]
    with H h₁ h₂ h₃ h₄ h₅ h₆ hz hl A B ha hb
  refine (h₂ _ _ ha hb).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (h₁ _ _ ha hb) (by positivity)) le_rfl).trans ?_)
  have ht : log H ^ (2*γ) * rate H (-4-2*γ) = rate H (-4) := by
    rw [mul_comm,rate_mul hl,sub_add_cancel]
  rw [mul_add,ht,rate_exp hl,log_power hl,mul_assoc 2,
    show δ*center H = 6*(γ*center H) by unfold γ;ring]
  exact squeeze_exp (Nat.cast_nonneg H)
    (by linarith only [h₄,h₆,loadSet ha hb hz]) (h₃ _ _ _ _ ha hb) h₅

theorem joint_log (hh : h ≠ 0) (hu : Rising U) (M : ℕ) (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ A B : ℕ → ℕ → ℝ, Under A U → Under B (poly M) →
      ∀ E : ℝ, loadSum A B (primes H) ≤ E*center H →
        jointSum h H (prodAt A) (prodAt B) ≤ rate H (E+δ) := by
  filter_upwards [joint_sieve hh hu M hd,logs.eventually_gt_atTop 0] with H h hl A B ha hb E he
  rw [rate_exp hl,add_mul]
  exact (h _ _ ha hb).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (add_le_add he le_rfl)) (Nat.cast_nonneg _))

end OGP.Model
end
