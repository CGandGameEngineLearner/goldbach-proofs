import Conjectures.EdgePublic.TothHiddenClockThreshold.HistJensen

namespace History726
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

private lemma affine_bl {g : (ℕ → ℝ) → ℝ} (hg : bl g) {m : ℝ} (hm : |m| ≤ 1) :
    bl (fun x => (1 / 2 : ℝ) * (g x - m)) := by
  refine ⟨fun x => ?_, fun x y a h => ?_⟩
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2)]
    linarith [abs_sub (g x) m, hg.1 x]
  · rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2)]
    linarith [hg.2 x y a h, abs_nonneg (g x - g y)]

private lemma affine_moment {d l : ℕ} (hd : 3 ≤ d) {a t : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (g : (ℕ → ℝ) → ℝ) (m : ℝ) :
    moment d l a t (fun x => (1/2:ℝ) * (g x - m)) =
      (1/4:ℝ) * (var d l a t g + (avg d l t (fun σ => g (ranks d l σ)) - m)^2) := by
  rw [← err_eq hd ha hat]
  unfold moment err
  simp_rw [avg_mul_const, avg_sub, avg_const, mul_pow]
  rw [avg_mul_const]
  norm_num

private lemma affine_P {k : ℕ} (hk : 1 ≤ k) (s : ℝ) (F : Equiv.Perm (Fin k) → ℝ) (m : ℝ) :
    P_t k s (fun π => (1/2:ℝ) * (F π - m)) = fun π => (1/2:ℝ) * (P_t k s F π - m) := by
  let G := fun π => (1/2:ℝ) * (F π - m)
  have e : (fun π => (F π - m) - G π) = G := by
    funext π
    unfold G
    ring
  have e' := congrArg (P_t k s) e
  change P_t k s (fun π => (F π - m) - G π) = P_t k s G at e'
  rw [P_t_sub k s (fun π => F π - m) G, P_t_sub k s F (fun _ => m), P_t_const hk] at e'
  change P_t k s G = _
  funext π
  have := congrFun e' π
  dsimp only at this ⊢
  linarith

private lemma affine_inner {k : ℕ} (hk : 1 ≤ k) (s : ℝ) (F : Equiv.Perm (Fin k) → ℝ) (m : ℝ) :
    let G := fun π => (1/2:ℝ) * (F π - m)
    unifK k (fun π => G π * P_t k s G π) =
      (1/4:ℝ) * (unifK k (fun π => F π * P_t k s F π) -
        unifK k F * unifK k F + (unifK k F - m)^2) := by
  intro G
  have e : (fun π => G π * P_t k s G π) =
      fun π => (1/4:ℝ) * (F π * P_t k s F π -
        m * F π - m * P_t k s F π + m^2) := by
    funext π
    unfold G
    rw [affine_P hk]
    ring
  rw [e,unifK_smul,unifK_add,unifK_sub,unifK_sub,unifK_smul,unifK_smul,
    unifK_P_t hk, unifK_const]
  ring

/-- Center at either mean to bound both signs of the variance difference.
This avoids a separate transfer estimate for the mean at the final time. -/
theorem center_compare {d l k : ℕ} (hd : 3 ≤ d) {a t : ℝ} (ha : 0 ≤ a)
    (hat : a ≤ t) (hk : 1 ≤ k) (s η C : ℝ)
    (moment_bound : ∀ g, bl g →
      let F := fun π : Equiv.Perm (Fin k) => g (fun i => η * ranksK k π i)
      |moment d l a t g - unifK k (fun π => F π * P_t k s F π)| ≤ C)
    (g : (ℕ → ℝ) → ℝ) (hg : bl g) :
    |var d l a t g - covK k s η g| ≤ 4*C := by
  let F := fun π : Equiv.Perm (Fin k) => g (fun i => η * ranksK k π i)
  let x := avg d l t (fun σ => g (ranks d l σ))
  let y := unifK k F
  have hx : |x| ≤ 1 := (avg_abs_le d l (ha.trans hat) _).trans
    ((avg_mono d l t (ha.trans hat) _ (fun _ => 1) fun _ => hg.1 _).trans_eq (avg_const d l t 1))
  have hy : |y| ≤ 1 := by
    have hh : |y| ≤ unifK k (fun π => |F π|) := by
      unfold y unifK
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    exact hh.trans ((unifK_mono fun π => hg.1 _).trans_eq (unifK_const k 1))
  have cmp (m : ℝ) (hm : |m| ≤ 1) :
      |(1/4:ℝ) * (var d l a t g + (x-m)^2) -
        (1/4:ℝ) * (covK k s η g + (y-m)^2)| ≤ C := by
    have h := moment_bound _ (affine_bl hg hm)
    let G := fun π => (1/2:ℝ) * (F π - m)
    change |moment d l a t (fun x => (1/2:ℝ) * (g x - m)) -
      unifK k (fun π => G π * P_t k s G π)| ≤ C at h
    have h1 := affine_inner hk s F m
    rw [affine_moment hd ha hat, h1] at h
    exact h
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp (cmp x hx)).1, sq_nonneg (y-x)]
  · linarith only [(abs_le.mp (cmp y hy)).2, sq_nonneg (x-y)]

end History726
