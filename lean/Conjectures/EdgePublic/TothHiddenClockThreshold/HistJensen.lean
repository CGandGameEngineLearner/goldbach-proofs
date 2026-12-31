import Conjectures.EdgePublic.TothHiddenClockThreshold.HistBase

-- Uses the public TorusModel, PoissonInsertion and SymRankBasics lemmas from
-- Conjectures.EdgePublic.TothEarlyWindowSharpCovariance (Apache-2.0).
namespace History726

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

private theorem avg_jensen {d l : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (f : Equiv.Perm (X d l) → ℝ) (m : ℝ) :
    (avg d l s f - m)^2 ≤ avg d l s (fun σ => (f σ - m)^2) := by
  have h := avg_cs_sq d l hs (fun σ => f σ - m) (fun _ => 1)
  simp only [mul_one, one_pow, avg_const] at h
  rw [avg_sub,avg_const] at h
  exact h

theorem err_mono {d l : ℕ} (hd : 3 ≤ d) {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t)
    (g : (ℕ → ℝ) → ℝ) (m : ℝ) : err d l a t g m ≤ err d l b t g m := by
  let F := fun σ : Equiv.Perm (X d l) => avg d l (t-b) (fun τ => g (ranks d l (τ*σ)))
  have hba := sub_nonneg.mpr hab
  have hb := avg_split_left d l ha hba (fun σ => (F σ - m)^2)
  rw [show a + (b-a)=b by ring] at hb
  change _ ≤ avg d l b (fun σ => (F σ - m)^2)
  rw [hb]
  unfold err
  apply avg_mono d l a ha
  intro σ
  have hc := avg_split_left d l hba (sub_nonneg.mpr hbt) (fun τ => g (ranks d l (τ*σ)))
  rw [show b-a+(t-b) = t-a by ring] at hc
  simp only [mul_assoc] at hc
  rw [hc]
  exact avg_jensen hba (fun υ => F (υ*σ)) m

theorem err_eq {d l : ℕ} (hd : 3 ≤ d) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (g : (ℕ → ℝ) → ℝ) (m : ℝ) :
    err d l a t g m = var d l a t g + (avg d l t (fun σ => g (ranks d l σ)) - m)^2 := by
  let F := fun σ : Equiv.Perm (X d l) => avg d l (t-a) (fun τ => g (ranks d l (τ*σ)))
  have he := avg_split_left d l ha (sub_nonneg.mpr hat) (fun σ => g (ranks d l σ))
  rw [show a + (t-a)=t by ring] at he
  change avg d l t (fun σ => g (ranks d l σ)) = avg d l a F at he
  unfold var
  rw [he]
  change avg d l a (fun σ => (F σ - m)^2) = avg d l a (fun σ => F σ ^ 2) -
    (avg d l a F)^2 + (avg d l a F - m)^2
  have hfun : (fun σ => (F σ - m)^2) =
      (fun σ => F σ ^ 2 - (2*m) * F σ + m^2) := by
    funext σ
    ring
  rw [hfun,avg_add,avg_sub,avg_mul_const,avg_const]
  ring

theorem err_small {d l : ℕ} (hd : 3 ≤ d) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (g : (ℕ → ℝ) → ℝ) (hg : bl g) (m : ℝ) (hm : |m| ≤ 1) :
    err d l a t g m ≤ 4 := by
  unfold err
  apply avg_le_const d l a 4 ha
  intro σ
  let F := fun τ : Equiv.Perm (X d l) => g (ranks d l (τ*σ))
  have hta := sub_nonneg.mpr hat
  have hh : |avg d l (t-a) F| ≤ 1 := (avg_abs_le d l hta F).trans
    (avg_le_const d l _ _ hta _ (fun _ => hg.1 _))
  have hb : |avg d l (t-a) F - m| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add hh hm).trans (by norm_num))
  exact (sq_le_sq.mpr (hb.trans (le_abs_self _))).trans (by norm_num)

end History726
