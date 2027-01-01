import Conjectures.EdgePublic.FerroFixedLengthConcentration.ReadResult
import Conjectures.EdgePublic.FerroFixedLengthConcentration.Estimate
import Conjectures.EdgePublic.FerroFixedLengthConcentration.Pattern

noncomputable section
namespace FTOD.FLC
open Finset Equiv FixedClock
open scoped Classical

variable {l D : ℕ} {β δ K : ℝ}

lemma replace_step (hb : 0 < β) (hs : dt β D ≤ 1) (t : ℝ)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (P : FixedClock.Path l D → ℝ) (hp : SafeTilt δ P)
    (f : Bits l D → ℝ) (hk : 0 < K)
    (hf : ∀ z : Slot l D, ∀ b c : Bits l D, (∀ i, i ≠ z → b i = c i) → |f b - f c| ≤ K)
    (A : Finset (Slot l D)) (z : Slot l D) (hz : z ∉ A) :
    expect D β t (fun p u => P p *
      (mix (patch (dt β D) A (mask p) u) f -
        mix (patch (dt β D) (insert z A) (mask p) u) f)) ≤
      K * (1000000*((dt β D)^2+δ) * fee β t P) := by
  let F (b : Bits l D) (u : Spins l D) := slope z (patch (dt β D) A b u) f / K
  have hF (b : Bits l D) (u : Spins l D) : |F b u| ≤ 1 := by
    unfold F
    rw [abs_div,abs_of_pos hk,div_le_one hk]
    exact slope_bound z (patch_coin (gap_nn hb D) _ _ _) (hf z)
  have hi (a b : Bits l D) (u : Spins l D) (hh : ∀ i, i ≠ z → a i = b i) :
      F a u = F b u := by
    unfold F
    rw [slope_congr (g:=patch (dt β D) A b u) (fun i h => by simp [patch,hh i h]) f]
  let R (p : FixedClock.Path l D) (u : Spins l D) :=
    P p * (bit p z - chance (dt β D) u z) * F (mask p) u
  have he (p : FixedClock.Path l D) (u : Spins l D) :
      P p * (mix (patch (dt β D) A (mask p) u) f -
        mix (patch (dt β D) (insert z A) (mask p) u) f) = K * R p u := by
    rw [patch_step _ A z hz]
    unfold R F
    field_simp
  simp only [he]
  rw [exp_mul]
  exact mul_le_mul_of_nonneg_left ((le_abs_self (expect D β t R)).trans
    (bit_read hb hs t hd hd' P hp z F hF hi)) hk.le

lemma replace_sub (hb : 0 < β) (hs : dt β D ≤ 1) (t : ℝ)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (P : FixedClock.Path l D → ℝ) (hp : SafeTilt δ P)
    (f : Bits l D → ℝ) (hk : 0 < K)
    (hf : ∀ z : Slot l D, ∀ b c : Bits l D, (∀ i, i ≠ z → b i = c i) → |f b - f c| ≤ K)
    (A : Finset (Slot l D)) :
    expect D β t (fun p u => P p * (f (mask p) - mix (patch (dt β D) A (mask p) u) f)) ≤
      (A.card : ℝ) * (K * (1000000*((dt β D)^2+δ) * fee β t P)) := by
  induction A using Finset.induction_on with
  | empty =>
    have he (p : FixedClock.Path l D) (u : Spins l D) :
        mix (patch (dt β D) ∅ (mask p) u) f = f (mask p) := by
      rw [show patch (dt β D) ∅ (mask p) u =
        (fun z => if mask p z then 1 else 0) from funext fun _ => ite_eq_right (notMem_empty _)]
      exact mix_det (mask p) f
    simp only [he,sub_self,mul_zero,expect,sum_const_zero,card_empty,Nat.cast_zero,
      zero_mul,le_refl]
  | @insert z A hz ih =>
    have h := add_le_add ih (replace_step hb hs t hd hd' P hp f hk hf A z hz)
    rw [card_insert_of_notMem hz,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine le_trans (le_of_eq ?_) h
    simp only [expect, ← sum_add_distrib, ← mul_add, sub_add_sub_cancel]

theorem replace_all (hb : 0 < β) (hs : dt β D ≤ 1) (t : ℝ)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (P : FixedClock.Path l D → ℝ) (hp : SafeTilt δ P)
    (f : Bits l D → ℝ) (hk : 0 < K)
    (hf : ∀ z : Slot l D, ∀ b c : Bits l D, (∀ i, i ≠ z → b i = c i) → |f b - f c| ≤ K) :
    expect D β t (fun p u => P p * (f (mask p) - mix (chance (dt β D) u) f)) ≤
      (Fintype.card (Slot l D) : ℝ) * (K * (1000000*((dt β D)^2+δ) * fee β t P)) := by
  have he (p : FixedClock.Path l D) (u : Spins l D) :
      patch (dt β D) univ (mask p) u = chance (dt β D) u :=
    funext fun i => ite_eq_left (mem_univ i)
  have h := replace_sub hb hs t hd hd' P hp f hk hf univ
  simp only [he,card_univ] at h
  exact h

end FTOD.FLC
