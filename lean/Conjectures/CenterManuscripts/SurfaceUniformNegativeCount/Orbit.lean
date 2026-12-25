import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryOrders.Final2
import Conjectures.CenterManuscripts.SurfaceGrowthGap.CountWords

namespace SGrid
open Filter Topology Polynomial SIO
noncomputable section

open SurfaceCore SurfaceDigitLength SurfaceGrowthGap
abbrev Word := List (Fin 3)

variable {K a b c : ℂ} {s : Fin 3 → ℂ}

lemma factor_gt (h : GrowHypC K a b c s) : 1 < ‖K‖ / 2 := by
  linarith [h.big, h.pos 0, h.pos 1, h.pos 2, norm_nonneg a, norm_nonneg b, norm_nonneg c]

lemma dominant (h : GrowHypC K a b c s) (i : Fin 3) (w : Word) (hr : Reduced (i :: w)) :
    ‖s i‖ < ‖act K a b c (i :: w) s i‖ ∧
    ∀ j, j ≠ i → ‖act K a b c (i :: w) s j‖ < ‖act K a b c (i :: w) s i‖ := by
  obtain ⟨hp, hd, hg⟩ := growC h w i hr
  have hk := factor_gt h
  constructor
  · refine lt_of_lt_of_le ?_ ((le_self_pow₀ hk.le (Nat.succ_ne_zero _)).trans hg)
    linarith [s_le_sum s i, h.big, norm_nonneg a, norm_nonneg b, norm_nonneg c]
  · exact fun j hj => lt_of_lt_of_le (lt_mul_of_one_lt_left (zero_lt_one.trans_le (hp j)) hk)
      (hd j hj)

lemma orbit_inj (h : GrowHypC K a b c s) :
    ∀ {w u : Word}, Reduced w → Reduced u → act K a b c w s = act K a b c u s → w = u := by
  intro w
  induction w with
  | nil =>
    intro u _ hu he
    cases u with
    | nil => rfl
    | cons i u =>
      have hh := (dominant h i u hu).1
      rw [← he] at hh
      exact (lt_irrefl _ hh).elim
  | cons i w ih =>
    intro u hw hu he
    cases u with
    | nil =>
      have hh := (dominant h i w hw).1
      rw [he] at hh
      exact (lt_irrefl _ hh).elim
    | cons j u =>
      have hij : i = j := by
        by_contra hn
        have hh := (dominant h i w hw).2 j (Ne.symm hn)
        rw [he] at hh
        exact hh.not_ge ((dominant h j u hu).2 i hn).le
      subst j
      have hs := congrArg (vieta K a b c i) he
      rw [SurfaceDigitLength.act_cons, SurfaceDigitLength.act_cons, SurfaceCore.vieta_vieta, SurfaceCore.vieta_vieta] at hs
      rw [ih (SurfaceDigitLength.reduced_tail hw) (SurfaceDigitLength.reduced_tail hu) hs]

set_option maxHeartbeats 1500000 in
lemma powers (h : GrowHypC K a b c s) (w : Word) (hr : Reduced w) (i : Fin 3) :
    (‖K‖ / 2) ^ expVec w i ≤ ‖act K a b c w s i‖ := by
  induction w generalizing i with
  | nil => rw [expVec, pow_zero]; exact h.pos i
  | cons l w ih =>
    have hr' := SurfaceDigitLength.reduced_tail hr
    by_cases hli : i = l
    · subst l
      obtain ⟨j,k,hj,hk,hjk,hall,hl,hv⟩ := vieta_split K a b c i
      let p := act K a b c w s
      let u := ‖K‖ / 2
      have h1 : 1 < u := factor_gt h
      have h0 : 0 ≤ u := by linarith
      have hp (m) : 1 ≤ ‖p m‖ := (one_le_pow₀ h1.le).trans (ih hr' m)
      have hprod : 1 ≤ ‖p j‖ * ‖p k‖ := one_le_mul_of_one_le_of_one_le (hp _) (hp _)
      have hsub : ‖linC a b c i‖ + ‖p i‖ ≤ u * (‖p j‖ * ‖p k‖) := by
        cases w with
        | nil =>
          apply le_trans _ (le_mul_of_one_le_right h0 hprod)
          change ‖linC a b c i‖ + ‖s i‖ ≤ ‖K‖ / 2
          linarith [h.big, s_le_sum s i]
        | cons l v =>
          have hil : i ≠ l := by simpa using hr 0 (by simp)
          have hli : ‖p i‖ < ‖p l‖ := (dominant h l v hr').2 i hil
          have hle : ‖p l‖ ≤ ‖p j‖ * ‖p k‖ := by
            rcases hall l with h' | h' | h'
            · exact (hil h'.symm).elim
            · rw [h']; exact le_mul_of_one_le_right (norm_nonneg _) (hp _)
            · rw [h']; exact le_mul_of_one_le_left (norm_nonneg _) (hp _)
          have hlin : ‖linC a b c i‖ + 1 ≤ u := by
            unfold u
            linarith [h.big, h.pos 0, h.pos 1, h.pos 2]
          nlinarith [mul_le_mul_of_nonneg_right hlin (by positivity : 0 ≤ ‖p j‖ * ‖p k‖),
            le_mul_of_one_le_right (norm_nonneg (linC a b c i)) hprod]
      have he : othSum (expVec w) i = expVec w j + expVec w k := by
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp [othSum] at hj hk hjk ⊢ <;> first | rfl | exact add_comm _ _
      rw [expVec_cons_self, he, pow_add, pow_one, pow_add, SurfaceDigitLength.act_cons, hv]
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul (ih hr' j) (ih hr' k)
        (pow_nonneg h0 _) (norm_nonneg _)) h0)
      have hb := norm_sub_le (K * p j * p k + linC a b c i - p i) (linC a b c i - p i)
      rw [show K * p j * p k + linC a b c i - p i - (linC a b c i - p i) = K * p j * p k by ring,
        norm_mul, norm_mul] at hb
      unfold u at hsub
      change ‖K‖ / 2 * (‖p j‖ * ‖p k‖) ≤ ‖K * p j * p k + linC a b c i - p i‖
      linarith [norm_sub_le (linC a b c i) (p i)]
    · rw [expVec_cons_ne l i hli, SurfaceDigitLength.act_cons, vieta_other _ _ _ _ _ _ hli]
      exact ih hr' i

variable {D : Data} {X : Aux D} {T : ℂ} {C2 : ℕ}
lemma growth (B : BigC D X C2 T) : GrowHypC (ev D.K T) (ev D.a T) (ev D.b T)
    (ev D.c T) (seedC D T) := by
  rw [seedC_val]
  refine ⟨?_, by simpa using B.gbig⟩
  intro j
  fin_cases j
  · exact B.pos0
  · exact B.pos1
  · exact B.pos2

end
end SGrid
