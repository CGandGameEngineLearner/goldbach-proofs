import Conjectures.EdgePublic.TothWindowLoopLaplaceLimit.PoisWalk

noncomputable section
open MeasureTheory TothPTL
open Classical
namespace PTLStep

variable {d m : ℕ} {β : ℝ}

private lemma round_mark {F : Mark d → ℝ} (hm : Measurable F)
    (hp : ∀ a, F a ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ a j, 0 < a.1 → F (shiftA a j) = F a) (k : ℕ) (hk : 0 < (k:ℝ)) :
    ∃ (c : Mark d → Fin (k+1)) (w : Fin (k+1) → ℝ),
      (∀ i, MeasurableSet (bins c i)) ∧ Invar (bins c) ∧ (∀ i, 0 ≤ w i) ∧
      Measurable (fun a => w (c a)) ∧
      (∀ a, w (c a) ≤ F a) ∧ (∀ a, F a ≤ w (c a) + 1 / (k:ℝ)) := by
  let c (a : Mark d) : Fin (k+1) := ⟨⌊(k:ℝ) * F a⌋₊,
    Nat.lt_succ_of_le (Nat.floor_le_of_le (mul_le_of_le_one_right hk.le (hp a).2))⟩
  let w (i : Fin (k+1)) := (i.val:ℝ) / k
  have hf : Measurable (fun a => ⌊(k:ℝ) * F a⌋₊) :=
    Nat.measurable_floor.comp (measurable_const.mul hm)
  refine ⟨c,w,?_,?_,fun i => div_nonneg (Nat.cast_nonneg _) hk.le,?_,?_,?_⟩
  · intro i
    have he : bins c i = {a | ⌊(k:ℝ)*F a⌋₊ = i.val} := Set.ext fun _ => Fin.ext_iff
    rw [he]
    exact hf (MeasurableSet.singleton i.val)
  · intro i a j ha _
    have he : c (shiftA a j) = c a := Fin.ext (by simp only [c,hs a j ha])
    simp only [bins,Set.mem_ofPred_eq,he]
  · exact ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp hf).div measurable_const
  · intro a
    apply (div_le_iff₀ hk).mpr
    rw [mul_comm]
    exact Nat.floor_le (mul_nonneg hk.le (hp a).1)
  · intro a
    dsimp only [w,c]
    rw [← add_div, le_div_iff₀ hk, mul_comm]
    exact (Nat.lt_floor_add_one _).le

private lemma compare_exp {ε a b c A B D : ℝ} (hab : b ≤ a) (hbc : c ≤ b)
    (ha : |a - Real.exp (-A)| ≤ ε/2) (hc : |c - Real.exp (-D)| ≤ ε/2)
    (hA : 0 ≤ A) (hAB : A ≤ B) (hBD : B ≤ D) (hsmall : D-A ≤ ε/2) :
    |b - Real.exp (-B)| ≤ ε := by
  have h₁ := delta_exp hA hAB
  have h₂ := delta_exp (hA.trans hAB) hBD
  apply abs_sub_le_iff.mpr
  constructor
  · linarith only [hab,(abs_sub_le_iff.mp ha).1,h₁,hBD,hsmall]
  · linarith only [hbc,(abs_sub_le_iff.mp hc).2,h₂,hAB,hsmall]

private lemma loss_meas {F : Mark d → ℝ} (hm : Measurable F) :
    Measurable (fun a => loss (F a)) :=
  measurable_const.sub hm.neg.exp

private lemma loss_mono {x y : ℝ} (h : x ≤ y) : loss x ≤ loss y :=
  sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg h)) _

private lemma weight_diff (r w : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hw : ∀ i, 0 ≤ w i) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∑ i, r i * loss (w i + δ)) - (∑ i, r i * loss (w i)) ≤ (∑ i, r i) * δ := by
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (hr i)
  have h := delta_exp (hw i) (le_add_of_nonneg_right hδ : w i ≤ w i + δ)
  unfold loss
  linarith only [h]

set_option maxHeartbeats 800000 in
lemma bound {C ε δ : ℝ} (hd : 3 ≤ d) (hβ : 1 ≤ β)
    (hT : Table (d := d) C (ε/2) β) (I : InterchangeData d β) (R : RWData d)
    (B : Finset (Lat d)) (hB : (B.card:ℝ) ≤ C*β^((d:ℝ)/2))
    {F : Mark d → ℝ} (hF : Measurable F) (hp : ∀ a, 0 ≤ F a)
    (c : Mark d → Fin m) (w : Fin m → ℝ)
    (hm : ∀ i, MeasurableSet (bins c i)) (hs : Invar (bins c))
    (hw : ∀ i, 0 ≤ w i) (hmw : Measurable (fun a => w (c a)))
    (hlo : ∀ a, w (c a) ≤ F a) (hhi : ∀ a, F a ≤ w (c a) + δ)
    (hr : ∀ i, 0 ≤ rateR R β B (bins c) i) (hδ : 0 ≤ δ)
    (hsmall : (∑ i, rateR R β B (bins c) i) * δ ≤ ε/2) :
    |lap I B F - Real.exp (-(walk R β B (fun a => loss (F a))))| ≤ ε := by
  let r := rateR R β B (bins c)
  let L := fun a => w (c a)
  let U := fun a => w (c a) + δ
  have hmu : Measurable U := hmw.add measurable_const
  have hwu (i) := add_nonneg (hw i) hδ
  have hlap := lap_bins (zero_le_one.trans hβ) hT I R B hB c hm hs hr
  refine compare_exp (a := lap I B L) (b := lap I B F) (c := lap I B U)
    (A := ∑ i, r i * loss (w i)) (D := ∑ i, r i * loss (w i + δ))
    (B := walk R β B (fun a => loss (F a)))
    (lap_anti I B hmw hF (fun a => hw (c a)) hlo)
    (lap_anti I B hF hmu hp hhi) (hlap w hw) (hlap (fun i => w i + δ) hwu)
    (Finset.sum_nonneg fun i _ => mul_nonneg (hr i) (loss_bounds (hw i)).1)
    ?_ ?_ ((weight_diff r w hr hw hδ).trans hsmall)
  · rw [← walk_bins hd hβ R B c hm (fun i => loss (w i))]
    exact walk_mono hd hβ R B (loss_meas hmw) (loss_meas hF)
      (fun a => loss_bounds (hw (c a))) (fun a => loss_bounds (hp a))
      (fun a => loss_mono (hlo a))
  · rw [← walk_bins hd hβ R B c hm (fun i => loss (w i + δ))]
    exact walk_mono hd hβ R B (loss_meas hF) (loss_meas hmu)
      (fun a => loss_bounds (hp a)) (fun a => loss_bounds (hwu (c a)))
      (fun a => loss_mono (hhi a))

end PTLStep

namespace Loop8
open PTLStep

theorem pois {d : ℕ} (hd : 3 ≤ d) (C : ℝ) (hC : 0 < C) (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →
    ∀ (I : InterchangeData d β) (R : RWData d) (B : Finset (Lat d)),
    (B.card:ℝ) ≤ C*β^((d:ℝ)/2) →
    ∀ F : ℕ × (ℚ → Lat d) → ℝ, Measurable F → (∀ a, F a ∈ Set.Icc (0:ℝ) 1) →
    (∀ a j, 0 < a.1 → F (shiftA a j) = F a) →
    |(∫ ω, Real.exp (-(∑ x ∈ B, ∑' n : ℕ, if hitI I ω {x} x x (n+1)
      then F (recXI I ω x (n+1)) / hitsB B (recXI I ω x (n+1)) else 0)) ∂I.μ) -
     Real.exp (-(∑ x ∈ B, ∑' n : ℕ, ∫ ξ,
       if rwPos R x ξ (((n:ℝ)+1)*β) = x
       then (1-Real.exp (-F (recYR R β ξ x (n+1)))) / hitsB B (recYR R β ξ x (n+1)) else 0 ∂R.ν))| ≤ ε := by
  obtain ⟨b,hb,ht⟩ := get_table hd C hC (ε/2) (half_pos he)
  obtain ⟨K,hK,hM⟩ := rateR_sum_bound d hd C hC
  obtain ⟨k,hk⟩ := exists_nat_gt (K / (ε/2))
  have hk' := (div_pos hK (half_pos he)).trans hk
  have hsmall : K * (1 / (k:ℝ)) ≤ ε/2 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hk',mul_comm]
    exact ((div_lt_iff₀ (half_pos he)).mp hk).le
  refine ⟨b,hb,?_⟩
  intro β hβ I R B hB F hm hp hs
  obtain ⟨c,w,hc,hsc,hw,hmw,hlo,hhi⟩ := PTLStep.round_mark hm hp hs k hk'
  have hβ' := hb.le.trans hβ
  obtain ⟨hr,hR⟩ := hM β hβ' R B hB _ _ hc (bins_disj c)
  have hδ := (one_div_pos.mpr hk').le
  exact PTLStep.bound hd hβ' (ht β hβ) I R B hB hm (fun a => (hp a).1)
    c w hc hsc hw hmw hlo hhi hr hδ ((mul_le_mul_of_nonneg_right hR hδ).trans hsmall)

end Loop8
end
