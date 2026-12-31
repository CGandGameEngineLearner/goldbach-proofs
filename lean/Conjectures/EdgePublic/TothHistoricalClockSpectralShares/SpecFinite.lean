import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.SpecLimit
import Conjectures.EdgePublic.TothOrderedClockProjectionLaplaceMoments

noncomputable section
namespace HC10.Sp
open MeasureTheory Finset

variable {m b : ℕ} {A : Type} [MeasurableSpace A]
variable (μ : Fin m → Measure A) [∀ j, IsProbabilityMeasure (μ j)]
variable {F : Vec m A → ℝ}

lemma proj_ctr (hm : Measurable F) (hb : ∀ x, |F x| ≤ 1)
    (B : Finset (Fin m)) (x : Vec m A) :
    proj μ B (ctr μ F) x = proj μ B F x - ∫ y, F y ∂Measure.pi μ := by
  have hi : Integrable (fun y => F (mix B x y)) (Measure.pi μ) :=
    Integrable.of_bound (hm.comp ((mix_meas B).comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable 1
      (.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb _)
  change (∫ y, F (mix B x y) - ∫ z, F z ∂Measure.pi μ ∂Measure.pi μ) = _
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
  rfl

lemma alt (B : Finset (Fin m)) (hne : B ≠ ∅) :
    ∑ C ∈ B.powerset, (-1:ℝ)^(B.card-C.card) = 0 := by
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have h := sum_powerset_insert (notMem_erase i B) (fun C => (-1:ℝ)^(B.card-C.card))
  rw [insert_erase hi] at h
  rw [h, ← sum_add_distrib]
  refine sum_eq_zero fun C hC => ?_
  have hc := mem_powerset.mp hC
  have hlt := lt_of_le_of_lt (card_le_card hc) (card_erase_lt_of_mem hi)
  have hn := notMem_mono hc (notMem_erase i B)
  rw [card_insert_of_notMem hn]
  conv_lhs => rw [show B.card - C.card = B.card - (C.card+1) + 1 by omega, pow_succ]
  ring

lemma diff_ctr (hm : Measurable F) (hb : ∀ x, |F x| ≤ 1)
    (B : Finset (Fin m)) (hne : B ≠ ∅) (x : Vec m A) :
    diff μ B (ctr μ F) x = diff μ B F x := by
  simp only [diff, proj_ctr μ hm hb, mul_sub, sum_sub_distrib, ← sum_mul, alt B hne,
    zero_mul, sub_zero]

lemma share_ctr (hm : Measurable F) (hb : ∀ x, |F x| ≤ 1) (B : Finset (Fin m)) :
    (∫ x, (diff μ B (ctr μ F) x)^2 ∂Measure.pi μ) / rms μ (ctr μ F) = share μ F B := by
  by_cases hn : B = ∅
  · subst B
    have hp : ∀ x, diff μ ∅ (ctr μ F) x = 0 := by
      intro x
      simp [diff, proj, ctr_zero μ hm hb]
    simp [share, hp]
  · simp only [share, ite_eq_right hn, diff_ctr μ hm hb B hn, ctr_rms μ hm hb]

def res (G : Vec m A → ℝ) (B : Finset (Fin m)) :=
  ∫ x, ∫ y, (G x - ∫ z, G z ∂Measure.pi μ) *
    (G (fun j => if j ∈ B then y j else x j) - ∫ z, G z ∂Measure.pi μ)
    ∂Measure.pi μ ∂Measure.pi μ

lemma centered_inner (hm : Measurable F) (hb : ∀ x, |F x| ≤ 1)
    {J : Vec m A → ℝ} (hj : Measurable J) (hbj : ∀ x, |J x| ≤ 1) :
    (∫ x, ctr μ F x * (J x - ∫ z, F z ∂Measure.pi μ) ∂Measure.pi μ) =
    ∫ x, ctr μ F x * J x ∂Measure.pi μ := by
  have hi : Integrable (ctr μ F) (Measure.pi μ) :=
    Integrable.of_bound (mc μ hm).aestronglyMeasurable 2
      (.of_forall fun x => by rw [Real.norm_eq_abs]; exact bc μ hb x)
  simp_rw [mul_sub]
  rw [integral_sub (prodInt μ (mc μ hm) hj (bc μ hb) hbj) (hi.mul_const _),
    integral_mul_const, ctr_zero μ hm hb, zero_mul, sub_zero]

lemma res_eq (hm : Measurable F) (hb : ∀ x, |F x| ≤ 1) (B : Finset (Fin m)) :
    res μ (ctr μ F) B = pair μ (ctr μ F) F (univ \ B) := by
  unfold res pair
  simp only [ctr_zero μ hm hb, sub_zero, integral_const_mul]
  rw [← dual μ _ (mc μ hm) hm (bc μ hb) hb, ← centered_inner μ hm hb (mp μ _ hm) (bp μ _ hb)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← proj_ctr μ hm hb]
  simp only [proj, mem_sdiff, mem_univ, true_and, ite_not]

lemma full_pair (hm : Measurable F) (hb : ∀ x, |F x| ≤ 1) :
    pair μ (ctr μ F) F univ = rms μ F := by
  rw [pair_all, ← centered_inner μ hm hb hm hb, rms]
  simp only [sq, ctr]

lemma covar_nil (hm : Measurable F) (hb : ∀ x, |F x| ≤ 1) (D : ℝ) :
    covar μ (fun _ => 0) D (ctr μ F) F 1 = rms μ F := by
  have he : flow univ (fun _ => 0 / D) (pair μ (ctr μ F) F) 1 =
      flow univ (fun _ => 0 / D) (pair μ (ctr μ F) F) 0 := by
    simp only [flow,zero_div,mul_zero]
  exact he.trans ((flow_zero _ _ _).trans (full_pair μ hm hb))

lemma covar_reindex (hm : Measurable F) (hb : ∀ x, |F x| ≤ 1)
    (u : Fin m → ℝ) (D : ℝ) :
    (∑ B : Finset (Fin m),
      (∏ j ∈ B, (1-Real.exp (-(u j/D)))) *
      (∏ j ∈ (Finset.univ \ B), Real.exp (-(u j/D))) * res μ (ctr μ F) B / rms μ (ctr μ F))
      = covar μ u D (ctr μ F) F 1 / rms μ F := by
  simp only [covar,flow, one_mul, show (univ : Finset (Fin m)).powerset = univ by ext; simp,
    sum_div, res_eq μ hm hb, ctr_rms μ hm hb]
  have hc (B : Finset (Fin m)) : univ \ (univ \ B) = B := by ext; simp
  refine sum_bij' (fun B _ => univ \ B) (fun B _ => univ \ B)
    (by simp) (by simp) (fun B _ => hc B) (fun B _ => hc B) ?_
  intro B _
  rw [hc]
  ring

lemma finite_law (u : Fin m → ℝ) (c : Fin m → Fin b) (D : ℝ)
    (count : Fin m → A → ℕ) (idle : Fin m → A)
    (hD : 0 < D) (hu : ∀ j, 0 ≤ u j)
    (hm : Measurable F) (hb : ∀ x, |F x| ≤ 1)
    (hidle : ∀ j x, count j x = 0 ↔ x = idle j)
    (hcount : ∀ j k, (μ j {x | count j x = k}).toReal =
      Real.exp (-u j)*u j^k/(k.factorial : ℝ)) (hr : 0 < rms μ F) :
    (∀ t : Fin b → ℝ, (∀ i, 0 ≤ t i) →
      (∑ B : Finset (Fin m), share μ F B * Real.exp (-(∑ j ∈ B, t (c j)/D))) =
        covar μ (fun j => t (c j)) D (ctr μ F) F 1 / rms μ F) ∧
    (∀ k : ℕ, ∑ B : Finset (Fin m), share μ F B * (B.card.descFactorial k : ℝ)
      ≤ 4^k*(2^2/rms μ F)*(∑ j, 2*u j)^k) := by
  have hv : 0 < rms μ (ctr μ F) := (ctr_rms μ hm hb).symm ▸ hr
  have h := Conjectures.EdgePublic.TothOrderedClockProjectionLaplaceMoments
    b m A μ u c D count idle (ctr μ F) 2 hD (by norm_num) hu (mc μ hm) (bc μ hb)
    hidle hcount hv (ctr_zero μ hm hb)
  let p (B : Finset (Fin m)) := (∫ x, (diff μ B (ctr μ F) x)^2 ∂Measure.pi μ)/rms μ (ctr μ F)
  have hpe : p = share μ F := funext (share_ctr μ hm hb)
  constructor
  · intro t ht
    rw [← hpe, ← covar_reindex μ hm hb]
    exact (h.1 t ht).symm
  · intro k
    rw [← hpe, ← ctr_rms μ hm hb]
    exact h.2 k

end HC10.Sp
end
