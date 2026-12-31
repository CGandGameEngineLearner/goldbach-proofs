import Conjectures.EdgePublic.TothHiddenClockThreshold.InsWindow
import Conjectures.EdgePublic.TothHiddenClockThreshold.NecGrid

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open MeasureTheory Filter Topology Finset Equiv
open scoped Classical
noncomputable section

private lemma prod_abs_le {W : Type} [MeasurableSpace W] {ρ : Measure W}
    [IsProbabilityMeasure ρ] {g Y : W → ℝ} (hg : ∀ w, |g w| ≤ 1) (hY : ∀ w, |Y w| ≤ 1) :
    |∫ w, g w * Y w ∂ρ| ≤ 1 := by
  have h : ∀ᵐ w ∂ρ, ‖g w * Y w‖ ≤ 1 := by
    refine ae_of_all _ fun w => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg _)).trans (hY _)
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const h

set_option maxHeartbeats 600000 in
theorem ins_select {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β)
    {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    (N : ℕ → W → ℕ) (e : ∀ l, W → ℕ → E d l) (t : ℕ → W → ℕ → ℝ)
    (ht : ∀ l, Sorted β (N l) (t l))
    (hm : ∀ l u A, MeasurableSet A →
      Measurable (fun w => num (N l) (e l) (t l) w u A))
    (havg : ∀ l (F : Perm (X d l) → ℝ),
      (∫ w, F (endp (N l) (e l) w) ∂ρ) = avg d l β F)
    (B : ∀ l, E d l → Set ℝ)
    (hB : ∀ l u, MeasurableSet (B l u) ∧ B l u ⊆ Set.Ioc 0 β)
    (hv : Tendsto (fun l => ∑ u : E d l, volume.real (B l u)) atTop atTop)
    (g : ℕ → W → ℝ) (hg : ∀ l, Measurable (g l) ∧ ∀ w, |g l w| ≤ 1)
    (hfix : ∀ l : ℕ, ∀ s r H : ℝ, 0 ≤ s → 0 < r → s + r ≤ β →
      H = (∑ z, volume.real (B l z ∩ Set.Ioc s (s+r))) → 0 < H →
      ∃ (D : E d l → ℝ) (S : W → Perm (X d l)),
        (∀ i, 0 ≤ D i ∧ D i ≤ β/H) ∧
        (∑ i, D i = 1) ∧
        (∀ w, ranks d l (S w) = ranks d l (endp (N l) (e l) w)) ∧
        (∀ F : Perm (X d l) → ℝ, Measurable (fun w => F (S w)) ∧
          (∫ w, F (S w) ∂ρ) = avg d l β F) ∧
        ∀ F : Perm (X d l) → ℝ, (∀ σ, |F σ| ≤ 1) →
          |(∫ w, g l w * F (S w) ∂ρ) -
           (∫ w, g l w * (∑ i, D i * F (S w * step d l i)) ∂ρ)| ≤
            4 * (d:ℝ) * r + Real.sqrt (1 / H + 2 * (4 * (d:ℝ) * r))) :
    ∃ (D : ∀ l, E d l → ℝ) (b δ : ℕ → ℝ) (S : ∀ l, W → Perm (X d l)),
      Tendsto b atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ l i, 0 ≤ D l i ∧ D l i ≤ b l) ∧
      (∀ l, ∑ i, D l i = 1) ∧
      (∀ l w, ranks d l (S l w) = ranks d l (endp (N l) (e l) w)) ∧
      (∀ l (F : Perm (X d l) → ℝ), Measurable (fun w => F (S l w)) ∧
        (∫ w, F (S l w) ∂ρ) = avg d l β F) ∧
      ∀ l (F : Perm (X d l) → ℝ), (∀ σ, |F σ| ≤ 1) →
        |(∫ w, g l w * F (S l w) ∂ρ) -
         (∫ w, g l w * (∑ i, D l i * F (S l w * step d l i)) ∂ρ)| ≤ δ l
    := by
  obtain ⟨s,r,hs,hr,hw⟩ := insWindow hβ B hB hv
  let H := fun l => ∑ z, volume.real (B l z ∩ Set.Ioc (s l) (s l+r l))
  let a (l : ℕ) := 4 * (d:ℝ) * r l
  let b (l : ℕ) := if 0 < H l then β / H l else 1
  let δ (l : ℕ) := if 0 < H l then a l + Real.sqrt (1/H l + 2*a l) else 2
  have hlim : Tendsto H atTop atTop := hw
  have hp : ∀ᶠ l in atTop, 0 < H l := hlim.eventually (eventually_gt_atTop 0)
  have hb : Tendsto b atTop (𝓝 0) := by
    refine ((tendsto_const_nhds (x := β)).div_atTop hlim).congr' ?_
    filter_upwards [hp] with l hl
    simp [b,hl]
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa [a] using hr.const_mul (4 * (d:ℝ))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hi := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hlim
    have h0 : Tendsto (fun l => a l + Real.sqrt (1 / H l + 2 * a l)) atTop (𝓝 0) := by
      simpa using ha.add (hi.add (ha.const_mul 2)).sqrt
    refine h0.congr' ?_
    filter_upwards [hp] with l hl
    simp [δ,hl]
  have hx (l : ℕ) : ∃ (D : E d l → ℝ) (S : W → Perm (X d l)),
      (∀ i, 0 ≤ D i ∧ D i ≤ b l) ∧
      (∑ i, D i = 1) ∧
      (∀ w, ranks d l (S w) = ranks d l (endp (N l) (e l) w)) ∧
      (∀ F : Perm (X d l) → ℝ, Measurable (fun w => F (S w)) ∧
        (∫ w, F (S w) ∂ρ) = avg d l β F) ∧
      ∀ F : Perm (X d l) → ℝ, (∀ σ, |F σ| ≤ 1) →
        |(∫ w, g l w * F (S w) ∂ρ) -
         (∫ w, g l w * (∑ i, D i * F (S w * step d l i)) ∂ρ)| ≤ δ l := by
    by_cases h : 0 < H l
    · simp only [b,δ,ite_eq_left h]
      exact hfix l (s l) (r l) (H l) (hs l).1 (hs l).2.1 (hs l).2.2 rfl h
    simp only [b,δ,ite_eq_right h]
    let z : E d l := (0,⟨0,by omega⟩)
    refine ⟨fun i => if i = z then 1 else 0, endp (N l) (e l), ?_, ?_, fun _ => rfl,
      fun F => ⟨endp_meas (by omega) hβ _ _ _ (ht l) (hm l) F, havg l F⟩, ?_⟩
    · intro i
      by_cases hiz : i = z <;> simp [hiz]
    · simp
    intro F hF
    refine (abs_sub _ _).trans ((add_le_add
      (prod_abs_le (ρ := ρ) (hg l).2 (fun w => hF (endp (N l) (e l) w)))
      (prod_abs_le (ρ := ρ) (hg l).2 ?_)).trans (by norm_num))
    intro w
    simp only [ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    exact hF _
  choose D S hD hn he hm' herr using hx
  exact ⟨D,b,δ,S,hb,hδ,hD,hn,he,hm',herr⟩

end
end Hide801
