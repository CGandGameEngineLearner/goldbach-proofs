import Conjectures.EdgePublic.FerroTrueOrbitDensity.Scale
import Conjectures.EdgePublic.FerroTrueOrbitDensity.Short

noncomputable section
namespace FTOD

open Finset Equiv
open scoped Classical

namespace TailField
variable {A B C I : Type} [Fintype A] [Fintype B] [Fintype C]

def profile (D : Finset A) (s h : ℝ) (x : A) : ℝ :=
  if x ∈ D then s+h else s

theorem split_field [DecidableEq C] (e : A ⊕ B ≃ C) (s h : ℝ) (u : C → Bool) :
    spinField (profile (univ.image fun x : A => e (Sum.inl x)) s h) u =
      (s+h) * spinSum (fun x : A => u (e (Sum.inl x))) +
      s * spinSum (fun y : B => u (e (Sum.inr y))) := by
  rw [spinField,← e.sum_comp,Fintype.sum_sum_type]
  simp [spinSum,profile,mul_sum]

omit [Fintype A] [Fintype B] [Fintype C] in
theorem fixed_split (e : A ⊕ B ≃ C) (σ : Perm A) (ρ : Perm B) (u : C → Bool) :
    u ∘ e.permCongr (Equiv.sumCongr σ ρ) = u ↔
      ((fun x : A => u (e (Sum.inl x))) ∘ σ = (fun x => u (e (Sum.inl x)))) ∧
      ((fun y : B => u (e (Sum.inr y))) ∘ ρ = (fun y => u (e (Sum.inr y)))) := by
  constructor
  · intro he
    constructor
    · funext x
      simpa using congrFun he (e (Sum.inl x))
    · funext y
      simpa using congrFun he (e (Sum.inr y))
  · rintro ⟨hx,hy⟩
    funext z
    obtain ⟨x,rfl⟩ := e.surjective z
    cases x with
    | inl x => simpa using congrFun hx x
    | inr y => simpa using congrFun hy y

variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem weight_split (e : A ⊕ B ≃ C) (g s h : ℝ) (σ : Perm A) (ρ : Perm B) :
    fieldWeight g (profile (univ.image fun x : A => e (Sum.inl x)) s h)
      (e.permCongr (Equiv.sumCongr σ ρ)) =
      weight (g*(s+h)) σ * weight (g*s) ρ := by
  let f := (e.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow A B Bool)
  rw [fieldWeight,weight_color,weight_color,sum_mul_sum,← Fintype.sum_prod_type']
  refine Fintype.sum_equiv f _ _ fun u => ?_
  simp only [fixed_split]
  rw [split_field,mul_add,Real.exp_add,← mul_assoc,← mul_assoc]
  let v := fun x : A => u (e (Sum.inl x))
  let w := fun y : B => u (e (Sum.inr y))
  change (if v ∘ σ = v ∧ w ∘ ρ = w then Real.exp (g*(s+h) * spinSum v) * Real.exp (g*s * spinSum w) else 0) =
    (if v ∘ σ = v then Real.exp (g*(s+h) * spinSum v) else 0) *
    (if w ∘ ρ = w then Real.exp (g*s * spinSum w) else 0)
  by_cases hv : v ∘ σ = v <;> by_cases hw : w ∘ ρ = w <;> simp [hv,hw]

theorem weight_const (g s : ℝ) (σ : Perm A) :
    fieldWeight g (fun _ => s) σ = weight (g*s) σ := by
  rw [fieldWeight,weight_color]
  simp only [spinField,spinSum,← mul_sum,mul_assoc]

theorem weight_nn (g : ℝ) (a : A → ℝ) (σ : Perm A) : 0 ≤ fieldWeight g a σ :=
  sum_nonneg fun _ _ => by split <;> positivity

theorem weight_total_pos [Fintype I] (τ : I → Perm A) {t : ℝ} (ht : 0 ≤ t) (h : ℝ) :
    0 < FSM.totf τ t (weight h) := by
  apply lt_of_lt_of_le _ ((FSM.tot_summable τ t (weight h)).le_tsum 0 fun n _ =>
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => (weight_pos h _).le))
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul]
  exact sum_pos (fun p _ => weight_pos h _) (univ_nonempty)

theorem split_ratio (e : A ⊕ B ≃ C)
    (τ : A × Fin 3 → Perm A) (ρ : B × Fin 3 → Perm B)
    (σ : C × Fin 3 → Perm C)
    (hs : ∃ j : (A × Fin 3) ⊕ (B × Fin 3) ≃ C × Fin 3,
      ∀ i, σ (j i) = e.permCongr (disjointLetters τ ρ i))
    {t : ℝ} (ht : 0 ≤ t) (g s h : ℝ) :
    FSM.totf σ t (fieldWeight g (profile (univ.image fun x : A => e (Sum.inl x)) s h)) /
        FSM.totf σ t (weight (g*s)) =
      FSM.totf τ t (weight (g*(s+h))) / FSM.totf τ t (weight (g*s)) := by
  obtain ⟨j,hj⟩ := hs
  let D := univ.image (fun x : A => e (Sum.inl x))
  have hnum := totf_disjoint τ ρ t (weight (g*(s+h))) (weight (g*s))
    (fun w => fieldWeight g (profile D s h) (e.permCongr w)) (weight_split e g s h)
  have hden := totf_disjoint τ ρ t (weight (g*s)) (weight (g*s))
    (fun w => weight (g*s) (e.permCongr w))
    (fun u v => (weight_permCongr _ e _).trans (weight_sumCongr _ u v))
  rw [totf_equiv e j _ _ hj t (fieldWeight g (profile D s h)),
    totf_equiv e j _ _ hj t (weight (g*s)),hnum,hden]
  exact mul_div_mul_right _ _ (weight_total_pos ρ ht _).ne'

end TailField
end FTOD

end

noncomputable section
namespace FTOD.TailField
open Finset Equiv
open scoped Classical

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I]

theorem field_cut (τ τ' : I → Perm A) (D : Finset I)
    (hτ : ∀ i ∉ D, τ i = τ' i)
    (h1 : ∀ i ∈ D, ∃ x y, τ i = swap x y)
    (h2 : ∀ i ∈ D, ∃ x y, τ' i = swap x y)
    {t : ℝ} (ht : 0 ≤ t) (g b : ℝ) (a : A → ℝ) (ha : ∀ z, 0 ≤ a z) :
    FSM.totf τ t (fieldWeight g a) / FSM.totf τ t (weight b) ≤
      Real.exp (t * 4 * D.card) *
        (FSM.totf τ' t (fieldWeight g a) / FSM.totf τ' t (weight b)) := by
  have hu := word_total τ τ' D hτ (fieldWeight g a) (weight_nn g a) 2
    (by norm_num) (by
      intro i hi u v
      obtain ⟨x,y,h⟩ := h1 i hi
      rw [h,swap_right_push]
      exact fieldWeight_swap_le g a ha _ _ _) t ht
  have hv := word_total τ' τ D (fun i hi => (hτ i hi).symm) (weight b)
    (fun v => (weight_pos b v).le) 2 (by norm_num) (by
      intro i hi u v
      obtain ⟨x,y,h⟩ := h2 i hi
      rw [h,swap_right_push]
      exact weight_swap_le b _ _ _) t ht
  have hm : 0 ≤ FSM.totf τ t (fieldWeight g a) :=
    tsum_nonneg fun n => mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => weight_nn g a _)
  rw [← mul_div_assoc,div_le_div_iff₀ (weight_total_pos τ ht b) (weight_total_pos τ' ht b)]
  refine (mul_le_mul_of_nonneg_left hv hm).trans ?_
  refine (mul_le_mul_of_nonneg_right hu (mul_nonneg (Real.exp_pos _).le
    (weight_total_pos τ ht b).le)).trans_eq ?_
  rw [show t * 4 * (D.card : ℝ) = t*2*D.card + t*2*D.card by ring,Real.exp_add]
  ring

variable {r l : ℕ} {β : ℝ}

theorem field_ratio (hr : r ≤ l) (hb : 0 < β) (g s h : ℝ)
    (hs : 0 ≤ s) (hsh : 0 ≤ s+h) :
    total l β (fieldWeight g (profile (boxSites r l) s h)) / part l β (g*s) ≤
      Real.exp (12*β * side (r+2)^2) * (part r β (g*(s+h)) / part r β (g*s)) := by
  have hf := field_cut (tau l) (patched hr) (cutEdges r l) (patched_agrees hr)
    (fun i _ => ⟨i.1,FSM.tip i,rfl⟩)
    (fun i _ => seam_swap (boxSplit hr) FSM.tip outsideTip i)
    (show 0 ≤ β/2 by positivity) g (g*s) (profile (boxSites r l) s h)
    (fun z => by unfold profile; split <;> assumption)
  have he : FSM.totf (patched hr) (β/2) (fieldWeight g (profile (boxSites r l) s h)) /
      FSM.totf (patched hr) (β/2) (weight (g*s)) =
        part r β (g*(s+h)) / part r β (g*s) :=
    split_ratio (boxSplit hr) (tau r)
      (fun p : BoxOutside r l × Fin 3 => swap p.1 (outsideTip p))
      (patched hr) (seam_letters (boxSplit hr) FSM.tip outsideTip) (by positivity) g s h
  rw [he] at hf
  refine hf.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (div_pos (part_pos r hb _) (part_pos r hb _)).le)
  have hc : ((cutEdges r l).card : ℝ) ≤ 6 * ((r:ℝ) + 3)^2 := by
    exact_mod_cast cutEdges_card r l
  refine (mul_le_mul_of_nonneg_left hc (show 0 ≤ β/2*4 by positivity)).trans_eq ?_
  unfold side
  push_cast
  ring

theorem field_sum (B : Finset A) (h : ℝ) :
    fieldWeight h (profile B 0 1) = (fun σ : Perm A =>
      ∑ u : A → Bool, if u ∘ σ = u then Real.exp (h * ∑ x ∈ B, spinValue (u x)) else 0) := by
  have he (u : A → Bool) : spinField (profile B 0 1) u =
      ∑ x ∈ B, spinValue (u x) := by
    simp [spinField,profile,ite_mul]
  funext σ
  simp only [fieldWeight,he]

theorem exp_ratio (hr : r ≤ l) (hb : 0 < β) (h : ℝ) :
    (∑ w : Sample l, law l β w *
        Real.exp (h * ∑ x ∈ boxSites r l, spinValue (w.2 x))) ≤
      Real.exp (12*β * side (r+2)^2) * (part r β h / part r β 0) := by
  rw [sum_law]
  have hu := field_ratio hr hb h 0 1 le_rfl (by norm_num)
  rw [field_sum,zero_add,mul_one,mul_zero] at hu
  exact hu

theorem ratio_exp (r : ℕ) (hb : 0 < β) (h : ℝ) :
    Real.exp (12*β * side (r+2)^2) * (part r β h / part r β 0) =
      Real.exp ((12*β / side (r+2) + (press β h r - press β 0 r)) * (V r : ℝ)) := by
  rw [add_mul,← log_ratio r hb,Real.exp_add,
    Real.exp_log (div_pos (part_pos r hb h) (part_zero r hb))]
  have hv := side_volume (R := r+2) (by omega)
  rw [Nat.add_sub_cancel] at hv
  rw [hv]
  have hp := side_pos (r+2)
  field_simp

theorem part_neg (l : ℕ) (β h : ℝ) : part l β (-h) = part l β h := by
  apply congrArg (total l β)
  funext σ
  simp only [weight,neg_mul,neg_div,Real.cosh_neg]

end FTOD.TailField

end

noncomputable section
namespace FTOD
open Filter Finset
open scoped Classical Topology

namespace TailField

theorem chernoff {n h : ℝ} (hn : 0 < n) (hh : 0 < h) (z t : ℝ) :
    Real.exp (h*t*n) * (if t < |z/n| then 1 else 0) ≤
      Real.exp (h*z) + Real.exp (-h*z) := by
  split
  · rename_i hz
    rw [abs_div,abs_of_pos hn,lt_div_iff₀ hn] at hz
    rw [mul_one,mul_assoc]
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.le hh.le)).trans ?_
    rcases le_total 0 z with hp|hp
    · rw [abs_of_nonneg hp]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hp,mul_neg,← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  · rw [mul_zero]
    positivity

variable {β h m : ℝ}

theorem scale_chernoff (s : Scale) (hb : 0 < β) (hh : 0 < h) (j : ℕ) (t : ℝ) :
    Real.exp (h*t*s.size j) * s.expect β j
        (fun w => if t < |meanSpin (s.block j) w| then 1 else 0) ≤
      2 * Real.exp ((12*β / side (s.r j+2) +
        (press β h (s.r j) - press β 0 (s.r j))) * s.size j) := by
  have hp := exp_ratio (s.le j) hb h
  have hm := exp_ratio (s.le j) hb (-h)
  rw [part_neg] at hm
  have he := add_le_add hp hm
  rw [← two_mul,ratio_exp _ hb,← s.vol] at he
  refine le_trans ?_ he
  rw [← Finset.sum_add_distrib,Scale.expect,mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [mul_left_comm,← mul_add]
  exact mul_le_mul_of_nonneg_left (chernoff (s.pos j) hh
    (∑ x ∈ s.block j, spinValue (w.2 x)) t) (law_nn hb w)

theorem pressure_gap (s : Scale) (hg : Mag β m)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ ∀ᶠ j : ℕ in atTop,
      12*β / side (s.r j+2) + (press β h (s.r j) - press β 0 (s.r j)) <
      h*(m+δ/2) := by
  obtain ⟨P,hp,hs⟩ := hg
  obtain ⟨h,hh,_,hs'⟩ := Slope.small hs (half_pos hd)
  have he : P h - P 0 < h*(m+δ/2) := by
    rw [mul_comm,← div_lt_iff₀ hh]
    linarith only [(abs_lt.mp hs').2]
  have ht := (effective_free_energy hp (12*β) h).comp
    (tendsto_atTop_mono (g := fun j => s.r j+2) (fun j => Nat.le_add_right _ _) s.grows)
  refine ⟨h,hh,?_⟩
  simpa only [Function.comp_def,Nat.add_sub_cancel] using ht.eventually_lt_const he

end TailField

namespace Scale

theorem tail (s : Scale) {β m : ℝ} (hb : 0 < β) (hg : Mag β m) : s.Tail β m := by
  intro δ hd
  obtain ⟨h,hh,hgap⟩ := TailField.pressure_gap s hg hd
  have ht : Tendsto (fun j => 2 * Real.exp (-(h*(δ/2)*s.size j))) atTop (𝓝 0) := by
    have hu := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (s.size_grows.const_mul_atTop (show 0 < h*(δ/2) by positivity))
    simpa only [Function.comp_def,mul_zero] using hu.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun j => sum_nonneg fun w _ =>
      mul_nonneg (law_nn hb w) (by dsimp only; split <;> norm_num)) ?_
  filter_upwards [hgap] with j hj
  apply le_of_mul_le_mul_left _ (Real.exp_pos (h*(m+δ)*s.size j))
  refine (TailField.scale_chernoff s hb hh j (m+δ)).trans ?_
  rw [mul_left_comm (Real.exp _) 2,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  exact (mul_le_mul_of_nonneg_right hj.le (s.pos j).le).trans_eq (by ring)

end Scale
end FTOD

end
