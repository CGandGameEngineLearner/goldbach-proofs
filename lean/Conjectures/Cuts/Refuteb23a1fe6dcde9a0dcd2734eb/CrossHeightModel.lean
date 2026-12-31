import Mathlib
import Conjectures.Erdos.P89.ScaleTuple

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Based on Conjectures.Erdos.P89.LocalCountable and ScaleTuple.
The polynomial equations still impose equality for all equal distances.
Only the field bound on nearby solutions now uses the bipartite hypothesis.
-/

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate Topology

namespace Erdos89.Progress
open Motion Erdos89.Additive Elim

variable {Q : Finset ℂ} {p t : ℂ} {k : ℕ} {X : ℝ} {F : StableField}
    {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Model
variable {m₀ : Model Q ι X} {y₀ : ℂ → ℂ} {v w : ι → ℂ} {I : Finset ι}

def Controlled (Q : Finset ℂ) : Prop :=
  ∀ f : ℂ → ℂ, Set.InjOn f (Q : Set ℂ) → Preserves Q f →
    ∃ F : StableField, Over (Q.image f) F.K

theorem Controlled.in_field (h : Controlled Q)
    (hi : Set.InjOn y₀ (Q : Set ℂ)) (he : Preserves Q y₀)
    (hp : p ∈ Q) (ht : t ∈ Q) (hz : y₀ p = 0) (ho : y₀ t = 1) :
    ∃ F : StableField, ∀ x ∈ Q, y₀ x ∈ F.K := by
  obtain ⟨F, hF⟩ := h y₀ hi he
  refine ⟨F, fun x hx => ?_⟩
  have hm := normalize_mem hF (mem_image_of_mem y₀ hp) (mem_image_of_mem y₀ ht)
    (mem_image_of_mem y₀ hx)
  simpa only [normalize_eq, hz, ho, sub_zero, div_one] using hm

structure CrossAnchored (m : Model Q ι X) (I : Finset ι) (v : ι → ℂ) (p t : ℂ) : Prop where
  controlled : Controlled Q
  first : p ∈ Q
  second : t ∈ Q
  good : m.Valid (m.output v) v
  inj : Set.InjOn (m.output v) (Q : Set ℂ)
  pins : Pins Q v I
  rigid : m.Rigid (m.output v) I
  zero : m.output v p = 0
  one : m.output v t = 1
  equal : Preserves Q (m.output v)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cross_anchored (hq : Controlled Q)
    (hi : Set.InjOn y₀ (Q : Set ℂ)) (he : Preserves Q y₀)
    (hp : p ∈ Q) (ht : t ∈ Q) (hz : y₀ p = 0) (ho : y₀ t = 1)
    (hv : ∃ v, m₀.Valid y₀ v) :
    ∃ v I, m₀.CrossAnchored I v p t ∧ m₀.Valid y₀ v := by
  obtain ⟨v,I,h,hf,hr⟩ := pin hv
  refine ⟨v,I,⟨hq,hp,ht,h.self,?_,hf,h.rigid hr,(h.out hp).trans hz,
    (h.out ht).trans ho,?_⟩,h⟩
  · intro x hx y hy ht
    exact hi hx hy ((h.out hx).symm.trans (ht.trans (h.out hy)))
  · intro c hc
    obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hc
    obtain ⟨h₃,h₄,_⟩ := mem_offDiag.mp h₁
    obtain ⟨h₅,h₆,_⟩ := mem_offDiag.mp h₂
    rw [h.out h₃,h.out h₄,h.out h₅,h.out h₆]
    exact he c hc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem CrossAnchored.nearby (h : m₀.CrossAnchored I v p t) :
    ∀ᶠ w in 𝓝 v, m₀.Valid (m₀.output w) w ∧
      (m₀.Constraints I v p t w → ∀ i, IsAlgebraic ℚ (w i)) := by
  filter_upwards [h.good.nearby,h.good.inj_nearby h.inj,h.good.cont.eventually h.rigid.nearby]
    with w hv hi hr
  refine ⟨hv,?_⟩
  rintro ⟨hw,h₀,h₁,he⟩
  obtain ⟨F,hF⟩ := h.controlled.in_field hi he h.first h.second h₀ h₁
  exact Rigid.algebraic hr hv (fun i hi => by rw [hw i hi]; exact h.pins i hi) hF

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem CrossAnchored.energy_iff (h : m₀.CrossAnchored I v p t) (hw : m₀.Valid (m₀.output w) w) :
    m₀.energy I v p t w = 0 ↔ m₀.Constraints I v p t w := by
  have hz (c : Comparison) (_ : c ∈ Motion.all Q) : 0 ≤ m₀.residual c w := sq_nonneg _
  rw [energy,add_eq_zero_iff_of_nonneg (by positivity) (sum_nonneg hz), add_eq_zero_iff_of_nonneg (by positivity) (by positivity), add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),sum_eq_zero_iff_of_nonneg hz,
    (hw _ h.first).2,(hw _ h.second).2]
  simp only [sq_eq_zero_iff,norm_eq_zero,sub_eq_zero,mul_eq_zero,(hw _ h.first).1,or_false,
    mul_eq_right₀ (hw _ h.second).1]
  simp only [Constraints,Preserves]
  have ht : (∀ c ∈ Motion.all Q, m₀.residual c w = 0) ↔ Preserves Q (m₀.output w) :=
    forall_congr' (fun _ => forall_congr' fun hc => hw.residual hc)
  rw [ht]
  unfold Preserves
  tauto

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem CrossAnchored.energy_zero (h : m₀.CrossAnchored I v p t) :
    m₀.energy I v p t (collect (split v)) = 0 :=
  (h.energy_iff h.good).mpr ⟨fun _ _ => rfl,h.zero,h.one,h.equal⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem CrossAnchored.thin (h : m₀.CrossAnchored I v p t) :
    Thin (fun x => m₀.energy I v p t (collect x)) (split v) := by
  refine ⟨_, (Set.countable_pi (fun _ : ι => Algebraic.countable ℚ ℂ)).image split, ?_⟩
  have hc : Tendsto collect (𝓝 (split v)) (𝓝 v) := continuous_collect.continuousAt
  filter_upwards [hc.eventually h.nearby] with x hx hz
  exact ⟨collect x,hx.2 ((h.energy_iff hx.1).mp hz),split_collect x⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem CrossAnchored.energy_poly (h : m₀.CrossAnchored I v p t) :
    Poly (fun x => m₀.energy I v p t (collect x)) 16 (energyCost (Fintype.card ι) Q.card X) := by
  have h₁ := (CPoly.lin (m₀.num_le p h.first)).norm
  have h₂ := ((CPoly.lin (m₀.num_le t h.second)).sub (CPoly.lin (m₀.den_le t h.second))).norm
  have h₃ : Poly (fun x => ∑ i ∈ I, ‖collect x i - v i‖^2)
      16 (Fintype.card ι*(2*(1+(Q.card:ℝ))^2)) := by
    refine (Poly.sum (s := I) (f := fun i x => ‖collect x i - v i‖^2)
      (b := fun _ => 2*(1+(Q.card:ℝ))^2) (d := 16) ?_).mono le_rfl ?_
    · intro i hi
      obtain ⟨n, hn, he⟩ := h.pins i hi
      rw [he]
      exact (CPoly.pin i n).norm.mono (by norm_num) (by gcongr)
    · rw [sum_const,nsmul_eq_mul]
      gcongr
      exact card_le_univ _
  have h₄ : Poly (fun x => ∑ c ∈ Motion.all Q, m₀.residual c (collect x))
      16 ((Q.card:ℝ)^4 * equationCost (Fintype.card ι*X)) := by
    refine (Poly.sum (s := Motion.all Q) (f := fun c x => m₀.residual c (collect x))
      (b := fun _ => equationCost (Fintype.card ι*X))
      (fun c hc => m₀.residual_poly hc)).mono le_rfl ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast all_card Q) (sq_nonneg _)
  exact (((h₁.add h₂).mono (by norm_num) le_rfl).add h₃).add h₄

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem CrossAnchored.roots (h : m₀.CrossAnchored I v p t) (j : ι × Bool) :
    Root (split v j) (rootBound (Fintype.card ι) Q.card X) := by
  obtain ⟨a,ha,hz,hs⟩ := h.energy_poly.eliminate h.energy_zero
    (fun _ => m₀.energy_nonneg ..) h.thin j
  refine ⟨a,ha,hz,fun k => (hs k).trans ?_⟩
  simpa only [Fintype.card_prod,Fintype.card_bool,rootBound] using
    (cost_le (ι × Bool) (energyCost_nonneg (Fintype.card ι) Q.card X (by positivity)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem CrossAnchored.clear (h : m₀.CrossAnchored I v p t) (h₀ : m₀.Valid y₀ v) (hX : 0 ≤ X)
    (hf : ∀ x ∈ Q, y₀ x ∈ F.K) (hk : (Q.image m₀.den).card ≤ k) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ x ∈ Q, Whole F (z * y₀ x) ((perForm (Fintype.card ι) Q.card X)^k) := by
  have hm : ∀ i, v i ∈ F.K := h.rigid.mem h.good h.pins fun x hx => (h₀.out hx).symm ▸ hf x hx
  obtain ⟨m,hm,hs⟩ := scale_tuple h.roots (rootBound_nonneg ..) hm
  exact (h₀.scale hm).clear hs (le_add_of_nonneg_left zero_le_one) (perForm_one _ _ hX) hk

end Model
end Erdos89.Progress
end
