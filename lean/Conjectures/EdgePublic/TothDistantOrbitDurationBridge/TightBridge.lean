import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.TightMax

open MeasureTheory TothFarBridge TothHeatLine
open scoped NNReal ENNReal Real

namespace DistantBridge.RW
noncomputable section

variable {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {N : Dir d → ℝ → Ξ → ℕ}

lemma pin (target : Fin d → ℤ) (hN : ∀ i t, Measurable (N i t)) (hm : ∀ i ξ, Monotone (fun t => N i t ξ))
    (hL : JointLaw ν N) {u v r t a b z : ℝ}
    (hu : 0 ≤ u) (hua : u ≤ a) (hab : a ≤ b) (hbv : b ≤ v)
    (hr : 0 ≤ r) (hrt : 1 ≤ t-r) (hdis : v ≤ r ∨ t ≤ u)
    (j : Dir d) (U : Finset ℝ) (hU : ∀ w ∈ U, a ≤ w ∧ w ≤ b) :
    ν.real (high N a z j U ∩ {ξ | delta N r t ξ = target - delta N u v ξ}) ≤
      ((t-r)^(-(1:ℝ)/2))^d * ν.real (high N a z j U) := by
  have hrt' : r < t := by linarith
  have huv := hua.trans (hab.trans hbv)
  let A := high N a z j U
  let g := fun x => A ∩ {ξ | delta N u v ξ = x}
  let h := fun x => {ξ | delta N r t ξ = target - x}
  let f := fun x => g x ∩ h x
  have hmeas : ∀ x, MeasurableSet (g x) := by
    intro x
    apply (high_meas hN _ _ _ _).inter
    exact (show Measurable (delta N u v) by unfold delta disp; fun_prop) (measurableSet_singleton x)
  refine dominate (by positivity) f g ?_ (fun _ => Set.inter_subset_left) ?_ hmeas ?_
  · rintro ξ ⟨he,hx⟩
    exact Set.mem_iUnion.mpr ⟨delta N u v ξ,⟨he,rfl⟩,hx⟩
  · intro x y hxy
    exact Set.disjoint_left.mpr fun _ hx hy => hxy (Eq.trans (Eq.symm hx.2) hy.2)
  intro x
  let S := insert v (insert a U)
  have hs : ∀ w ∈ S, u ≤ w ∧ w ≤ v := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact ⟨huv,le_rfl⟩
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact ⟨hua,hab.trans hbv⟩
    exact ⟨hua.trans (hU w hw).1,(hU w hw).2.trans hbv⟩
  let D := {w : Dir d → ℕ | (fun i => (w (i,true) : ℤ) - w (i,false)) = target - x}
  have he : h x = tab N r t ⁻¹' D := by
    ext ξ
    simp [h,D,funext_iff,delta_tab hm hrt'.le]
  have hf : ν.real (f x) = ν.real (g x) * ν.real (h x) := by
    unfold f
    rw [he]
    refine factor hN hm hL hu hr hrt' hdis S hs (g x) ?_ D
    intro ξ ζ heq hξ
    obtain ⟨⟨q,hq,hq'⟩,hx⟩ := hξ
    constructor
    · refine ⟨q,hq,?_⟩
      have hac := heq a (by simp [S])
      have hqc := heq q (by simp [S,hq])
      exact lt_of_lt_of_eq hq' (same_signed hm hua (hua.trans (hU q hq).1) hac hqc j)
    · change delta N u v ζ = x
      change delta N u v ξ = x at hx
      rw [← hx]
      funext i
      rw [delta_tab hm huv,delta_tab hm huv,heq v (by simp [S])]
  rw [hf,mul_comm]
  exact mul_le_mul_of_nonneg_right (delta_bound hN hm hL hr hrt (target - x)) measureReal_nonneg

lemma heat_control {b t : ℝ} (hb : 4 ≤ b) (ht : b/4 ≤ t) :
    t^(-(1:ℝ)/2) ≤ 2 / Real.sqrt b := by
  have hb' : 0 < b := by linarith
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) ht (by norm_num : -(1:ℝ)/2 ≤ 0)).trans_eq ?_
  rw [neg_div,Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
    Real.sqrt_div hb'.le,show Real.sqrt 4 = 2 by norm_num, inv_div]

lemma pinned_max (target : Fin d → ℤ) (hN : ∀ i t, Measurable (N i t)) (hm : ∀ i ξ, Monotone (fun t => N i t ξ))
    (h0 : ∀ i ξ, N i 0 ξ = 0) (hL : JointLaw ν N) {a b z T β : ℝ}
    (hb : 4 ≤ β) (hT : β ≤ T) (ha : 0 ≤ a) (hab : 1 ≤ b-a) (hbt : b ≤ T)
    (hs : b-a ≤ β/2) (hz : 0 < z)
    (j : Dir d) (U : Finset ℝ) (hU : ∀ w ∈ U, a ≤ w ∧ w ≤ b) :
    ν.real (high N a z j U ∩ {ξ | disp N ξ T = target}) ≤
      (2 / Real.sqrt β)^d * (768 * Real.exp 1 * (b-a)^2 / z^4) := by
  have hb' : 0 < β := by linarith
  have hspl : ∃ u v r t : ℝ, 0 ≤ u ∧ u ≤ a ∧ b ≤ v ∧ 0 ≤ r ∧ β/4 ≤ t-r ∧
      (v ≤ r ∨ t ≤ u) ∧ ∀ ξ, disp N ξ T = target → delta N r t ξ = target - delta N u v ξ := by
    by_cases h : β/4 ≤ T-b
    · refine ⟨0,b,b,T,le_rfl,ha,le_rfl,by linarith,h,Or.inl le_rfl,?_⟩
      intro ξ hx
      funext i
      have he : disp N ξ 0 i = 0 := by simp [disp,h0]
      simp [delta,hx,he]
    · refine ⟨a,T,0,a,ha,le_rfl,hbt,le_rfl,by linarith,Or.inr le_rfl,?_⟩
      intro ξ hx
      funext i
      have he : disp N ξ 0 i = 0 := by simp [disp,h0]
      simp [delta,hx,he]
  obtain ⟨u,v,r,t,hu,hua,hbv,hr,hrt,hdis,hx⟩ := hspl
  have ht : 1 ≤ t-r := by linarith
  have hm' := pin target (z:=z) hN hm hL hu hua (show a ≤ b by linarith) hbv hr ht hdis j U hU
  refine le_trans (measureReal_mono (Set.inter_subset_inter_right _
    (show {ξ | disp N ξ T = target} ⊆ {ξ | delta N r t ξ = target - delta N u v ξ} from hx)) (measure_ne_top ν _)) ?_
  refine hm'.trans ?_
  have hpos : 0 ≤ t-r := by linarith
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (heat_control hb hrt) d)
    (finite_max hN hm hL ha hab hz j U hU) measureReal_nonneg (by positivity)

end
end DistantBridge.RW
