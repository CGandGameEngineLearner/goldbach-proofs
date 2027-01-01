import UnitaryConsequence163
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]


theorem unitPoint_cont : Continuous (unitPoint (r := r)) := by
  apply coords_embedding.continuous_iff.mpr
  exact continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

theorem character_local {a b : Lattice r} {c d : ℂ} {u : Fin r → Circle}
    (hn : d * frequency b u ≠ 0)
    (h : ∀ᶠ v in 𝓝 u, c * frequency a v = d * frequency b v) :
    c = d ∧ a = b := by
  have ht : ∀ᶠ v in 𝓝 (1 : Fin r → Circle), frequency a v = frequency b v := by
    have hl : Tendsto (fun v => u*v) (𝓝 1) (𝓝 u) := by
      simpa only [Pi.mul_apply,id_eq,mul_one,inv_mul_cancel] using! (continuous_const.mul continuous_id : Continuous
        (fun v : Fin r → Circle => u*v)).tendsto 1
    filter_upwards [hl.eventually h] with v hv
    rw [map_mul,map_mul,← mul_assoc,← mul_assoc,h.self_of_nhds] at hv
    exact mul_left_cancel₀ hn hv
  have he : frequency a = frequency b := by
    let f := fun x => frequency a x / frequency b x
    have hc : IsLocallyConstant f := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro x
      have hl : Tendsto (fun v => x⁻¹*v) (𝓝 x) (𝓝 1) := by
        simpa only [Pi.mul_apply,id_eq,mul_one,inv_mul_cancel] using! (continuous_const.mul continuous_id : Continuous
          (fun v : Fin r → Circle => x⁻¹*v)).tendsto x
      filter_upwards [hl.eventually ht] with v hv
      have hz : frequency b (x⁻¹*v) ≠ 0 := ((Group.isUnit _).map (frequency b)).ne_zero
      change frequency a v / frequency b v = _
      conv_lhs => rw [← mul_inv_cancel_left x v,map_mul (frequency a) x,map_mul (frequency b) x,hv,mul_div_mul_right _ _ hz]
    apply MonoidHom.ext
    intro x
    have hx := hc.apply_eq_of_preconnectedSpace x 1
    simp only [f,map_one,div_one] at hx
    exact (div_eq_one_iff_eq ((Group.isUnit x).map (frequency b)).ne_zero).mp hx
  refine ⟨?_,frequency_inj he⟩
  have hx := h.self_of_nhds
  rw [he] at hx
  exact mul_right_cancel₀ (right_ne_zero_of_mul hn) hx
#print axioms character_local
