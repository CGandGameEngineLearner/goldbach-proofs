import Conjectures.EdgePublic.TothConditionedGraphPathLimit.ProductGrid
import Conjectures.EdgePublic.TothConditionedGraphPathLimit.Fdd

noncomputable section
namespace GPathBridge.Multi
open MeasureTheory Filter RW GPathHeat Topology
open scoped Classical

variable {d m : ℕ}

abbrev cond (R : TothPTL.RWData d) (b : ℝ) (z : Fin d → ℤ) : Measure R.Ξ :=
  (conditioned R.ν {ξ | disp R.N ξ b = z} : Measure R.Ξ)

def bad (R : TothPTL.RWData d) (b : ℝ) (s : Q → ℝ) (m : ℕ) (η : ℝ) : Set R.Ξ :=
  {ξ | ∃ q, missed R b s m η ξ q}

lemma bad_meas (R : TothPTL.RWData d) (b : ℝ) (s : Q → ℝ) (m : ℕ) (η : ℝ) :
    MeasurableSet (bad R b s m η) := by
  rw [show bad R b s m η = ⋃ q, {ξ | missed R b s m η ξ q} by ext; simp [bad]]
  exact MeasurableSet.iUnion (miss_meas R b s m η)

lemma cond_miss (R : TothPTL.RWData d) (z : Fin d → ℤ)
    {b η : ℝ} (he : 0 < η) (hm : 6 ≤ m) (hb : (m:ℝ) ≤ b) {s : Q → ℝ}
    (hs : spaced b m s) {c : ℝ} (hc : 0 < c)
    (hp : c ≤ (Real.sqrt b)^d * R.ν.real {ξ | disp R.N ξ b = z})
    (hm' : 144 * (price d 1 η / m) ≤ η * c) :
    (cond R b z).real (bad R b s m η) ≤ η := by
  let E := {ξ | disp R.N ξ b = z}
  have hpos : 0 < (R.ν E).toReal := pos_of_mul_pos_right (hc.trans_le hp) (by positivity)
  have hz := (ENNReal.toReal_pos_iff.mp hpos).1.ne'
  have hE : MeasurableSet E := meas_disp R.hN_meas _ (measurableSet_singleton _)
  have hcond : cond R b z = ProbabilityTheory.cond R.ν E := by
    change (if R.ν E = 0 then R.ν else ProbabilityTheory.cond R.ν E) = _
    exact ite_eq_right hz
  rw [measureReal_def,hcond,ProbabilityTheory.cond_apply hE,Set.inter_comm,
    ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_le_iff₀ hpos]
  let A := fun J : Finset Q => {ξ | ∃ q ∈ J, missed R b s m η ξ q} ∩ E
  have hmono : Monotone A := by
    rintro U V hUV ξ ⟨⟨q,hq,hq'⟩,hξ⟩
    exact ⟨⟨q,hUV hq,hq'⟩,hξ⟩
  have hdir : Directed (· ⊆ ·) A :=
    fun U V => ⟨U ∪ V,hmono Finset.subset_union_left,hmono Finset.subset_union_right⟩
  have hu : bad R b s m η ∩ E = ⋃ J, A J := by
    ext ξ
    constructor
    · rintro ⟨⟨q,hq⟩,hξ⟩
      exact Set.mem_iUnion.mpr ⟨{q},⟨q,Finset.mem_singleton_self _,hq⟩,hξ⟩
    intro h
    obtain ⟨_,⟨q,_,hq⟩,hξ⟩ := Set.mem_iUnion.mp h
    exact ⟨⟨q,hq⟩,hξ⟩
  have hη := mul_nonneg hpos.le he.le
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top R.ν _) hη).mp
  rw [hu,hdir.measure_iUnion]
  refine iSup_le fun J => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top R.ν _) hη).mpr ?_
  refine (finite_moved R z he hm hb hs J).trans ?_
  have hm0 : 0 < m := by omega
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity : (0:ℝ) < m) hb
  apply le_of_mul_le_mul_right _ (show 0 < (Real.sqrt b)^d by positivity)
  rw [mul_assoc, cost_eq d 1 hm0 he hb0]
  refine hm'.trans ((mul_le_mul_of_nonneg_left hp he.le).trans_eq ?_)
  change η * ((Real.sqrt b)^d * (R.ν E).toReal) = _
  ring

lemma eventual_miss (R : TothPTL.RWData d) {b : ℕ → ℝ}
    (hb : Tendsto b atTop atTop) {z : ℕ → Fin d → ℤ} {v : Y d}
    (hz : ∀ i, Tendsto (fun n => (z n i:ℝ)/Real.sqrt (b n)) atTop (𝓝 (v i)))
    {η : ℝ} (he : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n in atTop, ∀ s : Q → ℝ, spaced (b n) m s →
      (cond R (b n) (z n)).real (bad R (b n) s m η) ≤ η := by
  let C := (∏ i, Fdd.dens (v i)) / 2
  have hc : 0 < C := half_pos (Fdd.dens_prod_pos v)
  have hp := (Fdd.mass_limit R hb hz).eventually
    (lt_mem_nhds (show C < ∏ i, Fdd.dens (v i) from half_lt_self (Fdd.dens_prod_pos v)))
  have h0 : Tendsto (fun m : ℕ => 144 * (price d 1 η / m)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_const_nhds (x:=price d 1 η)).div_atTop tendsto_natCast_atTop_atTop).const_mul 144
  filter_upwards [eventually_ge_atTop 6,h0.eventually (gt_mem_nhds (mul_pos he hc))]
    with m hm hsmall
  filter_upwards [hb.eventually (eventually_ge_atTop (m:ℝ)),hp] with n hn hp'
  exact fun _ h => cond_miss R (z n) he hm hn h hc hp'.le hsmall.le

end GPathBridge.Multi
end
