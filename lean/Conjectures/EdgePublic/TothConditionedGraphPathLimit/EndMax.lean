import Conjectures.EdgePublic.TothConditionedGraphPathLimit.EndLaw

noncomputable section
open MeasureTheory TothPTL GPathHeat GPathBridge.RW
open scoped Classical

namespace GPathControl

variable {d : ℕ} {β a b z : ℝ}

def peak (R : RWData d) (β a b z : ℝ) (j : Dir d) :=
  {ξ | ∃ q : ℚ, a ≤ stamp β q ∧ stamp β q ≤ b ∧ z < signed R.N a (stamp β q) ξ j}

lemma peak_le (R : RWData d) (β : ℝ) (ha : 0 ≤ a) (hab : 1 ≤ b-a) (hz : 0 < z) (j : Dir d) :
    R.ν.real (peak R β a b z j) ≤ 768 * Real.exp 1 * (b-a)^2 / z^4 := by
  let U := fun J : Finset ℚ => (J.image (stamp β)).filter (fun t => a ≤ t ∧ t ≤ b)
  let A := fun J => high R.N a z j (U J)
  have ha' : Monotone A := by
    rintro J K hj ξ ⟨q,hq,he⟩
    exact ⟨q, Finset.filter_subset_filter _ (Finset.image_mono _ hj) hq, he⟩
  have hd : Directed (· ⊆ ·) A :=
    fun J K => ⟨J ∪ K, ha' Finset.subset_union_left, ha' Finset.subset_union_right⟩
  have hsub : peak R β a b z j ⊆ ⋃ J, A J := by
    rintro ξ ⟨q,hq,hq',h⟩
    exact Set.mem_iUnion.mpr ⟨{q},stamp β q,
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_singleton_self q),hq,hq'⟩,h⟩
  have hc : 0 ≤ 768 * Real.exp 1 * (b-a)^2 / z^4 := by positivity
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc).mp
  refine (measure_mono hsub).trans ?_
  rw [hd.measure_iUnion]
  refine iSup_le fun J => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc).mpr ?_
  exact finite_max R.hN_meas R.hN_mono R.hN_law ha hab hz j (U J)
    (fun _ ht => (Finset.mem_filter.mp ht).2)

def bound (d : ℕ) (h z : ℝ) := ((d:ℝ)*2) * (768 * Real.exp 1 * h^2 / (z/2)^4)

lemma walk_max (R : RWData d) (ha : 0 ≤ a) (hab : 1 ≤ b-a) (hz : 0 < z)
    {q₀ : ℚ} (hs : a ≤ stamp β q₀) (ht : stamp β q₀ ≤ b) :
    R.ν.real (walk R β 0 ⁻¹' off β a b z q₀) ≤ bound d (b-a) z := by
  let H := peak R β a b (z/2)
  have hsub : walk R β 0 ⁻¹' off β a b z q₀ ⊆ ⋃ j, H j := by
    rintro ξ ⟨q,hq,hq',i,h⟩
    by_contra hx
    have hu (s : ℚ) (hs : a ≤ stamp β s) (ht : stamp β s ≤ b) :
        |(walk R β 0 ξ s i : ℝ) - disp R.N ξ a i| ≤ z/2 := by
      have hh (j : Dir d) : signed R.N a (stamp β s) ξ j ≤ z/2 :=
        le_of_not_gt fun hg => hx (Set.mem_iUnion.mpr ⟨j,s,hs,ht,hg⟩)
      have h1 := hh (i,true)
      have h2 := hh (i,false)
      simp only [signed,delta,walk,rwPos,disp,Pi.zero_apply,zero_add,ite_true,
        Bool.false_eq_true,ite_false,Int.cast_sub] at h1 h2 ⊢
      exact abs_le.mpr ⟨by linarith, h1⟩
    have h1 := abs_le.mp (hu q hq hq')
    have h2 := abs_le.mp (hu q₀ hs ht)
    exact (not_lt.mpr (abs_le.mpr ⟨by linarith,by linarith⟩)) h
  refine (measureReal_mono hsub (measure_ne_top R.ν _)).trans ?_
  refine (measureReal_iUnion_fintype_le H).trans ?_
  refine (Finset.sum_le_sum (fun j _ => peak_le R β ha hab (half_pos hz) j)).trans ?_
  simp [Dir,bound]

lemma window_max (R : RWData d) (I : InterchangeData d β) (x y : Lat d)
    {h : ℝ} (hh : 1 ≤ h) (hb : 2*h < β) (hz : 0 < z) :
    I.μ.real ((line I x ⁻¹' off β 0 (2*h) z 0) ∪
      (back I y ⁻¹' off β (β-2*h) β z 1)) ≤ 2 * bound d (2*h) z := by
  have hβ : 0 < β := by linarith
  apply (measureReal_union_le _ _).trans
  rw [two_mul (bound _ _ _),off_forward hβ I R]
  have hw := walk_max R (β:=β) (a:=0) (b:=2*h) (q₀:=0)
    le_rfl (by linarith) hz (by rw [stamp_zero]) (by rw [stamp_zero]; linarith)
  rw [sub_zero] at hw
  have hwr := walk_max R (β:=β) (a:=β-2*h) (b:=β) (q₀:=1)
    (by linarith) (by linarith) hz (by rw [stamp_one]; linarith) (by rw [stamp_one])
  rw [sub_sub_cancel] at hwr
  exact add_le_add hw ((off_backward hβ I R _ _ _ _ _).trans hwr)

end GPathControl
end
