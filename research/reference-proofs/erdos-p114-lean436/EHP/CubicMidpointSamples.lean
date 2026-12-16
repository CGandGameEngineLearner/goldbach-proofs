module

public import EHP.CubicAngularSamples
public import EHP.MidpointSignMesh

@[expose] public section
noncomputable section
open Polynomial MeasureTheory Set
open scoped ENNReal

namespace EHP

private theorem sextic_root_cover (a b c d e : ℝ) :
    (∀ h, sexticDeficit a b c d e h=0) ∨ ∃ Z : Finset ℝ, Z.card≤6 ∧
      ∀ h, sexticDeficit a b c d e h=0 → h∈Z := by
  classical
  let P : ℝ[X] := C a+C b*X+C c*X^2+C d*X^3+C e*X^4-C 4*X^6
  have hd : P.natDegree≤6 := by dsimp [P]; compute_degree
  have ev (h : ℝ) : P.eval h=sexticDeficit a b c d e h := by simp [P,sexticDeficit]
  by_cases hz : P=0
  · exact Or.inl (fun h => by rw [←ev,hz,eval_zero])
  right
  exact ⟨P.roots.toFinset,P.roots.toFinset_card_le.trans ((card_roots' P).trans hd),
    fun h he => Multiset.mem_toFinset.mpr ((mem_roots hz).mpr ((ev h).trans he))⟩

private theorem angular_indicator (F : ℝ → ℝ) (hc : Continuous F) (J : Set ℝ) :
    (∫⁻ t in J, if 0<F t then (1:ℝ≥0∞) else 0) = volume ({t : ℝ | 0<F t} ∩ J) := by
  let A := {t : ℝ | 0<F t}
  have hm : MeasurableSet A := (isOpen_lt continuous_const hc).measurableSet
  change (∫⁻ t, A.indicator 1 t ∂volume.restrict J) = _
  rw [lintegral_indicator_one hm,Measure.restrict_apply hm]

/-- Over the prescribed angle interval, the loss is at most 2(4n-6)
half-widths. In particular, for n=5 this is 14 full angular mesh widths. -/
theorem cubic_midpoint_angle_count (k : ℕ) (α β f g h a u : ℝ) (hu : 0<u)
    (m : ℕ) (ha : -Real.pi≤a) (hb : a+2*(m:ℝ)*u≤Real.pi)
    (s : Finset ℕ) (hs : s ⊆ Finset.range m)
    (hp : ∀ i∈s, 0<cubicPhaseTest ((k:ℝ)+3) α β f g (a+(2*(i:ℝ)+1)*u) h) :
    (2*ENNReal.ofReal u)*(s.card:ℝ≥0∞) ≤
      (∫⁻ θ in Icc a (a+2*(m:ℝ)*u),
        if 0<cubicPhaseTest ((k:ℝ)+3) α β f g θ h then (1:ℝ≥0∞) else 0) +
      (2*(4*k+6):ℕ)*ENNReal.ofReal u := by
  let F := fun θ => cubicPhaseTest ((k:ℝ)+3) α β f g θ h
  have hc : Continuous F := by unfold F cubicPhaseTest; fun_prop
  have hroot := (cubicPhaseTest_trigDegree k α β f g h).zero_or_root_cover
  have low := midpoint_count_le_measure_add F hc a u hu m (2*(4*k+6)) s hs (by
    rcases hroot with all | ⟨Z,hd,hZ⟩
    · exact Or.inl all
    · exact Or.inr ⟨Z,hd,fun t ht => hZ t ⟨ha.trans_lt ht.1,ht.2.le.trans hb⟩⟩) hp
  rw [angular_indicator F hc]
  exact low.trans (add_le_add (measure_mono (inter_subset_inter_right _ Ioo_subset_Icc_self)) le_rfl)

/-- At a fixed source angle the loss is at most three full height mesh
widths. The estimate includes multiple roots and arbitrary coefficients. -/
theorem cubic_midpoint_height_count (n α β f g θ a v : ℝ) (hv : 0<v)
    (l : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range l)
    (hp : ∀ j∈s, 0<cubicPhaseTest n α β f g θ (a+(2*(j:ℝ)+1)*v)) :
    (2*ENNReal.ofReal v)*(s.card:ℝ≥0∞) ≤
      (∫⁻ h : ℝ, if 0<cubicPhaseTest n α β f g θ h then (1:ℝ≥0∞) else 0) +
      6*ENNReal.ofReal v := by
  let F := cubicPhaseTest n α β f g θ
  have hc : Continuous F := by unfold F cubicPhaseTest; fun_prop
  have low := midpoint_count_le_measure_add F hc a v hv l 6 s hs (by
    unfold F
    rw [cubicPhaseTest_as_sextic]
    rcases sextic_root_cover _ _ _ _ _ with all | ⟨Z,hd,hZ⟩
    · exact Or.inl all
    · exact Or.inr ⟨Z,hd,fun t _ => hZ t⟩) hp
  have eq := angular_indicator F hc univ
  rw [Measure.restrict_univ,inter_univ] at eq
  rw [eq]
  exact low.trans (add_le_add (measure_mono inter_subset_left) (by norm_num))

end EHP
