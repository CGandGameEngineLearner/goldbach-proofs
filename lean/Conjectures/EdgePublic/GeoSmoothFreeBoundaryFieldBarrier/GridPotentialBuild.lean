import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.GridCohomology
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXRow
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.GridPotential

open MeasureTheory Filter Topology BigOperators

namespace GeoFreeBdy
namespace GridCohom

private lemma grid_smooth_potential_of_vertex_pot {W K : Set ℂ} (hWo : IsOpen W)
    {h : ℝ} (hh : 0 < h) (K_grid : Finset (ℤ × ℤ))
    (hK_mem_grid : ∀ q : ℤ × ℤ, (∃ z ∈ K, ∃ w ∈ gridSq h q, dist z w < 3 * h) → q ∈ K_grid)
    (hK_sub_W : ∀ q ∈ K_grid, gridSq h q ⊆ W)
    {ω₁' ω₂' : ℂ → ℝ} (hω₁'_cd : ContDiffOn ℝ smTop ω₁' W) (hω₂'_cd : ContDiffOn ℝ smTop ω₂' W)
    (hclosed' : ∀ z ∈ W, dy ω₁' z = dx ω₂' z)
    (Φ : ℤ × ℤ → ℝ)
    (hΦ_edge_H : ∀ e, (e ∈ K_grid ∨ (e.1, e.2 - 1) ∈ K_grid) → Φ (e.1 + 1, e.2) - Φ e = intH ω₁' h e)
    (hΦ_edge_V : ∀ e, (e ∈ K_grid ∨ (e.1 - 1, e.2) ∈ K_grid) → Φ (e.1, e.2 + 1) - Φ e = intV ω₂' h e) :
    ∃ (O : Set ℂ) (φ : ℂ → ℝ), IsOpen O ∧ K ⊆ O ∧ O ⊆ W ∧ ContDiffOn ℝ smTop φ O ∧
      (∀ z ∈ O, dx φ z = ω₁' z ∧ dy φ z = ω₂' z) := by
  let all4 : ℤ × ℤ → Prop := fun v =>
    (v.1 - 1, v.2 - 1) ∈ K_grid ∧ (v.1, v.2 - 1) ∈ K_grid ∧ (v.1 - 1, v.2) ∈ K_grid ∧ v ∈ K_grid
  let O : Set ℂ := ⋃ (v : ℤ × ℤ) (_ : all4 v), openStar h v
  let φ : ℂ → ℝ := fun z => let q : ℤ × ℤ := (⌊z.re / h⌋, ⌊z.im / h⌋); Φ q + localPot ω₁' ω₂' h q z
  have hstar_o : ∀ v : ℤ × ℤ, IsOpen (openStar h v) := fun v =>
    (isOpen_lt continuous_const Complex.reCLM.continuous).inter
      ((isOpen_lt Complex.reCLM.continuous continuous_const).inter
        ((isOpen_lt continuous_const Complex.imCLM.continuous).inter
          (isOpen_lt Complex.imCLM.continuous continuous_const)))
  have hO_open : IsOpen O := isOpen_iUnion fun v => isOpen_iUnion fun _ => hstar_o v
  have hK_sub_O : K ⊆ O := fun z hz => by
    let v : ℤ × ℤ := (⌊z.re / h⌋, ⌊z.im / h⌋)
    have h1 := (le_div_iff₀ hh).mp (Int.floor_le (z.re / h))
    have h2 := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (z.re / h))
    have h3 := (le_div_iff₀ hh).mp (Int.floor_le (z.im / h))
    have h4 := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (z.im / h))
    have hv_in : z ∈ openStar h v := ⟨by push_cast; linarith, by push_cast; linarith, by push_cast; linarith, by push_cast; linarith⟩
    have hv_c : (⟨(v.1 : ℝ) * h, (v.2 : ℝ) * h⟩ : ℂ) ∈ gridSq h (v.1 - 1, v.2 - 1) ∩ gridSq h (v.1, v.2 - 1) ∩
        gridSq h (v.1 - 1, v.2) ∩ gridSq h v := by
      refine ⟨⟨⟨⟨by push_cast; linarith, by push_cast; ring_nf; linarith, by push_cast; linarith, by push_cast; ring_nf; linarith⟩,
        ⟨le_rfl, by push_cast; linarith, by push_cast; linarith, by push_cast; ring_nf; linarith⟩⟩,
        ⟨by push_cast; linarith, by push_cast; ring_nf; linarith, le_rfl, by push_cast; linarith⟩⟩,
        ⟨le_rfl, by push_cast; linarith, le_rfl, by push_cast; linarith⟩⟩
    have hdz : dist z ⟨(v.1 : ℝ) * h, (v.2 : ℝ) * h⟩ < 3 * h := by
      rw [dist_eq_norm]
      calc ‖z - ⟨(v.1 : ℝ) * h, (v.2 : ℝ) * h⟩‖ ≤ |z.re - (v.1 : ℝ) * h| + |z.im - (v.2 : ℝ) * h| := by
            calc ‖z - ⟨(v.1 : ℝ) * h, (v.2 : ℝ) * h⟩‖
                = ‖((z.re - (v.1 : ℝ) * h : ℝ) : ℂ) + ((z.im - (v.2 : ℝ) * h : ℝ) : ℂ) * Complex.I‖ := by
                  congr 1; apply Complex.ext <;> simp
              _ ≤ _ := norm_add_le _ _
              _ = _ := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        _ < h + h := add_lt_add (abs_lt.mpr ⟨by linarith, by push_cast at h2; linarith⟩)
            (abs_lt.mpr ⟨by linarith, by push_cast at h4; linarith⟩)
        _ < 3 * h := by linarith
    have ha4 : all4 v :=
      ⟨hK_mem_grid _ ⟨z, hz, _, hv_c.1.1.1, hdz⟩,
       hK_mem_grid _ ⟨z, hz, _, hv_c.1.1.2, hdz⟩,
       hK_mem_grid _ ⟨z, hz, _, hv_c.1.2, hdz⟩,
       hK_mem_grid _ ⟨z, hz, _, hv_c.2, hdz⟩⟩
    exact Set.mem_iUnion₂.mpr ⟨v, ha4, hv_in⟩
  have hstar_W : ∀ v, all4 v → {w : ℂ | ((v.1 - 1 : ℤ) : ℝ) * h ≤ w.re ∧ w.re ≤ ((v.1 + 1 : ℤ) : ℝ) * h ∧
      ((v.2 - 1 : ℤ) : ℝ) * h ≤ w.im ∧ w.im ≤ ((v.2 + 1 : ℤ) : ℝ) * h} ⊆ W := fun v ha4 w hw => by
    by_cases hx : w.re ≤ (v.1 : ℝ) * h <;> by_cases hy : w.im ≤ (v.2 : ℝ) * h
    · exact hK_sub_W _ ha4.1 ⟨hw.1, by push_cast; ring_nf; linarith, hw.2.2.1, by push_cast; ring_nf; linarith⟩
    · exact hK_sub_W _ ha4.2.2.1 ⟨hw.1, by push_cast; ring_nf; linarith, le_of_not_ge hy, hw.2.2.2⟩
    · exact hK_sub_W _ ha4.2.1 ⟨le_of_not_ge hx, hw.2.1, hw.2.2.1, by push_cast; ring_nf; linarith⟩
    · exact hK_sub_W _ ha4.2.2.2 ⟨le_of_not_ge hx, hw.2.1, le_of_not_ge hy, hw.2.2.2⟩
  have hO_sub_W : O ⊆ W := fun z hz => by
    obtain ⟨v, ha4, hv⟩ := Set.mem_iUnion₂.mp hz
    exact hstar_W v ha4 ⟨hv.1.le, hv.2.1.le, hv.2.2.1.le, hv.2.2.2.le⟩
  have hφ_eq_star : ∀ v, all4 v → ∀ z ∈ openStar h v, φ z = Φ v + localPot ω₁' ω₂' h v z := by
    intro v ha4 z hz
    have hrect := hstar_W v ha4
    let q : ℤ × ℤ := (⌊z.re / h⌋, ⌊z.im / h⌋)
    have hq_re : q.1 = v.1 - 1 ∨ q.1 = v.1 := by
      have h1 : (v.1 - 1 : ℤ) ≤ q.1 := Int.le_floor.mpr ((lt_div_iff₀ hh).mpr hz.1).le
      have h2 : q.1 < v.1 + 1 := Int.floor_lt.mpr ((div_lt_iff₀ hh).mpr hz.2.1)
      omega
    have hq_im : q.2 = v.2 - 1 ∨ q.2 = v.2 := by
      have h1 : (v.2 - 1 : ℤ) ≤ q.2 := Int.le_floor.mpr ((lt_div_iff₀ hh).mpr hz.2.2.1).le
      have h2 : q.2 < v.2 + 1 := Int.floor_lt.mpr ((div_lt_iff₀ hh).mpr hz.2.2.2)
      omega
    have hmid_eq : Φ v + localPot ω₁' ω₂' h v z = Φ (q.1, v.2) + localPot ω₁' ω₂' h (q.1, v.2) z := by
      rcases hq_re with hqx | hqx
      · have hΦx : Φ v - Φ (v.1 - 1, v.2) = intH ω₁' h (v.1 - 1, v.2) := by
          have := hΦ_edge_H (v.1 - 1, v.2) (Or.inl ha4.2.2.1)
          simpa only [sub_add_cancel] using this
        have hcnt1 : IntervalIntegrable (fun x : ℝ => ω₁' ⟨x, (v.2 : ℝ) * h⟩) volume (((v.1 - 1 : ℤ) : ℝ) * h) ((v.1 : ℝ) * h) :=
          (hω₁'_cd.continuousOn.comp
            (show Continuous (fun x : ℝ => (⟨x, (v.2 : ℝ) * h⟩ : ℂ)) from
              (Complex.continuous_ofReal.add (continuous_const (y := (⟨0, (v.2 : ℝ) * h⟩ : ℂ)))).congr fun x => by apply Complex.ext <;> simp).continuousOn
            fun x hx => by
              rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
              exact hrect ⟨hx.1, by push_cast; linarith [hx.2], by push_cast; linarith, by push_cast; linarith⟩).intervalIntegrable
        have hcnt2 : IntervalIntegrable (fun x : ℝ => ω₁' ⟨x, (v.2 : ℝ) * h⟩) volume ((v.1 : ℝ) * h) z.re :=
          (hω₁'_cd.continuousOn.comp
            (show Continuous (fun x : ℝ => (⟨x, (v.2 : ℝ) * h⟩ : ℂ)) from
              (Complex.continuous_ofReal.add (continuous_const (y := (⟨0, (v.2 : ℝ) * h⟩ : ℂ)))).congr fun x => by apply Complex.ext <;> simp).continuousOn
            fun x hx => hrect (by
              have hs := Set.uIcc_subset_Icc ⟨by push_cast; linarith, by push_cast; linarith⟩ ⟨hz.1.le, hz.2.1.le⟩ hx
              exact ⟨hs.1, hs.2, by push_cast; linarith, by push_cast; linarith⟩)).intervalIntegrable
        have hadj := intervalIntegral.integral_add_adjacent_intervals hcnt1 hcnt2
        rw [hqx]; unfold localPot; unfold intH at hΦx
        simp only [sub_add_cancel] at hΦx; linarith
      · rw [hqx]
    have hfin_eq : Φ (q.1, v.2) + localPot ω₁' ω₂' h (q.1, v.2) z = Φ q + localPot ω₁' ω₂' h q z := by
      rcases hq_im with hqy | hqy
      · have hq_eq : q = (q.1, v.2 - 1) := Prod.ext rfl hqy
        have hV_K : (q.1, v.2 - 1) ∈ K_grid ∨ ((q.1, v.2 - 1).1 - 1, (q.1, v.2 - 1).2) ∈ K_grid := by
          rcases hq_re with hqx | hqx
          · rw [hqx]; exact Or.inl ha4.1
          · rw [hqx]; exact Or.inl ha4.2.1
        have hΦy : Φ (q.1, v.2) - Φ (q.1, v.2 - 1) = intV ω₂' h (q.1, v.2 - 1) := by
          have := hΦ_edge_V (q.1, v.2 - 1) hV_K
          simpa only [sub_add_cancel] using this
        have hloc_mid := localPot_exact hWo hω₁'_cd hω₂'_cd hclosed' hrect
          (x₀ := (q.1 : ℝ) * h) (y₀ := ((v.2 - 1 : ℤ) : ℝ) * h)
          ⟨by rcases hq_re with hqx | hqx <;> rw [hqx] <;> push_cast <;> linarith,
           by rcases hq_re with hqx | hqx <;> rw [hqx] <;> push_cast <;> linarith⟩
          ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hsw_v := hloc_mid.1 ⟨z.re, (v.2 : ℝ) * h⟩
          ⟨hz.1.le, hz.2.1.le, by push_cast; linarith, by push_cast; linarith⟩
        have hcnt_x : IntervalIntegrable (fun y : ℝ => ω₂' ⟨z.re, y⟩) volume (((v.2 - 1 : ℤ) : ℝ) * h) ((v.2 : ℝ) * h) :=
          (hω₂'_cd.continuousOn.comp
            (show Continuous (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) from
              ((continuous_const (y := (⟨z.re, 0⟩ : ℂ))).add (Complex.continuous_ofReal.mul (continuous_const (y := Complex.I)))).congr fun y => by apply Complex.ext <;> simp).continuousOn
            fun y hy => by
              rw [Set.uIcc_of_le (by push_cast; linarith)] at hy
              exact hrect ⟨hz.1.le, hz.2.1.le, hy.1, by push_cast; linarith [hy.2]⟩).intervalIntegrable
        have hcnt_x2 : IntervalIntegrable (fun y : ℝ => ω₂' ⟨z.re, y⟩) volume ((v.2 : ℝ) * h) z.im :=
          (hω₂'_cd.continuousOn.comp
            (show Continuous (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) from
              ((continuous_const (y := (⟨z.re, 0⟩ : ℂ))).add (Complex.continuous_ofReal.mul (continuous_const (y := Complex.I)))).congr fun y => by apply Complex.ext <;> simp).continuousOn
            fun y hy => hrect (by
              have hs := Set.uIcc_subset_Icc ⟨by push_cast; linarith, by push_cast; linarith⟩ ⟨hz.2.2.1.le, hz.2.2.2.le⟩ hy
              exact ⟨hz.1.le, hz.2.1.le, hs.1, hs.2⟩)).intervalIntegrable
        have hadj := intervalIntegral.integral_add_adjacent_intervals hcnt_x hcnt_x2
        rw [hq_eq]; unfold localPot; unfold intV at hΦy
        simp only [sub_add_cancel] at hΦy; dsimp only at hsw_v; linarith
      · rw [show q = (q.1, v.2) from Prod.ext rfl hqy]
    exact (hmid_eq.trans hfin_eq).symm
  refine ⟨O, φ, hO_open, hK_sub_O, hO_sub_W, ?_, ?_⟩
  · refine (hO_open.contDiffOn_iff).mpr fun z hz => ?_
    obtain ⟨v, ha4, hv⟩ := Set.mem_iUnion₂.mp hz
    have hloc := localPot_exact hWo hω₁'_cd hω₂'_cd hclosed' (hstar_W v ha4)
      (x₀ := (v.1 : ℝ) * h) (y₀ := (v.2 : ℝ) * h)
      ⟨by push_cast; linarith, by push_cast; linarith⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hcd_v : ContDiffAt ℝ smTop (fun w => Φ v + localPot ω₁' ω₂' h v w) z :=
      (contDiffOn_const.add hloc.2.2.2).contDiffAt ((hstar_o v).mem_nhds hv)
    exact hcd_v.congr_of_eventuallyEq (Filter.eventually_of_mem ((hstar_o v).mem_nhds hv) (hφ_eq_star v ha4))
  · intro z hz
    obtain ⟨v, ha4, hv⟩ := Set.mem_iUnion₂.mp hz
    have hloc := localPot_exact hWo hω₁'_cd hω₂'_cd hclosed' (hstar_W v ha4)
      (x₀ := (v.1 : ℝ) * h) (y₀ := (v.2 : ℝ) * h)
      ⟨by push_cast; linarith, by push_cast; linarith⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hev : φ =ᶠ[nhds z] fun w => Φ v + localPot ω₁' ω₂' h v w :=
      Filter.eventually_of_mem ((hstar_o v).mem_nhds hv) (hφ_eq_star v ha4)
    have hdx_eq : dx φ z = dx (fun w => Φ v + localPot ω₁' ω₂' h v w) z :=
      (Filter.EventuallyEq.comp_tendsto hev (continuous_const.add Complex.continuous_ofReal |>.continuousAt.tendsto.mono_right (by simp))).deriv_eq
    have hdy_eq : dy φ z = dy (fun w => Φ v + localPot ω₁' ω₂' h v w) z :=
      (Filter.EventuallyEq.comp_tendsto hev (continuous_const.add (continuous_const.mul Complex.continuous_ofReal) |>.continuousAt.tendsto.mono_right (by simp))).deriv_eq
    have hadd_x : dx (fun w => Φ v + localPot ω₁' ω₂' h v w) z = dx (localPot ω₁' ω₂' h v) z := by
      unfold dx; exact deriv_const_add (Φ v)
    have hadd_y : dy (fun w => Φ v + localPot ω₁' ω₂' h v w) z = dy (localPot ω₁' ω₂' h v) z := by
      unfold dy; exact deriv_const_add (Φ v)
    dsimp only at hloc
    exact ⟨by rw [hdx_eq, hadd_x]; unfold localPot; exact (hloc.2.2.1 z hv).1,
           by rw [hdy_eq, hadd_y]; unfold localPot; exact (hloc.2.2.1 z hv).2⟩

private lemma intervalIntegral_sub_sum {M : ℕ} {a b : ℝ} {f : ℝ → ℝ}
    {g : Fin M → ℝ → ℝ} {cv : Fin M → ℝ}
    (hf : IntervalIntegrable f volume a b)
    (hg : ∀ j : Fin M, IntervalIntegrable (fun t => cv j * g j t) volume a b) :
    ∫ t in a..b, (f t - ∑ j : Fin M, cv j * g j t) =
      (∫ t in a..b, f t) - ∑ j : Fin M, cv j * ∫ t in a..b, g j t := by
  have hfs : IntervalIntegrable (fun t => ∑ j : Fin M, cv j * g j t) volume a b := by
    have : ∀ s : Finset (Fin M), IntervalIntegrable (fun t => ∑ j ∈ s, cv j * g j t) volume a b := fun s =>
      Finset.induction_on s (by simp) fun j s hj ih =>
        ((hg j).add ih).congr fun t _ => (Finset.sum_insert hj).symm
    exact this Finset.univ
  rw [intervalIntegral.integral_sub hf hfs]
  congr 1
  have : ∀ s : Finset (Fin M), ∫ t in a..b, ∑ j ∈ s, cv j * g j t = ∑ j ∈ s, cv j * ∫ t in a..b, g j t := fun s =>
    Finset.induction_on s (by simp) fun j s hj ih => by
      have hss : IntervalIntegrable (fun t => ∑ k ∈ s, cv k * g k t) volume a b := by
        clear ih
        exact Finset.induction_on s (by simp) fun k t hk iht =>
          ((hg k).add iht).congr fun u _ => (Finset.sum_insert hk).symm
      calc ∫ t in a..b, ∑ k ∈ insert j s, cv k * g k t
          = ∫ t in a..b, (cv j * g j t + ∑ k ∈ s, cv k * g k t) :=
            intervalIntegral.integral_congr fun u _ => Finset.sum_insert hj
        _ = (∫ t in a..b, cv j * g j t) + ∫ t in a..b, ∑ k ∈ s, cv k * g k t :=
            intervalIntegral.integral_add (hg j) hss
        _ = cv j * (∫ t in a..b, g j t) + ∑ k ∈ s, cv k * ∫ t in a..b, g k t := by
            rw [intervalIntegral.integral_const_mul, ih]
        _ = ∑ k ∈ insert j s, cv k * ∫ t in a..b, g k t := (Finset.sum_insert hj).symm
  exact this Finset.univ

private lemma grid_bd_period_zero {W : Set ℂ} {M : ℕ} {p : Fin M → ℂ} {h : ℝ} (hh : 0 < h)
    {ω₁ ω₂ : ℂ → ℝ} (hω₁ : ContDiffOn ℝ smTop ω₁ W) (hω₂ : ContDiffOn ℝ smTop ω₂ W)
    (hW_ne_p : ∀ z ∈ W, ∀ i : Fin M, z ≠ p i)
    {c : Fin M → ℝ} {B3 : Finset (ℤ × ℤ)} {bH bV : ℤ × ℤ → ℤ} {i : Fin M}
    (hbH_W : ∀ e, bH e ≠ 0 → ∀ x : ℝ, (e.1 : ℝ) * h ≤ x → x ≤ ((e.1 + 1 : ℤ) : ℝ) * h → (⟨x, (e.2 : ℝ) * h⟩ : ℂ) ∈ W)
    (hbV_W : ∀ e, bV e ≠ 0 → ∀ y : ℝ, (e.2 : ℝ) * h ≤ y → y ≤ ((e.2 + 1 : ℤ) : ℝ) * h → (⟨(e.1 : ℝ) * h, y⟩ : ℂ) ∈ W)
    (heta_period : ∀ j : Fin M,
      (∑ e ∈ B3, (bH e : ℝ) * intH (etaX (p j)) h e) +
      (∑ e ∈ B3, (bV e : ℝ) * intV (etaY (p j)) h e) = if j = i then 2 * Real.pi else 0)
    (hci_eq : 2 * Real.pi * c i =
      (∑ e ∈ B3, (bH e : ℝ) * intH ω₁ h e) + (∑ e ∈ B3, (bV e : ℝ) * intV ω₂ h e)) :
    (∑ e ∈ B3, (bH e : ℝ) * intH (fun z => ω₁ z - ∑ j : Fin M, c j * etaX (p j) z) h e) +
    (∑ e ∈ B3, (bV e : ℝ) * intV (fun z => ω₂ z - ∑ j : Fin M, c j * etaY (p j) z) h e) = 0 := by
  have hmkH : ∀ y : ℝ, Continuous (fun x : ℝ => (⟨x, y⟩ : ℂ)) := fun y =>
    (Complex.continuous_ofReal.add (continuous_const (y := (⟨0, y⟩ : ℂ)))).congr fun x => by apply Complex.ext <;> simp
  have hmkV : ∀ x : ℝ, Continuous (fun y : ℝ => (⟨x, y⟩ : ℂ)) := fun x =>
    ((continuous_const (y := (⟨x, 0⟩ : ℂ))).add (Complex.continuous_ofReal.mul (continuous_const (y := Complex.I)))).congr fun y => by apply Complex.ext <;> simp
  have hsplitH : ∑ e ∈ B3, (bH e : ℝ) * intH (fun z => ω₁ z - ∑ j : Fin M, c j * etaX (p j) z) h e =
      (∑ e ∈ B3, (bH e : ℝ) * intH ω₁ h e) -
      ∑ j : Fin M, c j * ∑ e ∈ B3, (bH e : ℝ) * intH (etaX (p j)) h e := by
    have hterm : ∀ e ∈ B3, (bH e : ℝ) * intH (fun z => ω₁ z - ∑ j : Fin M, c j * etaX (p j) z) h e =
        (bH e : ℝ) * intH ω₁ h e - ∑ j : Fin M, c j * ((bH e : ℝ) * intH (etaX (p j)) h e) := fun e _ => by
      by_cases h0 : bH e = 0
      · simp [h0]
      · have hmem : ∀ x ∈ Set.uIcc ((e.1 : ℝ) * h) (((e.1 + 1 : ℤ) : ℝ) * h), (⟨x, (e.2 : ℝ) * h⟩ : ℂ) ∈ W := fun x hx => by
          rw [Set.uIcc_of_le (by push_cast; linarith)] at hx; exact hbH_W e h0 x hx.1 hx.2
        have h1i : IntervalIntegrable (fun x => ω₁ ⟨x, (e.2 : ℝ) * h⟩) volume ((e.1 : ℝ) * h) (((e.1 + 1 : ℤ) : ℝ) * h) :=
          (hω₁.continuousOn.comp (hmkH _).continuousOn hmem).intervalIntegrable
        have hsi : ∀ j : Fin M,
            IntervalIntegrable (fun x => c j * etaX (p j) ⟨x, (e.2 : ℝ) * h⟩) volume ((e.1 : ℝ) * h) (((e.1 + 1 : ℤ) : ℝ) * h) := fun j =>
          (continuousOn_const.mul fun x hx =>
            ((eta_contDiffAt (hW_ne_p _ (hmem x hx) j)).1.continuousAt.comp
              (f := fun t : ℝ => (⟨t, (e.2 : ℝ) * h⟩ : ℂ)) (hmkH _).continuousAt).continuousWithinAt).intervalIntegrable
        unfold intH
        rw [intervalIntegral_sub_sum (f := fun t => ω₁ ⟨t, (e.2 : ℝ) * h⟩) (g := fun j t => etaX (p j) ⟨t, (e.2 : ℝ) * h⟩) (cv := c) h1i hsi,
          mul_sub, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_comm]
    congr 1; exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
  have hsplitV : ∑ e ∈ B3, (bV e : ℝ) * intV (fun z => ω₂ z - ∑ j : Fin M, c j * etaY (p j) z) h e =
      (∑ e ∈ B3, (bV e : ℝ) * intV ω₂ h e) -
      ∑ j : Fin M, c j * ∑ e ∈ B3, (bV e : ℝ) * intV (etaY (p j)) h e := by
    have hterm : ∀ e ∈ B3, (bV e : ℝ) * intV (fun z => ω₂ z - ∑ j : Fin M, c j * etaY (p j) z) h e =
        (bV e : ℝ) * intV ω₂ h e - ∑ j : Fin M, c j * ((bV e : ℝ) * intV (etaY (p j)) h e) := fun e _ => by
      by_cases h0 : bV e = 0
      · simp [h0]
      · have hmem : ∀ y ∈ Set.uIcc ((e.2 : ℝ) * h) (((e.2 + 1 : ℤ) : ℝ) * h), (⟨(e.1 : ℝ) * h, y⟩ : ℂ) ∈ W := fun y hy => by
          rw [Set.uIcc_of_le (by push_cast; linarith)] at hy; exact hbV_W e h0 y hy.1 hy.2
        have h1i : IntervalIntegrable (fun y => ω₂ ⟨(e.1 : ℝ) * h, y⟩) volume ((e.2 : ℝ) * h) (((e.2 + 1 : ℤ) : ℝ) * h) :=
          (hω₂.continuousOn.comp (hmkV _).continuousOn hmem).intervalIntegrable
        have hsi : ∀ j : Fin M,
            IntervalIntegrable (fun y => c j * etaY (p j) ⟨(e.1 : ℝ) * h, y⟩) volume ((e.2 : ℝ) * h) (((e.2 + 1 : ℤ) : ℝ) * h) := fun j =>
          (continuousOn_const.mul fun y hy =>
            ((eta_contDiffAt (hW_ne_p _ (hmem y hy) j)).2.continuousAt.comp
              (f := fun t : ℝ => (⟨(e.1 : ℝ) * h, t⟩ : ℂ)) (hmkV _).continuousAt).continuousWithinAt).intervalIntegrable
        unfold intV
        rw [intervalIntegral_sub_sum (f := fun t => ω₂ ⟨(e.1 : ℝ) * h, t⟩) (g := fun j t => etaY (p j) ⟨(e.1 : ℝ) * h, t⟩) (cv := c) h1i hsi,
          mul_sub, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_comm]
    congr 1; exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
  rw [hsplitH, hsplitV]
  have hsum_c : (∑ j : Fin M, c j * ∑ e ∈ B3, (bH e : ℝ) * intH (etaX (p j)) h e) +
      (∑ j : Fin M, c j * ∑ e ∈ B3, (bV e : ℝ) * intV (etaY (p j)) h e) = 2 * Real.pi * c i := by
    rw [← Finset.sum_add_distrib]
    calc ∑ j : Fin M, (c j * ∑ e ∈ B3, (bH e : ℝ) * intH (etaX (p j)) h e +
          c j * ∑ e ∈ B3, (bV e : ℝ) * intV (etaY (p j)) h e)
        = ∑ j : Fin M, c j * (if j = i then 2 * Real.pi else 0) :=
          Finset.sum_congr rfl fun j _ => by rw [← mul_add, heta_period j]
      _ = 2 * Real.pi * c i := by simp [mul_comm]
  linarith

/-- Unshifted discrete grid cohomology construction: given a step `h > 0` sufficiently small
    relative to `dist(K, Wᶜ)` and component separations, and no `p i` on grid lines,
    produce `c : Fin M → ℝ` (with `c unbdd = 0`) and a smooth potential `φ` on an open set `O ⊇ K`. -/
private lemma exists_exact_potential_grid {W K : Set ℂ} (hWo : IsOpen W) (_hK : IsCompact K) (_hKW : K ⊆ W)
    {M : ℕ} (U : Fin M → Set ℂ) (p : Fin M → ℂ) (unbdd : Fin M)
    (hU : ∀ i, IsConnected (U i) ∧ IsClosed (U i) ∧ U i ⊆ Wᶜ)
    (_hU_disj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hU_cov : ∀ z ∈ Wᶜ, ∃ i, z ∈ U i)
    (_hU_cpct : ∀ i, i ≠ unbdd → IsCompact (U i))
    (hU_unbdd : ¬ Bornology.IsBounded (U unbdd))
    (hp : ∀ i, p i ∈ U i)
    {ω₁ ω₂ : ℂ → ℝ} (hω₁ : ContDiffOn ℝ smTop ω₁ W) (hω₂ : ContDiffOn ℝ smTop ω₂ W)
    (hclosed : ∀ z ∈ W, dy ω₁ z = dx ω₂ z)
    {h d_K d_sep R_big : ℝ} (hh : 0 < h)
    (_hdK_pos : 0 < d_K) (hdK : ∀ z ∈ K, Metric.ball z d_K ⊆ W)
    (hdsep : ∀ i j, i ≠ j → ∀ z ∈ U i, ∀ w ∈ U j, d_sep ≤ dist z w)
    (_hR_big_pos : 0 < R_big)
    (hK_R : K ⊆ Metric.ball 0 R_big)
    (hU_R : ∀ i, i ≠ unbdd → U i ⊆ Metric.ball 0 R_big)
    (hh_K : 10 * h < d_K) (hh_sep : 10 * h < d_sep)
    (hp_off : ∀ i : Fin M, ∀ m : ℤ, (p i).re ≠ (m : ℝ) * h ∧ (p i).im ≠ (m : ℝ) * h) :
    ∃ (O : Set ℂ) (φ : ℂ → ℝ) (c : Fin M → ℝ),
      IsOpen O ∧ K ⊆ O ∧ O ⊆ W ∧ c unbdd = 0 ∧ ContDiffOn ℝ smTop φ O ∧
      (∀ z ∈ O, dx φ z = ω₁ z - ∑ i : Fin M, c i * etaX (p i) z ∧
                dy φ z = ω₂ z - ∑ i : Fin M, c i * etaY (p i) z) := by
  classical
  let Rn : ℕ := ⌈R_big / h⌉₊ + 4
  have hRn_ge : R_big + 3 * h ≤ (Rn : ℝ) * h := by
    have h1 : R_big / h ≤ (⌈R_big / h⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : R_big ≤ (⌈R_big / h⌉₊ : ℝ) * h := (div_le_iff₀ hh).mp h1
    dsimp [Rn]; push_cast; linarith
  let bigBox : ℕ → Finset (ℤ × ℤ) := fun k =>
    Finset.Icc (-((Rn + k : ℕ) : ℤ)) ((Rn + k : ℕ) : ℤ) ×ˢ
    Finset.Icc (-((Rn + k : ℕ) : ℤ)) ((Rn + k : ℕ) : ℤ)
  have hsq_diam : ∀ q : ℤ × ℤ, ∀ u ∈ gridSq h q, ∀ v ∈ gridSq h q, dist u v ≤ 2 * h := fun q u hu v hv => by
    rw [dist_eq_norm]
    calc ‖u - v‖ ≤ |u.re - v.re| + |u.im - v.im| := by
          calc ‖u - v‖ = ‖((u.re - v.re : ℝ) : ℂ) + ((u.im - v.im : ℝ) : ℂ) * Complex.I‖ := by
                congr 1; apply Complex.ext <;> simp
            _ ≤ ‖((u.re - v.re : ℝ) : ℂ)‖ + ‖((u.im - v.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |u.re - v.re| + |u.im - v.im| := by
                rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ h + h := add_le_add
          (abs_le.mpr ⟨by have hq : ((q.1 + 1 : ℤ) : ℝ) * h = (q.1 : ℝ) * h + h := by push_cast; ring
                          linarith [hu.1, hv.2.1, hq],
                       by have hq : ((q.1 + 1 : ℤ) : ℝ) * h = (q.1 : ℝ) * h + h := by push_cast; ring
                          linarith [hu.2.1, hv.1, hq]⟩)
          (abs_le.mpr ⟨by have hq : ((q.2 + 1 : ℤ) : ℝ) * h = (q.2 : ℝ) * h + h := by push_cast; ring
                          linarith [hu.2.2.1, hv.2.2.2, hq],
                       by have hq : ((q.2 + 1 : ℤ) : ℝ) * h = (q.2 : ℝ) * h + h := by push_cast; ring
                          linarith [hu.2.2.2, hv.2.2.1, hq]⟩)
      _ = 2 * h := by ring
  -- `K_grid`: all grid squares within distance `3 * h` of `K` (comfortably contained in `bigBox 0` and `W`!)
  let K_grid : Finset (ℤ × ℤ) := (bigBox 0).filter fun q =>
    ∃ z ∈ K, ∃ w ∈ gridSq h q, dist z w < 3 * h
  have hK_mem_grid : ∀ q : ℤ × ℤ, (∃ z ∈ K, ∃ w ∈ gridSq h q, dist z w < 3 * h) → q ∈ K_grid := by
    rintro q ⟨z, hz, w, hw, hdw⟩
    refine Finset.mem_filter.mpr ⟨?_, ⟨z, hz, w, hw, hdw⟩⟩
    have hzR : ‖z‖ < R_big := by simpa [Metric.mem_ball] using hK_R hz
    have hw_re : |w.re| < R_big + 3 * h := by
      have : |w.re - z.re| ≤ dist z w := by rw [dist_comm, dist_eq_norm]; exact Complex.abs_re_le_norm (w - z)
      linarith [abs_sub_abs_le_abs_sub w.re z.re, Complex.abs_re_le_norm z]
    have hw_im : |w.im| < R_big + 3 * h := by
      have : |w.im - z.im| ≤ dist z w := by rw [dist_comm, dist_eq_norm]; exact Complex.abs_im_le_norm (w - z)
      linarith [abs_sub_abs_le_abs_sub w.im z.im, Complex.abs_im_le_norm z]
    have hq1 : -(Rn : ℤ) ≤ q.1 ∧ q.1 ≤ (Rn : ℤ) := by
      have h1 : (q.1 : ℝ) * h ≤ w.re := hw.1
      have h2 : w.re ≤ ((q.1 : ℝ) + 1) * h := by simpa only [Int.cast_add, Int.cast_one] using hw.2.1
      have ha : ((q.1 : ℤ) : ℝ) < (Rn : ℝ) := by nlinarith [(abs_lt.mp hw_re).2, hRn_ge]
      have hb : -((Rn : ℤ) : ℝ) - 1 < (q.1 : ℝ) := by push_cast; nlinarith [(abs_lt.mp hw_re).1, hRn_ge]
      have ha' : q.1 < (Rn : ℤ) := by exact_mod_cast ha
      have hb' : -(Rn : ℤ) - 1 < q.1 := by exact_mod_cast hb
      omega
    have hq2 : -(Rn : ℤ) ≤ q.2 ∧ q.2 ≤ (Rn : ℤ) := by
      have h1 : (q.2 : ℝ) * h ≤ w.im := hw.2.2.1
      have h2 : w.im ≤ ((q.2 : ℝ) + 1) * h := by simpa only [Int.cast_add, Int.cast_one] using hw.2.2.2
      have ha : ((q.2 : ℤ) : ℝ) < (Rn : ℝ) := by nlinarith [(abs_lt.mp hw_im).2, hRn_ge]
      have hb : -((Rn : ℤ) : ℝ) - 1 < (q.2 : ℝ) := by push_cast; nlinarith [(abs_lt.mp hw_im).1, hRn_ge]
      have ha' : q.2 < (Rn : ℤ) := by exact_mod_cast ha
      have hb' : -(Rn : ℤ) - 1 < q.2 := by exact_mod_cast hb
      omega
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by simpa using hq1.1, by simpa using hq1.2⟩,
      Finset.mem_Icc.mpr ⟨by simpa using hq2.1, by simpa using hq2.2⟩⟩
  have hK_grid_box : K_grid ⊆ bigBox 0 := Finset.filter_subset _ _
  have hK_sub_W : ∀ q ∈ K_grid, gridSq h q ⊆ W := fun q hq u hu => by
    obtain ⟨z, hz, w, hw, hdw⟩ := (Finset.mem_filter.mp hq).2
    exact hdK z hz (by
      rw [Metric.mem_ball]
      calc dist u z ≤ dist u w + dist w z := dist_triangle _ _ _
        _ ≤ 2 * h + 3 * h := by rw [dist_comm w z]; linarith [hsq_diam q u hu w hw]
        _ < d_K := by linarith)
  have hK_adj_W : ∀ q ∈ K_grid, ∀ q' : ℤ × ℤ, (gridSq h q ∩ gridSq h q').Nonempty → gridSq h q' ⊆ W := by
    rintro q hq q' ⟨v, hv1, hv2⟩ u hu
    obtain ⟨z, hz, w, hw, hdw⟩ := (Finset.mem_filter.mp hq).2
    exact hdK z hz (by
      rw [Metric.mem_ball]
      calc dist u z ≤ dist u v + (dist v w + dist w z) := by linarith [dist_triangle u v z, dist_triangle v w z]
        _ ≤ 2 * h + (2 * h + 3 * h) := by rw [dist_comm w z]; linarith [hsq_diam q' u hu v hv2, hsq_diam q v hv1 w hw]
        _ < d_K := by linarith)
  -- `S i`: all grid squares meeting `U i` (for `i ≠ unbdd`, contained in `bigBox 1` and pairwise disjoint!)
  let S : Fin M → Finset (ℤ × ℤ) := fun i =>
    (bigBox 1).filter fun q => (gridSq h q ∩ U i).Nonempty
  have hS_mem : ∀ i, i ≠ unbdd → ∀ q : ℤ × ℤ, (gridSq h q ∩ U i).Nonempty → q ∈ S i := by
    rintro i hi q ⟨w, hw, hwU⟩
    refine Finset.mem_filter.mpr ⟨?_, ⟨w, hw, hwU⟩⟩
    have hwR : ‖w‖ < R_big := by simpa [Metric.mem_ball] using hU_R i hi hwU
    have hw_re : |w.re| < R_big := lt_of_le_of_lt (Complex.abs_re_le_norm w) hwR
    have hw_im : |w.im| < R_big := lt_of_le_of_lt (Complex.abs_im_le_norm w) hwR
    have hq1 : -((Rn + 1 : ℕ) : ℤ) ≤ q.1 ∧ q.1 ≤ ((Rn + 1 : ℕ) : ℤ) := by
      have h2 : w.re ≤ ((q.1 : ℝ) + 1) * h := by simpa only [Int.cast_add, Int.cast_one] using hw.2.1
      have ha : (q.1 : ℝ) < (Rn : ℝ) := by nlinarith [hw.1, (abs_lt.mp hw_re).2, hRn_ge]
      have hb : -((Rn + 1 : ℕ) : ℝ) < (q.1 : ℝ) := by push_cast; nlinarith [h2, (abs_lt.mp hw_re).1, hRn_ge]
      have ha' : q.1 < (Rn : ℤ) := by exact_mod_cast ha
      have hb' : -((Rn + 1 : ℕ) : ℤ) < q.1 := by exact_mod_cast hb
      omega
    have hq2 : -((Rn + 1 : ℕ) : ℤ) ≤ q.2 ∧ q.2 ≤ ((Rn + 1 : ℕ) : ℤ) := by
      have h2 : w.im ≤ ((q.2 : ℝ) + 1) * h := by simpa only [Int.cast_add, Int.cast_one] using hw.2.2.2
      have ha : (q.2 : ℝ) < (Rn : ℝ) := by nlinarith [hw.2.2.1, (abs_lt.mp hw_im).2, hRn_ge]
      have hb : -((Rn + 1 : ℕ) : ℝ) < (q.2 : ℝ) := by push_cast; nlinarith [h2, (abs_lt.mp hw_im).1, hRn_ge]
      have ha' : q.2 < (Rn : ℤ) := by exact_mod_cast ha
      have hb' : -((Rn + 1 : ℕ) : ℤ) < q.2 := by exact_mod_cast hb
      omega
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hq1, Finset.mem_Icc.mpr hq2⟩
  have hS_disj : ∀ i j, i ≠ j → ∀ q : ℤ × ℤ, (gridSq h q ∩ U i).Nonempty → ¬ (gridSq h q ∩ U j).Nonempty := by
    rintro i j hij q ⟨u, hu, huU⟩ ⟨v, hv, hvU⟩
    linarith [hsq_diam q u hu v hv, hdsep i j hij u huU v hvU, hh_sep]
  -- Boundary 1-chain `(bH i, bV i)` of `S i` (every edge in its support lies wholly in `W`!)
  let nInd : Fin M → ℤ × ℤ → ℤ := fun i q => if q ∈ S i then 1 else 0
  let bH : Fin M → ℤ × ℤ → ℤ := fun i e => nInd i e - nInd i (e.1, e.2 - 1)
  let bV : Fin M → ℤ × ℤ → ℤ := fun i e => nInd i (e.1 - 1, e.2) - nInd i e
  have hbH_W : ∀ i, i ≠ unbdd → ∀ e, bH i e ≠ 0 →
      ∀ x : ℝ, (e.1 : ℝ) * h ≤ x → x ≤ ((e.1 + 1 : ℤ) : ℝ) * h → (⟨x, (e.2 : ℝ) * h⟩ : ℂ) ∈ W := by
    intro i hi e hne x hx1 hx2
    by_contra hnot
    obtain ⟨j, hj⟩ := hU_cov _ hnot
    have hm1 : e ∈ S j := by
      have hw : (⟨x, (e.2 : ℝ) * h⟩ : ℂ) ∈ gridSq h e := ⟨hx1, hx2, le_rfl, by push_cast; linarith⟩
      exact by
        by_cases hju : j = unbdd
        · exfalso
          have hmem : e ∈ S i ∨ (e.1, e.2 - 1) ∈ S i := by
            by_contra hc; push Not at hc; apply hne; simp [bH, nInd, hc.1, hc.2]
          rcases hmem with hm | hm
          · exact hS_disj i j (by rw [hju]; exact hi) e (Finset.mem_filter.mp hm).2 ⟨_, hw, hj⟩
          · have hw' : (⟨x, (e.2 : ℝ) * h⟩ : ℂ) ∈ gridSq h (e.1, e.2 - 1) :=
              ⟨hx1, hx2, by push_cast; linarith, by push_cast; ring_nf; linarith⟩
            exact hS_disj i j (by rw [hju]; exact hi) (e.1, e.2 - 1) (Finset.mem_filter.mp hm).2 ⟨_, hw', hj⟩
        · exact hS_mem j hju e ⟨_, hw, hj⟩
    have hji : j = i := by
      by_contra hne_ji
      have hmem : e ∈ S i ∨ (e.1, e.2 - 1) ∈ S i := by
        by_contra hc; push Not at hc; apply hne; simp [bH, nInd, hc.1, hc.2]
      rcases hmem with hm | hm
      · exact hS_disj i j (Ne.symm hne_ji) e (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hm1).2
      · have hw' : (⟨x, (e.2 : ℝ) * h⟩ : ℂ) ∈ gridSq h (e.1, e.2 - 1) :=
          ⟨hx1, hx2, by push_cast; linarith, by push_cast; ring_nf; linarith⟩
        exact hS_disj i j (Ne.symm hne_ji) (e.1, e.2 - 1) (Finset.mem_filter.mp hm).2 ⟨_, hw', hj⟩
    subst hji
    have hm2 : (e.1, e.2 - 1) ∈ S j := hS_mem j hi (e.1, e.2 - 1)
      ⟨⟨x, (e.2 : ℝ) * h⟩, ⟨hx1, hx2, by push_cast; linarith, by push_cast; ring_nf; linarith⟩, hj⟩
    exact hne (by simp [bH, nInd, hm1, hm2])
  have hbV_W : ∀ i, i ≠ unbdd → ∀ e, bV i e ≠ 0 →
      ∀ y : ℝ, (e.2 : ℝ) * h ≤ y → y ≤ ((e.2 + 1 : ℤ) : ℝ) * h → (⟨(e.1 : ℝ) * h, y⟩ : ℂ) ∈ W := by
    intro i hi e hne y hy1 hy2
    by_contra hnot
    obtain ⟨j, hj⟩ := hU_cov _ hnot
    have hw1 : (⟨(e.1 : ℝ) * h, y⟩ : ℂ) ∈ gridSq h e := ⟨le_rfl, by push_cast; linarith, hy1, hy2⟩
    have hw2 : (⟨(e.1 : ℝ) * h, y⟩ : ℂ) ∈ gridSq h (e.1 - 1, e.2) :=
      ⟨by push_cast; linarith, by push_cast; ring_nf; linarith, hy1, hy2⟩
    have hmem : e ∈ S i ∨ (e.1 - 1, e.2) ∈ S i := by
      by_contra hc; push Not at hc; apply hne; simp [bV, nInd, hc.1, hc.2]
    have hji : j = i := by
      by_contra hne_ji
      rcases hmem with hm | hm
      · exact hS_disj i j (Ne.symm hne_ji) e (Finset.mem_filter.mp hm).2 ⟨_, hw1, hj⟩
      · exact hS_disj i j (Ne.symm hne_ji) (e.1 - 1, e.2) (Finset.mem_filter.mp hm).2 ⟨_, hw2, hj⟩
    subst hji
    have hm1 : e ∈ S j := hS_mem j hi e ⟨_, hw1, hj⟩
    have hm2 : (e.1 - 1, e.2) ∈ S j := hS_mem j hi (e.1 - 1, e.2) ⟨_, hw2, hj⟩
    exact hne (by simp [bV, nInd, hm1, hm2])
  -- Define period coefficients `c i` from the boundary cycle `∂(S i)`!
  let B3 : Finset (ℤ × ℤ) := Finset.Icc (-((Rn + 1 : ℕ) : ℤ) - 2) (((Rn + 1 : ℕ) : ℤ) + 2) ×ˢ
      Finset.Icc (-((Rn + 1 : ℕ) : ℤ) - 2) (((Rn + 1 : ℕ) : ℤ) + 2)
  let c : Fin M → ℝ := fun i =>
    if i = unbdd then 0 else
      (2 * Real.pi)⁻¹ * ((∑ e ∈ B3, (bH i e : ℝ) * intH ω₁ h e) + (∑ e ∈ B3, (bV i e : ℝ) * intV ω₂ h e))
  let ω₁' : ℂ → ℝ := fun z => ω₁ z - ∑ i : Fin M, c i * etaX (p i) z
  let ω₂' : ℂ → ℝ := fun z => ω₂ z - ∑ i : Fin M, c i * etaY (p i) z
  have hW_ne_p : ∀ z ∈ W, ∀ i : Fin M, z ≠ p i := fun z hz i heq => (hU i).2.2 (heq ▸ hp i) hz
  have hω₁'_cd : ContDiffOn ℝ smTop ω₁' W :=
    hω₁.sub (ContDiffOn.sum fun i _ => contDiffOn_const.mul
      (fun z hz => (eta_contDiffAt (hW_ne_p z hz i)).1.contDiffWithinAt))
  have hω₂'_cd : ContDiffOn ℝ smTop ω₂' W :=
    hω₂.sub (ContDiffOn.sum fun i _ => contDiffOn_const.mul
      (fun z hz => (eta_contDiffAt (hW_ne_p z hz i)).2.contDiffWithinAt))
  have hclosed' : ∀ z ∈ W, dy ω₁' z = dx ω₂' z := fun z hz => by
    have hd1 : DifferentiableAt ℝ ω₁ z := (hω₁.differentiableOn smTop_ne_zero).differentiableAt (hWo.mem_nhds hz)
    have hd2 : DifferentiableAt ℝ ω₂ z := (hω₂.differentiableOn smTop_ne_zero).differentiableAt (hWo.mem_nhds hz)
    have hs1 : DifferentiableAt ℝ (fun w => ∑ i : Fin M, c i * etaX (p i) w) z :=
      DifferentiableAt.fun_sum fun i _ => ((eta_contDiffAt (hW_ne_p z hz i)).1.differentiableAt smTop_ne_zero).const_mul _
    have hs2 : DifferentiableAt ℝ (fun w => ∑ i : Fin M, c i * etaY (p i) w) z :=
      DifferentiableAt.fun_sum fun i _ => ((eta_contDiffAt (hW_ne_p z hz i)).2.differentiableAt smTop_ne_zero).const_mul _
    change dy (ω₁ - fun w => ∑ i, c i * etaX (p i) w) z = dx (ω₂ - fun w => ∑ i, c i * etaY (p i) w) z
    rw [dy_eq_fderiv (hd1.sub hs1), dx_eq_fderiv (hd2.sub hs2),
      (hd1.hasFDerivAt.sub hs1.hasFDerivAt).fderiv, (hd2.hasFDerivAt.sub hs2.hasFDerivAt).fderiv,
      sub_apply, sub_apply, ← dy_eq_fderiv hd1, ← dx_eq_fderiv hd2, hclosed z hz]
    congr 1
    rw [(HasFDerivAt.fun_sum fun i _ => (((eta_contDiffAt (hW_ne_p z hz i)).1.differentiableAt smTop_ne_zero).const_mul (c i)).hasFDerivAt).fderiv,
      (HasFDerivAt.fun_sum fun i _ => (((eta_contDiffAt (hW_ne_p z hz i)).2.differentiableAt smTop_ne_zero).const_mul (c i)).hasFDerivAt).fderiv,
      sum_apply, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(((eta_contDiffAt (hW_ne_p z hz i)).1.differentiableAt smTop_ne_zero).hasFDerivAt.const_mul (c i)).fderiv,
      (((eta_contDiffAt (hW_ne_p z hz i)).2.differentiableAt smTop_ne_zero).hasFDerivAt.const_mul (c i)).fderiv,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ← dy_eq_fderiv ((eta_contDiffAt (hW_ne_p z hz i)).1.differentiableAt smTop_ne_zero),
      ← dx_eq_fderiv ((eta_contDiffAt (hW_ne_p z hz i)).2.differentiableAt smTop_ne_zero),
      eta_closed (hW_ne_p z hz i)]
  have hcirc_zero_W : ∀ q : ℤ × ℤ, gridSq h q ⊆ W → circSq ω₁' ω₂' h q = 0 := fun q hqW => by
    unfold circSq intH intV
    exact rect_circ_zero (by push_cast; linarith) (by push_cast; linarith)
      ((hω₁'_cd.of_le one_le_smTop).mono hqW) ((hω₂'_cd.of_le one_le_smTop).mono hqW)
      ⟨W, hWo, hqW, hω₁'_cd.of_le one_le_smTop, hω₂'_cd.of_le one_le_smTop, hclosed'⟩
  -- For each `i ≠ unbdd`, `∮_{∂(S i)} ω' = 0`!
  have hbd_zero : ∀ i, i ≠ unbdd →
      (∑ e ∈ B3, (bH i e : ℝ) * intH ω₁' h e) + (∑ e ∈ B3, (bV i e : ℝ) * intV ω₂' h e) = 0 := fun i hi =>
    grid_bd_period_zero hh hω₁ hω₂ hW_ne_p (hbH_W i hi) (hbV_W i hi)
      (fun j => eta_boundary_period hh hp (hp_off j) (fun q hq => (Finset.mem_filter.mp hq).1)
        (hS_mem i hi) (fun hij q hq => hS_disj i j hij q (Finset.mem_filter.mp hq).2))
      (by dsimp [c]; rw [ite_eq_right hi]; field_simp [Real.pi_pos.ne'])
  -- Key vanishing lemma: EVERY finite lattice 1-cycle supported on edges of `K_grid` has zero `ω'`-period!
  let edgeInK_H : ℤ × ℤ → Prop := fun e => e ∈ K_grid ∨ (e.1, e.2 - 1) ∈ K_grid
  let edgeInK_V : ℤ × ℤ → Prop := fun e => e ∈ K_grid ∨ (e.1 - 1, e.2) ∈ K_grid
  have hedgeK_W_H : ∀ e, edgeInK_H e →
      ∀ x : ℝ, (e.1 : ℝ) * h ≤ x → x ≤ ((e.1 + 1 : ℤ) : ℝ) * h → (⟨x, (e.2 : ℝ) * h⟩ : ℂ) ∈ W := by
    intro e he x hx1 hx2
    rcases he with hm | hm
    · exact hK_sub_W e hm ⟨hx1, hx2, le_rfl, by push_cast; linarith⟩
    · exact hK_sub_W (e.1, e.2 - 1) hm ⟨hx1, hx2, by push_cast; linarith, by push_cast; ring_nf; linarith⟩
  have hedgeK_W_V : ∀ e, edgeInK_V e →
      ∀ y : ℝ, (e.2 : ℝ) * h ≤ y → y ≤ ((e.2 + 1 : ℤ) : ℝ) * h → (⟨(e.1 : ℝ) * h, y⟩ : ℂ) ∈ W := by
    intro e he y hy1 hy2
    rcases he with hm | hm
    · exact hK_sub_W e hm ⟨le_rfl, by push_cast; linarith, hy1, hy2⟩
    · exact hK_sub_W (e.1 - 1, e.2) hm ⟨by push_cast; linarith, by push_cast; ring_nf; linarith, hy1, hy2⟩
  have hK_box' : ∀ q ∈ K_grid, q.1.natAbs ≤ Rn ∧ q.2.natAbs ≤ Rn := fun q hq => by
    have hb := Finset.mem_product.mp (hK_grid_box hq)
    have h1 := Finset.mem_Icc.mp hb.1; have h2 := Finset.mem_Icc.mp hb.2
    exact ⟨by omega, by omega⟩
  have hS_box' : ∀ i q, q ∈ S i → q.1.natAbs ≤ Rn + 1 ∧ q.2.natAbs ≤ Rn + 1 := fun i q hq => by
    have hb := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    have h1 := Finset.mem_Icc.mp hb.1; have h2 := Finset.mem_Icc.mp hb.2
    exact ⟨by omega, by omega⟩
  have hcycle_zero : ∀ {cH cV : ℤ × ℤ → ℤ},
      (∀ e, cH e ≠ 0 → edgeInK_H e) →
      (∀ e, cV e ≠ 0 → edgeInK_V e) →
      (∀ v : ℤ × ℤ, cH (v.1 - 1, v.2) - cH v + cV (v.1, v.2 - 1) - cV v = 0) →
      (∑ e ∈ B3, (cH e : ℝ) * intH ω₁' h e) + (∑ e ∈ B3, (cV e : ℝ) * intV ω₂' h e) = 0 :=
    fun hspH hspV hcl =>
      cycle_period_zero_on_K U unbdd (fun i => (hU i).1) (fun i => (hU i).2.2) hU_cov hU_unbdd
        hh hdK hh_K hsq_diam B3 K_grid S nInd bH bV
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        hK_box' (fun q hq => (Finset.mem_filter.mp hq).2) hK_sub_W
        hS_box' hS_mem (fun i q hq => (Finset.mem_filter.mp hq).2) hS_disj
        hbH_W hbV_W hbd_zero hcirc_zero_W rfl hspH hspV hcl
  have hmem_B3 : ∀ e : ℤ × ℤ, e.1.natAbs ≤ Rn + 1 ∧ e.2.natAbs ≤ Rn + 1 → e ∈ B3 := fun e ⟨h1, h2⟩ =>
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  obtain ⟨Φ, hΦ_edge_H, hΦ_edge_V⟩ := grid_vertex_pot (h := h) (B3 := B3)
    (fun e he => hmem_B3 e (by rcases he with hm | hm <;> [exact ⟨(hK_box' e hm).1.trans (Nat.le_succ _), (hK_box' e hm).2.trans (Nat.le_succ _)⟩; exact by have := hK_box' (e.1, e.2 - 1) hm; omega]))
    (fun e he => hmem_B3 e (by rcases he with hm | hm <;> [exact ⟨(hK_box' e hm).1.trans (Nat.le_succ _), (hK_box' e hm).2.trans (Nat.le_succ _)⟩; exact by have := hK_box' (e.1 - 1, e.2) hm; omega]))
    hcycle_zero
  obtain ⟨O, φ, hOo, hKO, hOW, hφ_cd, hφ_d⟩ :=
    grid_smooth_potential_of_vertex_pot hWo hh K_grid hK_mem_grid hK_sub_W
      hω₁'_cd hω₂'_cd hclosed' Φ hΦ_edge_H hΦ_edge_V
  exact ⟨O, φ, c, hOo, hKO, hOW, ite_eq_left rfl, hφ_cd, hφ_d⟩

/-- General exactness of closed smooth 1-forms on a planar domain with finitely many holes:
    subtracting real multiples of `η_{p_i}` (with `c unbdd = 0`) makes `ω` exact on an open
    neighborhood `O` of any compact `K ⊆ W`. -/
lemma exists_exact_potential_with_holes {W K : Set ℂ} (hWo : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    {M : ℕ} (U : Fin M → Set ℂ) (p : Fin M → ℂ) (unbdd : Fin M)
    (hU : ∀ i, IsConnected (U i) ∧ IsClosed (U i) ∧ U i ⊆ Wᶜ)
    (hU_disj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hU_cov : ∀ z ∈ Wᶜ, ∃ i, z ∈ U i)
    (hU_cpct : ∀ i, i ≠ unbdd → IsCompact (U i))
    (hU_unbdd : ¬ Bornology.IsBounded (U unbdd))
    (hp : ∀ i, p i ∈ U i)
    {ω₁ ω₂ : ℂ → ℝ} (hω₁ : ContDiffOn ℝ smTop ω₁ W) (hω₂ : ContDiffOn ℝ smTop ω₂ W)
    (hclosed : ∀ z ∈ W, dy ω₁ z = dx ω₂ z) :
    ∃ (O : Set ℂ) (φ : ℂ → ℝ) (c : Fin M → ℝ),
      IsOpen O ∧ K ⊆ O ∧ O ⊆ W ∧ c unbdd = 0 ∧ ContDiffOn ℝ smTop φ O ∧
      (∀ z ∈ O, dx φ z = ω₁ z - ∑ i : Fin M, c i * etaX (p i) z ∧
                dy φ z = ω₂ z - ∑ i : Fin M, c i * etaY (p i) z) := by
  by_cases hKe : K = ∅
  · subst hKe
    exact ⟨∅, fun _ => 0, fun _ => 0, isOpen_empty, Set.Subset.refl _, Set.empty_subset _, rfl,
      contDiffOn_const, fun _ hz => hz.elim⟩
  have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKe
  have hWc_ne : Wᶜ.Nonempty := ⟨p unbdd, (hU unbdd).2.2 (hp unbdd)⟩
  obtain ⟨d_K, hdK_pos, hdK⟩ : ∃ d_K > 0, ∀ z ∈ K, Metric.ball z d_K ⊆ W := by
    have hcont : ContinuousOn (fun z => Metric.infDist z Wᶜ) K :=
      (Metric.continuous_infDist_pt Wᶜ).continuousOn
    obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne hcont
    have hd_pos : 0 < Metric.infDist z₀ Wᶜ :=
      (hWo.isClosed_compl.notMem_iff_infDist_pos hWc_ne).mp fun h => h (hKW hz₀)
    refine ⟨Metric.infDist z₀ Wᶜ, hd_pos, fun z hz w hw => ?_⟩
    by_contra hnot
    have h1 : Metric.infDist z Wᶜ ≤ dist z w := Metric.infDist_le_dist_of_mem hnot
    have h2 : Metric.infDist z₀ Wᶜ ≤ Metric.infDist z Wᶜ := hmin hz
    rw [Metric.mem_ball, dist_comm] at hw
    linarith
  have hpair_sep : ∀ i j : Fin M, i ≠ j → ∃ d > 0, ∀ z ∈ U i, ∀ w ∈ U j, d ≤ dist z w := fun i j hij => by
    have hswap : ∀ a b : Fin M, a ≠ b → a ≠ unbdd → ∃ d > 0, ∀ z ∈ U a, ∀ w ∈ U b, d ≤ dist z w :=
      fun a b hab ha => by
        obtain ⟨z₀, hz₀, hmin⟩ := (hU_cpct a ha).exists_isMinOn (hU a).1.nonempty
          (Metric.continuous_infDist_pt (U b)).continuousOn
        have hpos : 0 < Metric.infDist z₀ (U b) :=
          ((hU b).2.1.notMem_iff_infDist_pos (hU b).1.nonempty).mp fun h =>
            Set.disjoint_left.mp (hU_disj a b hab) hz₀ h
        exact ⟨Metric.infDist z₀ (U b), hpos, fun z hz w hw =>
          (hmin hz).trans (Metric.infDist_le_dist_of_mem hw)⟩
    by_cases hi : i = unbdd
    · obtain ⟨d, hd, hle⟩ := hswap j i hij.symm (fun hj => hij (hi.trans hj.symm))
      exact ⟨d, hd, fun z hz w hw => by rw [dist_comm]; exact hle w hw z hz⟩
    · exact hswap i j hij hi
  choose d_pair hd_pair_pos hd_pair using hpair_sep
  let pairs : Finset (Fin M × Fin M) := (Finset.univ ×ˢ Finset.univ).filter fun x => x.1 ≠ x.2
  obtain ⟨d_sep, hd_sep_pos, hd_sep⟩ : ∃ d_sep > 0, ∀ i j, i ≠ j → ∀ z ∈ U i, ∀ w ∈ U j, d_sep ≤ dist z w := by
    by_cases hpe : pairs.Nonempty
    · let f : Fin M × Fin M → ℝ := fun x => if hx : x.1 ≠ x.2 then d_pair x.1 x.2 hx else 1
      refine ⟨pairs.inf' hpe f, (Finset.lt_inf'_iff hpe).mpr fun x hx => ?_, fun i j hij z hz w hw => ?_⟩
      · have hne : x.1 ≠ x.2 := (Finset.mem_filter.mp hx).2
        dsimp [f]; rw [dite_eq_left hne]; exact hd_pair_pos x.1 x.2 hne
      · have hmem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩
        have hle := Finset.inf'_le f hmem
        dsimp [f] at hle; rw [dite_eq_left hij] at hle
        exact hle.trans (hd_pair i j hij z hz w hw)
    · refine ⟨1, one_pos, fun i j hij => ?_⟩
      exact absurd ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩⟩ hpe
  let h : ℝ := min d_K d_sep / 20
  have hh : 0 < h := by dsimp [h]; positivity
  have hh_K : 10 * h < d_K := by dsimp [h]; linarith [min_le_left d_K d_sep, lt_min hdK_pos hd_sep_pos]
  have hh_sep : 10 * h < d_sep := by dsimp [h]; linarith [min_le_right d_K d_sep, lt_min hdK_pos hd_sep_pos]
  -- Pick shift `o = ⟨ox, oy⟩` avoiding finitely many fractional parts of `(p i)/h`
  let fs_re : Finset ℝ := Finset.univ.image fun i : Fin M => Int.fract ((p i).re / h) * h
  let fs_im : Finset ℝ := Finset.univ.image fun i : Fin M => Int.fract ((p i).im / h) * h
  obtain ⟨ox, hox_I, hox_n⟩ := ((Set.Ioo_infinite hh).sdiff fs_re.finite_toSet).nonempty
  obtain ⟨oy, hoy_I, hoy_n⟩ := ((Set.Ioo_infinite hh).sdiff fs_im.finite_toSet).nonempty
  let o : ℂ := ⟨ox, oy⟩
  have hp_off : ∀ i : Fin M, ∀ m : ℤ, (p i - o).re ≠ (m : ℝ) * h ∧ (p i - o).im ≠ (m : ℝ) * h := fun i m => by
    constructor
    · intro heq
      have hdiv : (p i).re / h = (m : ℝ) + ox / h := by
        simp only [Complex.sub_re, o] at heq; field_simp [hh.ne'] at heq ⊢; linarith
      have hfr : Int.fract ((p i).re / h) = ox / h := by
        rw [hdiv, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨(div_pos hox_I.1 hh).le, (div_lt_one hh).mpr hox_I.2⟩]
      exact hox_n (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [hfr, div_mul_cancel₀ _ hh.ne']⟩))
    · intro heq
      have hdiv : (p i).im / h = (m : ℝ) + oy / h := by
        simp only [Complex.sub_im, o] at heq; field_simp [hh.ne'] at heq ⊢; linarith
      have hfr : Int.fract ((p i).im / h) = oy / h := by
        rw [hdiv, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨(div_pos hoy_I.1 hh).le, (div_lt_one hh).mpr hoy_I.2⟩]
      exact hoy_n (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [hfr, div_mul_cancel₀ _ hh.ne']⟩))
  -- Translate everything by `-o`
  let W' : Set ℂ := (· - o) '' W
  let K' : Set ℂ := (· - o) '' K
  let U' : Fin M → Set ℂ := fun i => (· - o) '' U i
  let p' : Fin M → ℂ := fun i => p i - o
  let ω₁' : ℂ → ℝ := fun z => ω₁ (z + o)
  let ω₂' : ℂ → ℝ := fun z => ω₂ (z + o)
  have hT_sub : Homeomorph ℂ ℂ := Homeomorph.subRight o
  have hT_add : ContDiff ℝ smTop (fun z : ℂ => z + o) := contDiff_id.add contDiff_const
  have hK'_cpct : IsCompact K' := hK.image (continuous_id.sub continuous_const)
  have hK'_b : Bornology.IsBounded K' := hK'_cpct.isBounded
  have hU'_b : ∀ i, i ≠ unbdd → Bornology.IsBounded (U' i) := fun i hi =>
    ((hU_cpct i hi).image (continuous_id.sub continuous_const)).isBounded
  let K_union : Set ℂ := K' ∪ ⋃ i ∈ Finset.univ.erase unbdd, U' i
  have hKu_b : Bornology.IsBounded K_union :=
    hK'_b.union (by
      have : ∀ s : Finset (Fin M), s ⊆ Finset.univ.erase unbdd → Bornology.IsBounded (⋃ i ∈ s, U' i) := fun s =>
        Finset.induction_on s (fun _ => by simp) fun i t hi ih hs => by
          rw [Finset.set_biUnion_insert]
          exact (hU'_b i (Finset.mem_erase.mp (hs (Finset.mem_insert_self i t))).1).union
            (ih fun j hj => hs (Finset.mem_insert_of_mem hj))
      exact this _ (Finset.Subset.refl _))
  obtain ⟨R₀, hR₀⟩ := hKu_b.subset_closedBall (0 : ℂ)
  let R_big : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R_big := by dsimp [R_big]; positivity
  have hsub_ball : ∀ w ∈ K_union, w ∈ Metric.ball (0 : ℂ) R_big := fun w hw => by
    rw [Metric.mem_ball, dist_zero_right]
    have := Metric.mem_closedBall.mp (hR₀ hw)
    rw [dist_zero_right] at this; dsimp [R_big]; linarith [le_max_left R₀ 0]
  have hW'_open : IsOpen W' := (Homeomorph.subRight o).isOpenMap W hWo
  have hW'_compl : ∀ z : ℂ, z ∈ W'ᶜ ↔ z + o ∈ Wᶜ := fun z => by
    constructor
    · intro h hm; exact h ⟨z + o, hm, by ring⟩
    · rintro h ⟨w, hw, heq⟩; apply h; rwa [show z + o = w by rw [← heq]; ring]
  have hω₁'_cd : ContDiffOn ℝ smTop ω₁' W' :=
    hω₁.comp hT_add.contDiffOn (by rintro _ ⟨w, hw, rfl⟩; simpa using hw)
  have hω₂'_cd : ContDiffOn ℝ smTop ω₂' W' :=
    hω₂.comp hT_add.contDiffOn (by rintro _ ⟨w, hw, rfl⟩; simpa using hw)
  have hclosed' : ∀ z ∈ W', dy ω₁' z = dx ω₂' z := by
    rintro _ ⟨w, hw, rfl⟩
    have hdx_s : dx ω₂' (w - o) = dx ω₂ w := by
      unfold dx; dsimp [ω₂']
      have : (fun t : ℝ => ω₂ (w - o + (t : ℂ) + o)) = fun t : ℝ => ω₂ (w + (t : ℂ)) := funext fun t => by congr 1; ring
      rw [this]
    have hdy_s : dy ω₁' (w - o) = dy ω₁ w := by
      unfold dy; dsimp [ω₁']
      have : (fun t : ℝ => ω₁ (w - o + Complex.I * (t : ℂ) + o)) = fun t : ℝ => ω₁ (w + Complex.I * (t : ℂ)) :=
        funext fun t => by congr 1; ring
      rw [this]
    rw [hdy_s, hdx_s, hclosed w hw]
  obtain ⟨O', φ', c, hO'_o, hK'_O', hO'_W', hc_u, hφ'_cd, hφ'_d⟩ :=
    exists_exact_potential_grid hW'_open hK'_cpct (Set.image_mono hKW) U' p' unbdd
      (fun i => ⟨(hU i).1.image _ (continuous_id.sub continuous_const).continuousOn,
        (Homeomorph.subRight o).isClosedMap (U i) (hU i).2.1,
        by rintro _ ⟨w, hw, rfl⟩; exact (hW'_compl _).mpr (by simpa using (hU i).2.2 hw)⟩)
      (fun i j hij => Set.disjoint_left.mpr fun _ ⟨w₁, h1, e1⟩ ⟨w₂, h2, e2⟩ => by
        have heq : w₁ = w₂ := by dsimp only at e1 e2; rw [← e1] at e2; linear_combination e2.symm
        exact Set.disjoint_left.mp (hU_disj i j hij) h1 (heq ▸ h2))
      (fun z hz => by
        obtain ⟨i, hi⟩ := hU_cov _ ((hW'_compl z).mp hz)
        exact ⟨i, ⟨z + o, hi, by ring⟩⟩)
      (fun i hi => (hU_cpct i hi).image (continuous_id.sub continuous_const))
      (fun hb => hU_unbdd (by
        have hEq : U unbdd = (· + o) '' U' unbdd := by
          ext w; constructor
          · intro hw; exact ⟨w - o, ⟨w, hw, rfl⟩, by ring⟩
          · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; simpa using hv
        rw [hEq]
        obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
        exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R + ‖o‖)).subset fun _ ⟨v, hv, hveq⟩ => by
          rw [← hveq]; dsimp only
          rw [Metric.mem_closedBall, dist_zero_right]
          have := Metric.mem_closedBall.mp (hR hv); rw [dist_zero_right] at this
          linarith [norm_add_le v o]))
      (fun i => ⟨p i, hp i, rfl⟩)
      hω₁'_cd hω₂'_cd hclosed' hh hdK_pos
      (by rintro _ ⟨z, hz, rfl⟩ w hw
          refine ⟨w + o, hdK z hz ?_, by dsimp only; ring⟩
          rwa [Metric.mem_ball, dist_eq_norm, show w + o - z = w - (z - o) by ring, ← dist_eq_norm])
      (by rintro i j hij _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
          have : dist (z - o) (w - o) = dist z w := by rw [dist_eq_norm, dist_eq_norm]; ring_nf
          rw [this]; exact hd_sep i j hij z hz w hw)
      hR_pos
      (fun w hw => hsub_ball w (Or.inl hw))
      (fun i hi w hw => hsub_ball w (Or.inr (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, hw⟩)))
      hh_K hh_sep hp_off
  let O : Set ℂ := (· + o) '' O'
  let φ : ℂ → ℝ := fun z => φ' (z - o)
  have heta_shift : ∀ (q z : ℂ), etaX (q - o) (z - o) = etaX q z ∧ etaY (q - o) (z - o) = etaY q z := fun q z => by
    unfold etaX etaY; simp [sub_sub_sub_cancel_right]
  refine ⟨O, φ, c, (Homeomorph.addRight o).isOpenMap O' hO'_o,
    fun z hz => ⟨z - o, hK'_O' ⟨z, hz, rfl⟩, by ring⟩,
    by rintro _ ⟨w, hw, rfl⟩; obtain ⟨v, hv, heq⟩ := hO'_W' hw; dsimp only; rwa [show w + o = v by rw [← heq]; ring],
    hc_u, hφ'_cd.comp (contDiff_id.sub contDiff_const).contDiffOn (by rintro _ ⟨w, hw, rfl⟩; simpa using hw), ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have hdx_s : dx φ (w + o) = dx φ' w := by
    unfold dx; dsimp [φ]
    have : (fun t : ℝ => φ' (w + o + (t : ℂ) - o)) = fun t : ℝ => φ' (w + (t : ℂ)) := funext fun t => by congr 1; ring
    rw [this]
  have hdy_s : dy φ (w + o) = dy φ' w := by
    unfold dy; dsimp [φ]
    have : (fun t : ℝ => φ' (w + o + Complex.I * (t : ℂ) - o)) = fun t : ℝ => φ' (w + Complex.I * (t : ℂ)) :=
      funext fun t => by congr 1; ring
    rw [this]
  obtain ⟨hx, hy⟩ := hφ'_d w hw
  rw [hdx_s, hdy_s, hx, hy]
  constructor
  · dsimp [ω₁', p']; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have := (heta_shift (p i) (w + o)).1; rw [add_sub_cancel_right] at this; rw [this]
  · dsimp [ω₂', p']; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have := (heta_shift (p i) (w + o)).2; rw [add_sub_cancel_right] at this; rw [this]

/-- Recover the period coefficient `c i` by integrating `(ω₁, ω₂)` around any axis-aligned rectangle
    whose boundary lies in `O`, containing `p i` in its interior and avoiding every `p j` (`j ≠ i`). -/
lemma period_eq_rect_circ {O : Set ℂ} (hOo : IsOpen O) {M : ℕ} {p : Fin M → ℂ} {c : Fin M → ℝ}
    {ω₁ ω₂ φ : ℂ → ℝ} (hφ : ContDiffOn ℝ smTop φ O)
    (hgrad : ∀ z ∈ O, dx φ z = ω₁ z - ∑ j : Fin M, c j * etaX (p j) z ∧
                      dy φ z = ω₂ z - ∑ j : Fin M, c j * etaY (p j) z)
    {i : Fin M} {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ < y₂)
    (hbd_bot : ∀ x ∈ Set.Icc x₁ x₂, (⟨x, y₁⟩ : ℂ) ∈ O)
    (hbd_top : ∀ x ∈ Set.Icc x₁ x₂, (⟨x, y₂⟩ : ℂ) ∈ O)
    (hbd_right : ∀ y ∈ Set.Icc y₁ y₂, (⟨x₂, y⟩ : ℂ) ∈ O)
    (hbd_left : ∀ y ∈ Set.Icc y₁ y₂, (⟨x₁, y⟩ : ℂ) ∈ O)
    (hp_in : x₁ < (p i).re ∧ (p i).re < x₂ ∧ y₁ < (p i).im ∧ (p i).im < y₂)
    (hp_out : ∀ j : Fin M, j ≠ i → ¬ (x₁ ≤ (p j).re ∧ (p j).re ≤ x₂ ∧ y₁ ≤ (p j).im ∧ (p j).im ≤ y₂)) :
    (∫ x in x₁..x₂, ω₁ ⟨x, y₁⟩) + (∫ y in y₁..y₂, ω₂ ⟨x₂, y⟩) -
    (∫ x in x₁..x₂, ω₁ ⟨x, y₂⟩) - (∫ y in y₁..y₂, ω₂ ⟨x₁, y⟩) = 2 * Real.pi * c i := by
  have hO_ne : ∀ z ∈ O, ∀ j : Fin M, z ≠ p j → True := fun _ _ _ _ => trivial
  have hp_bd_ne : ∀ z ∈ O, ∀ j : Fin M, (z = ⟨z.re, z.im⟩) →
      (x₁ ≤ z.re ∧ z.re ≤ x₂ ∧ (z.im = y₁ ∨ z.im = y₂) ∨
       y₁ ≤ z.im ∧ z.im ≤ y₂ ∧ (z.re = x₁ ∨ z.re = x₂)) → z ≠ p j := by
    intro z _ j _ hbd heq; subst heq
    by_cases hji : j = i
    · subst hji; rcases hbd with ⟨_, _, hy' | hy'⟩ | ⟨_, _, hx' | hx'⟩ <;> linarith [hp_in.1, hp_in.2.1, hp_in.2.2.1, hp_in.2.2.2]
    · apply hp_out j hji
      rcases hbd with ⟨h1, h2, hy' | hy'⟩ | ⟨h1, h2, hx' | hx'⟩
      · exact ⟨h1, h2, by linarith, by linarith⟩
      · exact ⟨h1, h2, by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith, h1, h2⟩
      · exact ⟨by linarith, by linarith, h1, h2⟩
  have hftc_H : ∀ y₀ : ℝ, (y₀ = y₁ ∨ y₀ = y₂) → (∀ x ∈ Set.Icc x₁ x₂, (⟨x, y₀⟩ : ℂ) ∈ O) →
      ∫ x in x₁..x₂, dx φ ⟨x, y₀⟩ = φ ⟨x₂, y₀⟩ - φ ⟨x₁, y₀⟩ := fun y₀ _ hb => by
    have hd : ∀ x ∈ Set.uIcc x₁ x₂, HasDerivAt (fun t : ℝ => φ ⟨t, y₀⟩) (dx φ ⟨x, y₀⟩) x := fun x hx' => by
      rw [Set.uIcc_of_le hx.le] at hx'
      have hda := (hφ.differentiableOn smTop_ne_zero).differentiableAt (hOo.mem_nhds (hb x hx'))
      have hl : HasDerivAt (fun t : ℝ => (⟨t, y₀⟩ : ℂ)) 1 x :=
        (((Complex.ofRealCLM.hasDerivAt (x := x)).add (hasDerivAt_const x ((y₀ : ℂ) * Complex.I))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => by apply Complex.ext <;> simp)).congr_deriv (by simp [Complex.ofRealCLM_apply])
      exact (hda.hasFDerivAt.comp_hasDerivAt x hl).congr_deriv (dx_eq_fderiv hda).symm
    have hc : ContinuousOn (fun x : ℝ => dx φ ⟨x, y₀⟩) (Set.Icc x₁ x₂) :=
      (((hφ.continuousOn_fderiv_of_isOpen hOo one_le_smTop).clm_apply continuousOn_const).comp
        (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn hb).congr
        fun x hx' => dx_eq_fderiv ((hφ.differentiableOn smTop_ne_zero).differentiableAt (hOo.mem_nhds (hb x hx')))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hx.le)
  have hftc_V : ∀ x₀ : ℝ, (x₀ = x₁ ∨ x₀ = x₂) → (∀ y ∈ Set.Icc y₁ y₂, (⟨x₀, y⟩ : ℂ) ∈ O) →
      ∫ y in y₁..y₂, dy φ ⟨x₀, y⟩ = φ ⟨x₀, y₂⟩ - φ ⟨x₀, y₁⟩ := fun x₀ _ hb => by
    have hd : ∀ y ∈ Set.uIcc y₁ y₂, HasDerivAt (fun t : ℝ => φ ⟨x₀, t⟩) (dy φ ⟨x₀, y⟩) y := fun y hy' => by
      rw [Set.uIcc_of_le hy.le] at hy'
      have hda := (hφ.differentiableOn smTop_ne_zero).differentiableAt (hOo.mem_nhds (hb y hy'))
      have hl : HasDerivAt (fun t : ℝ => (⟨x₀, t⟩ : ℂ)) Complex.I y :=
        (((hasDerivAt_const y (x₀ : ℂ)).add ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => by apply Complex.ext <;> simp)).congr_deriv (by simp [Complex.ofRealCLM_apply])
      exact (hda.hasFDerivAt.comp_hasDerivAt y hl).congr_deriv (dy_eq_fderiv hda).symm
    have hc : ContinuousOn (fun y : ℝ => dy φ ⟨x₀, y⟩) (Set.Icc y₁ y₂) :=
      (((hφ.continuousOn_fderiv_of_isOpen hOo one_le_smTop).clm_apply continuousOn_const).comp
        (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn hb).congr
        fun y hy' => dy_eq_fderiv ((hφ.differentiableOn smTop_ne_zero).differentiableAt (hOo.mem_nhds (hb y hy')))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hy.le)
  have hω_H : ∀ y₀ : ℝ, (y₀ = y₁ ∨ y₀ = y₂) → (∀ x ∈ Set.Icc x₁ x₂, (⟨x, y₀⟩ : ℂ) ∈ O) →
      ∫ x in x₁..x₂, ω₁ ⟨x, y₀⟩ = (∫ x in x₁..x₂, dx φ ⟨x, y₀⟩) +
        ∑ j : Fin M, c j * ∫ x in x₁..x₂, etaX (p j) ⟨x, y₀⟩ := fun y₀ hy₀ hb => by
    have hdx_i : IntervalIntegrable (fun x => dx φ ⟨x, y₀⟩) volume x₁ x₂ :=
      ((((hφ.continuousOn_fderiv_of_isOpen hOo one_le_smTop).clm_apply continuousOn_const).comp
        (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn hb).congr
        fun x hx' => dx_eq_fderiv ((hφ.differentiableOn smTop_ne_zero).differentiableAt (hOo.mem_nhds (hb x hx')))).intervalIntegrable_of_Icc hx.le
    have he_i : ∀ j : Fin M, IntervalIntegrable (fun x => c j * etaX (p j) ⟨x, y₀⟩) volume x₁ x₂ := fun j =>
      (continuousOn_const.mul fun x hx' =>
        ((eta_contDiffAt (hp_bd_ne ⟨x, y₀⟩ (hb x hx') j rfl (Or.inl ⟨hx'.1, hx'.2, hy₀⟩))).1.continuousAt.comp
          (f := fun t : ℝ => (⟨t, y₀⟩ : ℂ))
          (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt).continuousWithinAt).intervalIntegrable_of_Icc hx.le
    have hsum_int : ∀ s : Finset (Fin M),
        IntervalIntegrable (fun x => ∑ j ∈ s, c j * etaX (p j) ⟨x, y₀⟩) volume x₁ x₂ ∧
        ∫ x in x₁..x₂, ∑ j ∈ s, c j * etaX (p j) ⟨x, y₀⟩ = ∑ j ∈ s, c j * ∫ x in x₁..x₂, etaX (p j) ⟨x, y₀⟩ := fun s =>
      Finset.induction_on s ⟨by simp, by simp⟩ fun j s hj ih =>
        ⟨((he_i j).add ih.1).congr fun t _ => (Finset.sum_insert hj).symm, by
          calc ∫ x in x₁..x₂, ∑ k ∈ insert j s, c k * etaX (p k) ⟨x, y₀⟩
              = ∫ x in x₁..x₂, (c j * etaX (p j) ⟨x, y₀⟩ + ∑ k ∈ s, c k * etaX (p k) ⟨x, y₀⟩) :=
                intervalIntegral.integral_congr fun t _ => Finset.sum_insert hj
            _ = (∫ x in x₁..x₂, c j * etaX (p j) ⟨x, y₀⟩) + ∫ x in x₁..x₂, ∑ k ∈ s, c k * etaX (p k) ⟨x, y₀⟩ :=
                intervalIntegral.integral_add (he_i j) ih.1
            _ = ∑ k ∈ insert j s, c k * ∫ x in x₁..x₂, etaX (p k) ⟨x, y₀⟩ := by
                rw [intervalIntegral.integral_const_mul, ih.2, Finset.sum_insert hj]⟩
    have hfun : ∀ x ∈ Set.uIcc x₁ x₂, ω₁ ⟨x, y₀⟩ = dx φ ⟨x, y₀⟩ + ∑ j : Fin M, c j * etaX (p j) ⟨x, y₀⟩ := fun x hx' => by
      rw [Set.uIcc_of_le hx.le] at hx'; linarith [(hgrad ⟨x, y₀⟩ (hb x hx')).1]
    rw [intervalIntegral.integral_congr hfun, intervalIntegral.integral_add hdx_i (hsum_int Finset.univ).1,
      (hsum_int Finset.univ).2]
  have hω_V : ∀ x₀ : ℝ, (x₀ = x₁ ∨ x₀ = x₂) → (∀ y ∈ Set.Icc y₁ y₂, (⟨x₀, y⟩ : ℂ) ∈ O) →
      ∫ y in y₁..y₂, ω₂ ⟨x₀, y⟩ = (∫ y in y₁..y₂, dy φ ⟨x₀, y⟩) +
        ∑ j : Fin M, c j * ∫ y in y₁..y₂, etaY (p j) ⟨x₀, y⟩ := fun x₀ hx₀ hb => by
    have hdy_i : IntervalIntegrable (fun y => dy φ ⟨x₀, y⟩) volume y₁ y₂ :=
      ((((hφ.continuousOn_fderiv_of_isOpen hOo one_le_smTop).clm_apply continuousOn_const).comp
        (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn hb).congr
        fun y hy' => dy_eq_fderiv ((hφ.differentiableOn smTop_ne_zero).differentiableAt (hOo.mem_nhds (hb y hy')))).intervalIntegrable_of_Icc hy.le
    have he_i : ∀ j : Fin M, IntervalIntegrable (fun y => c j * etaY (p j) ⟨x₀, y⟩) volume y₁ y₂ := fun j =>
      (continuousOn_const.mul fun y hy' =>
        ((eta_contDiffAt (hp_bd_ne ⟨x₀, y⟩ (hb y hy') j rfl (Or.inr ⟨hy'.1, hy'.2, hx₀⟩))).2.continuousAt.comp
          (f := fun t : ℝ => (⟨x₀, t⟩ : ℂ))
          (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt).continuousWithinAt).intervalIntegrable_of_Icc hy.le
    have hsum_int : ∀ s : Finset (Fin M),
        IntervalIntegrable (fun y => ∑ j ∈ s, c j * etaY (p j) ⟨x₀, y⟩) volume y₁ y₂ ∧
        ∫ y in y₁..y₂, ∑ j ∈ s, c j * etaY (p j) ⟨x₀, y⟩ = ∑ j ∈ s, c j * ∫ y in y₁..y₂, etaY (p j) ⟨x₀, y⟩ := fun s =>
      Finset.induction_on s ⟨by simp, by simp⟩ fun j s hj ih =>
        ⟨((he_i j).add ih.1).congr fun t _ => (Finset.sum_insert hj).symm, by
          calc ∫ y in y₁..y₂, ∑ k ∈ insert j s, c k * etaY (p k) ⟨x₀, y⟩
              = ∫ y in y₁..y₂, (c j * etaY (p j) ⟨x₀, y⟩ + ∑ k ∈ s, c k * etaY (p k) ⟨x₀, y⟩) :=
                intervalIntegral.integral_congr fun t _ => Finset.sum_insert hj
            _ = (∫ y in y₁..y₂, c j * etaY (p j) ⟨x₀, y⟩) + ∫ y in y₁..y₂, ∑ k ∈ s, c k * etaY (p k) ⟨x₀, y⟩ :=
                intervalIntegral.integral_add (he_i j) ih.1
            _ = ∑ k ∈ insert j s, c k * ∫ y in y₁..y₂, etaY (p k) ⟨x₀, y⟩ := by
                rw [intervalIntegral.integral_const_mul, ih.2, Finset.sum_insert hj]⟩
    have hfun : ∀ y ∈ Set.uIcc y₁ y₂, ω₂ ⟨x₀, y⟩ = dy φ ⟨x₀, y⟩ + ∑ j : Fin M, c j * etaY (p j) ⟨x₀, y⟩ := fun y hy' => by
      rw [Set.uIcc_of_le hy.le] at hy'; linarith [(hgrad ⟨x₀, y⟩ (hb y hy')).2]
    rw [intervalIntegral.integral_congr hfun, intervalIntegral.integral_add hdy_i (hsum_int Finset.univ).1,
      (hsum_int Finset.univ).2]
  rw [hω_H y₁ (Or.inl rfl) hbd_bot, hω_V x₂ (Or.inr rfl) hbd_right,
    hω_H y₂ (Or.inr rfl) hbd_top, hω_V x₁ (Or.inl rfl) hbd_left,
    hftc_H y₁ (Or.inl rfl) hbd_bot, hftc_V x₂ (Or.inr rfl) hbd_right,
    hftc_H y₂ (Or.inr rfl) hbd_top, hftc_V x₁ (Or.inl rfl) hbd_left]
  have hsum : ∑ j : Fin M, c j * ((∫ x in x₁..x₂, etaX (p j) ⟨x, y₁⟩) + (∫ y in y₁..y₂, etaY (p j) ⟨x₂, y⟩) -
        (∫ x in x₁..x₂, etaX (p j) ⟨x, y₂⟩) - (∫ y in y₁..y₂, etaY (p j) ⟨x₁, y⟩)) = 2 * Real.pi * c i := by
    rw [Finset.sum_eq_single i]
    · rw [eta_rect_circ_eq_two_pi hp_in.1 hp_in.2.1 hp_in.2.2.1 hp_in.2.2.2]; ring
    · intro j _ hji
      have hsub : {w : ℂ | x₁ ≤ w.re ∧ w.re ≤ x₂ ∧ y₁ ≤ w.im ∧ w.im ≤ y₂} ⊆ ({p j} : Set ℂ)ᶜ :=
        fun w hw heq => hp_out j hji (by simpa [Set.mem_singleton_iff.mp heq] using hw)
      have ho : IsOpen (({p j} : Set ℂ)ᶜ) := isClosed_singleton.isOpen_compl
      have h1 : ContDiffOn ℝ 1 (etaX (p j)) ({p j} : Set ℂ)ᶜ :=
        fun w hw => ((eta_contDiffAt hw).1.of_le one_le_smTop).contDiffWithinAt
      have h2 : ContDiffOn ℝ 1 (etaY (p j)) ({p j} : Set ℂ)ᶜ :=
        fun w hw => ((eta_contDiffAt hw).2.of_le one_le_smTop).contDiffWithinAt
      rw [rect_circ_zero hx.le hy.le (h1.mono hsub) (h2.mono hsub)
        ⟨({p j} : Set ℂ)ᶜ, ho, hsub, h1, h2, fun w hw => eta_closed hw⟩, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hrearr : (∑ j : Fin M, c j * ∫ x in x₁..x₂, etaX (p j) ⟨x, y₁⟩) +
      (∑ j : Fin M, c j * ∫ y in y₁..y₂, etaY (p j) ⟨x₂, y⟩) -
      (∑ j : Fin M, c j * ∫ x in x₁..x₂, etaX (p j) ⟨x, y₂⟩) -
      (∑ j : Fin M, c j * ∫ y in y₁..y₂, etaY (p j) ⟨x₁, y⟩) =
      ∑ j : Fin M, c j * ((∫ x in x₁..x₂, etaX (p j) ⟨x, y₁⟩) + (∫ y in y₁..y₂, etaY (p j) ⟨x₂, y⟩) -
        (∫ x in x₁..x₂, etaX (p j) ⟨x, y₂⟩) - (∫ y in y₁..y₂, etaY (p j) ⟨x₁, y⟩)) := by
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

end GridCohom
end GeoFreeBdy
