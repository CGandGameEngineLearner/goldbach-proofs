module

public import EHP.Certificates.QuinticDiskWidth
public import EHP.QuinticRadialWeights

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace EHP.Certificates.QuinticDisk
open QuinticSineGrid (angle)
open QuinticQuarter (edge height)

private theorem at_edge (i : ℕ) : angle (4*i)=edge i := by
  unfold angle edge
  push_cast
  ring

private theorem radial_enclosure (i : ℕ) (hi : i<64) (r : ℝ) (hr : r∈Icc (0:ℝ) 1)
    (hb : r∈Icc (Real.sin (edge i)) (Real.sin (edge (i+1)))) :
    (radial (i/2)).Contains (65536*r) := by
  have hl : 8*(i/2) ≤ 4*i := by omega
  have hu : 4*(i+1) ≤ 8*(i/2+1) := by omega
  have hm : 8*(i/2+1) ≤ 256 := by omega
  have ha : 0 ≤ angle (8*(i/2)) := by unfold angle; positivity
  have he : 0 ≤ edge (i+1) := (QuinticQuarter.edge_quadrant _ hi).1
  apply arc_enclosure (by omega) hm hr
  constructor
  · apply le_trans _ hb.1
    rw [←at_edge]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ha,Real.pi_pos])
      (angle_last ▸ angle_mono (by omega)) (angle_mono hl)
  · apply hb.2.trans
    rw [←at_edge] at he ⊢
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [he,Real.pi_pos])
      (angle_last ▸ angle_mono hm) (angle_mono hu)

private theorem root_contains {t s k : ℝ} (ht : t∈Icc (0:ℝ) (Real.pi/4))
    (hd : 81*(s^2+k^2)≤169) : root.Contains t s k := by
  have hs : |s| ≤ 3/2 := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤3/2)).mp
    (by rw [sq_abs]; nlinarith only [hd,sq_nonneg k])
  have hk : |k| ≤ 3/2 := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤3/2)).mp
    (by rw [sq_abs]; nlinarith only [hd,sq_nonneg s])
  have hstart : angle 0=0 := by simp [angle]
  have hend : angle 128=Real.pi/4 := by dsimp [angle]; ring
  obtain ⟨hs₀,hs₁⟩ := abs_le.mp hs
  obtain ⟨hk₀,hk₁⟩ := abs_le.mp hk
  refine ⟨by simpa only [root,hstart,hend] using ht,?_,?_⟩
  · change ((-98304:ℤ):ℝ)≤65536*s ∧ 65536*s≤((98304:ℤ):ℝ)
    push_cast
    constructor <;> linarith
  · change ((-98304:ℤ):ℝ)≤65536*k ∧ 65536*k≤((98304:ℤ):ℝ)
    push_cast
    constructor <;> linarith

/-- Each radial certificate applies to two consecutive bins in the
64-bin decomposition. Both directions use the same point of the disk. -/
theorem paired_width {i q : ℕ} (hi : i<64) (row : Covered (i/2) q root)
    (α f θ r : ℝ) (hf : f∈Icc (0:ℝ) (13/9)) (hr : r∈Icc (0:ℝ) 1)
    (hb : r∈Icc (Real.sin (edge i)) (Real.sin (edge (i+1)))) :
    ENNReal.ofReal (height q) ≤ quinticPairedWidth α f θ r := by
  obtain ⟨tree,ok⟩ := row
  obtain ⟨s,k,H,he⟩ := quintic_paired_width_disk α f θ r
  obtain ⟨t,ht,hdir⟩ := QuinticQuarter.phase_octant (5*θ+α)
  have hsq := pow_le_pow_left₀ hf.1 hf.2 2
  have d : 81*(s^2+k^2)≤169 := by rw [H]; linarith only [hsq]
  have dn : 81*(s^2+(-k)^2)≤169 := by simpa only [neg_sq] using d
  have rad := radial_enclosure i hi r hr hb
  rw [he]
  rcases hdir with ⟨hs,hc⟩ | ⟨hs,hc⟩
  · simpa only [hs,hc] using tree.width_lower ok (root_contains ht d) d rad
  · rw [add_comm]
    simpa only [hs,hc,neg_neg] using tree.width_lower ok (root_contains ht dn) dn rad

theorem area_from_rows (v : ℕ → ℕ) (rows : ∀ i<32, Covered i (v i) root)
    (α β f : ℝ) (hf : f∈Icc (0:ℝ) (13/9)) :
    ENNReal.ofReal (((∑ i ∈ Finset.range 64, v (i/2) : ℕ):ℝ)/512*(Real.pi/128)) ≤
      quinticPhaseArea α β f 1 := by
  let mass (i : ℕ) := ENNReal.ofReal (height (v (i/2)))
  have H := quintic_radial_weights_lower α β f (fun _ => 0) mass 0 measurable_const (by
    intro t _ i hi r hr hb
    simpa only [zero_add,add_zero,mass] using
      paired_width hi (rows (i/2) (by omega)) α f t r hf hr hb)
  simp only [lintegral_zero,zero_add,zero_mul,add_zero] at H
  have he : (∑ i ∈ Finset.range 64, mass i) =
      ENNReal.ofReal (((∑ i ∈ Finset.range 64, v (i/2) : ℕ):ℝ)/512) := by
    simp only [mass,height,Nat.cast_sum]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),Finset.sum_div]
  rw [he,←ENNReal.ofReal_mul (by positivity)] at H
  exact H

end EHP.Certificates.QuinticDisk
