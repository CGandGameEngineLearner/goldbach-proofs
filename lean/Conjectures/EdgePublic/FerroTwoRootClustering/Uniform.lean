import Conjectures.EdgePublic.FerroTwoRootClustering.GridLift
import Conjectures.EdgePublic.FerroTwoRootClustering.VaryLift

noncomputable section
namespace FTOD.Two
open Finset Axis EndWindow Matrix NormedSpace Filter
open scoped Classical Topology

def Variation (β : ℝ) : Prop :=
  ∀ {r l : ℕ} (hr : r ≤ l)
    (D : SpinOp (X r)), Dᵀ = D → ∀ P : SpinOp (X l), P.PosSemidef → (1-P).PosSemidef →
    (∃ P₀, P = lift hr P₀) → Commute P (lift hr (spinH r β)) → Commute P (lift hr D) →
    thermal l β (P * lift hr D) ≤
      thermal l β P * Real.log (trace (exp D * exp (spinH r β)) / part r β 0) +
        (12 * β * ((r:ℝ)+3)^2 + 1)

variable {β m : ℝ} {l r w : ℕ}

lemma read_quad (hr : r ≤ l) (hw : w+3 ∣ r+3) (β : ℝ) :
    thermal l β (lift hr (quad (boxSites w r) (grid w r))) =
      V r * thermal l β (casimir (boxSites w l)) := by
  have hw' := Nat.le_of_dvd (by omega : 0 < r+3) hw
  rw [quad_as,map_smul,map_sum,thermal_smul,thermal_sum,boxSites_card (by omega : w ≤ r)]
  rw [sum_congr rfl (g:=fun _ => thermal l β (casimir (boxSites w l))) (by
    intro i hi
    rw [lift_casimir,slide_image hw hr hi,thermal_slide])]
  rw [sum_const,nsmul_eq_mul,←grid_volume hw]
  ring

def cell (w l : ℕ) (β : ℝ) := thermal l β (casimir (boxSites w l))

theorem lower_cell (hvar : Variation β) (hb : 0 < β) (hmag : Mag β m)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w in atTop, ∀ᶠ l in atTop, m^2 - ε ≤ cell w l β := by
  filter_upwards [rate_upper hb hmag (half_pos he)] with w h
  obtain ⟨u,hu,_,hh⟩ := h 1 one_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hh.and
    ((surface β).eventually (gt_mem_nhds (mul_pos hu (half_pos he)))))
  obtain ⟨r,hr,hw,_⟩ := extend_size w 1 N
  obtain ⟨hx,ht⟩ := hN r hr
  filter_upwards [eventually_ge_atTop r] with l hl
  let Q := quad (boxSites w r) (grid w r)
  have h0 := hvar hl ((-u) • Q) (by rw [transpose_smul,quad_transpose])
    1 PosSemidef.one (by rw [sub_self];exact PosSemidef.zero) ⟨1,(map_one _).symm⟩
    (Commute.one_left _) (Commute.one_left _)
  rw [one_mul,map_smul,thermal_smul,read_quad hl hw,thermal_one l hb,one_mul] at h0
  have h1 := hx hw
  rw [rate,fixed,raw,mul_zero,tilted_zero,div_le_iff₀ (mul_pos hu (volume_pos r))] at h1
  have h2 := (div_lt_iff₀ (volume_pos r)).mp ht
  unfold cell
  apply le_of_mul_le_mul_left _ (mul_pos hu (volume_pos r))
  unfold Q at h0
  linarith only [h0,h1,h2]

theorem scales (hvar : Variation β) (hb : 0 < β) (hmag : Mag β m)
    (P : ℕ → ℕ → Prop) (hf : ∃ᶠ r in atTop, ∃ᶠ l in atTop, P r l) :
    ∃ s : Scale, s.SquareFloor β m ∧ ∀ n, P (s.r n) (s.l n) := by
  have he (j : ℕ) : ∃ r ≥ j, ∃ l ≥ r,
      P r l ∧ m^2 - Patch.tol j ≤ cell r l β := by
    obtain ⟨r,hp,hr,hf'⟩ := (hf.and_eventually ((eventually_ge_atTop j).and
      (lower_cell hvar hb hmag (Patch.tol_pos j)))).exists
    obtain ⟨l,hw,hl,hz⟩ := (hp.and_eventually ((eventually_ge_atTop r).and hf')).exists
    exact ⟨r,hr,l,hl,hw,hz⟩
  choose r hr l hl hP hg using he
  let s : Scale := ⟨r,l,hl,tendsto_atTop_mono hr tendsto_id⟩
  refine ⟨s,?_,hP⟩
  intro δ hd
  filter_upwards [Patch.tol_zero.eventually (gt_mem_nhds hd)] with j hj
  rw [← s.sphere_one, Scale.sphere,pow_one]
  exact (sub_le_sub_left hj.le _).trans (hg j)

end FTOD.Two
