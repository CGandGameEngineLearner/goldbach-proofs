import Conjectures.EdgePublic.FerroTwoRootClustering.Base

noncomputable section
namespace FTOD.Two
open Finset Equiv Axis Filter EndWindow
open scoped Classical Topology

variable {r l w : ℕ} {β m : ℝ}

theorem slide_image (hw : w+3 ∣ r+3) (_hr : r ≤ l) {x : X r} (hx : x ∈ grid w r) :
    (slide (boxSites w r) x).image (@coord r l) =
      slide (boxSites w l) (coord x) := by
  have eq (z : X w) : coord ((coord z : X r) + x) = (coord z : X l) + coord x := by
    funext i
    have hh : w+3 ∣ (r+3) - (x i).val := Nat.dvd_sub hw (mem_grid.mp hx i)
    have ht := ZMod.val_lt (x i)
    have he := Nat.le_of_dvd (by omega : 0 < (r+3) - (x i).val) hh
    have hu := ZMod.val_lt (z i)
    have hf := coord_val (by omega : w ≤ r) z i
    simp only [coord,Pi.add_apply]
    change (((((coord z : X r) i) + x i).val : ℕ) : ZMod (l+3)) = _
    rw [ZMod.val_add_of_lt (by omega),hf,Nat.cast_add]
  ext y
  rw [mem_image,slide_box_mem]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨z,rfl⟩ := slide_box_mem.mp ha
    exact ⟨z,(eq z).symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,slide_box_mem.mpr ⟨z,rfl⟩,eq z⟩

lemma thermal_mean (l : ℕ) (β : ℝ) (D : SpinOp (X l)) : thermal l β D = mean l β 0 D := by
  simp only [thermal,mean,tilted,zero_smul,add_zero]

lemma thermal_slide (B : Finset (X l)) (β : ℝ) (x : X l) :
    thermal l β (casimir (slide B x)) = thermal l β (casimir B) := by
  rw [thermal_mean,thermal_mean,casimir,casimir,mean_smul,mean_smul,mean_slide,slide,card_map]

lemma quad_as (B G : Finset (X l)) :
    quad B G = (B.card:ℝ) • ∑ x ∈ G, casimir (slide B x) := by
  rw [quad,Finset.smul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [casimir,slide,card_map,smul_smul]
  by_cases h : B.card = 0
  · simp [h]
  have h₀ : (B.card:ℝ) ≠ 0 := by exact_mod_cast h
  congr 1
  field_simp

lemma thermal_sum {I : Type} (s : Finset I) (g : I → SpinOp (X l)) (β : ℝ) :
    thermal l β (∑ x ∈ s, g x) = ∑ x ∈ s, thermal l β (g x) := by
  simp only [thermal, Finset.sum_mul, Matrix.trace_sum, Finset.sum_div]

lemma surface (β : ℝ) : Tendsto (fun r : ℕ =>
    (12 * β * ((r:ℝ)+3)^2 + 1) / (V r:ℝ)) atTop (𝓝 0) := by
  have hv : Tendsto (fun r : ℕ => (V r:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.cast_le.mpr (le_trans (Nat.le_add_right r 3)
      (Nat.le_self_pow (by decide) _))) tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun r : ℕ => (r:ℝ)+3) atTop atTop :=
    tendsto_atTop_mono (fun r : ℕ => le_add_of_nonneg_right (a:=(r:ℝ))
      (by norm_num : (0:ℝ) ≤ 3)) tendsto_natCast_atTop_atTop
  have h := (hs.const_div_atTop (12*β)).add (hv.const_div_atTop 1)
  rw [add_zero] at h
  exact h.congr fun i => by
    rw [add_div,show (V i:ℝ) = ((i:ℝ)+3)^3 by simp [V]]
    congr 1
    field_simp

end FTOD.Two
