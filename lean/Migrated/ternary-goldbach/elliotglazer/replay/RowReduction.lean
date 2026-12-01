import RectReduction
import ProfilePositive
import StripSelection

open Real GoldbachEnergy
noncomputable section
namespace GoldbachBoxes

def Slab.allowance (s : Slab) : ℝ := if s.factor=900 then 0.096 else 0.088

theorem constant_of_order (s : Slab) {N : ℝ} (hn : 2*10^19 ≤ N) (hs : s.Holds N) :
    minorConstant N ≤ s.allowance := by
  have hL := log_two_e19 hn
  have hp : 0 < (Real.log N)^4 := by positivity
  unfold minorConstant Slab.allowance
  by_cases h : N < 10^20
  · rw [if_pos h]
    have horder := hs.2.2
    unfold minorOrder at horder
    rw [if_pos h] at horder
    have h900 : (900:ℝ) = s.factor := mul_right_cancel₀ hp.ne' horder
    have hs' : s.factor=900 := by exact_mod_cast h900.symm
    rw [if_pos hs']
  · rw [if_neg h]; split <;> norm_num

def Box.numeric (s : Slab) (r : Box) : Prop :=
  0 < r.q0 ∧ 0 < r.radius ∧ r.radius ≤ 9 ∧ 0 < r.width ∧ r.width ≤ 18 ∧
  rectAmount s.a s.b s.allowance (r.q0:ℝ) r.q1 32 ((r.radius:ℝ)/32) r.width
    ((r.lo:ℝ)/2^32) ((r.hi:ℝ)/2^32) ≤ 0.315

theorem slab_of_numbers (s : Slab) (hnum : ∀ i : ℕ, i<s.rows.size → Box.numeric s (s.rows[i]!)) :
    s.ScalarProof := by
  intro N hn hs q hq δ i hi hbox
  let r := s.rows[i]!
  obtain ⟨hq₀,hA,hA9,hW,hW18,num⟩ := hnum i hi
  obtain ⟨hqlo,hqhi,htlo,hthi⟩ := hbox
  have hpositive : (0:ℝ) < r.radius := by exact_mod_cast hA
  have h9 : (r.radius:ℝ) ≤ 9 := by exact_mod_cast hA9
  have hh : 0 < (r.radius:ℝ)/32 := by positivity
  have hc : 32*((r.radius:ℝ)/32) ≤ 9 := by linarith
  have hc' : ((32:ℕ):ℝ)*((r.radius:ℝ)/32) ≤ 9 := by exact_mod_cast hc
  have hw : (0:ℝ)<r.width ∧ (r.width:ℝ) ≤ 18 := ⟨by exact_mod_cast hW,by exact_mod_cast hW18⟩
  letI : NeZero r.q1 := ⟨(hq.trans_le hqhi).ne'⟩
  apply minor_on_rectangle (m:=32) (by linarith : 1<N) hs.1 hs.2.1 (constant_of_order s hn hs)
    hq ⟨by exact_mod_cast hq₀,by exact_mod_cast hqlo⟩ hqhi _ (by positivity)
    (by norm_num) hh hc' hw _ _ num
  · exact ⟨(div_le_iff₀ (by norm_num)).mpr htlo,(le_div_iff₀ (by norm_num)).mpr hthi⟩
  · exact top_nonneg_on_box _ _ hh.le hc' hw (by positivity) (by positivity)
  · exact top_nonneg_on_box _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

#print axioms slab_of_numbers
end GoldbachBoxes
