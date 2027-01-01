import Conjectures.EdgePublic.FerroPressureDifferentiability.MeasureJensen

noncomputable section
namespace FTOD.Press
open Matrix NormedSpace Finset Equiv
open scoped Classical Matrix.Norms.L2Operator

namespace Grid
open Axis

variable {l : ℕ} {β : ℝ}

def drive (l : ℕ) (β t : ℝ) := spinH l β + t • spinM (X l)

lemma drive_symm (l : ℕ) (β t : ℝ) : (drive l β t)ᵀ = drive l β t := by
  rw [drive,transpose_add,transpose_smul,heat_symmetric,Lee.spinM_symm]

lemma spin_drive (l : ℕ) (β t v : ℝ) : Commute (spinH l (v/3)) (drive l β t) := by
  unfold drive
  refine Commute.add_right ?_ ((spinH_commute l _).smul_right _)
  unfold spinH
  exact ((Commute.refl _).smul_left _).smul_right _

lemma split_drive (l : ℕ) (β t v : ℝ) :
    exp (spinH l (v/3)) * exp (drive l β t) = tilted l (β+v/3) t := by
  rw [← Matrix.exp_add_of_commute _ _ (spin_drive _ _ _ _),tilted,drive,
    ← add_assoc, spinH, spinH, spinH,← add_smul]
  rw [show (v/3)/2+β/2=(β+v/3)/2 by ring]

lemma layer_average (hl : Even (l+3)) (v : ℝ) :
    ∑ d, v • layer hl d = (6:ℕ) • spinH l (v/3) := by
  rw [← Finset.smul_sum,layer_total,spinH,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    Nat.cast_ofNat,show 6*(v/3/2)=v by ring]

lemma layer_scaled (hl : Even (l+3)) (v : ℝ) (d : Direction) :
    (v • layer hl d)ᵀ = v • layer hl d := by
  rw [transpose_smul,layer_symm]

lemma trace_increase (hb : 0 < β) (t : ℝ) (A : SpinOp (X l)) (ha : Aᵀ = A) :
    0 < trace (exp A * exp (drive l β t)) := by
  have hp : 0 < trace (tilted l β t) := by rw [tilted_trace];exact part_pos _ hb _
  exact (mul_pos (Real.exp_pos _) hp).trans_le (trace_jensen (tilted_pos l β t) hp ha)

def logcost (hl : Even (l+3)) (β t v : ℝ) (d : Direction) :=
  Real.log (trace (exp (v • layer hl d) * Axis.tilted l β t) / part l β t)

lemma sum_logcost (hl : Even (l+3)) (hb : 0 < β) (t v : ℝ) :
    6 * (Real.log (part l (β+v/3) t) - Real.log (part l β t)) ≤
      ∑ d, logcost hl β t v d := by
  have hi (d : Direction) := trace_increase hb t _ (layer_scaled hl v d)
  have hc := Tangent.average (spin_drive l β t v) (heat_symmetric _ _) (drive_symm _ _ _)
    (fun d => v • layer hl d) (layer_scaled hl v) (layer_average hl v)
    hi (trace_increase hb t _ (heat_symmetric _ _))
  rw [split_drive,tilted_trace] at hc
  have he (d : Direction) : logcost hl β t v d =
      Real.log (trace (exp (v • layer hl d) * exp (drive l β t))) - Real.log (part l β t) :=
    Real.log_div (hi d).ne' (part_pos _ hb _).ne'
  simp only [he,sum_sub_distrib,sum_const,card_univ,direction_card,
    nsmul_eq_mul,Nat.cast_ofNat]
  rw [mul_sub]
  exact sub_le_sub hc le_rfl

end Grid

open Grid

theorem pressure_pair {l : ℕ} (hl : Even (l+3)) {β : ℝ} (hb : 0 < β) (t v C : ℝ)
    (hc : 0 ≤ C)
    (h : ∀ (J : Type) [Fintype J] (e : Pairs l J),
      Real.log (trace (exp (v • matchingSum e) * Axis.tilted l β t) / part l β t) +
      Real.log (trace (exp ((-v) • matchingSum e) * Axis.tilted l β t) / part l β t) ≤
        C * Fintype.card J) :
    Real.log (part l (β+v/3) t) + Real.log (part l (β-v/3) t) -
      2 * Real.log (part l β t) ≤ 2*C*V l := by
  have hu := sum_logcost hl hb t v
  have hw := sum_logcost hl hb t (-v)
  rw [neg_div,← sub_eq_add_neg] at hw
  have hs (d : Direction) : logcost hl β t v d + logcost hl β t (-v) d ≤ C * V l := by
    have hn : (Fintype.card (Left hl d):ℝ) ≤ V l := by
      linarith only [size hl d,Nat.cast_nonneg (α:=ℝ) (Fintype.card (Left hl d))]
    exact (h _ (matching hl d)).trans (mul_le_mul_of_nonneg_left hn hc)
  have hj := sum_le_sum (s:=univ) (fun d _ => hs d)
  rw [sum_add_distrib,sum_const,card_univ,direction_card,nsmul_eq_mul,Nat.cast_ofNat] at hj
  linarith only [hu,hw,hj,mul_nonneg hc (volume_pos l).le]

end FTOD.Press
end
