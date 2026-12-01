import RectConductor
import RectProfile
import RectScale
import RectPrincipal

open Real Complex TernaryGoldbach.Explicit
noncomputable section
namespace GoldbachEnergy

def rectAmount (a b c q₀ : ℝ) (Q m : ℕ) (h W l r : ℝ) :=
  let R := Real.exp (a/2)
  let U := twistSize l
  let V := twistSize r
  min c (b*Real.sqrt (2/q₀)/U) +
    rectScale b Q (Real.exp a) R (boxProfile Q m h W l r) (boxProfile Q 32 (4/32) 7 0 0)
      (trivialBox Q a b U V (twistAngle r)) (verticalBox (DN Q) V R (slowAngle r))

theorem minor_on_rectangle {N δ a b c q₀ h W l r : ℝ} {q Q m : ℕ}
    (hn : 1 < N) (ha : a ≤ Real.log N) (hb : Real.log N ≤ b) (hc : minorConstant N ≤ c)
    (hq : 0 < q) (hq₀ : 0 < q₀ ∧ q₀ ≤ q) (hQ : q ≤ Q) (hδ : l ≤ |δ| ∧ |δ| ≤ r)
    (hl : 0 ≤ l) (hm : 0 < m) (hh : 0 < h) (hmh : m*h ≤ 9) (hw : 0 < W ∧ W ≤ 18)
    (hG : 0 ≤ boxTopAt Q m h W l r) (hGU : 0 ≤ boxTopAt Q 32 (4/32) 7 0 0)
    (budget : rectAmount a b c q₀ Q m h W l r ≤ 0.315) :
    ∃ g u : ZeroTiling, twistedBudget N q δ g u + minorPrincipalBudget N q δ ≤ 0.315*N/Real.log N := by
  let z := twistRate δ
  let R := Real.exp (a/2)
  let G := boxProfile Q m h W l r
  let GU := boxProfile Q 32 (4/32) 7 0 0
  let U := twistSize l
  let V := twistSize r
  let T := trivialBox Q a b U V (twistAngle r)
  let Vb := verticalBox (DN Q) V R (slowAngle r)
  have hn0 : 0 < N := by linarith
  have hlog := Real.log_pos hn
  have hR : 0 < R := Real.exp_pos _
  have hE := (Real.le_log_iff_exp_le hn0).mp ha
  have hr : R ≤ Real.sqrt N := by
    apply Real.le_sqrt_of_sq_le
    dsimp only [R]; rw [sq,← Real.exp_add,show a/2+a/2=a by ring]; exact hE
  have hsize : ‖z‖ = twistSize |δ| := twist_norm_exact δ
  have hθ : |z.arg| = twistAngle |δ| := twist_angle_exact δ
  have hrl := hδ.1.trans hδ.2
  have hu : U ≤ ‖z‖ := hsize ▸ twistSize_mono hl hδ.1
  have hv : ‖z‖ ≤ V := hsize ▸ twistSize_mono (abs_nonneg _) hδ.2
  have htlo : twistAngle l ≤ |z.arg| := hθ ▸ twistAngle_mono hδ.1
  have hthi : |z.arg| ≤ twistAngle r := hθ ▸ twistAngle_mono hδ.2
  obtain ⟨g,hg⟩ := choose_box_tiling hm hh hmh hw hl hrl htlo hthi hu hG
  have a0 : twistAngle 0 = 0 := by simp [twistAngle]
  have u0 : twistSize 0 = 1 := by simp [twistSize]
  obtain ⟨u,hu'⟩ := choose_box_tiling (Q:=Q) (z:=(1:ℂ)) (m:=32) (h:=4/32) (W:=7) (l:=0) (r:=0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by simp [a0]) (by simp [a0]) (by simp [u0]) hGU
  have hslow : 0 < slowAngle r ∧ slowAngle r ≤ gapAngle z := by
    rw [slow_eq (hl.trans hrl)]
    exact ⟨sub_pos.mpr (Real.arctan_lt_pi_div_two _),sub_le_sub_left hthi _⟩
  have hU := twistSize_pos l
  have hcc := conductor_on_box hq hQ hn0 ha hb hU hu hv hthi hR hr hslow hg hu'
  have hG0 : 0 ≤ G := div_nonneg hG (Real.sqrt_nonneg _)
  have hGU0 : 0 ≤ GU := div_nonneg hGU (Real.sqrt_nonneg _)
  letI : NeZero Q := ⟨(hq.trans_le hQ).ne'⟩
  have hT0 : 0 ≤ T := mul_nonneg (div_nonneg (logBP_nonneg Q 0) (Real.log_nonneg (by norm_num))) (Real.sqrt_nonneg _)
  have hd0 : 0 ≤ DN Q := (by norm_num : (0:ℝ) ≤ 3).trans (three_le_dn (hq.trans_le hQ))
  have hgap0 := hslow.1
  have hVb : 0 ≤ Vb := by dsimp [Vb,verticalBox,leftCoeff]; positivity
  have hscale := scaled_twist hn (Real.exp_pos _) hE hR hr hb hq hQ hG0
    (show 0 ≤ GU+7+T+Vb by linarith) hcc
  have hp := principal_on_box hq hn hb hc hU hu hq₀.1 hq₀.2
  refine ⟨g,u,?_⟩
  have htotal := (add_le_add hp hscale).trans budget
  rw [← mul_add,div_mul_eq_mul_div,div_le_iff₀ hn0] at htotal
  rw [le_div_iff₀ hlog]
  linarith only [htotal]

#print axioms minor_on_rectangle
end GoldbachEnergy
