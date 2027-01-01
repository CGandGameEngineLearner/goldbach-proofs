import Conjectures.EdgePublic.FerroHalfCircleClockTail.PulseScalarArray

noncomputable section
namespace FTOD.HalfPulse.Scalar
open Finset
open scoped Classical ComplexConjugate

variable {Ω J I : Type} [Fintype Ω] [Fintype I] {s : ℂ} {κ : ℝ}
  {w : Ω → ℝ} {y : Ω → J → I → Bool} {χ : Ω → J → ℝ} {c : J → ℝ}

lemma Q_flip (s : ℂ) (y : I → Bool) : conj (Q s y) = Q (conj s) y := by
  simp only [Q,map_prod]
  exact prod_congr rfl fun i _ => by cases y i <;> simp

def turn (s : ℂ) : Option Bool → ℂ
  | none => 0
  | some true => s
  | some false => conj s

def factor (r : ℂ) : Option Bool → ℂ
  | none => 1
  | some true => r
  | some false => conj r

lemma factor_ne {r : ℂ} (hr : r ≠ 0) (i : Option Bool) : factor r i ≠ 0 := by
  rcases i with _|b
  · exact one_ne_zero
  cases b <;> simp [factor,hr]

def tap (r : ℂ) (a c : ℝ) (z : ℂ) : Option Bool → ℂ
  | none => 0
  | some b => factor r (some b) * (a*z*c)

lemma control (g : Angle I s κ) (hw : ∀ u, 0 ≤ w u) (hs : ∑ u, w u = 1)
    (y : Ω → J → I → Bool) (hc : ∀ j, |c j| ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ radius I)
    (j : J) (i : Option Bool) :
    (turn s i = 0 ∧ tap (avQ w y s j) (‖s‖^Fintype.card I) (c j) z i = 0) ∨
      (0 < (turn s i).re ∧ ‖turn s i‖ ≤ 1 ∧
      ‖tap (avQ w y s j) (‖s‖^Fintype.card I) (c j) z i‖ ≤
        ((turn s i).re/8)^Fintype.card I) := by
  rcases i with _|b
  · exact .inl ⟨rfl,rfl⟩
  right
  have h : 0 < s.re := by linarith only [g.pos,g.radial]
  have hb := (g.norm hw hs y j).2
  cases b
  · simpa only [tap,turn,factor,RCLike.norm_conj,Complex.conj_re] using
      And.intro h (And.intro g.small (g.room (v:=conj (avQ w y s j))
        ((RCLike.norm_conj _).le.trans hb) hz (hc j)))
  exact ⟨h,g.small,g.room hb hz (hc j)⟩

theorem tile_read {a : ℝ} {z : ℂ} {u : Ω} {j : J} (hr : avQ w y s j ≠ 0)
    (c : J → ℝ) (χ : Ω → J → ℝ) (i : Option Bool) :
    (tile w y χ c s u j).pick a z i = (factor (avQ w y s j) i)⁻¹ *
      (Q (turn s i) (y u j) + tap (avQ w y s j) a (c j) z i * (χ u j:ℂ)) := by
  rcases i with _|b
  · simp [turn,Cell.pick,factor,tap,Q]
  have he (r : ℂ) (hr : r ≠ 0) (P : ℂ) :
      r⁻¹ * P + a*z*((c j:ℂ) * (χ u j:ℂ)) =
        r⁻¹ * (P + r*(a*z*c j)*χ u j) := by
    field_simp
  cases b
  · simp only [turn,tap,tile,Cell.pick,Cell.read,Cell.flip,factor,map_mul,map_inv₀,
      Q_flip,Complex.ofReal_mul]
    exact he _ (map_ne_zero _ |>.mpr hr) _
  simp only [turn,tap,tile,Cell.pick,Cell.read,factor,Complex.ofReal_mul]
  exact he _ hr _

variable [Fintype J]

theorem free (g : Angle I s κ) (hw : ∀ u, 0 ≤ w u) (hs : ∑ u, w u = 1)
    (safe : Safe w y χ) (hc : ∀ j, |c j| ≤ 1) (i : J → Option Bool)
    (z : ℂ) (hz : z ∈ Metric.closedBall (0:ℂ) (radius I)) :
    F w (tile w y χ c s) (‖s‖ ^ Fintype.card I) i z ≠ 0 := by
  rw [Metric.mem_closedBall,dist_zero_right] at hz
  have hr (j : J) := g.ne hw hs y j
  have hk := safe (fun j => turn s (i j))
    (fun j => tap (avQ w y s j) (‖s‖^Fintype.card I) (c j) z (i j))
    (fun j => control g hw hs y hc hz j (i j))
  have hn : (∏ j, (factor (avQ w y s j) (i j))⁻¹) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (factor_ne (hr j) _)
  apply ne_of_eq_of_ne _ (mul_ne_zero hn hk)
  simp only [F,Read,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_left_comm]
  refine congrArg (fun d : ℂ => (w u:ℂ)*d) ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => tile_read (hr j) c χ (i j)

end FTOD.HalfPulse.Scalar
