import Conjectures.EdgePublic.FerroPressureDifferentiability.Response
import Conjectures.EdgePublic.FerroPressureDifferentiability.MeasurePressure
import Conjectures.EdgePublic.FerroPressureDifferentiability.MeasureResult
import Conjectures.EdgePublic.FerroPressureDifferentiability.ScalarPair
import Conjectures.EdgePublic.FerroPressureDifferentiability.StableResult

noncomputable section
namespace FTOD.Press

private theorem face_bound {l : ℕ} {J : Type} (e : Pairs l J)
    {m : ℝ} (hm : |m| ≤ 1/2) (b : Bool) (u : Col l) (j : J) :
    |face e m b u j| ≤ 1 := by
  apply (abs_sub _ _).trans
  rw [spinValue_abs]
  linarith only [hm]

theorem pulse_bound {β : ℝ} (hb : 0 < β) : PulseControl β 1000000000 := by
  intro l hl t α x ht hta ha hx hxr
  apply pressure_pair hl hb t (t*α^2*x) (1000000000*(α+x^2)*t*α^2)
    (by have := ht.trans_le hta; positivity)
  intro J inst e
  obtain ⟨m,hm,hmg⟩ := diag_moment e hb ht
  obtain ⟨Ω,I,w,y,χ,hw,hw1,hχ,hp,hr,hs⟩ := measurement e hb ht m
  rw [← hs,← hs]
  apply cost_pair w (fun u => face e m false (y u)) (fun u => face e m true (y u)) χ
    hw hw1 (fun u => face_bound e hm false (y u)) (fun u => face_bound e hm true (y u)) hχ
    ht hta ha hx hxr
  · intro c hc d hd hd'
    exact (hp (fun g => Real.exp (d * ∑ j, c j * g j))).le.trans (hmg c hc d hd hd')
  · intro ι z hz
    rw [hr]
    exact reading_ne e hb ht (ht.trans_le hta) ha hm ι z hz

end FTOD.Press
