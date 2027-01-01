import Conjectures.EdgePublic.GeoSobolevLogQuadrature.MoveLog

noncomputable section
namespace GSQ
namespace Move
open MeasureTheory Filter

variable {R W : ℝ} (m : Move R W)

lemma mul_ratio_right (p : ℂ) (a b : ℝ) :
    a * rho R p * b * m.ratio p = a * rho R (m.rev p) * b := by
  rw [mul_right_comm,mul_assoc a,mul_comm (rho R p),m.ratio_mul]

lemma ratio_prod_bdd {F : ℂ × ℂ → ℝ}
    (h : Integrable F (volume.prod volume)) :
    Integrable (fun z => F z * m.ratio z.2) (volume.prod volume) := by
  refine h.mul_bdd (c:=4) ?_ ?_
  · exact (m.ratio_meas.comp measurable_snd).aestronglyMeasurable
  · filter_upwards with z
    exact (Real.norm_of_nonneg (m.ratio_pos z.2).le).le.trans (m.ratio_le z.2)

lemma shifted_prod {K : ℂ → ℂ → ℝ} (hk : PairOK R K) :
    Integrable (fun z : ℂ × ℂ => K z.1 z.2 * rho R (m.rev z.2) * rho R z.1)
      (volume.prod volume) := by
  have hi := m.ratio_prod_bdd hk.prod
  exact hi.congr (ae_of_all _ fun z => m.mul_ratio_right z.2 (K z.1 z.2) (rho R z.1))

lemma pull_right {K : ℂ → ℂ → ℝ} (hk : PairOK R K) :
    PairOK R (fun p q => K p (m.tx q)) := by
  constructor
  · exact fun p => m.moved_int (f:=K p) (hk.row p)
  · exact fun q => hk.col (m.tx q)
  · have ht : MeasurePreserving (Prod.map (id : ℂ → ℂ) m.tx) (volume.prod volume)
        (volume.prod volume) := (MeasurePreserving.id _).prod m.tx_pres
    have ha := ht.integrable_comp_of_integrable (m.shifted_prod hk)
    refine ha.congr (ae_of_all _ fun z => ?_)
    change K z.1 (m.tx z.2) * rho R (m.rev (m.tx z.2)) * rho R z.1 =
      K z.1 (m.tx z.2) * rho R z.2 * rho R z.1
    rw [m.rev_tx]

lemma pulled_ok : PairOK R (fun p q => g (m.tx p) (m.tx q)) :=
  (m.pull_right (m.pull_right (g_ok m.hR)).swap).swap

lemma delta_ok : PairOK R (ellDelta m.η W m.y m.l) :=
  (g_ok m.hR).sub m.pulled_ok

lemma delta_symm (p q : ℂ) : ellDelta m.η W m.y m.l p q = ellDelta m.η W m.y m.l q p := by
  rw [ellDelta,ellDelta,norm_sub_rev p q,norm_sub_rev (ellMap m.η W m.y m.l p) (ellMap m.η W m.y m.l q)]

def E (p : ℂ) := ∫ q, g p q * m.e q

def ψ (p : ℂ) := m.E (m.tx p) - m.E p

lemma row_E (p : ℂ) :
    rowInt R (fun a b => g a (m.tx b)) p = ambient R p + m.E p := by
  exact (m.integral_move (f:=g p) ((g_ok m.hR).row p)).trans
    (congrArg (· + m.E p) (g_mean m.hR p))

lemma row_E_swap (p : ℂ) :
    rowInt R (fun a b => g b (m.tx a)) p = ambient R (m.tx p) := by
  simp only [rowInt,g_symm _ (m.tx p)]
  exact g_mean m.hR _

lemma E_int : Integrable (fun p => m.E p * rho R p) := by
  have h := (m.pull_right (g_ok m.hR)).rowInt
  simp only [m.row_E,add_mul] at h
  simpa only [Pi.sub_def,add_sub_cancel_left] using h.sub (ambient_int m.hR)

lemma E_mean : (∫ p, m.E p * rho R p) = ∫ p, ambient R p * m.e p := by
  have h := pair_swap_integral (m.pull_right (g_ok m.hR))
  simp only [m.row_E,m.row_E_swap,add_mul] at h
  rw [integral_add (ambient_int m.hR) m.E_int,
    m.integral_move (f:=ambient R) (ambient_int m.hR)] at h
  exact add_left_cancel h

lemma row_delta (p : ℂ) :
    rowInt R (ellDelta m.η W m.y m.l) p =
      ambient R p - (ambient R (m.tx p) + m.E (m.tx p)) := by
  change (∫ q, (g p q - g (m.tx p) (m.tx q)) * rho R q) = _
  simp only [sub_mul]
  rw [integral_sub ((g_ok m.hR).row p) (m.pulled_ok.row p)]
  exact congrArg₂ (· - ·) (g_mean m.hR p) (m.row_E (m.tx p))

lemma row_delta_v (p : ℂ) :
    rowInt R (ellDelta m.η W m.y m.l) p =
      R^2 * m.v p - m.E p - m.ψ p := by
  rw [m.row_delta,ambient,ambient,v,ψ]
  ring

lemma psi_int : Integrable (fun p => m.ψ p * rho R p) := by
  simpa only [ψ,sub_mul,Pi.sub_def] using (m.moved_int (f:=m.E) m.E_int).sub m.E_int

lemma row_delta_integral :
    (∫ p, rowInt R (ellDelta m.η W m.y m.l) p * rho R p) =
      -2 * (∫ p, ambient R p * m.e p) - ∫ p, m.ψ p * rho R p := by
  have hi := ambient_int m.hR
  have ha := m.moved_int (f:=ambient R) hi
  have hb := m.moved_int (f:=m.E) m.E_int
  have he : (∫ p, m.ψ p * rho R p) =
      (∫ p, m.E (m.tx p) * rho R p) - ∫ p, m.E p * rho R p := by
    simp only [ψ,sub_mul,integral_sub hb m.E_int]
  simp only [m.row_delta,sub_mul,add_mul]
  rw [integral_sub hi (ha.fun_add hb),integral_add ha hb,
    m.integral_move (f:=ambient R) hi,he,m.E_mean]
  ring

end Move

theorem ellDelta_ok {R W : ℝ} {η y : ℂ} {l : ℝ} (hR : 0 < R)
    (hW : 1 ≤ W) (hle : W ≤ R/8) (he : ‖η‖ ≤ 1/4) (hy : ‖y‖ ≤ R) (hl : 0 ≤ l) :
    PairOK R (ellDelta η W y l) :=
  (Move.mk η y l hR hW hle he hy hl).delta_ok

end GSQ
