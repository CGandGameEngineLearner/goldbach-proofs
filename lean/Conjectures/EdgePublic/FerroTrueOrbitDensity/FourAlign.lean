import Conjectures.EdgePublic.FerroTrueOrbitDensity.FourAxes
import Conjectures.EdgePublic.FerroTrueOrbitDensity.Tail

noncomputable section
namespace FTOD.Axis
open Matrix Finset NormedSpace Filter
open scoped Topology Matrix.Norms.L2Operator

variable {l : ℕ} {β h t m : ℝ} {B G : Finset (X l)}

lemma press_increment (l : ℕ) (hb : 0 < β) (h t : ℝ) :
    press β (h+t) l - press β h l ≤ t * (mean l β (h+t) (spinM (X l)) / (V l:ℝ)) := by
  have hmul : exp ((-t) • spinM (X l)) * tilted l β (h+t) = tilted l β h := by
    rw [tilted_factor, tilted_factor, ← Matrix.mul_assoc,
      ← Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _),
      ← add_smul, show -t + (h+t) = h by ring]
  have hp : 0 < trace (tilted l β (h+t)) := by rw [tilted_trace]; exact part_pos _ hb _
  have hu := trace_jensen (tilted_pos l β (h+t)) hp
    (show ((-t) • spinM (X l)).transpose = (-t) • spinM (X l) by
      rw [transpose_smul,Lee.spinM_symm])
  rw [hmul, tilted_trace, tilted_trace, Matrix.smul_mul, trace_smul,smul_eq_mul,mul_div_assoc] at hu
  have hw := Real.log_le_log (mul_pos (Real.exp_pos _) (part_pos _ hb _)) hu
  rw [Real.log_mul (Real.exp_pos _).ne' (part_pos _ hb _).ne',Real.log_exp] at hw
  rw [press,press,sub_sub_sub_cancel_right,← sub_div,← mul_div_assoc,mean]
  exact div_le_div_of_nonneg_right (by linarith only [hw]) (volume_pos _).le

lemma Tiling.magnetization (ht : Tiling B G) (β h : ℝ) :
    mean l β h (spinM (X l)) / (V l:ℝ) = mean l β h (az B) := by
  have hu := volume_pos l
  have hg : 0 < (G.card:ℝ) := pos_of_mul_pos_left (ht.size.trans_gt hu) ht.block_pos.le
  have hf (x : X l) : mean l β h (blockZ (slide B x)) = mean l β h (blockZ B) :=
    mean_conj β h x (blockZ_covariant _ _)
  have hv : mean l β h (spinM (X l)) = (G.card:ℝ)*mean l β h (blockZ B) := by
    rw [← ht.sumZ, show mean l β h (∑ x ∈ G, blockZ (slide B x)) =
      ∑ x ∈ G, mean l β h (blockZ (slide B x)) by
        unfold mean
        rw [Finset.sum_mul,trace_sum,Finset.sum_div]]
    rw [sum_congr rfl (fun x _ => hf x),sum_const,nsmul_eq_mul]
  rw [hv,az,mean_smul,←ht.size]
  have hp := ht.block_pos
  field_simp

lemma Tiling.long_lower (hg : Tiling B G) (hb : 0 < β) (ht : 0 < t) (x : ℝ) :
    secant l β t x ≤ x * mean l β (t*x) (az B) := by
  have he := press_increment l hb 0 (t*x)
  rw [zero_add, hg.magnetization, mul_assoc] at he
  rw [secant,div_le_iff₀ ht,mul_comm (x*_)]
  exact he

lemma pressure_lipschitz (l : ℕ) (hb : 0 < β) (h : ℝ) (ht : 0 ≤ t) :
    press β (h+t) l - press β h l ≤ t * (1/2) := by
  have hx := (le_abs_self _).trans
    ((mean_abs hb (az (univ : Finset (X l))) (h+t)).trans (az_norm _))
  rw [az,blockZ_univ,card_univ,volume_card,mean_smul,← div_eq_inv_mul] at hx
  exact (press_increment l hb h t).trans (mul_le_mul_of_nonneg_left hx ht)

/-- A tangent at the desired exponential scale avoids dividing by the
expectation of the square of the inserted observable. -/
lemma test_tangent (hb : 0 < β) (h c r : ℝ) {A P : SpinOp (X l)}
    (ha : A.transpose = A) (hp : P.transpose = P) :
    Real.exp (c*r) * (mean l β h (P^2) +
      c*(mean l β h (P*A*P) - r * mean l β h (P^2))) ≤
      mean l β h (P * exp (c • A) * P) := by
  let K := P * tilted l β h * P
  have hk : K.PosSemidef := by
    have he := (tilted_pos l β h).mul_mul_conjTranspose_same P
    rwa [conjTranspose_eq_transpose_of_trivial,hp] at he
  have he := trace_tangent hk
    (show (c • A + (-(c*r)) • (1 : SpinOp (X l))).transpose =
      c • A + (-(c*r)) • (1 : SpinOp (X l)) by
      rw [transpose_add,transpose_smul,transpose_smul,ha,transpose_one])
  rw [shifted_exp, add_mul, Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,
    trace_add,trace_smul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _)] at he
  have hf (D : SpinOp (X l)) : trace (D*K) = trace (P * D * P * tilted l β h) := by
    unfold K
    rw [← mul_assoc D,trace_mul_cycle,← mul_assoc (P*D)]
  have hi : trace K = trace (P^2 * tilted l β h) := by
    simpa only [one_mul,mul_one,sq] using hf 1
  rw [hf A,hf (exp (c • A)),hi] at he
  unfold mean
  rw [← mul_div_assoc, ← sub_div, ← mul_div_assoc, ← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_trans (le_of_eq (by ring)) he)
    (part_pos _ hb _).le

lemma upper_of_exp (hb : 0 < β) {h q ε c : ℝ} {A P : SpinOp (X l)}
    (ha : A.transpose = A) (hp : P.transpose = P)
    (hP : ‖P‖ ≤ 2) (hc : 0 < c) (hε : 0 < ε) (hec : 2 ≤ ε*c)
    (he : mean l β h (P * exp (c • A) * P) ≤ Real.exp (c*(q+ε/8))) :
    Upper l β h A P q ε := by
  have he' := (test_tangent hb h c (q+ε/8) ha hp).trans he
  have hu := (mul_le_mul_iff_right₀ (Real.exp_pos _)).mp (he'.trans_eq (mul_one _).symm)
  have hl := mean_sq hb hp h
  have hx : mean l β h (P^2) ≤ 4 := (le_abs_self _).trans ((mean_abs hb _ _).trans
    ((norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) hP 2).trans_eq (by norm_num))))
  unfold Upper
  apply le_of_mul_le_mul_left _ hc
  linarith only [hu,hec,hl,mul_le_mul_of_nonneg_left hx (mul_pos hε hc).le]

variable {s : Scale} {u : ℕ → ℝ} {x : ℝ} {P : ℝ → ℝ}

lemma long_limit_lower {G' : ∀ n, Finset (X (s.l n))} (hg : ∀ n, Tiling (s.block n) (G' n))
    (hb : 0 < β) (hs : Slope P m) (hu : ∀ n, 0 < u n)
    (hu0 : Tendsto u atTop (𝓝 0)) (hx : 0 < x) (ht : Tracks s β P u x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, m-ε ≤ mean (s.l n) β (u n*x) (az (s.block n)) := by
  have hh : x*(m-ε) < m*x := by nlinarith
  filter_upwards [(ht.limit hs hu hu0 hx).eventually (lt_mem_nhds hh)] with n hn
  exact le_of_mul_le_mul_left (hn.le.trans ((hg n).long_lower hb (hu n) x)) hx

def ExpCeiling (s : Scale) (β : ℝ) (u : ℕ → ℝ) (x q : ℝ)
    (A R : ∀ n, SpinOp (X (s.l n))) :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ᶠ n in atTop,
    mean (s.l n) β (u n*x) (R n * exp ((k*s.size n) • A n) * R n) ≤
      Real.exp (k*s.size n * (q+ε))

lemma ExpCeiling.upper {q ε : ℝ} {A R : ∀ n, SpinOp (X (s.l n))}
    (he : ExpCeiling s β u x q A R) (hb : 0 < β) (hε : 0 < ε)
    (ha : ∀ n, (A n).transpose = A n) (hr : ∀ n, (R n).transpose = R n)
    (hR : ∀ n, ‖R n‖ ≤ 2) :
    ∀ᶠ n in atTop, Upper (s.l n) β (u n*x) (A n) (R n) q ε := by
  obtain ⟨k,hk,hk'⟩ := he (ε/8) (by positivity)
  have hh := (s.size_grows.const_mul_atTop hk).const_mul_atTop hε
  filter_upwards [hk',hh.eventually (eventually_ge_atTop 2)] with n hn hne
  exact upper_of_exp hb (ha n) (hr n) (hR n) (mul_pos hk (s.pos n)) hε hne hn

structure ExpTests (s : Scale) (β m : ℝ) (u : ℕ → ℝ) (x : ℝ) : Prop where
  axial : ExpCeiling s β u x m (fun n => az (s.block n)) (fun n => 1 + az (s.block n))
  pos : ∀ d : ℝ, 0 < d → d ≤ 1 → ExpCeiling s β u x (m+d^2)
    (fun n => az (s.block n) + d • ax (s.block n)) (fun n => 1 + ax (s.block n))
  neg : ∀ d : ℝ, 0 < d → d ≤ 1 → ExpCeiling s β u x (m+d^2)
    (fun n => az (s.block n) - d • ax (s.block n)) (fun n => 1 - ax (s.block n))

lemma ExpTests.aligned {G' : ∀ n, Finset (X (s.l n))} (h : ExpTests s β m u x)
    (hg : ∀ n, Tiling (s.block n) (G' n))
    (hb : 0 < β) (hm : 0 ≤ m) (hm' : m ≤ 1/2) (hs : Slope P m) (hu : ∀ n, 0 < u n)
    (hu0 : Tendsto u atTop (𝓝 0)) (hx : 0 < x) (ht : Tracks s β P u x) :
    Aligned s β m u x := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min (by positivity : 0 < ε/12) zero_lt_one)
  obtain ⟨he,hd1⟩ := lt_min_iff.mp hd'
  have he' : 12*d < ε := by linarith
  have hd4 : 0 < d^4 := by positivity
  have hz := h.axial.upper hb hd4 (fun _ => az_sym _) (fun n => by
    rw [transpose_add,transpose_one,az_sym]) (fun n => by
    exact (norm_add_le _ _).trans (by linarith [az_norm (s.block n),norm_one (α := SpinOp (X (s.l n)))]))
  have hplus := (h.pos d hd hd1.le).upper hb hd4
    (fun n => by simp only [transpose_add,transpose_smul,ax_sym,az_sym])
    (fun n => by simp only [transpose_add,transpose_one,ax_sym])
    (fun n => (norm_add_le _ _).trans (by rw [norm_one]; linarith [ax_norm (s.block n)]))
  have hminus := (h.neg d hd hd1.le).upper hb hd4
    (fun n => by simp only [transpose_sub,transpose_smul,ax_sym,az_sym])
    (fun n => by simp only [transpose_sub,transpose_one,ax_sym])
    (fun n => (norm_sub_le _ _).trans (by rw [norm_one]; linarith [ax_norm (s.block n)]))
  have hsize := s.size_grows.inv_tendsto_atTop.eventually
    (gt_mem_nhds (show 0 < d^2 by positivity))
  filter_upwards [hsize, long_limit_lower hg hb hs hu hu0 hx ht hd4,hz,hplus,hminus] with
    n hn hlo h₁ h₂ h₃
  rw [Real.dist_eq]
  exact (aligned_estimate hb hm hm' hd hd1.le hn.le hlo h₁ h₂ h₃).trans_lt he'


private lemma tilt_square (l : ℕ) (β h : ℝ) :
    ∃ S : SpinOp (X l), S * S.transpose = tilted l β h := by
  let A := spinH l β + h • spinM (X l)
  have ha : A.transpose = A := by
    unfold A
    rw [transpose_add,transpose_smul,heat_symmetric,Lee.spinM_symm]
  refine ⟨exp ((1/2:ℝ) • A),?_⟩
  rw [← Matrix.exp_transpose,transpose_smul,ha,half_exp,one_smul]
  rfl

private lemma energy_trace (S U : SpinOp (X l)) :
    Pack.energy (U * S) = trace (U.transpose * U * (S * S.transpose)) := by
  rw [Pack.energy,transpose_mul,Matrix.mul_assoc,trace_mul_comm]
  simp only [Matrix.mul_assoc]

private lemma insert_trace {R D A S : SpinOp (X l)} (c : ℝ)
    (hr : R.transpose = R) (ha : A.transpose = A)
    (he : exp ((c/2) • A) * R = D * exp ((c/2) • A)) :
    trace (R * exp (c • A) * R * (S * S.transpose)) ≤
      ‖D‖^2 * trace (exp (c • A) * (S * S.transpose)) := by
  let E := exp ((c/2) • A)
  have ht : E.transpose = E := by unfold E; rw [← Matrix.exp_transpose,transpose_smul,ha]
  have hh : E * E = exp (c • A) := half_exp _ _
  have hl := Pack.energy_le (E*S) D
  change E * R = D * E at he
  rw [← Matrix.mul_assoc,← he,energy_trace,energy_trace,transpose_mul,ht,hr,
    Matrix.mul_assoc R E,← Matrix.mul_assoc E E,hh, ← Matrix.mul_assoc R (exp (c • A))] at hl
  exact hl

lemma dress_trace (hb : 0 < β) (h : ℝ) (hp : 0 < (B.card:ℝ)) (k : ℝ)
    {d r : ℝ} (hd : |d| ≤ 1) (hr : |r| ≤ 1) :
    mean l β h ((1+r • ax B) * exp ((k*(B.card:ℝ)) • (az B+d • ax B)) * (1+r • ax B)) ≤
      (1 + dressCost k)^2 * mean l β h (exp ((k*(B.card:ℝ)) • (az B+d • ax B))) := by
  obtain ⟨S,hS⟩ := tilt_square l β h
  let D := 1 + r • dress B k d
  let A := az B + d • ax B
  let R := 1 + r • ax B
  let c := k*(B.card:ℝ)
  have he : exp ((c/2) • A) * R = D * exp ((c/2) • A) := by
    unfold R D
    rw [mul_add,add_mul,mul_one,one_mul,Matrix.mul_smul,Matrix.smul_mul]
    exact congrArg (fun M => exp ((c/2) • A) + r • M) (dressed_identity B hp k d)
  have ht : ‖D‖ ≤ 1 + dressCost k := by
    refine (norm_add_le _ _).trans (add_le_add norm_one.le ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans (dress_bound _ _ hd)
  have ha : A.transpose = A := by unfold A; rw [transpose_add,transpose_smul,az_sym,ax_sym]
  have hv : R.transpose = R := by unfold R; rw [transpose_add,transpose_smul,transpose_one,ax_sym]
  have hw := insert_trace (S:=S) c hv ha he
  rw [hS] at hw
  have hn : 0 ≤ trace (exp (c • A) * tilted l β h) :=
    FSM.trace_psd_mul (symmetric_exp ha _) (tilted_pos _ _ _)
  rw [mean,mean,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hw.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) ht 2) hn)) (part_pos _ hb _).le

/-- A one-slot conjugation absorbs both insertions at constant cost. -/
lemma plain_to_dressed {d r q : ℝ} (hd : |d| ≤ 1) (hr : |r| ≤ 1) (hb : 0 < β)
    (he : ExpCeiling s β u x q (fun n => az (s.block n)+d • ax (s.block n)) (fun _ => 1)) :
    ExpCeiling s β u x q (fun n => az (s.block n)+d • ax (s.block n))
      (fun n => 1+r • ax (s.block n)) := by
  intro ε hε
  obtain ⟨k,hk,hk'⟩ := he (ε/2) (half_pos hε)
  have hw := (s.size_grows.const_mul_atTop hk).atTop_mul_const (half_pos hε)
  have hp : 0 < (1+dressCost k)^2 := by unfold dressCost; positivity
  refine ⟨k,hk,?_⟩
  filter_upwards [hk',hw.eventually (eventually_ge_atTop (Real.log ((1+dressCost k)^2)))]
    with n hn hl
  simp only [one_mul,mul_one] at hn
  refine (dress_trace hb (u n*x) (s.pos n) k hd hr).trans
    ((mul_le_mul_of_nonneg_left hn hp.le).trans ?_)
  rw [← Real.exp_log hp, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hl]

end FTOD.Axis
