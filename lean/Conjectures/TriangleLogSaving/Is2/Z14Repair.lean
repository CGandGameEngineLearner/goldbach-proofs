import Conjectures.TriangleLogSaving.Is2.Z13InkLog
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z35Agree
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z33CloudBound

section PartRepair
noncomputable section
namespace Extend
open Shape Quarter Finset PowerSeries
open scoped Classical
variable {K j : ℕ}
def purse (K j : ℕ) := basis K ^ j
lemma Strong.purse_pos (h : Strong K) (j : ℕ) : 0 < purse K j := pow_pos h.basis_pos _
namespace ArrayP
variable {a : ArrayP K} {ω : a.Toss}

lemma Calm.ratio_norm (h : a.Calm ω) (M : ℕ) (t : ℝ) :
    (1+|t|)^3 * pn M (1/basis K) t (a.ratio ω) ≤ 1/2 := by
  have hR := a.scale.toScale.ghuge
  have hr : 0 < gate K := by linarith
  have hs := seedBase_pos K
  have hp := a.scale.basis_pos
  have he : 1/basis K ≤ 1/seedBase K :=
    one_div_le_one_div_of_le hs (le_mul_of_one_le_right hs.le (one_le_pow₀ a.scale.gate_one))
  have ⟨ha,hb⟩ := h.pair M t
  have h1 := (pn_flat hs a.scale.gate_one M t (a.canvas ω)).trans
    (mul_le_mul_of_nonneg_left ha (by positivity))
  have h2 := (pn_mono (by positivity) he M t (a.reverseP ω)).trans hb
  have h3 : 0 < 1+|t| := by positivity
  apply le_of_mul_le_mul_left _ h3
  rw [←mul_assoc,←pow_succ',ratio,pn_neg]
  apply (mul_le_mul_of_nonneg_left (pn_mul (by positivity) ..) (by positivity)).trans
  rw [←mul_assoc]
  refine (mul_le_mul h1 h2 (pn_nn (by positivity) ..) (by positivity)).trans ?_
  calc
    _ = 59049 / gate K * (1+|t|) := by
      rw [mul_assoc,←sq,mul_pow,Real.sq_sqrt h3.le];ring
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by rw [div_le_iff₀ hr];linarith) h3.le

lemma Calm.correct_norm (h : a.Calm ω) (M : ℕ) (t : ℝ) :
    (1+|t|)^3 * pn M (1/basis K) t (a.repair ω) ≤ 1 := by
  have hp := a.scale.basis_pos
  have h1 := h.ratio_norm M t
  have h2 : 1 ≤ (1+|t|)^3 := one_le_pow₀ (by simp)
  have hh := (le_mul_of_one_le_left (pn_nn (by positivity : 0 ≤ 1/basis K) M t
    (a.ratio ω)) h2).trans h1
  exact (mul_le_mul_of_nonneg_left (pn_lg (by positivity) (a.ratio_zero ω) hh)
    (by positivity : 0 ≤ (1+|t|)^3)).trans (by linarith)

theorem Calm.correct_decay (h : a.Calm ω) (j : ℕ) (t : ℝ) :
    ‖PowerSeries.coeff j (a.repair ω) t‖ ≤ (basis K)^j / (1+|t|)^3 := by
  have hp := a.scale.basis_pos
  have hh := (mul_le_mul_of_nonneg_left
    (pn_coeff (by positivity : 0 ≤ 1/basis K) (a.repair ω) t le_rfl)
    (by positivity : 0 ≤ (1+|t|)^3)).trans (h.correct_norm j t)
  rw [div_pow,one_pow,one_div,←div_eq_inv_mul,←mul_div_assoc,div_le_iff₀ (by positivity),one_mul,mul_comm] at hh
  exact (le_div_iff₀ (by positivity)).mpr hh


lemma Calm.smooth (hc : a.Calm ω) (j : ℕ) :
    Smooth (ledge K j) (wall K j) (purse K j) (PowerSeries.coeff j (a.repair ω)) := by
  have hp := a.scale.basis_pos
  refine ⟨a.strip_repair ω j,(a.scale.purse_pos j).le,fun t =>
    (hc.correct_decay j t).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by simp) (by decide)))⟩
end ArrayP
end Extend
end
end PartRepair

section PartBeamEdge
noncomputable section
namespace Extend
open Shape Quarter Finset PowerSeries
open scoped Classical

def upperRate := (1:ℝ)/4+100*chip
structure Edge (m : ℕ) (f : Wave) : Prop where
  supp : Supp m (top m) f
  check : ∀ {b : Bool} {ε y F : ℝ} {ψ : Wave}, Reads b ε y m ψ → 0 ≤ ε → 0 ≤ F →
    y ≤ (m:ℝ)+F → ‖act f ψ‖ ≤ strength m F
  spec : ∀ t, ‖f t‖ ≤ 18*Real.exp (upperRate*m) * (1+|t|)^(2*dust)

namespace ArrayP
variable {K l n : ℕ} {a : ArrayP K} {ω : a.Toss}
structure Panel (a : ArrayP K) (ω : a.Toss) : Prop where
  env : Fit K
  test : a.Tested ω
  calm : a.Calm ω

lemma Panel.blend_spec (h : a.Panel ω) (l n : ℕ) (t : ℝ) :
    ‖a.blend ω l n t‖ ≤ 9*Real.exp (upperRate*age K (l+n)) * (1+|t|)^(2*dust) := by
  have hh := a.scale.toScale.ledge_hi (l+n)
  rw [ledge_add,top] at hh
  have hu : Real.exp (firstRate*ledge K l) * Real.exp (5*chip*ledge K n) ≤
      Real.exp (upperRate*age K (l+n)) := by
    rw [←Real.exp_add,Real.exp_le_exp,firstRate,upperRate,chip]
    unfold dust at hh
    linarith [a.scale.large n,Nat.cast_nonneg (α:=ℝ) (age K (l+n))]
  rw [blend,Pi.mul_apply,norm_mul]
  have he := h.calm.drawn l t
  apply (mul_le_mul he (frame_bound h.env.rh a.scale n t) (norm_nonneg _) ((norm_nonneg _).trans he)).trans
  rw [two_mul,Real.rpow_add (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num :
    (0:ℝ) ≤ 9)) (by positivity))
  exact le_of_eq (by ring)

lemma Panel.edge (h : a.Panel ω) (l n : ℕ) : Edge (age K (l+n)) (a.beam ω l n) := by
  refine ⟨a.beam_supp h.env ω l n,fun hv he hf hy => h.test.check h.env hv he hf hy,?_⟩
  intro t
  have hh : ‖a.beam ω l n t‖ ≤ ‖a.blend ω l n t‖*2 := by
    rcases Nat.eq_zero_or_pos l with hl|hl
    · subst l;rw [a.beam_zero];linarith [norm_nonneg (a.blend ω 0 n t)]
    rw [a.beam_pos ω hl,←mul_one_sub,Pi.mul_apply,norm_mul,
      Pi.sub_apply,Pi.one_apply]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
      (by rw [norm_one]; linarith [kernel_bound (gate K) l t])) (norm_nonneg _)
  exact (hh.trans (mul_le_mul_of_nonneg_right (h.blend_spec l n t) (by norm_num))).trans_eq (by ring)
end ArrayP
end Extend
end
end PartBeamEdge

section PartReindex
noncomputable section
namespace Extend.ArrayP
open Shape Finset PowerSeries
open scoped Classical
variable {K j i : ℕ} {P : PS}
def liftP (a : ArrayP K) : PS →ₐ[Wave] PS := expand (tick K) a.scale.toScale.pos.ne'
lemma lift_const (a : ArrayP K) (P : PS) : constantCoeff (a.liftP P) = constantCoeff P :=
  constantCoeff_expand .. 
lemma lift_read (a : ArrayP K) (P : PS) (j : ℕ) :
    PowerSeries.coeff (age K j) (a.liftP P) = PowerSeries.coeff j P := by
  rw [age,mul_comm];exact coeff_expand_mul ..
lemma lift_other (a : ArrayP K) (P : PS) (hn : ¬tick K ∣ i) :
    PowerSeries.coeff i (a.liftP P) = 0 := coeff_expand_of_not_dvd _ _ _ hn
lemma lift_mon (a : ArrayP K) (j : ℕ) (f : Wave) : a.liftP (mon j f) = mon (age K j) f := by
  rw [mon,map_mul,map_pow,liftP,expand_C,expand_X,←pow_mul,mon,age,mul_comm j]
lemma lift_mono (a : ArrayP K) (f : Wave) : a.liftP (mon 1 f) = mon (tick K) f := by
  rw [a.lift_mon,age,one_mul]
lemma lift_ex (a : ArrayP K) (hz : constantCoeff P = 0) : a.liftP (ex P) = ex (a.liftP P) :=
  expand_subst _ a.scale.toScale.pos.ne' (HasSubst.of_constantCoeff_zero' hz) _
lemma lift_lg (a : ArrayP K) (hz : constantCoeff P = 0) : a.liftP (lg P) = lg (a.liftP P) :=
  expand_subst _ a.scale.toScale.pos.ne' (HasSubst.of_constantCoeff_zero' hz) _

lemma lift_cover (a : ArrayP K) (hp : Strip (blockL K) (blockL K+4) P) :
    Covered (a.liftP P) := by
  intro n
  by_cases hn : tick K ∣ n
  · obtain ⟨j,hj⟩ := hn
    rw [hj,mul_comm,←show age K j = j*tick K from rfl,a.lift_read]
    have hh := a.scale.toScale.room j
    apply (hp j).mono
    · change _ ≤ ledge K j
      linarith [hh.1,Nat.cast_nonneg (α:=ℝ) j]
    · change wall K j ≤ _
      linarith [hh.2,Nat.cast_nonneg (α:=ℝ) j]
  rw [a.lift_other _ hn];exact (encl_zero ..).supp

lemma lift_same {M : ℕ} (a : ArrayP K) {P Q : PS} (he : Same M P Q) :
    Same M (a.liftP P) (a.liftP Q) := by
  intro n hn
  by_cases hd : tick K ∣ n
  · obtain ⟨j,hj⟩ := hd
    rw [hj,mul_comm,←show age K j = j*tick K from rfl,a.lift_read,a.lift_read]
    exact he j ((Nat.le_mul_of_pos_left _ a.scale.toScale.pos).trans (hj ▸ hn))
  rw [a.lift_other _ hd,a.lift_other _ hd]

lemma age_pos (a : ArrayP K) (hj : 0 < j) : 0 < age K j := Nat.mul_pos hj a.scale.toScale.pos
lemma age_ge (a : ArrayP K) (j : ℕ) : j ≤ age K j := Nat.le_mul_of_pos_right _ a.scale.toScale.pos

def front (a : ArrayP K) (ω : a.Toss) := a.filterP ω * formula K
def major (a : ArrayP K) (ω : a.Toss) : PS := a.liftP (a.front ω)
variable {a : ArrayP K} {ω : a.Toss}
lemma Panel.front_strip (h : a.Panel ω) :
    Strip (blockL K) (blockL K+4) (a.front ω) := by
  have he : Strip (blockL K) (blockL K+1) (formula K) := fun n => (frame_encl h.env n).supp
  rw [front,←a.repair_eq,←a.sketch_ex]
  exact ((((a.strip_sketch ω).ex (a.sketch_const ω)).mono le_rfl (by linarith)).mul
    ((a.strip_repair ω).ex (a.repair_zero ω))).mul (he.mono le_rfl (by linarith))
lemma Panel.major_cover (h : a.Panel ω) : Covered (a.major ω) := a.lift_cover h.front_strip
lemma major_const (a : ArrayP K) (ω : a.Toss) : constantCoeff (a.major ω) = 1 := by
  rw [major,a.lift_const,front,map_mul,filterP,map_sub,flat_const,sub_zero,a.canvas_const,
    formula_const,one_mul]
lemma major_read (a : ArrayP K) (ω : a.Toss) (j : ℕ) :
    PowerSeries.coeff (age K j) (a.major ω) = ∑ p ∈ antidiagonal j, a.beam ω p.1 p.2 := by
  rw [major,a.lift_read,front,coeff_mul];rfl

lemma principal (a : ArrayP K) (ω : a.Toss) (i : ℕ) (hi : PowerSeries.coeff i (a.major ω-1) ≠ 0) :
    ∃ j, 1 ≤ j ∧ i = age K j ∧ PowerSeries.coeff i (a.major ω-1) =
      ∑ p ∈ antidiagonal j, a.beam ω p.1 p.2 := by
  have hn : i ≠ 0 := fun he => hi (by rw [he,coeff_zero_eq_constantCoeff,map_sub,a.major_const,
    map_one,sub_self])
  have hh : PowerSeries.coeff i (a.major ω-1) = PowerSeries.coeff i (a.major ω) := by
    rw [map_sub,coeff_one,ite_eq_right hn,sub_zero]
  have hd : tick K ∣ i := Classical.byContradiction fun hd => hi (hh.trans (a.lift_other _ hd))
  obtain ⟨j,hj⟩ := hd
  have he : i = age K j := hj.trans (mul_comm ..)
  exact ⟨j,by by_contra h0;have : j = 0 := by omega
              rw [this,mul_zero] at hj;contradiction,he,by rw [hh,he,a.major_read]⟩


end Extend.ArrayP
end
end PartReindex

section PartEdgeTest
/- The frequency and direct estimates follow the BN05 argument. The
edge exponent is enlarged for the inhomogeneous centered product. -/
noncomputable section
namespace Extend
open Shape MeasureTheory Finset
open scoped Classical
variable {m n : ℕ} {S F y : ℝ} {b : Bool} {f ψ : Wave} {P : PS}
lemma Edge.freq_product (h : Edge m f) (q : Cloud P) (n : ℕ)
    (hS : 0 ≤ S) (hf : 0 ≤ F) (hy : y ≤ ↑(m+n:ℕ)+F) (b : Bool) (t : ℝ) :
    ‖(f*PowerSeries.coeff n P) t * sampleFreq b (↑(m+n:ℕ)) y (veil S) F t‖ ≤
      972*Real.exp (upperRate*m+sRate*n+2*F+feeExp*S)*weightT t := by
  rw [Pi.mul_apply,norm_mul,norm_mul]
  have he := mul_le_mul (h.spec t) (q.spec n t) (norm_nonneg _) (by positivity)
  refine (mul_le_mul he (veil_bound hS hf hy b t) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [←fade_weight,Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_add]
  ring

lemma Edge.freq_action (h : Edge m f) (q : Cloud P) (n : ℕ)
    (hS : 0 ≤ S) (hf : 0 ≤ F) (hy : y ≤ ↑(m+n:ℕ)+F) (b : Bool) :
    ‖act (f*PowerSeries.coeff n P) (sampleFreq b (↑(m+n:ℕ)) y (veil S) F)‖ ≤
      costT*Real.exp (upperRate*m+sRate*n+2*F+feeExp*S) := by
  apply (norm_integral_le_of_norm_le (weightT_int.const_mul _)
    (Filter.Eventually.of_forall (h.freq_product q n hS hf hy b))).trans
  rw [integral_const_mul,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold costT
  linarith [show 0 ≤ ∫ t, weightT t from integral_nonneg fun _ => (weightT_pos _).le]

lemma Edge.fused_supp (h : Edge m f) (q : Cloud P) (n : ℕ) :
    Supp ↑(m+n:ℕ) (top (m+n)) (f*PowerSeries.coeff n P) := by
  rw [top_add,Nat.cast_add];exact h.supp.mul (q.mass n).supp

lemma Edge.direct (h : Edge m f) (q : Cloud P) (n : ℕ)
    (hr : Reads b (veil S) y ↑(m+n:ℕ) ψ) (hf : 0 ≤ F) (hy : y ≤ ↑(m+n:ℕ)+F) (hs : 0 ≤ S) :
    ‖act (f*PowerSeries.coeff n P) ψ‖ ≤
      costT * Real.exp (leftRate*m+mRate*n+tailRate*F+feeExp*S) := by
  rw [mul_comm,act_assoc]
  obtain ⟨C,hc⟩ := h.supp
  calc
    _ ≤ 3*Real.exp (mRate*n)*strength m F := by
      apply (q.mass n).test _ (hc.integrable hr.int) _ (strength_pos _ _).le
      intro u hu hv
      rw [←act_assoc,mul_comm,act_assoc]
      rw [Nat.cast_add] at hy
      exact h.check (hr.displace (by rw [Nat.cast_add];linarith)) (veil_pos _).le hf (by linarith)
    _ = 30000 * Real.exp (leftRate*m+mRate*n+tailRate*F) := by
      rw [strength,Real.exp_add,Real.exp_add,Real.exp_add];ring
    _ ≤ _ := mul_le_mul costT_big
      (Real.exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg fee_pos.le hs)))
      (Real.exp_pos _).le costT_pos.le

lemma price_edged (m n : ℕ) (hf : 0 ≤ F) :
    min (leftRate*m+mRate*n+tailRate*F+feeExp*S)
      (upperRate*m+sRate*n+2*F+feeExp*S) ≤
    thetaA*(↑(m+n:ℕ)+F)+feeExp*S-drain*↑(m+n:ℕ) := by
  have ha := min_le_left (leftRate*m+mRate*n+tailRate*F+feeExp*S)
    (upperRate*m+sRate*n+2*F+feeExp*S)
  have hb := min_le_right (leftRate*m+mRate*n+tailRate*F+feeExp*S)
    (upperRate*m+sRate*n+2*F+feeExp*S)
  generalize min (leftRate*m+mRate*n+tailRate*F+feeExp*S)
    (upperRate*m+sRate*n+2*F+feeExp*S) = w at *
  unfold leftRate mRate tailRate chip fat at ha
  unfold upperRate sRate chip at hb
  rw [thetaA,drain,chip,Nat.cast_add]
  linarith only [ha,hb,hf,Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) n]

theorem Edge.fusion (h : Edge m f) (q : Cloud P) (n : ℕ)
    (hr : Reads b (veil S) y 0 ψ) (hs : 0 ≤ S) :
    ‖act (f*PowerSeries.coeff n P) ψ‖ ≤
      costT * unitCost y S * disc drain ^ (m+n) := by
  have hc := h.fused_supp q n
  have hl : (0:ℝ) ≤ ↑(m+n:ℕ) := by positivity
  rcases lt_or_ge y ↑(m+n:ℕ) with hy|hy
  · rw [hr.kill (veil_pos _).le hy hl hc,norm_zero]
    exact mul_nonneg (mul_pos costT_pos (unitCost_pos ..)).le (pow_nonneg (disc_pos _).le _)
  let F := y - ↑(m+n:ℕ)
  have hf : 0 ≤ F := sub_nonneg.mpr hy
  have he : y = ↑(m+n:ℕ)+F := by unfold F;ring
  have hd := h.direct q n (hr.lower hl) hf he.le hs
  have hv := h.freq_action q n hs hf he.le b
  rw [←(hr.lower hl).eq_action (sample_reads b (veil_pos S) (veil_one hs) he.le) hc] at hv
  have hz := price_edged (S:=S) m n hf
  rw [←he] at hz
  unfold unitCost disc
  rw [←Real.exp_nat_mul,mul_assoc,←Real.exp_add,mul_comm (↑(m+n:ℕ)) (-drain),neg_mul,←sub_eq_add_neg]
  rcases min_le_iff.mp hz with h1|h2
  · exact hd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) costT_pos.le)
  exact hv.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) costT_pos.le)
lemma Edge.fusion_sum (h : Edge m f) (q : Cloud P)
    (hr : Reads b (veil S) y 0 ψ) (hs : 0 ≤ S) (M : ℕ) :
    ‖act (f*clip M P) ψ‖ ≤ cloudCost * disc drain ^ m * unitCost y S := by
  rw [act_clip M h.supp q.covered hr.int]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum fun i _ => h.fusion q i hr hs).trans
  have hu := unitCost_pos y S
  have hc := costT_pos
  have hd := disc_pos drain
  simp only [pow_add,←mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (drain_sum drain_pos _)
    (by positivity)) (by positivity)).trans_eq ?_
  unfold cloudCost;ring

end Extend
end
end PartEdgeTest

section PartMainCost
noncomputable section
namespace Extend.ArrayP.Panel
open Shape Finset PowerSeries
open scoped Classical
variable {K : ℕ} {a : ArrayP K} {ω : a.Toss} {P : PS}
lemma incremental_row (h : a.Panel ω) (q : Cloud P)
    {S y : ℝ} {ψ : Wave} {b : Bool}
    (hr : Reads b (veil S) y 0 ψ) (hs : 0 ≤ S) (i M : ℕ) :
    ‖act (PowerSeries.coeff i (a.major ω-1)*clip M P) ψ‖ ≤
    if tick K ≤ i then ((i:ℝ)+1)*(cloudCost * disc drain ^ i * unitCost y S) else 0 := by
  have hc := cloudCost_pos
  have hd := disc_pos drain
  have hu := unitCost_pos y S
  by_cases hi : PowerSeries.coeff i (a.major ω-1) = 0
  · rw [hi,zero_mul,show act 0 ψ = 0 by simp [act],norm_zero]
    split <;> positivity
  obtain ⟨j,hj,rfl,he⟩ := a.principal ω _ hi
  have ht : tick K ≤ age K j := Nat.le_mul_of_pos_left _ hj
  rw [ite_eq_left ht,he,sum_mul,act_sum _ _ (fun p _ =>
    ⟨_,_,(a.beam_supp h.env ω p.1 p.2).mul (q.covered.clip M)⟩) hr.int]
  apply (norm_sum_le ..).trans
  have hb (p : ℕ × ℕ) (hp : p ∈ antidiagonal j) :
      ‖act (a.beam ω p.1 p.2 * clip M P) ψ‖ ≤ cloudCost * disc drain ^ age K j * unitCost y S := by
    have hh := h.edge p.1 p.2
    rw [HasAntidiagonal.mem_antidiagonal.mp hp] at hh
    exact hh.fusion_sum q hr hs M
  apply (sum_le_sum hb).trans
  rw [sum_const,nsmul_eq_mul,Finset.Nat.card_antidiagonal,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (by gcongr;exact a.age_ge j) (by positivity)

theorem increment (h : a.Panel ω) (q : Cloud P) :
    Accurate (callCost (tick K)) ((a.major ω-1)*P) where
  nn := (callCost_pos _).le
  covered := (h.major_cover.sub Covered.one).mul q.covered
  bound := by
    intro S y b ψ hr hs M
    rw [probePS_mul M (h.major_cover.sub Covered.one) q.covered hr.int]
    exact (norm_sum_le ..).trans ((sum_le_sum fun i _ =>
      h.incremental_row q hr hs i (M-i)).trans (stage_summation ..))

lemma main_count (h : a.Panel ω) (hs : callCost (tick K) ≤ 2) (hc : Cloud P) :
    Accurate firstCost (a.major ω * P) := by
  rw [show a.major ω * P = P + (a.major ω - 1)*P by ring]
  exact (hc.accurate.add (h.increment hc)).mono (add_le_add le_rfl hs)
end Extend.ArrayP.Panel
end
end PartMainCost

section PartFunds
noncomputable section
namespace Extend
open Shape Quarter Finset PowerSeries
open scoped Classical
variable {K j : ℕ}
lemma Strong.purse_le (h : Strong K) (hj : 1 ≤ j) :
    purse K j * tax ≤ Real.exp ((1/4+fat/10)*(age K j:ℝ)) := by
  apply (mul_le_mul_of_nonneg_left (h.toScale.qabsorbs hj h.pay) (h.purse_pos j).le).trans
  rw [purse,basis,seedBase,h.toScale.gex,←Real.exp_nat_mul _ 5,←Real.exp_add,←Real.exp_nat_mul,
    ←Real.exp_add,Real.exp_le_exp]
  have hh : (j:ℝ)*(firstRate*blockL K+↑(5:ℕ)*(rho*blockL K)) =
      (firstRate+5*rho)*ledge K j := by unfold ledge;push_cast;ring
  rw [hh]
  have ht := h.toScale.ledge_hi j
  unfold top dust at ht
  unfold firstRate chip dust rho fat
  linarith [Nat.cast_nonneg (α:=ℝ) (age K j)]
lemma Strong.toll_le (h : Strong K) (hj : 1 ≤ j) :
    toll (ledge K j) (16*j) (purse K j) ≤ Real.exp (-(age K j:ℝ)/5) := by
  have hn := normal_pos
  have hf := fare_pos
  have ht := tax_pos
  have h0 := h.purse_pos j
  unfold toll
  apply (mul_le_mul (mul_le_mul
    (mul_le_mul (h.toScale.qabsorbs hj h.toScale.shape) (h.toScale.count_slots hj) (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_right (h.toScale.qabsorbs hj h.toScale.fee) (by positivity))
    (by positivity) (by positivity)) (h.purse_le hj) (by positivity) (by positivity)).trans
  simp only [←Real.exp_add,Real.exp_le_exp]
  have hh := (h.toScale.room j).1
  unfold dust fat
  linarith [h.toScale.age_huge hj,Nat.cast_nonneg (α:=ℝ) j]

lemma Strong.room_growth (hh : Strong K) (hj : 1 ≤ j) :
    (wall K j - ledge K j)*(purse K j * tax) ≤ packetMass (age K j) := by
  have hu : wall K j - ledge K j ≤ Real.exp (dust * ledge K j) := by
    apply le_trans _ (hh.toScale.count_slots hj)
    rw [wall_eq];push_cast;linarith [Nat.cast_nonneg (α:=ℝ) j]
  apply (mul_le_mul hu (hh.purse_le hj) (mul_pos (hh.purse_pos j) tax_pos).le
    (Real.exp_pos _).le).trans
  rw [packetMass,←Real.exp_add,Real.exp_le_exp]
  have he := hh.toScale.ledge_hi j
  unfold top dust at he
  unfold dust fat
  linarith [Nat.cast_nonneg (α:=ℝ) (age K j)]


namespace ArrayP
variable {a : ArrayP K} {ω : a.Toss}
lemma Calm.repair_encl (h : a.Calm ω) (hj : 1 ≤ j) :
    Encl (age K j) (top (age K j)) (packetMass (age K j)) (PowerSeries.coeff j (a.repair ω)) := by
  have hh := a.scale.toScale.range hj
  exact ((h.smooth j).encl (ledge_le_wall ..)).mono (by linarith [hh.2.1]) (by linarith [hh.2.2])
    (a.scale.room_growth hj)
end ArrayP
end Extend
end
end PartFunds
