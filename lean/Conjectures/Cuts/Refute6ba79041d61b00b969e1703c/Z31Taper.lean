import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z30Reads

section PartTaper
noncomputable section
namespace Shape
open Quarter MeasureTheory Set Complex
open scoped Classical
variable {a c ε : ℝ}

lemma boxInt_cont (a c : ℝ) : Continuous (boxInt a c) := by
  refine continuous_of_dominated (bound:=fun _ => (1:ℝ))
    (fun t => (atom_cont (-t)).aestronglyMeasurable)
    (fun t => Filter.Eventually.of_forall fun u => (atom_norm ..).le)
    (by simp) (Filter.Eventually.of_forall fun u => ?_)
  unfold atom osc;fun_prop

lemma boxInt_le (ha : a ≤ c) (t : ℝ) : ‖boxInt a c t‖ ≤ c-a := by
  apply (norm_integral_le_integral_norm ..).trans
  simp [atom_norm, Real.volume_real_Ioc,sub_nonneg.mpr ha]

lemma boxInt_diff (ha : a ≤ c) (t : ℝ) :
    boxInt a c t * ((↑(-t):ℂ)*I) = atom (-t) c - atom (-t) a := by
  have hd (u : ℝ) : HasDerivAt (atom (-t)) (atom (-t) u * ((↑(-t):ℂ)*I)) u := by
    have he : atom (-t) = fun v : ℝ => Complex.exp ((↑(-t):ℂ)*I*v) := by
      ext v : 1;unfold atom osc;congr 1;push_cast;ring
    rw [he]
    simpa using (ofRealCLM.hasDerivAt (x:=u) |>.const_mul ((↑(-t):ℂ)*I)).cexp
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=c)
    (f:=atom (-t)) (f':=fun u : ℝ => atom (-t) u * ((↑(-t):ℂ)*I))
    (fun u _ => hd u)
    (((atom_cont _).mul continuous_const).intervalIntegrable ..)
  rw [intervalIntegral.integral_of_le ha,integral_mul_const] at he
  exact he

lemma boxInt_decay (ha : a ≤ c) (t : ℝ) :
    ‖boxInt a c t‖ ≤ (2+(c-a))/(1+|t|) := by
  have hh := norm_sub_le (atom (-t) c) (atom (-t) a)
  rw [←boxInt_diff ha,norm_mul,norm_mul,norm_real,Real.norm_eq_abs,abs_neg,norm_I,mul_one,
    atom_norm,atom_norm] at hh
  rw [le_div_iff₀ (by positivity)]
  linarith [boxInt_le ha t]

def feeExp := 4*dust
def fade (t : ℝ) := (1+|t|)^(-(1+feeExp))
def weightT (t : ℝ) := (1+|t|)^(-(1+dust))
lemma fee_pos : 0 < feeExp := mul_pos (by norm_num) dust_pos
lemma fee_le : feeExp ≤ 1 := by norm_num [feeExp,dust]
lemma fade_int : Integrable fade := by
  have he : Integrable (fun t : ℝ => (1 + ‖t‖)^(-(1+feeExp))) :=
    integrable_one_add_norm (by simp [fee_pos])
  unfold fade;simpa only [Real.norm_eq_abs] using he
lemma weightT_int : Integrable weightT := by
  have he : Integrable (fun t : ℝ => (1 + ‖t‖)^(-(1+dust))) :=
    integrable_one_add_norm (by simp [dust_pos])
  unfold weightT;simpa only [Real.norm_eq_abs] using he

lemma box_small (he : 0 < ε) (he1 : ε ≤ 1) (t : ℝ) :
    ‖box ε t‖ ≤ 3*(1/ε)^feeExp * (1+|t|)^(-feeExp) := by
  have hb := box_bound ε t
  have h1 : ‖box ε t‖ ≤ 3*(1/ε)/(1+|t|) := by
    rw [le_div_iff₀ (by positivity),←mul_div_assoc,mul_one,le_div_iff₀ he]
    linarith only [box_decay ε t he.le,mul_le_mul_of_nonneg_right hb he.le,he1]
  have hu : ‖box ε t‖ ≤ ‖box ε t‖^feeExp := by
    rcases (norm_nonneg (box ε t)).eq_or_lt with h|h
    · rw [←h];positivity
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h hb fee_le
  apply (hu.trans (Real.rpow_le_rpow (norm_nonneg _) h1 fee_pos.le)).trans
  rw [Real.div_rpow (by positivity) (by positivity),Real.mul_rpow (by norm_num) (by positivity),
    Real.rpow_neg (by positivity : 0 ≤ 1+|t|),←div_eq_mul_inv]
  have h3 : (3:ℝ)^feeExp ≤ 3 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) fee_le
  gcongr

lemma rectangle_cont (a c ε : ℝ) : Continuous (rectangle a c ε) :=
  (continuous_const.mul (boxInt_cont a c)).mul (box_cont ε)
lemma rectangle_le (ha : a ≤ c) (he : 0 < ε) (he1 : ε ≤ 1) (t : ℝ) :
    ‖rectangle a c ε t‖ ≤ (2+(c-a))*3*(1/ε)^feeExp * fade t := by
  rw [rectangle,Pi.mul_apply,Pi.mul_apply,norm_mul,norm_mul,val,norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr tau_pos)]
  have hu := (mul_le_of_le_one_left (norm_nonneg _) tau_inv_small).trans (boxInt_decay ha t)
  apply (mul_le_mul hu (box_small he he1 t) (norm_nonneg _) ((mul_nonneg (inv_pos.mpr tau_pos).le (norm_nonneg _)).trans hu)).trans_eq
  rw [fade,neg_add,Real.rpow_add (by positivity),Real.rpow_neg_one];ring
lemma rectangle_int (ha : a ≤ c) (he : 0 < ε) (he1 : ε ≤ 1) : Integrable (rectangle a c ε) :=
  (fade_int.const_mul _).mono' (rectangle_cont ..).aestronglyMeasurable
    (Filter.Eventually.of_forall (rectangle_le ha he he1))
end Shape
end
end PartTaper

section PartSoftStep
noncomputable section
namespace Shape
open Quarter MeasureTheory Set Complex
open scoped Classical FourierTransform
variable {a c ε y F : ℝ}

lemma rectangle_F (ha : a ≤ c) (ε s : ℝ) :
    𝓕 (flatStep a c ε) s = (tau:ℂ) * rectangle a c ε (tau*s) := by
  rw [fourier_act,flatStep_transform ha,rectangle,Pi.mul_apply,Pi.mul_apply,val,
    ←mul_assoc,←mul_assoc,←ofReal_mul,mul_inv_cancel₀ tau_pos.ne',ofReal_one,one_mul]

lemma rectangle_val (ha : a ≤ c) (he : 0 < ε) (he1 : ε ≤ 1) (x : ℝ) :
    act (atom x) (rectangle a c ε) = flatStep a c ε x := by
  have hi : Integrable (𝓕 (flatStep a c ε)) := by
    rw [funext (rectangle_F ha ε)]
    exact ((integrable_comp_smul_iff volume _ tau_pos.ne').mpr
      (rectangle_int ha he he1)).const_mul _
  have hh := congrFun ((flatStep_cont he a c).fourierInv_fourier_eq (flatStep_int he ha) hi) x
  rw [Real.fourierInv_eq_fourier_neg,fourier_act] at hh
  have hu : act (𝓕 (flatStep a c ε)) (atom (-(tau * -x))) =
      ∫ s : ℝ, (tau:ℂ)*(atom x (tau*s)*rectangle a c ε (tau*s)) := by
    unfold act;congr 1;ext s : 1
    rw [rectangle_F ha,show atom (-(tau * -x)) s = atom x (tau*s) by
      unfold atom osc;congr 3;ring]
    ring
  rw [hu,integral_const_mul,Measure.integral_comp_mul_left
      (fun t => atom x t*rectangle a c ε t),abs_of_pos (inv_pos.mpr tau_pos),
    Complex.real_smul,←mul_assoc,←ofReal_mul,mul_inv_cancel₀ tau_pos.ne',ofReal_one,one_mul] at hh
  exact hh

lemma soft_before (he : 0 < ε) (hy : y ≤ 0) : soft true ε y = 0 := by
  rw [soft_formula he,max_eq_right ((min_le_right ..).trans (div_nonpos_of_nonpos_of_nonneg hy he.le))]

def stair (a y ε : ℝ) : Wave := if a ≤ y then rectangle a y ε else 0
lemma stair_reads (a y : ℝ) (he : 0 < ε) (he1 : ε ≤ 1) : Reads true ε y a (stair a y ε) := by
  unfold stair;split
  · rename_i h
    refine ⟨rectangle_int h he he1,fun x hx => ?_⟩
    rw [rectangle_val h he he1,flatStep,soft_before he (sub_nonpos.mpr hx),sub_zero]
  · rename_i h
    refine ⟨by simp,fun x hx => ?_⟩
    rw [soft_before he (by linarith : y-x ≤ 0)]
    simp [act]

def expense (ε F : ℝ) := (2+F)*3*(1/ε)^feeExp
lemma expense_nn (ε : ℝ) (hf : 0 ≤ F) (he : 0 ≤ ε) : 0 ≤ expense ε F := by unfold expense;positivity
lemma fade_pos (t : ℝ) : 0 < fade t := by unfold fade;positivity
lemma stair_le (he : 0 < ε) (he1 : ε ≤ 1) (hf : 0 ≤ F) (hy : y ≤ a+F) (t : ℝ) :
    ‖stair a y ε t‖ ≤ expense ε F * fade t := by
  have ht := fade_pos t
  rw [stair];split
  · rename_i h
    refine (rectangle_le h he he1 t).trans ?_
    unfold expense;gcongr;linarith
  · rw [Pi.zero_apply,norm_zero]
    exact mul_nonneg (expense_nn _ hf he.le) ht.le
end Shape
end
end PartSoftStep

section PartReading
noncomputable section
namespace Shape
open Quarter MeasureTheory Complex Finset
open scoped Classical
variable {a ε y F : ℝ} {n : ℕ}

lemma count_tiles (hy : y ≤ F) :
    (⌊Real.exp y⌋₊:ℝ) = ∑ d ∈ Icc 1 ⌊Real.exp F⌋₊, readout true (Real.exp (y-Real.log d)) := by
  have he : (Icc 1 ⌊Real.exp F⌋₊).filter (fun d : ℕ => 0 ≤ y-Real.log d) = Icc 1 ⌊Real.exp y⌋₊ := by
    ext d
    simp only [mem_filter,mem_Icc]
    by_cases hd : 1 ≤ d
    · have hh : (0:ℝ) < d := by exact_mod_cast hd
      rw [and_iff_right hd,and_iff_right hd,Nat.le_floor_iff (Real.exp_pos _).le,
        sub_nonneg,Real.log_le_iff_le_exp hh,Nat.le_floor_iff (Real.exp_pos _).le]
      exact and_iff_right_of_imp fun h => h.trans (Real.exp_le_exp.mpr hy)
    · simp [hd]
  simp_rw [first_read,←sum_filter,he]
  simp

def floorFreq (a y ε F : ℝ) : Wave :=
  ∑ d ∈ Icc 1 ⌊Real.exp F⌋₊, stair a (y-Real.log d) ε
def sampleFreq (b : Bool) (a y ε F : ℝ) : Wave :=
  if b then stair a y ε else floorFreq a y ε F - val 2 * floorFreq a (y-Real.log 2) ε F

lemma floorFreq_int (a y F : ℝ) (he : 0 < ε) (he1 : ε ≤ 1) :
    Integrable (floorFreq a y ε F) := by
  unfold floorFreq
  exact integrable_finsetSum' _ fun i _ => (stair_reads _ _ he he1).int

lemma floorFreq_le (he : 0 < ε) (he1 : ε ≤ 1) (hf : 0 ≤ F) (hy : y ≤ a+F) (t : ℝ) :
    ‖floorFreq a y ε F t‖ ≤ Real.exp F * (expense ε F * fade t) := by
  rw [floorFreq,wave_sum]
  refine (norm_sum_le ..).trans ((sum_le_sum fun (d : ℕ) _ =>
    stair_le he he1 hf (show y - Real.log d ≤ a+F by linarith [Real.log_natCast_nonneg d]) t).trans ?_)
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos _).le)
    (mul_nonneg (expense_nn _ hf he.le) (fade_pos _).le)

lemma freq_digit (hy : y ≤ F) :
    digit (Real.exp y) = ∑ d ∈ Icc 1 ⌊Real.exp F⌋₊, (readout true (Real.exp (y-Real.log d)) -
      2*readout true (Real.exp (y-Real.log 2-Real.log d))) := by
  have hh : y - Real.log 2 ≤ F := by linarith [Real.log_two_gt_d9]
  rw [digit,show Real.exp y/2 = Real.exp (y-Real.log 2) by
    rw [Real.exp_sub,Real.exp_log (by norm_num)],count_tiles hy,count_tiles hh,
    mul_sum,←sum_sub_distrib]

lemma soft_digit (he : 0 < ε) (hy : y ≤ F) :
    soft false ε y = ∑ d ∈ Icc 1 ⌊Real.exp F⌋₊, (soft true ε (y-Real.log d) -
      2*soft true ε (y-Real.log 2-Real.log d)) := by
  let A := fun (d : ℕ) (s : ℝ) => readout true (Real.exp (y-Real.log d-ε*s)) -
    2*readout true (Real.exp (y-Real.log 2-Real.log d-ε*s))
  have hi (d : ℕ) : IntegrableOn (A d) (Set.Ioc (0:ℝ) 1) :=
    (soft_int ..).sub ((soft_int ..).const_mul 2)
  calc
    _ = ∫ s in Set.Ioc (0:ℝ) 1, ∑ d ∈ Icc 1 ⌊Real.exp F⌋₊, A d s := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      have hu : y-ε*s ≤ F := by linarith [mul_nonneg he.le hs.1.le]
      change digit (Real.exp (y-ε*s)) = _
      rw [freq_digit hu]
      refine sum_congr rfl fun d _ => ?_
      rw [show y-ε*s-Real.log d = y-Real.log d-ε*s by ring,
        show y-ε*s-Real.log 2-Real.log d = y-Real.log 2-Real.log d-ε*s by ring]
    _ = _ := by
      rw [integral_finsetSum _ (fun d _ => hi d)]
      refine sum_congr rfl fun d _ => ?_
      unfold A soft
      rw [integral_sub (soft_int ..) ((soft_int ..).const_mul 2),integral_const_mul]

lemma floorFreq_act (he : 0 < ε) (he1 : ε ≤ 1) (F y : ℝ) {x : ℝ} (hx : a ≤ x) :
    act (atom x) (floorFreq a y ε F) = ∑ d ∈ Icc 1 ⌊Real.exp F⌋₊,
      ↑(soft true ε (y-x-Real.log d)) := by
  unfold act floorFreq
  simp only [wave_sum,mul_sum]
  rw [integral_finsetSum _ (by
    intro d hd
    exact (encl_atom x).integrable (stair_reads a (y-Real.log d) he he1).int)]
  refine sum_congr rfl fun d _ => ?_
  rw [show y-x-Real.log d = y-Real.log d-x by ring]
  exact (stair_reads _ _ he he1).match_at _ hx

lemma sample_reads (b : Bool) (he : 0 < ε) (he1 : ε ≤ 1) (hy : y ≤ a+F) :
    Reads b ε y a (sampleFreq b a y ε F) := by
  cases b
  · change Reads false ε y a (floorFreq a y ε F - val 2 * floorFreq a (y-Real.log 2) ε F)
    have hi := floorFreq_int a y F he he1
    have hj := (encl_val 2).integrable (floorFreq_int a (y-Real.log 2) F he he1)
    refine ⟨hi.sub hj,fun x hx => ?_⟩
    have hd (g z : Wave) (hg : Integrable g) (hz : Integrable z) :
        act (atom x) (g-z) = act (atom x) g - act (atom x) z := by
      simp only [act,Pi.sub_apply,mul_sub]
      exact integral_sub ((encl_atom _).integrable hg) ((encl_atom _).integrable hz)
    rw [hd _ _ hi hj,←act_assoc,mul_comm (atom x),act_val,
      floorFreq_act he he1 _ _ hx,floorFreq_act he he1 _ _ hx,
      soft_digit he (by linarith : y-x ≤ F),ofReal_sum,mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun d _ => by rw [ofReal_sub,ofReal_mul,show y-Real.log 2-x = y-x-Real.log 2 by ring]
  · exact stair_reads a y he he1

lemma sample_le (b : Bool) (he : 0 < ε) (he1 : ε ≤ 1) (hf : 0 ≤ F) (hy : y ≤ a+F) (t : ℝ) :
    ‖sampleFreq b a y ε F t‖ ≤ 3*Real.exp F * (expense ε F * fade t) := by
  have hp := mul_nonneg (expense_nn _ hf he.le) (fade_pos t).le
  rw [sampleFreq];split
  · exact (stair_le he he1 hf hy t).trans (le_mul_of_one_le_left hp
      (one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp_iff.mpr hf)))
  rw [Pi.sub_apply,Pi.mul_apply,val]
  apply (norm_sub_le ..).trans
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (add_le_add (floorFreq_le he he1 hf hy t) (mul_le_mul_of_nonneg_left
    (floorFreq_le he he1 hf (by linarith [Real.log_two_gt_d9] : y-Real.log 2 ≤ a+F) t)
      (by norm_num))).trans_eq (by ring)
end Shape
end
end PartReading

section PartFrequencyTest
noncomputable section
namespace Shape
open Quarter MeasureTheory
open scoped Classical
variable {m n : ℕ} {S a F y : ℝ} {b : Bool} {f g ψ φ : Wave} {P : PS}

def veil (S : ℝ) := Real.exp (-S)
lemma veil_pos (S : ℝ) : 0 < veil S := Real.exp_pos _
lemma veil_one (hS : 0 ≤ S) : veil S ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
lemma veil_bound (hS : 0 ≤ S) (hf : 0 ≤ F) (hy : y ≤ a+F) (b : Bool) (t : ℝ) :
    ‖sampleFreq b a y (veil S) F t‖ ≤
      18*Real.exp (2*F+feeExp*S) * fade t := by
  apply (sample_le b (veil_pos S) (veil_one hS) hf hy t).trans
  have he : (1/veil S)^feeExp = Real.exp (feeExp*S) := by
    rw [veil,Real.exp_neg,one_div,inv_inv,Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp,mul_comm]
  rw [expense,he,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (fade_pos _).le
  have hh : 2+F ≤ 2*Real.exp F := by linarith [Real.add_one_le_exp F]
  calc
    _ ≤ 3*Real.exp F * (2*Real.exp F*3*Real.exp (feeExp*S)) := by gcongr
    _ = _ := by rw [two_mul F,Real.exp_add,Real.exp_add];ring

def costT := 31000 + 1000*(∫ t, weightT t)
lemma weightT_pos (t : ℝ) : 0 < weightT t := by unfold weightT;positivity
lemma costT_big : 30000 ≤ costT := by
  unfold costT
  linarith [show 0 ≤ ∫ t, weightT t from integral_nonneg fun _ => (weightT_pos _).le]
lemma costT_pos : 0 < costT := by linarith [costT_big]

lemma fade_weight (t : ℝ) :
    (1+|t|)^(2*dust) * (1+|t|)^dust * fade t = weightT t := by
  rw [fade,weightT,←Real.rpow_add (by positivity),←Real.rpow_add (by positivity),feeExp]
  congr 1;ring

lemma Head.freq_product (h : Head m f) (q : Cloud P) (n : ℕ)
    (hS : 0 ≤ S) (hf : 0 ≤ F) (hy : y ≤ ↑(m+n:ℕ)+F) (b : Bool) (t : ℝ) :
    ‖(f*PowerSeries.coeff n P) t * sampleFreq b (↑(m+n:ℕ)) y (veil S) F t‖ ≤
      972*Real.exp (edgeRate*m+sRate*n+2*F+feeExp*S)*weightT t := by
  rw [Pi.mul_apply,norm_mul,norm_mul]
  have he := mul_le_mul (h.spec t) (q.spec n t) (norm_nonneg _) (by positivity)
  refine (mul_le_mul he (veil_bound hS hf hy b t) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [←fade_weight,Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_add]
  ring

lemma Head.freq_action (h : Head m f) (q : Cloud P) (n : ℕ)
    (hS : 0 ≤ S) (hf : 0 ≤ F) (hy : y ≤ ↑(m+n:ℕ)+F) (b : Bool) :
    ‖act (f*PowerSeries.coeff n P) (sampleFreq b (↑(m+n:ℕ)) y (veil S) F)‖ ≤
      costT*Real.exp (edgeRate*m+sRate*n+2*F+feeExp*S) := by
  apply (norm_integral_le_of_norm_le (weightT_int.const_mul _)
    (Filter.Eventually.of_forall (h.freq_product q n hS hf hy b))).trans
  rw [integral_const_mul,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold costT
  linarith [show 0 ≤ ∫ t, weightT t from integral_nonneg fun _ => (weightT_pos _).le]

lemma Reads.eq_action {l v : ℝ} (h : Reads b (veil S) y l ψ) (g : Reads b (veil S) y l φ)
    (hu : Supp l v f) : act f ψ = act f φ := by
  obtain ⟨C,hf⟩ := hu
  have hs := hf.test (ψ-φ) (h.int.sub g.int) 0 le_rfl
  have hn {L H M : ℝ} {u : Wave} (hh : Encl L H M u) :
      act u (ψ-φ) = act u ψ - act u φ := by
    simp only [act,Pi.sub_apply,mul_sub]
    exact integral_sub (hh.integrable h.int) (hh.integrable g.int)
  have hz := hs fun x hl _ => by
    rw [hn (encl_atom x),h.match_at _ hl,g.match_at _ hl,sub_self,norm_zero]
  rw [hn hf,mul_zero,norm_le_zero_iff,sub_eq_zero] at hz
  exact hz

end Shape
end
end PartFrequencyTest
