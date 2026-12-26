import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z29BiWave

section PartReads
noncomputable section
namespace Shape
open Quarter MeasureTheory Set Complex
open scoped Classical

def soft (b : Bool) (ε y : ℝ) :=
  ∫ s in Ioc (0:ℝ) 1, readout b (Real.exp (y-ε*s))
structure Reads (b : Bool) (ε y l : ℝ) (ψ : Wave) : Prop where
  int : Integrable ψ
  match_at : ∀ x, l ≤ x → act (atom x) ψ = (soft b ε (y-x):ℂ)

variable {b : Bool} {l u v ε y z D : ℝ} {ψ f g : Wave}

lemma act_sub (h : Supp u v f) (k : Supp l z g) (hp : Integrable ψ) :
    act (f-g) ψ = act f ψ - act g ψ := by
  obtain ⟨_,h⟩ := h;obtain ⟨_,k⟩ := k
  simp only [act,Pi.sub_apply,sub_mul]
  exact integral_sub (h.integrable hp) (k.integrable hp)

lemma act_sum {ι : Type} (s : Finset ι) (w : ι → Wave)
    (h : ∀ i ∈ s, ∃ u v, Supp u v (w i)) (hp : Integrable ψ) :
    act (∑ i ∈ s, w i) ψ = ∑ i ∈ s, act (w i) ψ := by
  simp only [act,wave_sum,Finset.sum_mul]
  refine integral_finsetSum _ fun i hi => ?_
  obtain ⟨_,_,_,h⟩ := h i hi
  exact h.integrable hp

lemma readout_bound (b : Bool) {x : ℝ} (hx : 0 ≤ x) : |readout b x| ≤ 3 := by
  cases b
  · change |digit x| ≤ _
    rw [digit_eq]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [saw_le hx,saw_le (show 0 ≤ x/2 by positivity)]
  · change |prefixTest x| ≤ _
    unfold prefixTest;split <;> norm_num

lemma readout_meas (b : Bool) : Measurable (readout b) := by
  cases b
  · change Measurable digit;unfold digit;fun_prop
  · change Measurable prefixTest
    exact Measurable.ite measurableSet_Ici measurable_const measurable_const

lemma soft_int (b : Bool) (ε y : ℝ) :
    IntegrableOn (fun s => readout b (Real.exp (y-ε*s))) (Ioc (0:ℝ) 1) := by
  apply Integrable.mono' (g:=fun _ => (3:ℝ)) (by simp)
  · exact ((readout_meas b).comp (by fun_prop :
      Measurable fun s => Real.exp (y-ε*s))).aestronglyMeasurable
  · filter_upwards with s;rw [Real.norm_eq_abs];exact readout_bound b (Real.exp_pos _).le

lemma soft_small (b : Bool) (he : 0 ≤ ε) (hy : y < 0) : soft b ε y = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro s hs
  exact readout_small b (Real.exp_lt_one_iff.mpr (by linarith [mul_nonneg he hs.1.le]))

lemma soft_bound (b : Bool) (ε y : ℝ) : |soft b ε y| ≤ 3 := by
  rw [←Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le (g:=fun _ => (3:ℝ)) (by simp) ?_) (by simp)
  filter_upwards with x
  rw [Real.norm_eq_abs];exact readout_bound b (Real.exp_pos _).le

lemma Reads.displace (h : Reads b ε y l ψ) (hh : l ≤ u+z) :
    Reads b ε (y-z) u (atom z * ψ) where
  int := (encl_atom _).integrable h.int
  match_at := by
    intro x hx
    rw [act_atom,h.match_at _ (by linarith),show y-(x+z) = y-z-x by ring]

lemma Ribbon.act_eq (r : Ribbon u v) (h : Reads b ε y l ψ) (hl : l ≤ u) :
    act r.signal ψ =
      ↑(∫ s in Ioc (0:ℝ) 1, r.scan (readout b) (Real.exp (y-ε*s))) := by
  rw [Ribbon.signal,act_sum _ _ (fun i _ => ⟨_,_,(encl_atom _).supp.smul _⟩) h.int]
  simp_rw [act_val,h.match_at _ (hl.trans (r.support _).1),soft]
  unfold Ribbon.scan
  have hx (s : ℝ) (i : r.index) : Real.exp (y-ε*s) * Real.exp (-r.site i) =
      Real.exp (y-r.site i-ε*s) := by rw [←Real.exp_add];congr 1;ring
  simp_rw [hx]
  rw [integral_finsetSum _ (fun i _ => (soft_int ..).const_mul _),Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul,ofReal_mul]

lemma Ribbon.act_le (r : Ribbon u v) (h : Reads b ε y l ψ) (hl : l ≤ u)
    (he : 0 ≤ ε) (hh : ∀ x : ℝ, 0 ≤ x → x ≤ Real.exp y → |r.scan (readout b) x| ≤ D) :
    ‖act r.signal ψ‖ ≤ D := by
  rw [r.act_eq h hl,Complex.norm_real]
  apply le_trans (norm_integral_le_of_norm_le (g:=fun _ => D) (by simp) ?_) (by simp)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs]
  exact hh _ (Real.exp_pos _).le (Real.exp_le_exp.mpr (sub_le_self _ (mul_nonneg he hs.1.le)))

end Shape
end
end PartReads

section PartHeadAct
noncomputable section
namespace Shape
open Quarter MeasureTheory Finset PowerSeries
open scoped Classical

variable {K k l r j : ℕ} {ω : Pick K} {F x δ y ε : ℝ} {b : Bool} {ψ : Wave}

lemma Stage.raw_supp (h : Stage k ω) (l r : ℕ) :
    Supp (ledge K (l+r)) (crown K (l+r)) (rawW k ω l r) := by
  have he := (strip_core h.hK k ω l).mul (strip_meanP h.hK k r)
  rw [rawW,ledge_add,crown_add]
  apply he.mono le_rfl
  unfold crown ledge blockL;exact le_of_eq (by ring)

lemma Stage.moved_act (h : Stage k ω) (hRH : RiemannHypothesis)
    (hj : 1 ≤ l+r) (hv : Reads b ε y (age K (l+r)) ψ) (he : 0 ≤ ε)
    (hf : 0 ≤ F) (hy : y ≤ (age K (l+r):ℝ)+F) (hd : 0 ≤ δ) (hh : δ ≤ 1/gate K^l) :
    ‖act (moved k ω l r δ) ψ‖ ≤ strength (age K (l+r)) F := by
  have hl := (h.toScale.band_cover hj).1
  rw [←h.moved_signal l r hd hh]
  exact Ribbon.act_le _ hv hl he fun x hx hx' => h.moved_scan hRH l r hd hh b hx hf
    (hx'.trans (Real.exp_le_exp.mpr (by linarith)))

lemma Stage.pair_act_pos (h : Stage k ω) (hRH : RiemannHypothesis)
    (hj : 1 ≤ l+r) (hv : Reads b ε y (age K (l+r)) ψ) (he : 0 ≤ ε)
    (hf : 0 ≤ F) (hy : y ≤ (age K (l+r):ℝ)+F) :
    ‖act (pairW k ω l r) ψ‖ ≤ strength (age K (l+r)) F := by
  rcases Nat.eq_zero_or_pos l with hl|hl
  · subst l
    rw [←pairW_unchanged k ω r 0]
    exact h.moved_act hRH hj hv he hf hy le_rfl (by simp)
  have hu := h.raw_supp l r
  obtain ⟨M,hM⟩ := hu
  have ha := kernel_avg h.hr l
  rw [pairW_pos k ω hl,mul_sub,mul_one,act_sub hM.supp (hM.mul ha.encl).supp hv.int,
    mul_comm (rawW k ω l r),act_assoc]
  apply ha.test _ (hM.integrable hv.int)
  intro d hd hd'
  have hh := h.moved_act hRH hj hv he hf hy hd hd'
  rw [pairW_shifted k ω hl,act_sub hM.supp (hM.mul (encl_atom _)).supp hv.int,
    mul_comm (rawW k ω l r),act_assoc] at hh
  exact hh

lemma Stage.pair_act (h : Stage k ω) (hRH : RiemannHypothesis)
    (hv : Reads b ε y (age K (l+r)) ψ) (he : 0 ≤ ε)
    (hf : 0 ≤ F) (hy : y ≤ (age K (l+r):ℝ)+F) :
    ‖act (pairW k ω l r) ψ‖ ≤ strength (age K (l+r)) F := by
  rcases Nat.eq_zero_or_pos (l+r) with hj|hj
  · have hl : l = 0 := by omega
    have hr : r = 0 := by omega
    subst l r
    have hx := hv.match_at 0 (by simp [age])
    rw [atom_zero] at hx
    rw [pairW_base,hx,Complex.norm_real,Real.norm_eq_abs]
    apply (soft_bound ..).trans
    unfold strength
    have hh : 1 ≤ Real.exp (leftRate*↑(age K (0+0)) + tailRate*F) :=
      Real.one_le_exp_iff.mpr (by simpa [age] using mul_nonneg tail_pos.le hf)
    linarith
  exact h.pair_act_pos hRH hj hv he hf hy

lemma Stage.pair_cover (h : Stage k ω) (l r : ℕ) :
    Supp (age K (l+r)) (top (age K (l+r))) (pairW k ω l r) := by
  have hh := h.toScale.room (l+r)
  exact (h.pair_supp l r).mono (by linarith [hh.1,Nat.cast_nonneg (α:=ℝ) (l+r)])
    (by linarith [hh.2,Nat.cast_nonneg (α:=ℝ) (l+r)])
end Shape
end
end PartHeadAct

section PartHead
noncomputable section
namespace Shape
open Quarter PowerSeries
open scoped Classical

def edgeRate := (1:ℝ)/4+2*dust

structure Head (m : ℕ) (f : Wave) : Prop where
  supp : Supp m (top m) f
  check : ∀ {b : Bool} {ε y F : ℝ} {ψ : Wave}, Reads b ε y m ψ → 0 ≤ ε → 0 ≤ F →
    y ≤ (m:ℝ)+F → ‖act f ψ‖ ≤ strength m F
  spec : ∀ t, ‖f t‖ ≤ 18*Real.exp (edgeRate*m) * (1+|t|)^(2*dust)

variable {K k : ℕ} {ω : Pick K}

lemma Stage.front_pay (h : Stage k ω) (l r : ℕ) :
    sbase K (quiet K)^l * quiet K ^ r ≤ Real.exp (edgeRate*age K (l+r)) := by
  have hu := h.toScale.ledge_hi (l+r)
  rw [ledge_add] at hu
  rw [sbase,mul_pow,h.toScale.root_exp,←Real.exp_nat_mul,h.toScale.qpow,
    h.toScale.qpow,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  have he : (l:ℝ)*(blockL K/4) = ledge K l / 4 := by unfold ledge;ring
  rw [he]
  unfold top dust at hu
  unfold edgeRate dust
  linarith [h.toScale.ledge_nn r,Nat.cast_nonneg (α:=ℝ) (age K (l+r))]

lemma Stage.raw_spec (h : Stage k ω) (hRH : RiemannHypothesis) (l r : ℕ) (t : ℝ) :
    ‖rawW k ω l r t‖ ≤ 9*Real.exp (edgeRate*age K (l+r)) * (1+|t|)^(2*dust) := by
  rw [rawW,Pi.mul_apply,norm_mul]
  have he := h.toChosen.core_bound h.qbig h.toScale.qdust l t
  apply (mul_le_mul he (h.meanP_bound hRH r t) (norm_nonneg _)
    ((norm_nonneg _).trans he)).trans
  rw [mul_mul_mul_comm,two_mul,Real.rpow_add (by positivity)]
  exact (mul_le_mul_of_nonneg_right (h.front_pay l r)
    (by positivity)).trans_eq (by ring)

lemma Stage.head (h : Stage k ω) (hRH : RiemannHypothesis) (l r : ℕ) :
    Head (age K (l+r)) (pairW k ω l r) := by
  refine ⟨h.pair_cover l r,fun hv he hf hy => h.pair_act hRH hv he hf hy,?_⟩
  intro t
  have hh : ‖pairW k ω l r t‖ ≤ ‖rawW k ω l r t‖*2 := by
    rcases Nat.eq_zero_or_pos l with hl|hl
    · subst l;rw [pairW_zero];linarith [norm_nonneg (rawW k ω 0 r t)]
    rw [pairW_pos _ _ hl,Pi.mul_apply,norm_mul,Pi.sub_apply,Pi.one_apply]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
      (by rw [norm_one]; linarith [kernel_bound (gate K) l t])) (norm_nonneg _)
  exact (hh.trans (mul_le_mul_of_nonneg_right (h.raw_spec hRH l r t)
    (by norm_num))).trans_eq (by ring)

lemma head_one : Head 0 1 := by
  refine ⟨by simpa [top] using encl_one.supp,?_,?_⟩
  · intro b ε y F ψ hv he hf hy
    have hx := hv.match_at 0 (by simp)
    rw [atom_zero] at hx
    rw [hx,Complex.norm_real,Real.norm_eq_abs]
    apply (soft_bound ..).trans
    unfold strength
    have hh : 1 ≤ Real.exp (leftRate*↑(0:ℕ) + tailRate*F) :=
      Real.one_le_exp_iff.mpr (by simpa using mul_nonneg tail_pos.le hf)
    linarith
  · intro t
    simp only [Pi.one_apply,norm_one,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
    exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (Real.one_le_rpow (by simp) (mul_nonneg (by norm_num) dust_pos.le))
end Shape
end
end PartHead

section PartTrapezoid
noncomputable section
namespace Shape
open Quarter MeasureTheory Set Complex
open scoped Classical FourierTransform

variable {ε a c x : ℝ}
def flatStep (a c ε : ℝ) : Wave := fun x =>
  ((soft true ε (c-x) - soft true ε (a-x):ℝ):ℂ)
def gateI (a c : ℝ) : Wave := (Ioc a c).indicator (fun _ => 1)

lemma first_read (y : ℝ) : readout true (Real.exp y) = if 0 ≤ y then 1 else 0 := by
  simp [readout,prefixTest]
lemma soft_formula (he : 0 < ε) (y : ℝ) :
    soft true ε y = max (min 1 (y/ε)) 0 := by
  have hu : (fun s => readout true (Real.exp (y-ε*s))) =
      (Iic (y/ε)).indicator (fun _ => (1:ℝ)) := by
    ext s : 1
    simp only [first_read,indicator,mem_Iic,le_div_iff₀ he,sub_nonneg,mul_comm ε]
  unfold soft
  rw [hu,setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic]
  rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,smul_eq_mul,mul_one]

lemma flatStep_cont (he : 0 < ε) (a c : ℝ) : Continuous (flatStep a c ε) := by
  unfold flatStep
  simp_rw [soft_formula he];fun_prop

lemma flatStep_int (he : 0 < ε) (ha : a ≤ c) : Integrable (flatStep a c ε) := by
  apply (flatStep_cont he a c).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (K:=Icc (a-ε) c) isCompact_Icc
  intro x hx
  by_contra h
  change flatStep a c ε x ≠ 0 at hx
  apply hx
  rw [flatStep,soft_formula he,soft_formula he]
  rcases not_and_or.mp h with h0|h0
  · have h1 : 1 ≤ (a-x)/ε := (le_div_iff₀ he).mpr (by linarith)
    have h2 : 1 ≤ (c-x)/ε := (le_div_iff₀ he).mpr (by linarith)
    rw [min_eq_left h1,min_eq_left h2,sub_self,ofReal_zero]
  · have h1 : (a-x)/ε ≤ 0 := (div_le_iff₀ he).mpr (by linarith)
    have h2 : (c-x)/ε ≤ 0 := (div_le_iff₀ he).mpr (by linarith)
    rw [max_eq_right ((min_le_right ..).trans h1),max_eq_right ((min_le_right ..).trans h2),
      sub_self,ofReal_zero]

lemma flatStep_eq (ha : a ≤ c) (ε x : ℝ) :
    flatStep a c ε x = ∫ s in Ioc (0:ℝ) 1, gateI a c (x+ε*s) := by
  rw [flatStep,soft,soft,←integral_sub (soft_int ..) (soft_int ..),←integral_complex_ofReal]
  congr 1;ext s : 1
  rw [first_read,first_read,gateI,indicator]
  simp only [mem_Ioc]
  split_ifs <;> norm_num
  all_goals grind

lemma gateI_int (a c : ℝ) : Integrable (gateI a c) :=
  (integrable_indicator_iff measurableSet_Ioc).mpr (by simp)

def boxInt (a c : ℝ) : Wave := fun t => ∫ x in Ioc a c, atom (-t) x
def rectangle (a c ε : ℝ) : Wave := val (tau⁻¹) * boxInt a c * box ε

lemma gateI_act (t a c : ℝ) : act (gateI a c) (atom (-t)) = boxInt a c t := by
  unfold act gateI boxInt
  rw [←integral_indicator measurableSet_Ioc]
  congr 1;ext x : 1
  by_cases hx : x ∈ Ioc a c <;> simp [hx]

lemma gateI_shift (t a c y : ℝ) :
    ∫ x : ℝ, gateI a c (x+y) * atom (-t) x = boxInt a c t * atom y t := by
  rw [←gateI_act,act,←integral_mul_const,←integral_add_right_eq_self
    (fun x => gateI a c x * atom (-t) x * atom y t) y]
  congr 1;ext x : 1
  rw [mul_assoc,show atom (-t) (x+y) * atom y t = atom (-t) x by
    unfold atom osc;rw [←Complex.exp_add];congr 1;push_cast;ring]

lemma flatStep_swap (a c ε t : ℝ) :
    Integrable (Function.uncurry (fun s x => gateI a c (x+ε*s) * atom (-t) x))
      ((volume.restrict (Ioc (0:ℝ) 1)).prod volume) := by
  apply (integrable_prod_iff ?_).mpr
  · constructor
    · filter_upwards with s
      exact ((gateI_int a c).comp_add_right _).mul_bdd (atom_cont _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => (atom_norm ..).le)
    simp only [Function.uncurry_apply_pair,norm_mul,atom_norm,mul_one]
    have he (s : ℝ) : (∫ x, ‖gateI a c (x+ε*s)‖) = ∫ x, ‖gateI a c x‖ :=
      integral_add_right_eq_self (fun x => ‖gateI a c x‖) (ε*s)
    simp_rw [he]
    simp
  · have hm : Measurable (gateI a c) := measurable_const.indicator measurableSet_Ioc
    exact ((hm.comp (by fun_prop : Measurable fun z : ℝ × ℝ => z.2+ε*z.1)).mul
      ((atom_cont _).measurable.comp measurable_snd)).aestronglyMeasurable

lemma flatStep_transform (ha : a ≤ c) (ε t : ℝ) :
    act (flatStep a c ε) (atom (-t)) = boxInt a c t * box ε t := by
  unfold act
  simp_rw [flatStep_eq ha,←integral_mul_const]
  rw [←integral_integral_swap (flatStep_swap a c ε t)]
  simp_rw [gateI_shift,integral_const_mul]
  rfl
end Shape
end
end PartTrapezoid
