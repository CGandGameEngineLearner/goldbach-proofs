import Conjectures.TriangleLogSaving.Is2.Z07Radius

section PartFluid
noncomputable section
namespace Extend
open Shape Quarter MeasureTheory Filter
open scoped Classical

structure Fit (K : ℕ) : Prop extends Strong K where
  crit : Critical K
  affords : 100000 * costT ≤ quiet K
  rh : RiemannHypothesis

theorem fit_event (hRH : RiemannHypothesis) : ∀ᶠ K in atTop, Fit K := by
  filter_upwards [strong_event,critical_event,head_event.eventually (eventually_ge_atTop
    (100000*costT))] with K h hc he
  exact ⟨h,hc,by linarith [h.toScale.qbig,h.vast],hRH⟩

def fluid (K n : ℕ) := if n=0 then (0:Wave) else seed K * frame K (n-1)
def wet (K n : ℕ) := density (fluid K n)
def thin (K n : ℕ) := Real.exp (alpha * blockL K + 10*chip * ledge K n)

variable {K n : ℕ} {l h M : ℝ} {f : Wave}
lemma fluid_next (K j : ℕ) : fluid K (j+1) = seed K * frame K j := by simp [fluid]
lemma fluid_one (K : ℕ) : fluid K 1 = seed K := by rw [fluid_next,frame_zero,mul_one]
lemma wet_one (K : ℕ) (u : ℝ) : wet K 1 u = sizeW K * win (u-blockL K) := by
  rw [wet,fluid_one,seed,density_scaled,pulse_density]
lemma wet_zero (K : ℕ) (u : ℝ) : wet K 0 u = 0 := by simp [wet,fluid,density,act]
lemma thin_pos (K n : ℕ) : 0 < thin K n := Real.exp_pos _
lemma frame_eq (K n : ℕ) : frame K n = PowerSeries.coeff n (paper K) + fluid K n := by
  rcases n with _|n
  · simp [frame_zero,PowerSeries.coeff_zero_eq_constantCoeff,paper_const,fluid]
  rw [fluid_next,frame_repr]
lemma fluid_loc (h : Strong K) (n : ℕ) : Supp (ledge K n) (ceilL K n) (fluid K n) := by
  rcases n with _|n
  · simp only [fluid,ite_eq_left rfl];exact (encl_zero ..).supp
  rw [fluid_next,mul_comm,ledge_add,ceil_add]
  apply (frame_loc h n).mul
  exact (seed_encl K).supp.mono (by simp [ledge]) (by unfold ceilL;push_cast;linarith)

lemma weight_div (t : ℝ) : (1+|t|)^dust/(1+|t|)^2 ≤ weightT t := by
  rw [←Real.rpow_natCast (1+|t|) 2,←Real.rpow_sub (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (by simp) (by norm_num [dust])

lemma fluid_decay (h : Fit K) (n : ℕ) (t : ℝ) :
    ‖fluid K (n+1) t‖ ≤
      (3600 * sizeW K * Real.exp (5*chip*ledge K n)) * weightT t := by
  rw [fluid_next,Pi.mul_apply,norm_mul]
  have hs := sizeW_pos K
  apply (mul_le_mul (seed_decay ..) (frame_bound h.rh h.toStrong n t)
    (norm_nonneg _) (by positivity)).trans
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (weight_div t) (by positivity))

lemma fluid_int (h : Fit K) (n : ℕ) : Integrable (fluid K n) := by
  rcases n with _|n
  · simp [fluid]
  exact (weightT_int.const_mul _).mono' (fluid_loc h.toStrong _).cont.aestronglyMeasurable
    (Eventually.of_forall (fluid_decay h n))
lemma wet_int (h : Fit K) (n : ℕ) : Integrable (wet K n) :=
  (fluid_loc h.toStrong n).density_int (fluid_int h n)
lemma wet_out (h : Fit K) (n : ℕ) (x : ℝ) (hx : wet K n x ≠ 0) :
    ledge K n ≤ x ∧ x ≤ ceilL K n := by
  by_contra hn;exact hx ((fluid_loc h.toStrong _).density_out (fluid_int h _) hn)
lemma wet_bound (h : Fit K) (n : ℕ) (x : ℝ) : |wet K n x| ≤ thin K n := by
  rcases n with _|n
  · rw [wet_zero,abs_zero];exact (thin_pos ..).le
  rw [wet,density,abs_mul,abs_of_pos (inv_pos.mpr tau_pos)]
  apply (mul_le_of_le_one_left (abs_nonneg _) tau_inv_small).trans
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_integral_le_of_norm_le (weightT_int.const_mul _) (by
    filter_upwards with t;rw [norm_mul,atom_norm,mul_one];exact fluid_decay h n t)).trans
  rw [integral_const_mul]
  have hc : 3600 * (∫ t, weightT t) ≤ Real.exp (dust*ledge K (n+1)) := by
    apply h.toScale.qabsorbs (by omega)
    have ha := h.affords;unfold costT at ha
    linarith [show 0 ≤ ∫ t, weightT t from integral_nonneg fun _ => (weightT_pos _).le]
  apply le_trans (le_of_eq (by ring)) (le_trans (mul_le_mul_of_nonneg_right hc (by
    have := sizeW_pos K;positivity : 0 ≤ sizeW K * Real.exp (5*chip*ledge K n))) ?_)
  rw [sizeW,thin,←Real.exp_add,←Real.exp_add,Real.exp_le_exp,ledge_add]
  unfold dust chip;linarith [h.toStrong.large n,h.toStrong.large 1]
end Extend
end
end PartFluid

section PartMeasure
noncomputable section
namespace Extend
open Shape Quarter MeasureTheory Filter Set
open scoped Classical
variable {l h H M : ℝ} {f : Wave} {K n : ℕ}

lemma clipped_mass {g : ℝ → ℝ} (hi : Integrable g) (hl : l ≤ h) (hM : 0 ≤ M)
    (hb : ∀ x, |g x| ≤ M) (hs : ∀ x, g x ≠ 0 → l ≤ x ∧ x ≤ h) :
    ∫ x, |g x| ≤ (h-l)*M := by
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Icc l h) (f:=fun x => |g x|)
    (fun x hx => by rw [show g x = 0 from by by_contra he;exact hx (hs x he),abs_zero])]
  apply (integral_mono hi.abs.integrableOn (g:=fun _ => M) (by simp) hb).trans_eq
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hl),smul_eq_mul]

lemma from_density (hf : Supp l h f) (hi : Integrable f)
    (hb : ∫ x, |density f x| ≤ M) : Encl l h M f := by
  have ha : Encl l h (∫ x, |density f x|) (Shape.average volume (density f) id) :=
    encl_average (hf.density_int hi) continuous_id (Eventually.of_forall fun x hx => by
      by_contra he;exact hx (hf.density_out hi he))
  rw [hf.inverse hi] at ha
  exact ha.mono le_rfl le_rfl hb

def thick (K n : ℕ) := Real.exp (alpha*blockL K + 11*chip*ledge K n)
def bounty (K n : ℕ) := Real.exp ((1/2+12*chip)*ledge K n)
lemma thick_pos (K n : ℕ) : 0 < thick K n := Real.exp_pos _
lemma bounty_pos (K n : ℕ) : 0 < bounty K n := Real.exp_pos _
lemma wet_mass (h : Fit K) (n : ℕ) : ∫ x, |wet K n x| ≤ thick K n := by
  apply (clipped_mass (wet_int h n) (ceil_gt ..) (thin_pos ..).le
    (wet_bound h n) (wet_out h n)).trans
  rw [ceil_decomp,add_sub_cancel_left]
  have ht : (n:ℝ) ≤ Real.exp (chip * ledge K n) := by
    apply le_trans _ (Real.add_one_le_exp _)
    have hh := h.toStrong.narrow n;unfold dust at hh;unfold chip;linarith [h.toStrong.large n]
  apply (mul_le_mul_of_nonneg_right ht (thin_pos ..).le).trans_eq
  rw [thin,thick,←Real.exp_add];congr 1;ring

lemma wet_bounty (h : Fit K) (n : ℕ) : ∫ x, |wet K n x| ≤ bounty K n := by
  rcases Nat.eq_zero_or_pos n with hn|hn
  · simp only [hn,wet_zero,abs_zero,integral_zero];exact (bounty_pos ..).le
  apply (wet_mass h _).trans
  rw [thick,bounty,Real.exp_le_exp]
  have ht : blockL K ≤ ledge K n := le_mul_of_one_le_left h.toScale.Lpos.le (by exact_mod_cast hn)
  linarith [mul_le_mul_of_nonneg_left ht (by linarith [alpha_above] : 0 ≤ alpha),
    show alpha*ledge K n + 11*chip*ledge K n = (1/2+12*chip)*ledge K n by unfold alpha;ring]

lemma dry_bounty (h : Strong K) (n : ℕ) :
    ∑ m ∈ zone K n, |dry K n m| ≤ bounty K n := by
  apply (dry_mass h _).trans
  rw [bounty,Real.exp_le_exp]
  linarith [mul_nonneg chip_pos.le (h.large n)]

lemma frame_encl (h : Fit K) (n : ℕ) :
    Encl (ledge K n) (ceilL K n) (2*bounty K n) (frame K n) := by
  have hf := from_density (fluid_loc h.toStrong n) (fluid_int h n) (wet_bounty h n)
  have hg : Encl (ledge K n) (ceilL K n) (bounty K n) (PowerSeries.coeff n (paper K)) := by
    rw [paper_repr h.toStrong]
    refine (Encl.sum _ _ _ ?_).mono le_rfl le_rfl (dry_bounty h.toStrong n)
    intro i hi
    obtain ⟨ha,hb⟩ := zone_log hi
    simpa only [mul_one] using ((encl_atom _).mono ha hb le_rfl).smul (dry K n i)
  rw [frame_eq,two_mul]
  exact hg.add hf
end Extend
end
end PartMeasure

section PartObserve
noncomputable section
namespace Extend
open Shape Quarter MeasureTheory Filter Finset
open scoped Classical
variable {K n : ℕ} {x y u δ : ℝ} {b : Bool}

def response (b : Bool) (y u : ℝ) := readout b (Real.exp (y-u))
def onGrid (K n : ℕ) (b : Bool) (y : ℝ) :=
  ∑ m ∈ zone K n, dry K n m * response b y (Real.log m)
def onAir (K n : ℕ) (b : Bool) (y : ℝ) := ∫ u, wet K n u * response b y u
def observe (K n : ℕ) (b : Bool) (y : ℝ) := onGrid K n b y + onAir K n b y

lemma response_le (b : Bool) (y u : ℝ) : |response b y u| ≤ 3 :=
  readout_bound _ (Real.exp_pos _).le
lemma response_meas (b : Bool) : Measurable (Function.uncurry (response b)) :=
  (readout_meas b).comp (by fun_prop : Measurable fun p : ℝ × ℝ => Real.exp (p.1-p.2))

lemma wet_cont (h : Fit K) (n : ℕ) : Continuous (wet K n) := density_cont (fluid_int h n)
lemma air_int (h : Fit K) (n : ℕ) (b : Bool) (y : ℝ) :
    Integrable (fun u => wet K n u * response b y u) := by
  apply (wet_int h n).mul_bdd
  · exact ((response_meas b).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact Eventually.of_forall fun u => (Real.norm_eq_abs _).le.trans (response_le ..)
lemma observe_meas (h : Fit K) (n : ℕ) (b : Bool) : Measurable (observe K n b) := by
  unfold observe onGrid onAir
  refine Measurable.add ?_ ?_
  · refine Finset.measurable_sum (f:=fun i : ℕ => fun y => dry K n i * response b y (Real.log i)) (zone K n) ?_
    intro i _
    exact measurable_const.mul ((readout_meas b).comp (by fun_prop :
      Measurable fun y : ℝ => Real.exp (y-Real.log i)))
  exact ((show Measurable (fun p : ℝ × ℝ => wet K n p.2 * response b p.1 p.2)
    from ((wet_cont h _).measurable.comp measurable_snd).mul (response_meas b))).stronglyMeasurable.integral_prod_right'.measurable

lemma observe_zero (h : Fit K) (b : Bool) (y : ℝ) : observe K 0 b y = readout b (Real.exp y) := by
  have he : dry K 0 1 = 1 := by
    have hw : (1:ℕ) ∈ zone K 0 := by simp [in_zone,ledge,ceilL]
    have hh := congrFun (paper_repr h.toStrong 0) 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff,paper_const,wave_sum,sum_eq_single_of_mem 1 hw] at hh
    · apply Complex.ofReal_injective;simpa [atom_zero,Shape.val] using hh.symm
    intro i hi hne
    have hn := (in_zone.mp hi).2
    simp only [ceilL,Nat.cast_zero,zero_mul,Real.exp_zero,Nat.cast_le_one] at hn
    have := zone_pos hi;omega
  have hu : zone K 0 = {1} := by ext i;simp [in_zone,ledge,ceilL];omega
  simp [observe,onGrid,onAir,hu,he,wet_zero,response]
lemma observe_low (h : Fit K) (b : Bool) (hy : y < ledge K n) : observe K n b y = 0 := by
  have he (u) (hu : ledge K n ≤ u) : response b y u = 0 :=
    readout_small _ (Real.exp_lt_one_iff.mpr (by linarith))
  have hd : onGrid K n b y = 0 := sum_eq_zero fun _ hi => by rw [he _ (zone_log hi).1,mul_zero]
  have hw : onAir K n b y = 0 := by
    have hh : (fun u => wet K n u * response b y u) = fun _ => (0:ℝ) := by
      ext u
      by_cases ht : wet K n u = 0
      · simp [ht]
      rw [he _ (wet_out h _ u ht).1,mul_zero]
    rw [onAir,hh,integral_zero]
  rw [observe,hd,hw,zero_add]

lemma air_le (h : Fit K) (n : ℕ) (b : Bool) (y : ℝ) :
    |onAir K n b y| ≤ (∫ u, |wet K n u|)*3 := by
  rw [←integral_mul_const]
  apply (abs_integral_le_integral_abs ..).trans
  exact integral_mono (air_int h n b y).abs ((wet_int h n).abs.mul_const _)
    fun u => (abs_mul ..).le.trans (mul_le_mul_of_nonneg_left (response_le ..) (abs_nonneg _))

lemma observe_le (h : Fit K) (n : ℕ) (b : Bool) (y : ℝ) :
    |observe K n b y| ≤ 6*bounty K n := by
  apply (abs_add_le ..).trans
  have hd : |onGrid K n b y| ≤ bounty K n * 3 := by
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (dry_bounty h.toStrong n) (by norm_num : (0:ℝ) ≤ 3))
    rw [sum_mul]
    exact sum_le_sum fun _ _ => (abs_mul ..).le.trans (mul_le_mul_of_nonneg_left
      (response_le ..) (abs_nonneg _))
  linarith [air_le h n b y,wet_bounty h n]
end Extend
end
end PartObserve

section PartObserveAct
noncomputable section
namespace Extend
open Shape MeasureTheory Filter
open scoped Classical

variable {K n : ℕ} {y l ε : ℝ} {ψ : Wave} {b : Bool}

lemma grid_int (K n : ℕ) (b : Bool) (y ε : ℝ) :
    IntegrableOn (fun s => onGrid K n b (y-ε*s)) (Set.Ioc (0:ℝ) 1) := by
  apply integrable_finsetSum
  intro i _
  apply Integrable.const_mul
  simp only [response,show ∀ s : ℝ, y-ε*s-Real.log i = y-Real.log i-ε*s by intro s; ring]
  exact soft_int .. 

def mixedAir (K n : ℕ) (b : Bool) (y ε u s : ℝ) := wet K n u * response b (y-ε*s) u
lemma mixedAir_int (h : Fit K) (n : ℕ) (b : Bool) (y ε : ℝ) :
    Integrable (Function.uncurry (mixedAir K n b y ε))
      (volume.prod (volume.restrict (Set.Ioc (0:ℝ) 1))) := by
  have hu : IntegrableOn (fun _ => (1:ℝ)) (Set.Ioc (0:ℝ) 1) := by simp
  have hv : Integrable (fun p : ℝ × ℝ => wet K n p.1)
      (volume.prod (volume.restrict (Set.Ioc (0:ℝ) 1))) := by
    simpa using (wet_int h n).mul_prod hu
  apply hv.mul_bdd
  · exact ((readout_meas b).comp (by fun_prop : Measurable fun p : ℝ × ℝ =>
      Real.exp (y-ε*p.2-p.1))).aestronglyMeasurable
  exact Eventually.of_forall fun p => (Real.norm_eq_abs _).le.trans (response_le ..)

lemma observe_int (h : Fit K) (n : ℕ) (b : Bool) (y ε : ℝ) :
    IntegrableOn (fun s => observe K n b (y-ε*s)) (Set.Ioc (0:ℝ) 1) :=
  (grid_int K n b y ε).add (mixedAir_int h n b y ε).integral_prod_right

lemma grid_act (h : Fit K) (hr : Reads b ε y l ψ) (hl : l ≤ ledge K n) :
    act (PowerSeries.coeff n (paper K)) ψ =
      (↑(∫ s in Set.Ioc (0:ℝ) 1, onGrid K n b (y-ε*s)):ℂ) := by
  rw [paper_repr h.toStrong,act_sum _ _ (fun i _ =>
    ⟨_,_,(encl_atom _).supp.smul _⟩) hr.int]
  have hi (i : ℕ) : IntegrableOn (fun s => dry K n i * response b (y-ε*s) (Real.log i))
      (Set.Ioc (0:ℝ) 1) := by
    simp only [response,show ∀ s : ℝ, y-ε*s-Real.log i = y-Real.log i-ε*s by intro s;ring]
    exact (soft_int ..).const_mul _
  simp only [onGrid]
  rw [integral_finsetSum _ (fun i _ => hi i),Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [act_val,hr.match_at _ (hl.trans (zone_log hi).1),integral_const_mul,Complex.ofReal_mul,soft]
  simp only [response,show ∀ s : ℝ, y-ε*s-Real.log i = y-Real.log i-ε*s by intro s;ring]

lemma air_act (h : Fit K) (hr : Reads b ε y l ψ) (hl : l ≤ ledge K n) :
    act (fluid K n) ψ =
      (↑(∫ s in Set.Ioc (0:ℝ) 1, onAir K n b (y-ε*s)):ℂ) := by
  have he : Shape.average volume (wet K n) id = fluid K n :=
    (fluid_loc h.toStrong n).inverse (fluid_int h n)
  rw [←he,average_swap (wet_int h n) continuous_id hr.int]
  change _ = (↑(∫ s in Set.Ioc (0:ℝ) 1, ∫ u, mixedAir K n b y ε u s):ℂ)
  rw [←integral_integral_swap (mixedAir_int h n b y ε),←integral_complex_ofReal]
  congr 1;ext u : 1
  simp only [id_eq,mixedAir]
  by_cases hu : wet K n u = 0
  · simp [hu]
  rw [hr.match_at _ (hl.trans (wet_out h _ _ hu).1),integral_const_mul,Complex.ofReal_mul,soft]
  simp only [response,show ∀ s : ℝ, y-ε*s-u = y-u-ε*s by intro s;ring]

lemma observe_act (h : Fit K) (hr : Reads b ε y l ψ) (hl : l ≤ ledge K n) :
    act (frame K n) ψ =
      (↑(∫ s in Set.Ioc (0:ℝ) 1, observe K n b (y-ε*s)):ℂ) := by
  have ha : Integrable (PowerSeries.coeff n (paper K) * ψ) := by
    have hh := (frame_encl h n).integrable hr.int
    have hu := (from_density (fluid_loc h.toStrong n) (fluid_int h n) (wet_bounty h n)).integrable hr.int
    rw [frame_eq,add_mul] at hh
    simpa only [add_sub_cancel_right] using hh.sub hu
  have hu := (from_density (fluid_loc h.toStrong n) (fluid_int h n) (wet_bounty h n)).integrable hr.int
  rw [frame_eq]
  change act (_+_) ψ = ↑(∫ s in Set.Ioc (0:ℝ) 1, onGrid K n b (y-ε*s) + onAir K n b (y-ε*s))
  have hi : IntegrableOn (fun s => onAir K n b (y-ε*s)) (Set.Ioc (0:ℝ) 1) :=
    (mixedAir_int h n b y ε).integral_prod_right
  rw [integral_add (grid_int K n b y ε) hi,
    Complex.ofReal_add,←grid_act h hr hl,←air_act h hr hl]
  simp only [act,Pi.add_apply,add_mul];exact integral_add ha hu
end Extend
end
end PartObserveAct
