import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z18Kernel

section PartSupport
noncomputable section
namespace Shape
open Finset PowerSeries
open scoped Classical

def Supp (l h : ℝ) (f : Wave) := ∃ M, Encl l h M f
def Strip (l h : ℝ) (f : PS) := ∀ n : ℕ, Supp (n*l) (n*h) (PowerSeries.coeff n f)
variable {l h L H M : ℝ} {f g : Wave} {P Q : PS} {ι : Type}

lemma Encl.supp (hf : Encl l h M f) : Supp l h f := ⟨_,hf⟩
lemma Supp.mono (hf : Supp l h f) (hl : L ≤ l) (hh : h ≤ H) : Supp L H f := by
  obtain ⟨_,hf⟩ := hf; exact (hf.mono hl hh le_rfl).supp
lemma Supp.cont (hf : Supp l h f) : Continuous f := by obtain ⟨_,hf⟩ := hf;exact hf.cont
lemma Supp.herm (hf : Supp l h f) (t : ℝ) : f (-t) = star (f t) := by
  obtain ⟨_,hf⟩ := hf;exact hf.herm _
lemma Supp.neg (hf : Supp l h f) : Supp l h (-f) := by obtain ⟨_,hf⟩ := hf;exact hf.neg.supp
lemma Supp.add (hf : Supp l h f) (hg : Supp l h g) : Supp l h (f+g) := by
  obtain ⟨_,hf⟩ := hf;obtain ⟨_,hg⟩ := hg;exact (hf.add hg).supp
lemma Supp.sub (hf : Supp l h f) (hg : Supp l h g) : Supp l h (f-g) := by
  rw [sub_eq_add_neg];exact hf.add hg.neg
lemma Supp.mul (hf : Supp l h f) (hg : Supp L H g) : Supp (l+L) (h+H) (f*g) := by
  obtain ⟨_,hf⟩ := hf;obtain ⟨_,hg⟩ := hg;exact (hf.mul hg).supp
lemma Supp.smul (hf : Supp l h f) (a : ℝ) : Supp l h (val a * f) := by
  obtain ⟨_,hf⟩ := hf;exact (hf.smul a).supp
lemma Supp.rat (hf : Supp l h f) (a : ℚ) : Supp l h (algebraMap ℚ Wave a * f) := by
  have he : algebraMap ℚ Wave a = val a := by ext t : 1;simp [val,Pi.algebraMap_apply]
  rw [he];exact hf.smul _
lemma Supp.sum (s : Finset ι) (w : ι → Wave) (hw : ∀ i ∈ s, Supp l h (w i)) :
    Supp l h (∑ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (encl_zero l h).supp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hw i (by simp)).add (ih fun j hj => hw j (by simp [hj]))

lemma Strip.mono (hp : Strip l h P) (hl : L ≤ l) (hh : h ≤ H) : Strip L H P :=
  fun n => (hp _).mono (by gcongr) (by gcongr)
lemma strip_one (l h : ℝ) : Strip l h 1 := by
  intro n
  rw [coeff_one]
  split
  · subst n;simpa using encl_one.supp
  · exact (encl_zero ..).supp
lemma Strip.neg (hp : Strip l h P) : Strip l h (-P) := by
  intro n; rw [map_neg];exact (hp _).neg
lemma Strip.add (hp : Strip l h P) (hq : Strip l h Q) : Strip l h (P+Q) := by
  intro n; rw [map_add];exact (hp _).add (hq _)
lemma Strip.sub (hp : Strip l h P) (hq : Strip l h Q) : Strip l h (P-Q) := by
  intro n;rw [map_sub];exact (hp _).sub (hq _)
lemma Strip.mul (hp : Strip l h P) (hq : Strip l h Q) : Strip l h (P*Q) := by
  intro n
  rw [coeff_mul]
  apply Supp.sum
  intro p h
  rw [←HasAntidiagonal.mem_antidiagonal.mp h,Nat.cast_add,add_mul,add_mul]
  exact (hp _).mul (hq _)
lemma Strip.pow (hp : Strip l h P) (n : ℕ) : Strip l h (P^n) := by
  induction n with
  | zero => rw [pow_zero];exact strip_one l h
  | succ n ih => rw [pow_succ];exact ih.mul hp
lemma Strip.sum (s : Finset ι) (w : ι → PS) (hw : ∀ i ∈ s, Strip l h (w i)) :
    Strip l h (∑ i ∈ s, w i) := by
  intro n;rw [map_sum];exact Supp.sum _ _ fun i hi => hw i hi n
lemma Strip.ex (hp : Strip l h P) (hz : constantCoeff P = 0) : Strip l h (ex P) := by
  intro n
  rw [Shape.ex,subst_short hz _ (le_refl n)]
  apply Supp.sum
  intro d _
  rw [coeff_exp]
  exact (hp.pow d n).rat _
lemma Strip.lg (hp : Strip l h P) (hz : constantCoeff P = 0) : Strip l h (lg P) := by
  intro n
  rw [Shape.lg,subst_short hz _ (le_refl n)]
  apply Supp.sum
  intro d _
  rw [coeff_log]
  split
  · rw [zero_mul];exact (encl_zero ..).supp
  · exact (hp.pow d n).rat _
lemma strip_mon (d : ℕ) (hf : Supp (d*l) (d*h) f) : Strip l h (mon d f) := by
  intro n
  rw [read_mon]
  split
  · subst n;exact hf
  · exact (encl_zero ..).supp
lemma Supp.strip (hf : Supp l h f) : Strip l h (mon 1 f) := strip_mon _ (by simpa using hf)
lemma strip_block (s : Finset ι) (a : ι → Wave) (ha : ∀ i ∈ s, Supp l h (a i)) :
    Strip l h (blockLog s a) := Strip.sum _ _ fun i hi => (ha i hi).strip.lg (mon_const (by decide) _)
end Shape
end
end PartSupport

section PartDetect
noncomputable section
namespace Shape
open Quarter Complex MeasureTheory Set Filter
open scoped Classical Topology ComplexConjugate

def probe (s : ℝ) : Wave := fun t => profile (t/s+1/4)
lemma probe_int {s : ℝ} (hs : 0 < s) : Integrable (probe s) :=
  (profile_int.comp_add_right (1/4)).comp_div hs.ne'

lemma probe_value {s : ℝ} (hs : 0 < s) (u : ℝ) :
    act (atom u) (probe s) = (s:ℂ)*(atom (-u*s/4) 1 * W ((↑(u*s):ℂ)*I)) := by
  let f := fun v : ℝ => atom (-u*s/4) 1 * ((win v:ℂ) * Complex.exp ((↑(u*s):ℂ)*I*v))
  have he : act (atom u) (probe s) = ∫ t : ℝ, f (t/s+1/4) := by
    unfold act
    congr 1; ext t : 1
    dsimp only [f,atom,osc,probe,profile]
    rw [mul_left_comm (Complex.exp _),←Complex.exp_add,mul_comm]
    congr 2
    push_cast;field_simp [Complex.ofReal_ne_zero.mpr hs.ne'];ring
  rw [he,Measure.integral_comp_div (fun v => f (v+1/4)),integral_add_right_eq_self,abs_of_pos hs,
    Complex.real_smul]
  unfold f W transform
  rw [integral_const_mul]

lemma probe_away {s d u : ℝ} (hs : 0 < s) (hd : 0 < d) (hu : d ≤ |u|) :
    ‖act (atom u) (probe s)‖ ≤ 1200/d^2/s := by
  rw [probe_value hs,norm_mul,norm_mul,atom_norm,one_mul,norm_real,Real.norm_eq_abs,abs_of_pos hs]
  apply (mul_le_mul_of_nonneg_left (W_bound (by simp)) hs.le).trans
  rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hs]
  have he : s*(1200/(d*s)^2) = 1200/d^2/s := by field_simp
  rw [←he]
  gcongr
  linarith [mul_le_mul_of_nonneg_right hu hs.le]

lemma probe_limit {f : Wave} (hf : Integrable f) :
    Tendsto (fun s => act f (probe s)) atTop (𝓝 (act f (val (win (1/4))))) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖*4)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    exact hf.aestronglyMeasurable.mul (probe_int hs).aestronglyMeasurable
  · filter_upwards with s
    filter_upwards with t
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simp only [probe,profile,norm_real,Real.norm_eq_abs,abs_of_nonneg (win_bound _).1]
    exact (win_bound _).2
  · exact hf.norm.mul_const _
  · filter_upwards with t
    apply tendsto_const_nhds.mul
    have he : Tendsto (fun s : ℝ => t/s+1/4) atTop (𝓝 (1/4)) := by
      simpa using (tendsto_const_nhds (x:=t) |>.div_atTop (tendsto_id (α:=ℝ))).add
        (tendsto_const_nhds (x:=(1:ℝ)/4))
    exact (profile_cont.tendsto _).comp he

variable {l h M x : ℝ} {f : Wave}
lemma Supp.detect (hf : Supp l h f) (hi : Integrable f) (hx : x ∉ Icc l h) :
    act f (atom (-x)) = 0 := by
  obtain ⟨M,he⟩ := hf
  obtain ⟨d,hd,hdist⟩ : ∃ d : ℝ, 0 < d ∧ ∀ u, l ≤ u → u ≤ h → d ≤ |u + -x| := by
    by_cases h0 : l ≤ x
    · have h1 : h < x := lt_of_not_ge fun hh => hx ⟨h0,hh⟩
      exact ⟨x-h,by linarith,fun u _ hu => by linarith [neg_le_abs (u + -x)]⟩
    · exact ⟨l-x,by linarith,fun u hu _ => by linarith [le_abs_self (u + -x)]⟩
  have hu : Tendsto (fun s : ℝ => M*(1200/d^2/s)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=M)).mul
      ((tendsto_const_nhds (x:=(1200:ℝ)/d^2)).div_atTop (tendsto_id (α:=ℝ)))
  have hi' : Integrable (f*atom (-x)) := hi.mul_bdd (atom_cont _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => (atom_norm ..).le)
  have h0 : ‖act (f*atom (-x)) (val (win (1/4)))‖ ≤ 0 := by
    apply le_of_tendsto_of_tendsto (probe_limit hi').norm hu
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    rw [act_assoc]
    apply he.test _ ((encl_atom _).integrable (probe_int hs)) _ (by positivity)
    intro u hl hh
    rw [act_atom]
    exact probe_away hs hd (hdist u hl hh)
  rw [norm_le_zero_iff,act] at h0
  unfold val at h0
  rw [integral_mul_const] at h0
  exact (mul_eq_zero.mp h0).resolve_right (by
    have : 0 < win (1/4) := by
      unfold win tent
      exact div_pos (by norm_num) normal_pos
    exact Complex.ofReal_ne_zero.mpr this.ne')

lemma Supp.real_act (hf : Supp l h f) (x : ℝ) : ↑(act f (atom x)).re = act f (atom x) := by
  apply Complex.conj_eq_iff_re.mp
  rw [act,←integral_conj,←integral_neg_eq_self (fun t => f t * atom x t) volume]
  simp only [hf.herm,atom_cc,star_def,map_mul]
end Shape
end
end PartDetect

section PartAverage
noncomputable section
namespace Shape
open Quarter MeasureTheory Set
open scoped Classical ComplexConjugate

variable {l h a R : ℝ} {μ : Measure ℝ} [SFinite μ] {b u : ℝ → ℝ} {ψ : Wave}

def average (μ : Measure ℝ) (b u : ℝ → ℝ) : Wave :=
  fun t => ∫ x, (b x:ℂ) * atom (u x) t ∂μ

lemma average_swap (hb : Integrable b μ) (hu : Continuous u) (hp : Integrable ψ) :
    act (average μ b u) ψ = ∫ x, (b x:ℂ) * act (atom (u x)) ψ ∂μ := by
  have hi : Integrable (Function.uncurry (fun x t => (b x:ℂ) * atom (u x) t * ψ t))
      (μ.prod volume) := by
    have hc : Continuous (fun z : ℝ × ℝ => atom (u z.1) z.2) := by unfold atom osc;fun_prop
    have hi := (hb.ofReal.mul_prod hp).mul_bdd hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => (atom_norm ..).le)
    simp only [mul_right_comm _ (ψ _)] at hi
    exact hi
  unfold act average
  simp_rw [←integral_mul_const]
  rw [←integral_integral_swap hi]
  simp_rw [mul_assoc,integral_const_mul]

lemma atom_at_cont (u : ℝ → ℝ) (hu : Continuous u) (t : ℝ) :
    Continuous (fun x => atom (u x) t) := by unfold atom osc;fun_prop

omit [SFinite μ] in
lemma average_cont (hb : Integrable b μ) (hu : Continuous u) :
    Continuous (average μ b u) := by
  apply continuous_of_dominated (bound:=fun x => |b x|)
    (fun t => hb.ofReal.aestronglyMeasurable.mul (atom_at_cont _ hu t).aestronglyMeasurable)
    _ hb.abs
  · exact Filter.Eventually.of_forall fun x => continuous_const.mul (atom_cont (u x))
  · intro t
    filter_upwards with x
    simp [atom_norm]

lemma encl_average (hb : Integrable b μ) (hu : Continuous u)
    (hs : ∀ᵐ x ∂μ, b x ≠ 0 → l ≤ u x ∧ u x ≤ h) :
    Encl l h (∫ x, |b x| ∂μ) (average μ b u) where
  nn := integral_nonneg fun _ => abs_nonneg _
  cont := average_cont hb hu
  herm := by
    intro t
    unfold average
    rw [Complex.star_def,←integral_conj]
    simp [atom_cc]
  bound := by
    intro t
    apply (norm_integral_le_integral_norm ..).trans
    simp [atom_norm]
  test := by
    intro ψ hp D hd ht
    rw [average_swap hb hu hp,←integral_mul_const]
    refine (norm_integral_le_of_norm_le (hb.abs.mul_const D) ?_)
    filter_upwards [hs] with x hx
    by_cases hh : b x = 0
    · simp [hh]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (ht _ (hx hh).1 (hx hh).2) (abs_nonneg _)

lemma box_encl (ha : 0 ≤ a) : Encl 0 a 1 (box a) := by
  have he := encl_average (μ:=volume.restrict (Ioc (0:ℝ) 1))
    (b:=fun _ => 1) (u:=fun x => a*x) (by simp) (by fun_prop) (l:=0) (h:=a) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact fun _ => ⟨mul_nonneg ha hx.1.le,mul_le_of_le_one_right ha hx.2⟩)
  unfold box;unfold average at he
  simpa using he

lemma kernel_encl (hR : 1 ≤ R) (n : ℕ) : Encl 0 (1/R^n) 1 (kernel R n) := by
  have hp : 0 < R := by linarith
  have he := (box_encl (a:=step R n) (by unfold step;positivity)).pow 4
  have eq : (4:ℝ)*step R n = 1/R^n := by unfold step;ring
  simpa [eq,kernel] using he
end Shape
end
end PartAverage
