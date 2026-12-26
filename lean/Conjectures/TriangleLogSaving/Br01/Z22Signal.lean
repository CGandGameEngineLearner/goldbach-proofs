import Conjectures.TriangleLogSaving.Br01.Z19RayTime
import Conjectures.TriangleLogSaving.Br01.Z21Triple

section PartSignal
noncomputable section
namespace Osc
open Complex
open scoped ComplexConjugate

def arrow (p : Ray) := (horiz p:ℂ) - (vert p:ℂ)*I
def slide (j : ℝ) (p : Ray) := p.1 - (j:ℂ)
def node (j : ℝ) (p : Ray) := I * slide j p
def mate (j : ℝ) (p : Ray) := I * conj (slide j p)
def chirp (z : ℂ) (v : ℝ) := Complex.exp ((v:ℂ)*z)
def signal (j : ℝ) (p : Ray) (v : ℝ) :=
  arrow p * chirp (node j p) v + conj (arrow p) * chirp (mate j p) v
def probeD (j : ℝ) (p : Ray) (v : ℝ) : ℂ × ℂ :=
  (I*v*chirp (node j p) v, -I*v*chirp (-node j p) v)
def atom (j : ℝ) (p : Ray) (v : ℝ) : Triple := (signal j p v,probeD j p v)
def interfer (j : ℝ) (p q : Ray) (v : ℝ) := signal j p v - signal j q v

lemma proj_formula (p : Ray) (z : ℂ) :
    p.2.1 * proj p.2.2 z = (arrow p * z).re := by
  simp [proj,arrow,horiz,vert];ring

lemma arrow_norm (p : Ray) : ‖arrow p‖ ≤ 2*|p.2.1| * ‖p.2.2‖ := by
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_I,mul_one,norm_real,norm_real,horiz,vert,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le p.2.2) (abs_nonneg p.2.1))
    (mul_le_mul_of_nonneg_right (norm_snd_le p.2.2) (abs_nonneg p.2.1))).trans_eq
  ring

lemma signal_zero (j : ℝ) (p : Ray) : signal j p 0 = 2*(horiz p:ℂ) := by
  simp [signal,chirp,arrow]; ring

lemma signal_slope (j : ℝ) (p : Ray) :
    deriv (signal j p) 0 = 2*I*(travel j p:ℂ) := by
  have he : signal j p = fun v => Band.stem (arrow p) (node j p) 0 v +
      Band.stem (conj (arrow p)) (mate j p) 0 v := by ext1; simp [signal,Band.stem,chirp]
  rw [he,(((Band.stem_runs _ _ 0).sum (Band.stem_runs _ _ 0)) 0).deriv]
  apply Complex.ext <;> simp [Band.stem,arrow,node,mate,slide,travel] <;> ring

lemma signal_diff (j : ℝ) (p : Ray) : Differentiable ℝ (signal j p) := by
  unfold signal chirp
  fun_prop

lemma interfer_slope (j : ℝ) (p q : Ray) :
    deriv (interfer j p q) 0 = 2*I*((travel j p-travel j q:ℝ):ℂ) := by
  rw [show interfer j p q = signal j p - signal j q by rfl,
    deriv_sub (signal_diff j p 0) (signal_diff j q 0),signal_slope,signal_slope,ofReal_sub]
  ring

lemma signal_four (j : ℝ) (p : Ray) :
    signal j p = Band.four (arrow p) (node j p) (conj (arrow p)) (mate j p)
      0 0 0 0 0 := by
  ext1 t;simp [signal,chirp,Band.four,Band.stem]

lemma interfer_four (j : ℝ) (p q : Ray) :
    interfer j p q = Band.four (arrow p) (node j p) (conj (arrow p)) (mate j p)
    (-(arrow q)) (node j q) (-conj (arrow q)) (mate j q) 0 := by
  ext1 t;simp [interfer,signal,chirp,Band.four,Band.stem];ring

lemma interfer_ct (j : ℝ) (p q : Ray) : Continuous (interfer j p q) := by
  rw [interfer_four]; exact (Band.four_runs _ _ _ _ _ _ _ _ _).ct
end Osc
end
end PartSignal

section PartGram
noncomputable section
namespace Osc
open Complex
open scoped ComplexConjugate

abbrev Vec := ℂ × (ℂ × ℂ) × (ℂ × ℂ)
abbrev Mat := ℂ × ℂ × ℂ × ℂ

def tie (a b : Triple) : Vec := (a.1-b.1,(a.2.1,conj a.2.2),(b.2.1,conj b.2.2))
def act (x : Vec) := duo x.1 (x.2.1.1,conj x.2.1.2) (x.2.2.1,conj x.2.2.2)
def gram (y x : Vec) : Mat :=
  (conj y.1 * x.1 / 4,
    (conj y.1 * x.2.1.1 + x.1 * conj y.2.1.2)/2,
    (conj y.2.2.1 * x.1 + x.2.2.2 * conj y.1)/2,
    x.2.1.1 * conj y.2.2.1 + conj y.2.1.2 * x.2.2.2)
def realGram (x : Mat) : Cov := ⟨x.1.re,x.2⟩
def covar (x : Vec) := realGram (gram x x)

lemma act_tie (a b : Triple) : act (tie a b) = both a b := by simp [act,tie,both]
lemma act_stats (x : Vec) : stats (act x) = covar x := by
  simp only [act,stats_duo,covar,realGram,gram,contractions,contract,pairing,
    map_div₀,map_ofNat,map_add,map_mul,starRingEnd_self_apply]
  refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl))
  · dsimp only;rw [mul_comm (conj x.1) x.1,Complex.mul_conj,normSq_eq_norm_sq,show (4:ℂ) = ((4:ℝ):ℂ) by norm_num,← ofReal_div,ofReal_re]
  dsimp;ring

lemma gram_add (a b x : Vec) : gram (a+b) x = gram a x + gram b x := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [gram] <;> ring
lemma add_gram (x a b : Vec) : gram x (a+b) = gram x a + gram x b := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [gram] <;> ring
lemma gram_sub (a b x : Vec) : gram (a-b) x = gram a x - gram b x := by
  rw [eq_sub_iff_add_eq,← gram_add,sub_add_cancel]
lemma sub_gram (x a b : Vec) : gram x (a-b) = gram x a - gram x b := by
  rw [eq_sub_iff_add_eq,← add_gram,sub_add_cancel]

lemma gram_pad (a b : ℂ) (x y : Vec) : gram (a • x) (b • y) = (conj a*b) • gram x y := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [gram] <;> ring

lemma gram_rot {a : ℂ} (ha : ‖a‖ = 1) (x y : Vec) : gram (a • x) (a • y) = gram x y := by
  rw [gram_pad,mul_comm (conj a),Complex.mul_conj,normSq_eq_norm_sq,ha,one_pow,ofReal_one,one_smul]

lemma realGram_le (x : Mat) : ‖realGram x‖ ≤ ‖x‖ :=
  max_le_max (abs_re_le_norm _) le_rfl

lemma realGram_sub (x y : Mat) : realGram (x-y) = realGram x-realGram y := rfl
lemma realGram_add (x y : Mat) : realGram (x+y) = realGram x+realGram y := rfl
end Osc
end
end PartGram

section PartGramNorm
noncomputable section
namespace Osc
open Complex
open scoped ComplexConjugate
variable {x y z : Vec} {B H : ℝ}

lemma vec_le {x : Vec} (hx : ‖x‖ ≤ B) :
    ‖x.1‖ ≤ B ∧ (‖x.2.1.1‖ ≤ B ∧ ‖x.2.1.2‖ ≤ B) ∧ (‖x.2.2.1‖ ≤ B ∧ ‖x.2.2.2‖ ≤ B) := by
  simpa only [Prod.norm_def,max_le_iff] using hx

lemma gram_bound (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ H) : ‖gram y x‖ ≤ 2*(B*H) := by
  obtain ⟨ha,⟨hb,hc⟩,hd,he⟩ := vec_le hx
  obtain ⟨hf,⟨hg,hh⟩,hi,hj⟩ := vec_le hy
  have hn := mul_nonneg ((norm_nonneg _).trans hx) ((norm_nonneg _).trans hy)
  have hm {a b : ℂ} (hu : ‖a‖ ≤ B) (hv : ‖b‖ ≤ H) : ‖a*conj b‖ ≤ B*H := by
    rw [norm_mul,norm_conj];exact mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu)
  have hq {a b : ℂ} (hu : ‖a‖ ≤ B) (hv : ‖b‖ ≤ H) : ‖conj b*a‖ ≤ B*H := by
    rw [mul_comm];exact hm hu hv
  simp only [gram,Prod.norm_def,max_le_iff,norm_div,show ‖(4:ℂ)‖=4 by norm_num,
    show ‖(2:ℂ)‖=2 by norm_num]
  exact ⟨by linarith [hq ha hf],by linarith [Jet.bound_add (hq hb hf) (hm ha hh)],
    by linarith [Jet.bound_add (hq ha hi) (hm he hf)],
    by linarith [Jet.bound_add (hm hb hi) (hq he hh)]⟩

lemma gram_diff (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (hd : ‖x-y‖ ≤ H) :
    ‖gram x x-gram y y‖ ≤ 4*B*H := by
  rw [show gram x x-gram y y = gram (x-y) x+gram y (x-y) by rw [gram_sub,sub_gram];abel]
  exact (norm_add_le _ _).trans ((add_le_add (gram_bound hx hd)
    (gram_bound hd hy)).trans_eq (by ring))

lemma covar_diff (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (hd : ‖x-y‖ ≤ H) :
    ‖covar x-covar y‖ ≤ 4*B*H := by
  rw [covar,covar,← realGram_sub]
  exact (realGram_le (gram x x-gram y y)).trans (gram_diff hx hy hd)
lemma covar_le (hx : ‖x‖ ≤ B) : ‖covar x‖ ≤ 2*(B*B) :=
  (realGram_le _).trans (gram_bound hx hx)
lemma covar_nn (x : Vec) : 0 ≤ (covar x).1 := by rw [← act_stats];exact stats_nn _
lemma covar_val (x : Vec) : (covar x).1 = ‖x.1‖^2/4 := by rw [← act_stats];simp [act,stats_duo,contractions]
lemma act_axis (hx : ‖x‖ ≤ B) : Axis (act x) (2*B) := by
  obtain ⟨ha,⟨hb,hc⟩,hd,he⟩ := vec_le hx
  exact duo_axis (by linarith [norm_nonneg x.1]) (by rw [norm_conj];linarith)
    (by rw [norm_conj];linarith)
end Osc
end
end PartGramNorm
