import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z28Cloud
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z19Support

section PartBiWave
noncomputable section
namespace Shape
open Quarter Finset PowerSeries Complex
open scoped Classical

def expected (K k : ℕ) : Wave := ∑ e, letter (mBlk K e) (mean K k e)
def meanP (K k : ℕ) : PS := ex (mon 1 (expected K k))
def front (k : ℕ) {K : ℕ} (ω : Pick K) := banded k (gate K) ω * meanP K k
def pairW (k : ℕ) {K : ℕ} (ω : Pick K) (l r : ℕ) :=
  PowerSeries.coeff l (banded k (gate K) ω) * PowerSeries.coeff r (meanP K k)
def rawW (k : ℕ) {K : ℕ} (ω : Pick K) (l r : ℕ) :=
  PowerSeries.coeff l (coreP k ω) * PowerSeries.coeff r (meanP K k)

variable {K k l r : ℕ} {ω : Pick K}
lemma expected_eq (hK : minK ≤ (K:ℝ)) (k : ℕ) (t : ℝ) :
    expected K k t = E1Sum K k (-((t:ℂ)*I)) := by
  rw [expected,wave_sum,E1Sum]
  exact sum_congr rfl fun e _ => by
    rw [neg_neg,cast_cpow _ (mpos hK e)];rfl

lemma meanP_val (k r K : ℕ) (t : ℝ) :
    PowerSeries.coeff r (meanP K k) t = expected K k t ^ r / r.factorial := by
  rw [meanP,ex,read_sub_mon,coeff_exp,Pi.mul_apply,Pi.pow_apply]
  simp [Pi.algebraMap_apply,div_eq_inv_mul]

lemma meanP_row (hK : minK ≤ (K:ℝ)) (k r : ℕ) (t : ℝ) :
    PowerSeries.coeff r (meanP K k) t = ∑ n ∈ ps K r, (pw K k r n:ℂ) * atom (Real.log n) t := by
  rw [meanP_val,expected_eq hK,←pw_spec hK];rfl

lemma strip_expected (hK : minK ≤ (K:ℝ)) (k : ℕ) :
    Supp (blockL K) (blockL K+3) (expected K k) :=
  Supp.sum _ _ fun e _ => (letter_encl (horizon hK e).1 (horizon hK e).2 _).supp

lemma strip_meanP (hK : minK ≤ (K:ℝ)) (k : ℕ) :
    Strip (blockL K) (blockL K+3) (meanP K k) :=
  (strip_expected hK k).strip.ex (mon_const (by decide) _)

lemma Stage.front_strip (h : Stage k ω) :
    Strip (blockL K) (blockL K+4) (front k ω) :=
  (strip_banded h.hK _ _ h.hr).mul ((strip_meanP h.hK k).mono le_rfl (by unfold blockL;linarith))

lemma Stage.pair_supp (h : Stage k ω) (l r : ℕ) :
    Supp (ledge K (l+r)) (wall K (l+r)) (pairW k ω l r) := by
  rw [ledge_add,wall_add]
  exact (strip_banded h.hK _ _ h.hr l).mul
    ((strip_meanP h.hK k r).mono le_rfl (by unfold wall;gcongr;norm_num))

lemma pairW_zero (k : ℕ) (ω : Pick K) (r : ℕ) :
    pairW k ω 0 r = rawW k ω 0 r := by
  rw [pairW,rawW,banded,map_sub,coeff_zero_eq_constantCoeff,flat_const,sub_zero]
lemma pairW_pos (k : ℕ) (ω : Pick K) (hl : 1 ≤ l) (r : ℕ) :
    pairW k ω l r = rawW k ω l r * (1-kernel (gate K) l) := by
  rw [pairW,rawW,banded_coeff _ _ _ hl,mul_right_comm]

lemma Stage.expec_bound (h : Stage k ω) (hRH : RiemannHypothesis) (t : ℝ) :
    ‖expected K k t‖ ≤ growth t := by
  rw [expected_eq h.hK]
  apply (E1_bound hRH h.hK k (by simp)).trans
  simp only [neg_re,mul_I_re,ofReal_im,neg_zero,Real.rpow_zero,mul_one,
    neg_im,mul_I_im,ofReal_re,abs_neg]
  refine (mul_le_of_le_one_left (Real.log_nonneg (by linarith [abs_nonneg t])) ?_).trans
    (growth_log t)
  rw [div_le_one (by linarith [(aBox_bounds h.hK).hlogN])]
  linarith [h.hL,(aBox_bounds h.hK).hlogN]

lemma Scale.qdust (h : Scale K) : 22 / quiet K ≤ dust := by
  rw [div_le_iff₀ h.qpos,dust];linarith [h.qbig,h.size]

lemma Stage.meanP_bound (h : Stage k ω) (hRH : RiemannHypothesis) (r : ℕ) (t : ℝ) :
    ‖PowerSeries.coeff r (meanP K k) t‖ ≤ quiet K ^ r * (3*(1+|t|)^dust) := by
  rw [meanP_val,norm_div,norm_pow,norm_natCast]
  have hq := h.toScale.qpos
  have hg := growth_pos t
  have hd := dust_pos
  have hh : ‖expected K k t‖ ≤ quiet K * (dust * growth t) := by
    rw [←mul_assoc]
    apply (h.expec_bound hRH t).trans
    apply le_mul_of_one_le_left hg.le
    linarith [(div_le_iff₀ hq).mp h.toScale.qdust]
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hh r) (by positivity)).trans
  rw [mul_pow,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Real.pow_div_factorial_le_exp _ (by positivity) _).trans
  rw [growth,mul_add,mul_one,Real.exp_add,mul_comm dust,←Real.rpow_def_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_right exp_dust (by positivity)
end Shape
end
end PartBiWave

section PartDouble
noncomputable section
namespace Shape
open Quarter Finset Complex
open scoped Classical
variable {K k l r j : ℕ} {ω : Pick K} {u v δ : ℝ}

def crown (K j : ℕ) := ledge K j + 3*j
lemma crown_add (K l r : ℕ) : crown K (l+r) = crown K l + crown K r := by
  rw [crown,ledge_add,crown,crown];push_cast;ring
lemma scale_log (hK : minK ≤ (K:ℝ)) {n : ℕ}
    (hb : base K^j ≤ (n:ℝ) ∧ (n:ℝ) ≤ (cap K:ℝ)^j) :
    ledge K j ≤ Real.log n ∧ Real.log n ≤ crown K j := by
  have hx : 0 < base K := (aBox_bounds hK).hN_pos
  have hp := pow_pos hx j
  have hu := Real.log_le_log hp hb.1
  have hv := Real.log_le_log (hp.trans_le hb.1) hb.2
  rw [Real.log_pow] at hu
  rw [cap_cast,Real.log_pow,Real.log_mul (by norm_num) hx.ne'] at hv
  refine ⟨hu,?_⟩
  unfold crown ledge blockL
  nlinarith [mul_le_mul_of_nonneg_left log9 (Nat.cast_nonneg (α:=ℝ) j)]

def Stage.plain (h : Stage k ω) (l r : ℕ) : Ribbon (ledge K (l+r)) (crown K (l+r)) where
  index := ↥(layers K l) × ↥(ps K r)
  site := fun p => Real.log (raw K p.1.val) + Real.log p.2.val
  amp := fun p => coeff k ω p.1.val * pw K k r p.2.val
  support := by
    rintro ⟨⟨J,hJ⟩,⟨n,hn⟩⟩
    have h1 := scale_log h.hK (layer_bounds hJ)
    have h2 := scale_log h.hK (n:=n) (j:=r) (by rw [cap_cast];exact ps_bounds hn)
    rw [ledge_add,crown_add]
    exact ⟨add_le_add h1.1 h2.1,add_le_add h1.2 h2.2⟩

lemma Stage.plain_scan (h : Stage k ω) (l r : ℕ) (x : ℝ) :
    (h.plain l r).scan saw x = comb k ω l r x := by
  rw [Ribbon.scan,comb_row]
  change (∑ p : ↥(layers K l) × ↥(ps K r),
    (coeff k ω p.1.val * pw K k r p.2.val) *
      saw (x * Real.exp (-(Real.log (raw K p.1.val)+Real.log p.2.val)))) = _
  rw [Fintype.sum_prod_type]
  rw [←sum_attach (layers K l)]
  refine sum_congr rfl fun J _ => ?_
  rw [←sum_attach (ps K r)]
  refine sum_congr rfl fun n _ => ?_
  have hr : 0 < (raw K J.val:ℝ) := by exact_mod_cast raw_pos h.hK J.val
  have hn : 0 < (n.val:ℝ) := by exact_mod_cast ps_pos h.hK n.prop
  rw [Real.exp_neg,Real.exp_add,Real.exp_log hr,Real.exp_log hn,Nat.cast_mul,div_eq_mul_inv]

lemma Stage.plain_signal (h : Stage k ω) (l r : ℕ) : (h.plain l r).signal = rawW k ω l r := by
  ext t : 1
  rw [Ribbon.signal,wave_sum,rawW,Pi.mul_apply,coreP_coeff h.hK,meanP_row h.hK,sum_mul]
  change (∑ p : ↥(layers K l) × ↥(ps K r), (↑(coeff k ω p.1.val * pw K k r p.2.val):ℂ) *
      atom (Real.log (raw K p.1.val)+Real.log p.2.val) t) = _
  rw [Fintype.sum_prod_type,←sum_attach (layers K l)]
  refine sum_congr rfl fun J _ => ?_
  rw [mul_sum,←sum_attach (ps K r)]
  refine sum_congr rfl fun n _ => ?_
  rw [atom_add,Pi.mul_apply,ofReal_mul];ring

namespace Ribbon
def double (p : Ribbon u v) (z : ℝ) (hd : 0 ≤ δ) (he : δ ≤ 1) : Ribbon u (v+1) where
  index := Bool × p.index
  amp := fun i => if i.1 then -(p.amp i.2 * z) else p.amp i.2
  site := fun i => if i.1 then p.site i.2+δ else p.site i.2
  support := by
    rintro ⟨b,i⟩
    have hh := p.support i
    cases b <;> simp <;> constructor <;> linarith [hh.1,hh.2]

lemma double_scan (p : Ribbon u v) (z : ℝ) (hd : 0 ≤ δ) (he : δ ≤ 1) (f : ℝ → ℝ) (x : ℝ) :
    (p.double z hd he).scan f x = p.scan f x - z*p.scan f (x*Real.exp (-δ)) := by
  rw [scan,scan,scan]
  change (∑ i : Bool × p.index, (if i.1 then -(p.amp i.2 * z) else p.amp i.2) *
      f (x * Real.exp (-(if i.1 then p.site i.2+δ else p.site i.2)))) = _
  rw [Fintype.sum_prod_type,Fintype.sum_bool,mul_sum]
  simp only [Bool.false_eq_true,↓reduceIte]
  rw [←sum_add_distrib,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => by
    rw [neg_add_rev, Real.exp_add,←mul_assoc x]; ring

lemma double_signal (p : Ribbon u v) (z : ℝ) (hd : 0 ≤ δ) (he : δ ≤ 1) :
    (p.double z hd he).signal = p.signal - val z * (p.signal * atom δ) := by
  ext t : 1
  rw [signal,wave_sum,signal]
  change (∑ i : Bool × p.index, (↑(if i.1 then -(p.amp i.2 * z) else p.amp i.2):ℂ) *
      atom (if i.1 then p.site i.2+δ else p.site i.2) t) = _
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Bool.false_eq_true,↓reduceIte,Pi.sub_apply,Pi.mul_apply,val,wave_sum]
  rw [sum_mul,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [atom_add,Pi.mul_apply];push_cast;ring
end Ribbon
end Shape
end
end PartDouble

section PartHeads
noncomputable section
namespace Shape
open Quarter Finset PowerSeries
open scoped Classical

def leftRate := (1:ℝ)/4-900*chip
def strength (m : ℕ) (F : ℝ) := 10000*Real.exp (leftRate*m + tailRate*F)
def useShift (l : ℕ) : ℝ := if l=0 then 0 else 1
def moved (k : ℕ) {K : ℕ} (ω : Pick K) (l r : ℕ) (δ : ℝ) : Wave :=
  rawW k ω l r - val (useShift l) * (rawW k ω l r * atom δ)
lemma strength_pos (m : ℕ) (F : ℝ) : 0 < strength m F := by unfold strength;positivity

variable {K k l r j : ℕ} {ω : Pick K} {F x δ : ℝ}

lemma Scale.head_ineq (h : Scale K) (j : ℕ) (F : ℝ) :
    3 * Ribbon.span (ledge K j) (crown K j+1)^2 *
        (5*Real.exp (headBudget (ledge K j) F)) ≤ strength (age K j) F := by
  have hu : (1/4-1000*chip)*ledge K j + 6*j ≤ leftRate * age K j := by
    have hl := h.ledge_hi j
    have he : 10^34*(j:ℝ) ≤ (age K j:ℝ) := by
      rw [age,Nat.cast_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left h.huge (by positivity)
    unfold top dust at hl
    unfold leftRate chip
    linarith [Nat.cast_nonneg (α:=ℝ) (age K j)]
  have h4 : 3*5 * Real.exp 4 ≤ 10000 := by
    have hh := pow_le_pow_left₀ (Real.exp_pos 1).le
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 4
    rw [←Real.exp_nat_mul] at hh;norm_num at hh;linarith
  rw [strength,Ribbon.span, ←Real.exp_nat_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le)
  rw [mul_mul_mul_comm,←Real.exp_add,mul_assoc (3*5),←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp,crown,headBudget,headRate,Nat.cast_ofNat]
  linarith

lemma Stage.delta_small (h : Stage k ω) (he : δ ≤ 1/gate K^l) : δ ≤ 1 :=
  he.trans ((div_le_one (pow_pos (zero_lt_one.trans_le h.hr) _)).mpr (one_le_pow₀ h.hr))

lemma Scale.band_cover (h : Scale K) (hj : 1 ≤ j) :
    (age K j:ℝ) ≤ ledge K j ∧ crown K j + 1 ≤ top (age K j) := by
  have hh := h.range hj
  refine ⟨by linarith [hh.2.1],?_⟩
  have he := hh.2.2
  unfold wall at he
  unfold crown ledge
  linarith [Nat.cast_nonneg (α:=ℝ) j]

lemma Stage.moved_scan (h : Stage k ω) (hRH : RiemannHypothesis) (l r : ℕ)
    (hd : 0 ≤ δ) (he : δ ≤ 1/gate K^l) (b : Bool) (hx : 0 ≤ x)
    (hf : 0 ≤ F) (hu : x ≤ Real.exp (ledge K (l+r)+F)) :
    |((h.plain l r).double (useShift l) hd (h.delta_small he)).scan (readout b) x| ≤
      strength (age K (l+r)) F := by
  apply le_trans _ (h.toScale.head_ineq (l+r) F)
  apply Ribbon.read_bound _ b hx (by unfold crown;linarith [Nat.cast_nonneg (α:=ℝ) (l+r)]) (by positivity)
  intro y hy hh
  rw [Ribbon.double_scan,h.plain_scan,h.plain_scan]
  have hv := h.loTest hRH l r hy hf (hh.trans hu) hd he
  by_cases hl : l = 0 <;> simpa [useShift,Shape.loTest,hl] using hv

lemma Stage.moved_signal (h : Stage k ω) (l r : ℕ) (hd : 0 ≤ δ) (he : δ ≤ 1/gate K^l) :
    ((h.plain l r).double (useShift l) hd (h.delta_small he)).signal = moved k ω l r δ := by
  rw [Ribbon.double_signal,h.plain_signal];rfl

lemma pairW_base (k : ℕ) (ω : Pick K) : pairW k ω 0 0 = 1 := by
  rw [pairW_zero,rawW,coeff_zero_eq_constantCoeff,coreP_const,meanP,
    ex_const (mon_const (by decide) _),one_mul]

lemma pairW_unchanged (k : ℕ) (ω : Pick K) (r : ℕ) (δ : ℝ) :
    moved k ω 0 r δ = pairW k ω 0 r := by
  rw [moved,pairW_zero,useShift,ite_eq_left rfl,show val 0 = 0 by ext; simp [val],zero_mul,sub_zero]

lemma pairW_shifted (k : ℕ) (ω : Pick K) (hl : 1 ≤ l) (r : ℕ) (δ : ℝ) :
    moved k ω l r δ = rawW k ω l r - rawW k ω l r * atom δ := by
  rw [moved,useShift,ite_eq_right (by omega),show val 1 = 1 by ext;simp [val],one_mul]
end Shape
end
end PartHeads

section PartAveraging
noncomputable section
namespace Shape
open Quarter MeasureTheory Set
open scoped Classical

structure Averaging (d : ℝ) (f : Wave) : Prop where
  encl : Encl 0 d 1 f
  test : ∀ ψ : Wave, Integrable ψ → ∀ c : ℂ, ∀ D : ℝ,
    (∀ y, 0 ≤ y → y ≤ d → ‖c - act (atom y) ψ‖ ≤ D) → ‖c - act f ψ‖ ≤ D

variable {d e : ℝ} {f g ψ : Wave}

lemma Averaging.mul (h : Averaging d f) (k : Averaging e g) : Averaging (d+e) (f*g) where
  encl := by simpa using h.encl.mul k.encl
  test := by
    intro ψ hp c D hu
    rw [act_assoc]
    apply h.test _ (k.encl.integrable hp)
    intro x hx hd
    rw [←act_assoc,mul_comm,act_assoc]
    apply k.test _ ((encl_atom _).integrable hp)
    intro y hy he
    rw [act_atom]
    exact hu _ (add_nonneg hy hx) (by linarith)

lemma Averaging.pow (h : Averaging d f) (n : ℕ) : Averaging (n*d) (f^n) := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul]
    exact ⟨encl_one,fun ψ hp c D hu => by simpa [atom_zero] using hu 0 le_rfl le_rfl⟩
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,pow_succ]; exact ih.mul h

lemma atom_act_cont (hp : Integrable ψ) : Continuous fun x => act (atom x) ψ := by
  refine continuous_of_dominated (bound:=fun t => ‖ψ t‖)
    (fun x => (atom_cont x).aestronglyMeasurable.mul hp.aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun t => by simp [atom_norm]) hp.norm
    (Filter.Eventually.of_forall fun t => ?_)
  exact (atom_at_cont id continuous_id t).mul continuous_const

lemma box_avg (hd : 0 ≤ d) : Averaging d (box d) where
  encl := box_encl hd
  test := by
    intro ψ hp c D hu
    have hh := average_swap (μ:=volume.restrict (Ioc (0:ℝ) 1))
      (b:=fun _ => 1) (u:=fun x => d*x) (by simp) (by fun_prop) hp
    unfold average at hh
    simp only [Complex.ofReal_one,one_mul] at hh
    unfold box;rw [hh]
    have hi : IntegrableOn (fun x => act (atom (d*x)) ψ) (Ioc (0:ℝ) 1) :=
      ((atom_act_cont hp).comp (continuous_const.mul continuous_id)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hx : c - (∫ x in Ioc (0:ℝ) 1, act (atom (d*x)) ψ) =
        ∫ x in Ioc (0:ℝ) 1, c-act (atom (d*x)) ψ := by
      rw [integral_sub (by simp) hi];simp
    rw [hx]
    have he := norm_integral_le_of_norm_le
      (μ:=volume.restrict (Ioc (0:ℝ) 1)) (f:=fun x => c-act (atom (d*x)) ψ)
      (g:=fun _ => D) (by simp) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hu _ (mul_nonneg hd hx.1.le) (mul_le_of_le_one_right hd hx.2))
    simpa using he

lemma kernel_avg (hR : 1 ≤ d) (l : ℕ) : Averaging (1/d^l) (kernel d l) := by
  have hd : 0 < d := by linarith
  have hv := (box_avg (d:=step d l) (by unfold step;positivity)).pow 4
  norm_num only [Nat.cast_ofNat] at hv
  rw [show 4*step d l = 1/d^l by unfold step;ring] at hv
  exact hv
end Shape
end
end PartAveraging
