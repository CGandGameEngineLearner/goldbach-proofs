import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z27Gauge

section PartCloud
noncomputable section
namespace Shape
open Finset PowerSeries
open scoped Classical

structure Budgeted (b : ℝ) (P : PS) : Prop where
  clear : constantCoeff P = 0
  covered : Covered P
  mass : ∀ M, gn M mRate P ≤ b
  spec : ∀ M t, pn M (disc sRate) t P ≤ b * growth t

structure Cloud (P : PS) : Prop where
  mass : ∀ m : ℕ, Encl m (top m) (3*Real.exp (mRate*m)) (PowerSeries.coeff m P)
  spec : ∀ (m : ℕ) (t : ℝ), ‖PowerSeries.coeff m P t‖ ≤ 3*Real.exp (sRate*m) * (1+|t|)^dust

variable {P Q : PS} {f : Wave} {m : ℕ} {b c : ℝ}
lemma Residue.mon (h : Residue m f) : Budgeted (rent m) (mon m f) where
  clear := mon_const (by intro hm;have he := h.size;rw [hm] at he;norm_num at he) _
  covered := Covered.mon h.mass.supp
  mass := fun M => (gn_mon M mRate h.mass).trans (residual_cost h.size)
  spec := fun M t => (pn_mon M sRate t m f).trans (h.spec_cost t)

lemma Budgeted.add (h : Budgeted b P) (g : Budgeted c Q) : Budgeted (b+c) (P+Q) where
  clear := by rw [map_add,h.clear,g.clear,add_zero]
  covered := h.covered.add g.covered
  mass := fun M => (gn_add M mRate h.covered g.covered).trans (add_le_add (h.mass _) (g.mass _))
  spec := fun M t => (pn_add (disc_pos _).le M t _ _).trans
    ((add_le_add (h.spec M t) (g.spec M t)).trans_eq (add_mul ..).symm)

lemma Budgeted.mono (h : Budgeted b P) (hh : b ≤ c) : Budgeted c P :=
  ⟨h.clear,h.covered,fun M => (h.mass M).trans hh,fun M t => (h.spec M t).trans
    (mul_le_mul_of_nonneg_right hh (growth_pos _).le)⟩

lemma Budgeted.sum {ι : Type} (s : Finset ι) (p : ι → PS) (a : ι → ℝ)
    (h : ∀ i ∈ s, Budgeted (a i) (p i)) : Budgeted (∑ i ∈ s, a i) (∑ i ∈ s, p i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact ⟨map_zero _,Covered.zero,by simp,by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma disc_cancel {a x y : ℝ} (h : disc a ^ m * x ≤ y) : x ≤ Real.exp (a*m) * y := by
  rw [disc,←Real.exp_nat_mul,mul_comm (m:ℝ),neg_mul,Real.exp_neg,←div_eq_inv_mul] at h
  rw [mul_comm];exact (div_le_iff₀ (Real.exp_pos _)).mp h

lemma exp_dust : Real.exp dust ≤ 3 := (Real.exp_le_exp.mpr
  (by norm_num [dust] : dust ≤ 1)).trans (by linarith [Real.exp_one_lt_d9])

lemma Budgeted.cloud (h : Budgeted dust P) : Cloud (ex P) where
  mass := by
    intro m
    have hc := (h.covered.ex h.clear).encl m
    have hh := (gn_term mRate (ex P) le_rfl).trans ((gn_ex m mRate h.covered h.clear).trans
      ((Real.exp_le_exp.mpr (h.mass m)).trans exp_dust))
    exact hc.mono le_rfl le_rfl ((disc_cancel hh).trans_eq (mul_comm ..))
  spec := by
    intro m t
    have hh := (pn_coeff (disc_pos sRate).le (ex P) t le_rfl).trans
      ((pn_ex (disc_pos sRate).le m t h.clear).trans (Real.exp_le_exp.mpr (h.spec m t)))
    refine (disc_cancel hh).trans ?_
    rw [growth,mul_add,mul_one,Real.exp_add,Real.rpow_def_of_pos (by positivity),mul_comm (Real.log _)]
    calc
      _ ≤ Real.exp (sRate*m) * (3 * Real.exp (dust * Real.log (1+|t|))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right exp_dust (by positivity)) (by positivity)
      _ = _ := by ring

lemma Cloud.covered (h : Cloud P) : Covered P := fun m => (h.mass m).supp
end Shape
end
end PartCloud

section PartInterpolate
noncomputable section
namespace Shape
open Quarter
open scoped Classical

def headRate : ℝ := 1/4-1000*chip
def tailRate : ℝ := 0.2499992
def wideRate (U V F : ℝ) := (1/4+2*dust)*U + (ds+dust)*V + ds*F
def closeRate (U V F : ℝ) := (1/4+2*dust-rho/2)*U + (1/2+dust)*V + F
def headBudget (U F : ℝ) := headRate*U+tailRate*F
lemma head_pos : 0 < headRate := by norm_num [headRate,chip]
lemma tail_pos : 0 < tailRate := by norm_num [tailRate]
lemma interpolate_head {U V F : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V) (hf : 0 ≤ F) :
    min (wideRate U V F) (closeRate U V F) ≤ headBudget (U+V) F := by
  have e1 := min_le_left (wideRate U V F) (closeRate U V F)
  have e2 := min_le_right (wideRate U V F) (closeRate U V F)
  generalize min (wideRate U V F) (closeRate U V F) = z at *
  unfold wideRate at e1
  unfold closeRate at e2
  unfold headBudget headRate tailRate
  unfold ds dust rho chip at *
  linarith only [hu,hv,hf,e1,e2]

variable {K k l r : ℕ} {ω : Pick K} {F x δ : ℝ}

lemma Scale.ledge_nn (h : Scale K) (n : ℕ) : 0 ≤ ledge K n :=
  mul_nonneg (Nat.cast_nonneg n) h.Lpos.le

lemma Stage.pay_price (h : Stage k ω) (hl : 1 ≤ l) (r : ℕ) :
    price K l r (quiet K) ≤ Real.exp
      ((1/4-ds+2*dust)*ledge K l + dust*ledge K r) := by
  have hq := h.toScale.qpos
  have hx := h.toScale.bpos
  have h1 : 1 ≤ loss K r := Real.one_le_sqrt.mpr (one_le_pow₀ (by linarith [h.hw]))
  have hd := dev_pos K l
  rw [price]
  calc
    _ ≤ (1/base K ^ l)^ds * (quiet K * Real.sqrt K)^l * quiet K^(l+r) := by
      gcongr
      · exact div_le_self (by positivity) h1
      · exact dev_le h.hK hl
    _ = _ := by
      rw [h.toScale.bpow,one_div,←Real.exp_neg,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,
        mul_pow,h.toScale.qpow,h.toScale.qpow,h.toScale.root_exp,←Real.exp_nat_mul,
        ←Real.exp_add,←Real.exp_add,←Real.exp_add,ledge_add]
      unfold ledge;congr 1;ring

lemma Stage.wide (h : Stage k ω) (hl : 1 ≤ l) (r : ℕ) (hx : 0 ≤ x)
    (hu : x ≤ Real.exp (ledge K (l+r)+F)) :
    |comb k ω l r x| ≤ 2*Real.exp (wideRate (ledge K l) (ledge K r) F) := by
  apply (h.mixed l r hl x hx).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (mul_le_mul (Real.rpow_le_rpow hx hu ds_pos.le) (h.pay_price hl r)
    (price_pos h.hK h.toScale.qpos ..).le (by positivity)).trans_eq ?_
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,←Real.exp_add,ledge_add]
  unfold wideRate;congr 1;ring

lemma Stage.pay_short (h : Stage k ω) (l r : ℕ) :
    rough K l (quiet K) (gate K) * (3*(K:ℝ))^r ≤
      Real.exp ((1/4+2*dust-rho/2)*ledge K l + (1/2+dust)*ledge K r) := by
  unfold rough
  have hq := h.toScale.qpos
  have he : 3 ≤ quiet K := by linarith [h.toScale.qhuge]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) K)) r)
    (by positivity : 0 ≤ (quiet K ^2 * Real.sqrt (K/gate K))^l)).trans_eq
  rw [h.toScale.gex,h.toScale.kexp,h.toScale.qex,←Real.exp_sub,Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,←Real.exp_nat_mul _ 2,
    ←Real.exp_add,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_nat_mul,←Real.exp_add]
  unfold ledge;congr 1;push_cast;ring

lemma Stage.close (h : Stage k ω) (hl : 1 ≤ l) (r : ℕ) (hx : 0 ≤ x)
    (hu : x ≤ Real.exp (ledge K (l+r)+F)) (hd : 0 ≤ δ) (he : δ ≤ 1/gate K^l) :
    |comb k ω l r x - comb k ω l r (x*Real.exp (-δ))| ≤
      5*Real.exp (closeRate (ledge K l) (ledge K r) F) := by
  apply (h.toChosen.tilt hl r hx hd he).trans
  rw [h.toScale.bpow,mul_div_assoc,mul_assoc (5 * _)]
  have h1 : x/Real.exp (ledge K (l+r)) ≤ Real.exp F :=
    (div_le_iff₀ (Real.exp_pos _)).mpr (by rw [←Real.exp_add,add_comm];exact hu)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) (h.pay_short l r)
    (by unfold rough;positivity) (by positivity)).trans_eq ?_
  rw [mul_assoc,←Real.exp_add,closeRate,add_comm F]

end Shape
end
end PartInterpolate

section PartGain
noncomputable section
namespace Shape
open Quarter
open scoped Classical
variable {K k l r : ℕ} {ω : Pick K} {F x δ : ℝ}

lemma Stage.gain (h : Stage k ω) (hl : 1 ≤ l) (r : ℕ) (hx : 0 ≤ x)
    (hf : 0 ≤ F) (hu : x ≤ Real.exp (ledge K (l+r)+F))
    (hd : 0 ≤ δ) (he : δ ≤ 1/gate K^l) :
    |comb k ω l r x - comb k ω l r (x*Real.exp (-δ))| ≤
      5*Real.exp (headBudget (ledge K (l+r)) F) := by
  have hy := (mul_le_of_le_one_right hx (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd))).trans hu
  have h1 := (abs_sub ..).trans (add_le_add (h.wide hl r hx hu)
    (h.wide hl r (mul_nonneg hx (Real.exp_pos _).le) hy))
  have h2 := h.close hl r hx hu hd he
  have hh := interpolate_head (h.toScale.ledge_nn l) (h.toScale.ledge_nn r) hf
  rw [←ledge_add] at hh
  rcases min_le_iff.mp hh with ha|ha
  · apply h1.trans
    rw [←add_mul]
    exact mul_le_mul (by norm_num) (Real.exp_le_exp.mpr ha) (Real.exp_pos _).le (by norm_num)
  exact h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ha) (by norm_num))

lemma Stage.no_shift (h : Stage k ω) (hRH : RiemannHypothesis) (r : ℕ) (hx : 0 ≤ x)
    (hf : 0 ≤ F) (hu : x ≤ Real.exp (ledge K (0+r)+F)) :
    |comb k ω 0 r x| ≤ 5*Real.exp (headBudget (ledge K (0+r)) F) := by
  have he := h.toScale.ledge_nn (0+r)
  have hl : 1 ≤ loss K r := Real.one_le_sqrt.mpr (one_le_pow₀ (by linarith [h.hw]))
  rw [comb_base]
  apply (rem_all hRH h.toRaw r hx).trans
  apply (div_le_self (by positivity) hl).trans
  refine (Real.rpow_le_rpow hx hu ds_pos.le).trans (le_trans ?_
    (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num : (1:ℝ) ≤ 5)))
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,Real.exp_le_exp]
  unfold headBudget headRate tailRate ds chip
  linarith

def loTest (K l r : ℕ) (k : ℕ) (ω : Pick K) (δ x : ℝ) :=
  comb k ω l r x - if l = 0 then 0 else comb k ω l r (x*Real.exp (-δ))

lemma Stage.loTest (h : Stage k ω) (hRH : RiemannHypothesis) (l r : ℕ)
    (hx : 0 ≤ x) (hf : 0 ≤ F) (hu : x ≤ Real.exp (ledge K (l+r)+F))
    (hd : 0 ≤ δ) (he : δ ≤ 1/gate K^l) :
    |Shape.loTest K l r k ω δ x| ≤ 5*Real.exp (headBudget (ledge K (l+r)) F) := by
  rw [Shape.loTest];split
  · subst l;rw [sub_zero];exact h.no_shift hRH r hx hf hu
  exact h.gain (by omega) r hx hf hu hd he

end Shape
end
end PartGain

section PartStepTest
noncomputable section
namespace Shape
open Quarter Finset Complex
open scoped Classical ArithmeticFunction.Moebius

def prefixTest (x : ℝ) : ℝ := if 1 ≤ x then 1 else 0
def digit (x : ℝ) : ℝ := (⌊x⌋₊:ℝ)-2*(⌊x/2⌋₊:ℝ)
def readout (b : Bool) : ℝ → ℝ := if b then prefixTest else digit

lemma digit_eq (x : ℝ) : digit x = saw x - 2*saw (x/2) := by
  unfold digit saw;ring

lemma prefix_count (x : ℝ) : prefixTest x = if 1 ≤ ⌊x⌋₊ then 1 else 0 := by
  have h1 : 1 ≤ x ↔ 1 ≤ ⌊x⌋₊ := by
    rw [←Nat.one_le_floor_iff]
  exact if_congr h1 rfl rfl

lemma mob_count (y D : ℕ) (hy : y ≤ D) :
    ((if 1 ≤ y then 1 else 0):ℂ) = ∑ d ∈ Icc 1 D, (μ d:ℂ)* ↑(y/d : ℕ) := by
  have h := Endpoint.conv_bil (Icc_subset_Icc_right (a:=1) hy)
    (μ : ArithmeticFunction ℂ) Endpoint.zetaA (fun _ => 1)
  rw [show (μ:ArithmeticFunction ℂ) * Endpoint.zetaA = 1 by
    exact ArithmeticFunction.coe_moebius_mul_coe_zeta] at h
  refine Eq.trans ?_ (h.trans ?_)
  · simp [ArithmeticFunction.one_apply]
  rw [Endpoint.bil]
  refine sum_congr rfl fun d hd => ?_
  have h1 := (mem_Icc.mp hd).1
  have h2 : (Icc 1 D).filter (fun v => d*v ∈ Icc 1 y) = Icc 1 (y/d) := by
    ext v
    simp only [mem_filter,mem_Icc,Nat.le_div_iff_mul_le h1,mul_comm v d]
    constructor
    · exact fun h => ⟨h.1.1,h.2.2⟩
    · rintro ⟨hv,hdv⟩
      exact ⟨⟨hv,(Nat.le_mul_of_pos_left _ h1).trans (hdv.trans hy)⟩,Nat.mul_pos h1 hv,hdv⟩
  rw [←sum_filter,h2]
  have hh (v) (hv : v ∈ Icc 1 (y/d)) :
      (μ:ArithmeticFunction ℂ) d * Endpoint.zetaA v * 1 = (μ d:ℂ) := by
    rw [Endpoint.zetaA_of_pos (mem_Icc.mp hv).1,ArithmeticFunction.intCoe_apply];ring
  rw [sum_congr rfl hh,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_comm]

lemma prefix_floor {x D : ℝ} (h : x ≤ D) :
    prefixTest x = ∑ d ∈ Icc 1 ⌊D⌋₊, (μ d:ℝ) * (⌊x/d⌋₊:ℝ) := by
  apply Complex.ofReal_injective
  rw [prefix_count]
  simp only [Nat.floor_div_natCast,ofReal_sum,ofReal_mul,ofReal_intCast,ofReal_natCast,
    apply_ite Complex.ofReal,ofReal_one,ofReal_zero]
  exact mob_count _ _ (Nat.floor_mono h)

lemma prefix_saw {x D : ℝ} (hx : 0 ≤ x) (h : x < D) :
    prefixTest x = ∑ d ∈ Icc 1 ⌊D⌋₊, (μ d:ℝ)*(saw (x/d) - D*saw (x/d/D)) := by
  rw [prefix_floor h.le]
  refine sum_congr rfl fun d hd => ?_
  have hv := (mem_Icc.mp hd).1
  have hp := hx.trans_lt h
  have hh : x/d < D := (div_le_self hx (by exact_mod_cast hv)).trans_lt h
  rw [saw,saw,Nat.floor_eq_zero.mpr ((div_lt_one hp).mpr hh),Nat.cast_zero,
    zero_sub,mul_neg,mul_div_cancel₀ _ hp.ne',sub_neg_eq_add,sub_add_cancel]

lemma readout_floor (b : Bool) (x : ℝ) : readout b x = readout b (⌊x⌋₊:ℝ) := by
  cases b <;> simp [readout,digit,prefix_count,Nat.floor_div_ofNat]
lemma readout_small (b : Bool) {x : ℝ} (hx : x < 1) : readout b x = 0 := by
  rw [readout_floor,Nat.floor_eq_zero.mpr hx];cases b <;> norm_num [readout,prefixTest,digit]
end Shape
end
end PartStepTest

section PartRibbon
noncomputable section
namespace Shape
open Quarter Finset
open scoped Classical ArithmeticFunction.Moebius

structure Ribbon (l h : ℝ) where
  index : Type
  [fin : Fintype index]
  site : index → ℝ
  amp : index → ℝ
  support : ∀ i, l ≤ site i ∧ site i ≤ h

instance {l h : ℝ} (r : Ribbon l h) : Fintype r.index := r.fin

namespace Ribbon
variable {l h x F D B : ℝ}

def signal (r : Ribbon l h) : Wave := ∑ i, val (r.amp i) * atom (r.site i)
def scan (r : Ribbon l h) (f : ℝ → ℝ) (x : ℝ) :=
  ∑ i, r.amp i * f (x * Real.exp (-r.site i))
def span (l h : ℝ) := Real.exp (h-l+1)

lemma digit_scan (r : Ribbon l h) (x : ℝ) :
    r.scan digit x = r.scan saw x - 2*r.scan saw (x/2) := by
  rw [scan,scan,scan,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [digit_eq,div_mul_eq_mul_div];ring

lemma cut (r : Ribbon l h) (x : ℝ) :
    r.scan prefixTest x = r.scan prefixTest (min x (Real.exp h)) := by
  rcases le_total x (Real.exp h) with h|hh
  · rw [min_eq_left h]
  rw [min_eq_right hh,scan,scan]
  refine sum_congr rfl fun i _ => ?_
  have h1 : 1 ≤ Real.exp h * Real.exp (-r.site i) := by
    rw [←Real.exp_add, Real.one_le_exp_iff];linarith [(r.support i).2]
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)
  rw [prefixTest,prefixTest,if_pos h1,if_pos h2]

lemma invert (r : Ribbon l h) (hx : 0 ≤ x) (hh : x ≤ Real.exp h) (hd : D = span l h) :
    r.scan prefixTest x = ∑ d ∈ Icc 1 ⌊D⌋₊, (μ d:ℝ) *
      (r.scan saw (x/d)-D*r.scan saw (x/d/D)) := by
  have h1 (i : r.index) : x * Real.exp (-r.site i) < D := by
    apply (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_lt
    rw [←Real.exp_add,hd,span,Real.exp_lt_exp]
    linarith [(r.support i).1]
  unfold scan
  simp_rw [prefix_saw (mul_nonneg hx (Real.exp_pos _).le) (h1 _),mul_sum,←sum_sub_distrib,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun i _ => ?_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div];ring

lemma prefix_bound (r : Ribbon l h) (hx : 0 ≤ x) (hh : x ≤ Real.exp h)
    (hl : l ≤ h) (hb : 0 ≤ B)
    (hs : ∀ y, 0 ≤ y → y ≤ x → |r.scan saw y| ≤ B) :
    |r.scan prefixTest x| ≤ 2*span l h ^ 2 * B := by
  let D := span l h
  have hd : 1 ≤ D := Real.one_le_exp_iff.mpr (by linarith)
  have hp := zero_lt_one.trans_le hd
  rw [r.invert hx hh (rfl : D = _)]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _d ∈ Icc 1 ⌊D⌋₊, (B+D*B) := by
      refine sum_le_sum fun d hu => ?_
      have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hu).1
      have hh' := div_le_self hx hd1
      have hh'' := (div_le_self (by positivity : 0 ≤ x/d) hd).trans hh'
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (show |(μ d:ℝ)| ≤ 1 by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d)))).trans ?_
      apply (abs_sub ..).trans
      rw [abs_mul,abs_of_pos hp]
      exact add_le_add (hs _ (by positivity) hh') (mul_le_mul_of_nonneg_left
        (hs _ (by positivity) hh'') hp.le)
    _ ≤ _ := by
      rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.floor_le hp.le) (by positivity)).trans ?_
      change _ ≤ 2*D^2*B
      nlinarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg hp.le hb)]

lemma read_bound (r : Ribbon l h) (b : Bool) (hx : 0 ≤ x) (hl : l ≤ h) (hb : 0 ≤ B)
    (hs : ∀ y, 0 ≤ y → y ≤ x → |r.scan saw y| ≤ B) :
    |r.scan (readout b) x| ≤ 3*span l h ^ 2 * B := by
  have hd : 1 ≤ span l h := Real.one_le_exp_iff.mpr (by linarith)
  have h1 := one_le_pow₀ hd (n:=2)
  cases b
  · change |r.scan digit x| ≤ _
    rw [digit_scan]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [hs x hx le_rfl,hs (x/2) (by positivity) (by linarith),
      mul_le_mul_of_nonneg_right h1 hb]
  · change |r.scan prefixTest x| ≤ _
    rw [r.cut]
    refine (r.prefix_bound (le_min hx (Real.exp_pos _).le) (min_le_right ..) hl hb
      fun y hy hu => hs _ hy (hu.trans (min_le_left ..))).trans ?_
    gcongr;norm_num

end Ribbon
end Shape
end
end PartRibbon
