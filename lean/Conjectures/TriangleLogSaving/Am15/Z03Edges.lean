import Conjectures.TriangleLogSaving.Am15.Z02Grid
import Conjectures.TriangleLogSaving.Br01.Z09Lp
import Conjectures.TriangleLogSaving.Br01
import Conjectures.TriangleLogSaving.Am15.Z01Digits

section PartEdges
noncomputable section
namespace Many.Grid
open Osc (loc freq interval harmonic_upper)
open Finset
variable {K r : ℕ} (g : Grid K)

lemma left_cost : ∑ r ∈ g.left, (r:ℝ)⁻¹ ≤ g.debt := by
  have hs : g.left ⊆ Icc 1 (point g.Q g.m) := by
    intro r hr
    exact mem_Icc.mpr ⟨(axes_mem.mp (g.left_sub hr)).1.le,(mem_filter.mp hr).2.le⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (by intros;positivity)).trans
  exact (harmonic_upper _).trans (by unfold debt;linarith [g.ln_top])

lemma right_cost : ∑ r ∈ g.right, (r:ℝ)⁻¹ ≤ g.debt := by
  let s := Icc 1 (step g.Q*g.n)
  have hd : Disjoint s g.right := by
    rw [disjoint_left]
    intro i hi hr
    exact not_lt_of_ge (mem_filter.mp hr).2 (Nat.lt_succ_iff.mpr (mem_Icc.mp hi).2)
  have hs : s ∪ g.right ⊆ Icc 1 K := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact mem_Icc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans ((Nat.le_succ _).trans g.stop)⟩
    exact mem_Icc.mpr ⟨(axes_mem.mp (g.right_sub h)).1.le,(axes_mem.mp (g.right_sub h)).2.1⟩
  have he := (sum_le_sum_of_subset_of_nonneg hs (f := fun r : ℕ => (r:ℝ)⁻¹)
    (fun r _ _ => inv_nonneg.mpr (Nat.cast_nonneg r))).trans (harmonic_upper K)
  rw [sum_union hd] at he
  have hh : Real.log (point g.Q g.n) ≤ ∑ r ∈ s, (r:ℝ)⁻¹ := by
    simpa only [s,point,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
      log_add_one_le_harmonic (step g.Q*g.n)
  unfold debt;linarith [g.ln_nonneg g.m]

include g in
lemma freq_mem (hr : 1 ≤ r) (hu : r ≤ K) : freq (Real.log K) r ∈ interval := by
  have hk := g.logpos
  have hn : (1:ℝ) ≤ r := by exact_mod_cast hr
  have ha := Real.log_le_log (by linarith : (0:ℝ) < r) (Nat.cast_le.mpr hu)
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hk).mpr (by simpa)),
    sub_le_self _ (div_nonneg (Real.log_nonneg hn) hk.le)⟩

lemma right_freq (hr : r ∈ g.right) : freq (Real.log K) r ≤ g.debt/Real.log K := by
  have ha := Real.log_le_log (Nat.cast_pos.mpr (point_pos _ _)) (Nat.cast_le.mpr (mem_filter.mp hr).2)
  unfold freq loc debt
  rw [← div_self g.logpos.ne',← sub_div]
  apply div_le_div_of_nonneg_right _ g.logpos.le
  linarith [g.ln_nonneg g.m]
end Many.Grid
end
end PartEdges

section PartHarm
noncomputable section
namespace Many.Grid
open Osc (freq Tame bandMean interval modulate)
open Finset
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ} (g : Grid K)

def bandSum (f : ℝ → E) := g.comb (fun r => f (freq (Real.log K) r))

lemma comb_add (f h : ℕ → E) : g.comb (f+h) = g.comb f + g.comb h := by
  simp [comb,smul_add,sum_add_distrib]
lemma comb_sub (f h : ℕ → E) : g.comb (f-h) = g.comb f - g.comb h := by
  simp [comb,smul_sub,sum_sub_distrib]
lemma comb_le {f : ℕ → E} {B : ℝ} (hb : 0 ≤ B) (hf : ∀ r ∈ g.body, ‖f r‖ ≤ B) :
    ‖g.comb f‖ ≤ 2*B := by
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ r ∈ g.body, g.mass r * B) ?_ ?_)
  · refine sum_le_sum (fun r hr => ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (g.mass_nn _)]
    exact mul_le_mul_of_nonneg_left (hf _ hr) (g.mass_nn _)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right g.mass_sum hb

lemma combine {f : ℕ → E} {h : ℝ → E} {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ r ∈ g.body, ‖f r - h (freq (Real.log K) r)‖ ≤ B) :
    ‖g.comb f - bandSum g h‖ ≤ 2*B := by
  change ‖g.comb f - g.comb (fun r => h (freq (Real.log K) r))‖ ≤ _
  rw [← g.comb_sub]
  exact g.comb_le hb hf

lemma body_freq {r : ℕ} (hr : r ∈ g.body) : freq (Real.log K) r ∈ interval :=
  g.freq_mem (axes_mem.mp (g.body_sub hr)).1.le (axes_mem.mp (g.body_sub hr)).2.1

lemma transfer [CompleteSpace E] {f : ℕ → E} {h : ℝ → E} {B D : ℝ}
    (hh : Tame 1 B h) (hd : 0 ≤ D)
    (hf : ∀ r ∈ g.body, ‖f r - h (freq (Real.log K) r)‖ ≤ D) :
    ‖g.comb f - bandMean h‖ ≤ 2*D+g.debt/Real.log K*B := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (bandSum g h) _).trans
  apply add_le_add (g.combine hd hf)
  exact g.quadrature ⟨hh.nn,hh.ct,hh.val,fun t ht v hv =>
    (hh.lip _ ht _ hv).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right g.log hh.nn) (abs_nonneg _))⟩

lemma far {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    {f : ℝ → U} {B d : ℝ} (hf : Tame 1 B f) (hd : 4 ≤ |d|) (hu : |d| ≤ 40*Real.log K) :
    ‖g.bandSum (modulate d f)‖ ≤ g.debt/Real.log K * (41*B) + 8*B/|d| := by
  apply (norm_le_norm_sub_add _ (bandMean (modulate d f))).trans
  apply add_le_add (g.quadrature (hf.mod g.log hu))
  rw [bandMean,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (hf.cancel hd)
end Many.Grid
end
end PartHarm

section PartProxy
noncomputable section
namespace Many
open Osc (Tame Vec freq Cov covar ideal twistAt twist_norm gram_rot covar_diff)
open Finset Complex
open scoped ComplexConjugate

def actualCov {K : ℕ} (g : Grid K) (f : ℕ → Vec) := g.comb (fun r => covar (f r))

structure Proxy {K : ℕ} (g : Grid K) (η : ℕ → ℂ) (j : ℝ) (f : ℕ → Vec)
    (F : ℝ → Vec) (B D : ℝ) : Prop where
  tune : Tame 1 B F
  cost : D ≤ B
  nn : 0 ≤ D
  shade : ∀ r ∈ g.body, ‖η r‖ = 1
  anchor : ∃ e : ℂ, ‖e‖ = 1 ∧ ∀ r ∈ g.body, let v := freq (Real.log K) r
                          ‖f r - twistAt η j e r v • F v‖ ≤ D

variable {K r : ℕ} {g : Grid K} {η : ℕ → ℂ} {j k B D : ℝ}
    {f h : ℕ → Vec} {F H : ℝ → Vec} {e a : ℂ}

lemma Proxy.form (hp : Proxy g η j f F B D) (hr : r ∈ g.body) (he : ‖e‖ = 1) :
    let v := freq (Real.log K) r
    ‖twistAt η j e r v • F v‖ ≤ B := by
  dsimp only
  rw [norm_smul,twist_norm (hp.shade _ hr) he,one_mul]
  exact hp.tune.val _ (g.body_freq hr)

lemma Proxy.bound (hp : Proxy g η j f F B D) (hr : r ∈ g.body) : ‖f r‖ ≤ 2*B := by
  obtain ⟨e,he,ht⟩ := hp.anchor
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add ((ht _ hr).trans hp.cost)
    (hp.form hr he)).trans_eq (two_mul _).symm)

lemma Proxy.near (hp : Proxy g η j f F B D) :
    ‖actualCov g f-ideal F‖ ≤ 2*(4*(2*B)*D)+g.debt/Real.log K*(4*(B*B)) := by
  have hb := hp.tune.nn;have hd := hp.nn
  refine g.transfer hp.tune.covar (by positivity) (fun r hr => ?_)
  obtain ⟨e,he,ht⟩ := hp.anchor
  have hh := covar_diff (hp.bound hr) ((hp.form hr he).trans (by linarith : B ≤ 2*B)) (ht r hr)
  rw [covar,covar,gram_rot (twist_norm (hp.shade _ hr) he _ _)] at hh
  exact hh
end Many
end
end PartProxy

section PartCross
noncomputable section
namespace Many
open Osc (Vec Mat gram farRate gram_comp gram_pad twist_rot realGram realGram_add covar gram_add add_gram realGram_le)
open Finset Complex
open scoped ComplexConjugate

variable {K : ℕ} {g : Grid K} {η : ℕ → ℂ} {j k B D : ℝ}
    {f h : ℕ → Vec} {F H : ℝ → Vec} {e : ℂ}

lemma Proxy.cross (hp : Proxy g η j f F B D) (hq : Proxy g η k h H B D)
    (hl : 4 ≤ |k-j|) (hu : |k-j| ≤ 40*Real.log K) :
    ‖g.comb (fun r => gram (f r) (h r))‖ ≤ farRate B D (k-j) (g.debt/Real.log K) := by
  obtain ⟨e,he,hf⟩ := hp.anchor
  obtain ⟨a,ha,hh⟩ := hq.anchor
  have hc : ‖conj e*a‖ = 1 := by simp [ha,he]
  have hs := g.far ((hq.tune.gram hp.tune).unit hc) hl hu
  have hb := hp.tune.nn;have hd := hp.nn
  apply (norm_le_norm_sub_add _ _).trans
  refine add_le_add (g.combine (by positivity) ?_) hs
  intro r hr
  have ht := gram_comp (hq.bound hr) (hp.form hr he) (hh _ hr) (hf _ hr)
  rw [gram_pad,twist_rot (hp.shade r hr),mul_comm (conj e*a),mul_smul] at ht
  exact ht

lemma real_comb (g : Grid K) (m : ℕ → Mat) :
    g.comb (fun r => realGram (m r)) = realGram (g.comb m) := by
  unfold Grid.comb
  induction g.body using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];rfl
  | insert r s hr ih =>
    rw [sum_insert hr,sum_insert hr,realGram_add,ih]
    congr 1
    exact Prod.ext (map_smul Complex.reCLM (g.mass r) (m r).1).symm rfl

lemma Proxy.far (hp : Proxy g η j f F B D) (hq : Proxy g η k h H B D)
    (hl : 4 ≤ |k-j|) (hu : |k-j| ≤ 40*Real.log K) :
    ‖actualCov g (f+h)-(actualCov g f+actualCov g h)‖ ≤
      2*farRate B D (k-j) (g.debt/Real.log K) := by
  have ha := hp.cross hq hl hu
  rw [abs_sub_comm] at hl hu
  have hb := hq.cross hp hl hu
  rw [farRate,abs_sub_comm] at hb
  have hh : (fun r => covar ((f+h) r)) - ((fun r => covar (f r))+(fun r => covar (h r))) =
        (fun r => realGram (gram (f r) (h r)))+(fun r => realGram (gram (h r) (f r))) := by
    ext1 r
    simp only [Pi.sub_apply,Pi.add_apply,covar,gram_add,add_gram,realGram_add];abel
  rw [actualCov,actualCov,actualCov,← g.comb_add,← g.comb_sub,hh,g.comb_add,real_comb,real_comb,two_mul]
  exact (norm_add_le _ _).trans (add_le_add ((realGram_le _).trans ha) ((realGram_le _).trans hb))
end Many
end
end PartCross

section PartEighth
noncomputable section
namespace Many
open Finset Real

def eighth (u : ℝ) := √(√(√u))
variable {u v : ℝ}

lemma eighth_pos (hu : 0 < u) : 0 < eighth u := by unfold eighth;positivity
lemma eighth_mono (h : u ≤ v) : eighth u ≤ eighth v :=
  sqrt_le_sqrt (sqrt_le_sqrt (sqrt_le_sqrt h))
lemma eighth_one (hu : 1 ≤ u) : 1 ≤ eighth u := by
  simpa [eighth] using eighth_mono hu

lemma eighth_four (u : ℝ) : eighth u ^ 4 = √u := by
  rw [eighth,show 4=2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt (sqrt_nonneg _)]
lemma eighth_pow (hu : 0 ≤ u) : eighth u ^ 8 = u := by
  rw [show 8=4*2 by decide,pow_mul,eighth_four,sq_sqrt hu]

lemma eighth_lower (hu : 2 ≤ u) : 17/16 ≤ eighth u := by
  have he : 0 < u := by linarith
  apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (eighth_pos he).le
  rw [eighth_pow he.le];exact le_trans (by norm_num) hu

lemma eighth_log (hu : 1 ≤ u) : Real.log u ≤ 8*eighth u := by
  have he := Real.log_le_sub_one_of_pos (eighth_pos (zero_lt_one.trans_le hu))
  unfold eighth at he
  rw [Real.log_sqrt (sqrt_nonneg _),Real.log_sqrt (sqrt_nonneg _),
    Real.log_sqrt (zero_le_one.trans hu)] at he
  unfold eighth;linarith

lemma eighth_mul (hu : 0 ≤ u) (v : ℝ) : eighth (u*v) = eighth u * eighth v := by
  rw [eighth,sqrt_mul hu,sqrt_mul (sqrt_nonneg _),sqrt_mul (sqrt_nonneg _)];rfl

lemma eighth_nat (hu : 0 ≤ u) (a : ℕ) : eighth (u^a) = eighth u ^ a := by
  induction a with
  | zero => simp [eighth]
  | succ n ih => rw [pow_succ,eighth_mul (by positivity),ih,pow_succ]

lemma eighth_prod {ι : Type} {f : ι → ℝ} (s : Finset ι) (hf : ∀ i, 0 ≤ f i) :
    eighth (∏ i ∈ s, f i) = ∏ i ∈ s, eighth (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eighth]
  | insert a s ha ih => rw [prod_insert ha,prod_insert ha,eighth_mul (hf _),ih]
end Many
end
end PartEighth

section PartPot
noncomputable section
namespace Many
open Finset
variable {Q K : ℕ}

def pot (Q : ℕ) : ℝ := 17^Fintype.card (Pr Q)
def ticket (a : Digit Q K) : ℝ := (eighth (part a))⁻¹

lemma pot_one (Q : ℕ) : 1 ≤ pot Q := one_le_pow₀ (by norm_num)
lemma pot_pos (Q : ℕ) : 0 < pot Q := zero_lt_one.trans_le (pot_one Q)
lemma part_real (a : Digit Q K) : (1:ℝ) ≤ part a := by
  exact_mod_cast (show 1 ≤ part a from part_pos a)
lemma part_pos' (a : Digit Q K) : (0:ℝ) < part a := Nat.cast_pos.mpr (part_pos a)
lemma part_log (a : Digit Q K) : 0 ≤ Real.log (part a) := Real.log_nonneg (part_real a)
lemma ticket_pos (a : Digit Q K) : 0 < ticket a := inv_pos.mpr (eighth_pos (part_pos' a))
lemma ticket_le (a : Digit Q K) : ticket a ≤ 1 := inv_le_one_of_one_le₀ (eighth_one (part_real a))

lemma ticket_prod (a : Digit Q K) :
    ticket a = ∏ p : Pr Q, (eighth p.val)⁻¹ ^ (a p).val := by
  rw [ticket,part,Nat.cast_prod,eighth_prod _ (fun _ => by positivity),← prod_inv_distrib]
  exact prod_congr rfl fun p _ => by rw [Nat.cast_pow,eighth_nat (by positivity),inv_pow]

lemma ticket_geom (p : Pr Q) (K : ℕ) :
    ∑ a : Fin (K+1), (eighth p.val)⁻¹ ^ a.val ≤ 17 := by
  have hp : (2:ℝ) ≤ p.val := by exact_mod_cast (prime p).two_le
  have hh := eighth_lower hp
  have hu : 0 < eighth p.val := by linarith
  have he : (eighth p.val)⁻¹ ≤ 16/17 := by
    rw [inv_le_iff_one_le_mul₀ hu];linarith
  have ht := hasSum_geometric_of_lt_one (inv_nonneg.mpr hu.le) (by linarith)
  rw [Fin.sum_univ_eq_sum_range (fun n => (eighth p.val)⁻¹ ^ n)]
  apply (ht.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans
  rw [ht.tsum_eq,inv_le_iff_one_le_mul₀ (by linarith)];linarith

lemma all_tickets (Q K : ℕ) : ∑ a : Digit Q K, ticket a ≤ pot Q := by
  simp_rw [ticket_prod]
  rw [← Fintype.prod_sum (fun (p : Pr Q) (a : Fin (K+1)) => (eighth p.val)⁻¹ ^ a.val)]
  refine le_trans (b := ∏ _ : Pr Q, (17:ℝ)) (prod_le_prod₀ ?_ (fun p _ => ticket_geom p K)) ?_
  · intro p _
    have he := eighth_pos (Nat.cast_pos (α := ℝ) |>.mpr (prime p).pos)
    exact sum_nonneg fun _ _ => by positivity
  simp [pot]

lemma tickets (s : Finset (Digit Q K)) : ∑ a ∈ s, ticket a ≤ pot Q :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => (ticket_pos a).le)).trans
    (all_tickets _ _)
end Many
end
end PartPot
