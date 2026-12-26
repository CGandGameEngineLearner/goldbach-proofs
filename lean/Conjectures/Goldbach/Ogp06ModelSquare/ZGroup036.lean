import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup035

-- Pay
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k : ℕ} {W : ℕ → ℝ} {P : ℕ → Finset ℕ}

lemma Base.tail_cut (h : Base J W c) (hp : p.Prime) (hn : p ≤ J) (M : ℕ) (a : ℝ) :
    Sift.tail M a W p = 0 := by
  refine sum_eq_zero fun j _ => ?_
  have ht := pow_pos hp.pos (j+1)
  have he := h.support _ ht (fun hh => hn.not_gt (hh _ (hp.mem_primeFactors
    (dvd_pow_self _ (Nat.succ_ne_zero j)) ht.ne')))
  rw [tilt,he,zero_div]

lemma Base.tail_price (h : Base J W c) (hp : p.Prime) (hc : Real.log p*(1-a) ≤ 1) (M : ℕ) :
    Sift.tail M a W p ≤ 24/p ∧ Sift.tail M a W p ≤ 1/2 := by
  by_cases he : J < p
  · have hp' : (96:ℝ) ≤ p := by exact_mod_cast h.size.trans he.le
    have ht := (h.power p hp he).tail (by norm_num) hp (by linarith) hc M
    have hh : Sift.tail M a W p ≤ 24/p := ht.trans_eq (by norm_num)
    exact ⟨hh,hh.trans ((div_le_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by linarith))⟩
  rw [h.tail_cut hp (le_of_not_gt he)]
  constructor <;> positivity

def main0 (W : ℕ → ℝ) (c : ℝ) (N : ℕ) := c / localProd N W (small (root N))
def main1 (W : ℕ → ℝ) (c : ℝ) (N : ℕ) :=
  Mark.bill N (marks N) (core W N) (main0 W c N)
def alpha (W : ℕ → ℝ) (c : ℝ) (N : ℕ) := Mark.ratio (root N) (main1 W c N)
def tax0 (N : ℕ) (A : ℝ) := A * Real.exp (48*invs (small (root N)))
def tax (N : ℕ) (A : ℝ) := Mark.toll (marks N) (tax0 N A)

lemma root_test (hn : 0 ≤ ll N) (hp : p ∈ small (root N)) :
    Real.log p * (1-sigma highMark N) ≤ 1 :=
  sig_test ((mem_small.mp hp).2.trans (bot_mono hn
    (by norm_num [zeroCut,highMark] : zeroCut ≤ highMark))) (mem_small.mp hp).1.pos

lemma Base.law0 (h : Base J W c) (hl : law N q W c (sigma highMark N) A)
    (he : 0 ≤ A) (hn : 0 ≤ ll N) :
    law N q (core W N) (main0 W c N) (sigma highMark N) (tax0 N A) := by
  have hp := small_primes (root N)
  have hh (p) (hu : p ∈ small (root N)) := h.tail_price (hp p hu) (root_test hn hu) N
  have hu : unitCost N (sigma highMark N) W (small (root N)) ≤ 24*invs (small (root N)) := by
    rw [invs,mul_sum]
    exact sum_le_sum fun p he => (hh p he).1.trans_eq (by ring)
  intro a ha
  rw [main0,center_div]
  exact (iterate h.mul (bare_char a c) (hl a ha) he hp (fun p he => (hh p he).2)).mono
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) he)

lemma tax_nn (N : ℕ) (ha : 0 ≤ A) : 0 ≤ tax N A := by
  have h0 := Mark.invs_nn (marks N)
  unfold tax Mark.toll tax0
  positivity

lemma Base.law1 (h : Base J W c) (hl : law N q W c (sigma highMark N) A)
    (he : 0 ≤ A) (hn : 0 ≤ ll N) (hf : Mark.Field (root N) N (core W N))
    (hg : Mark.Pool (root N) N (marks N)) :
    law N q (Mark.column (marks N) (core W N)) (main1 W c N) (sigma highMark N) (tax N A) := by
  exact Mark.column_law hg hf (fun _ hp => belt_test le_rfl hn hp) (h.law0 hl he hn)
    (mul_nonneg he (Real.exp_pos _).le)
end Scale

end DM
end

-- MainSizes
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k : ℕ} {W : ℕ → ℝ} {P : ℕ → Finset ℕ}

lemma Base.local_inv (h : Base J W c) :
    grow (-zeroCut) (fun N => 1 / localProd N W (small (root N))) := by
  have h1 := small_at h.prices (a:=zeroCut) (by norm_num [zeroCut])
  have h2 := (squares_zero (fun N => small (root N))).mul 16
  have hh := ((h1.sub h2).mul (-1)).exp
  rw [mul_zero,sub_zero,neg_one_mul] at hh
  refine hh.of_le ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  have hp := small_primes (root N)
  have hu := exp_pop h.mul (P:=small (root N)) (fun p he => h.gentle.val (hp _ he)) hn
  refine ⟨div_nonneg zero_le_one (zero_le_one.trans (local_lb h.mul _ _)),?_⟩
  exact (one_div_le_one_div_of_le (Real.exp_pos _) hu).trans_eq
    (by rw [one_div,neg_one_mul,Real.exp_neg];rfl)

lemma Base.main0_nn (h : Base J W c) (N : ℕ) : 0 ≤ main0 W c N :=
  div_nonneg h.pos.le (zero_le_one.trans (local_lb h.mul _ _))

lemma Base.main0_size (h : Base J W c) : grow (-zeroCut) (main0 W c) :=
  (h.local_inv.left h.pos.le).congr (Eventually.of_forall fun _ => mul_one_div _ _)

lemma Base.main1_size (h : Base J W c) : grow (-zeroCut) (main1 W c) := by
  have h1 := select_belt h.prices (a:=zeroCut) (b:=lowMark) (c:=highMark)
    (by norm_num [zeroCut]) (by norm_num [zeroCut,lowMark]) (by norm_num [lowMark,highMark])
  have h2 := h1.grow (Eventually.of_forall fun N => pop_nn (select_pos h.mul zeroCut N) _)
  have h3 := h.main0_size.mul h2.sq
  rw [zero_add,add_zero] at h3
  exact h3.of_le (Eventually.of_forall fun N => Mark.bill_bounds (select_pos h.mul zeroCut N)
    (show primes (marks N) from fun _ hp => band_prime hp) (h.main0_nn N) N)

lemma Base.alpha_size (h : Base J W c) : grow 0 (alpha W c) := by
  have hh := h.main1_size.div inv_density
  rw [neg_add_cancel] at hh
  exact hh

lemma Base.abs_alpha (h : Base J W c) : grow 0 (fun N => |alpha W c N|) :=
  h.alpha_size.congr (h.alpha_size.nn.mono fun _ h => (abs_of_nonneg h).symm)

lemma tax0_size (hf : grow a f) : grow (a+48*zeroCut) (fun N => tax0 N (f N)) :=
  hf.mul (((invs_at (by norm_num [zeroCut] : 0 < zeroCut)).mul 48).exp)

lemma tax_size (hf : grow a f) : grow (a+25) (fun N => tax N (f N)) := by
  have hi := belt_invs (a:=lowMark) (b:=highMark) (by norm_num [lowMark])
    (by norm_num [lowMark,highMark])
  have ht := inv_mark.left (by norm_num : (0:ℝ) ≤ 12)
  apply (((((tax0_size hf).mul (hi.mul 48).exp).mul (hi.mul 24).exp).mul ht).mul ht).up
  norm_num [zeroCut,lowMark,highMark]
  linarith
end Scale

end DM
end

-- Heights
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k : ℕ} {W : ℕ → ℝ} {P : ℕ → Finset ℕ}

def sky (N : ℕ) := (N:ℝ)^4
def roof (N : ℕ) := (N:ℝ)^3

lemma sky_bound : ∀ᶠ N : ℕ in atTop, 16 ≤ sky N ∧ (N:ℝ)^2 ≤ sky N ∧ (N:ℝ) ≤ sky N := by
  filter_upwards [eventually_ge_atTop 2] with N hn
  have hN : (2:ℝ) ≤ N := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ N := by linarith
  exact ⟨(by exact le_trans (by norm_num : (16:ℝ) ≤ 2^4) (pow_le_pow_left₀ (by norm_num) hN _)),
    pow_le_pow_right₀ h1 (by decide),le_self_pow₀ h1 (by decide)⟩

lemma log_sky : grow 1 (fun N => Real.log (sky N)) :=
  (log_size 4).congr (Eventually.of_forall fun _ => by rw [Nat.cast_pow];rfl)

lemma allowance (ha : 0 < a) (d : ℝ) :
    ∀ᶠ N : ℕ in atTop, allows (sky N) (1/pw d N) (bottom a N) := by
  have hc : 0 ≤ Twist.cost+1 := by linarith [Twist.cost_pos]
  have hh := (log_sky.sq.left hc).mul (pw_grow d)
  filter_upwards [hh.le_sqrt ha,(bottom_big ha).eventually_ge_atTop 1] with N h hn
  refine ⟨by exact_mod_cast hn,?_⟩
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (pw_pos _ _)]
  exact h

lemma test_at (ha : 0 < a) (d : ℝ) :
    ∀ᶠ N : ℕ in atTop, allows (sky N) (1/pw d N) (top a N) := by
  filter_upwards [allowance ha d] with N hn
  have hN : (bottom a N:ℝ) ≤ top a N := Nat.floor_le (top_pos _ _).le
  exact ⟨hn.1.trans hN,hn.2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hN)
    (one_div_nonneg.mpr (pw_pos _ _).le))⟩

lemma span (hb : b ≤ 1) :
    ∀ᶠ N : ℕ in atTop, Real.log (top b N / top a N) ≤ length N := by
  filter_upwards [grow_ll.nn] with N hn
  rw [Real.log_div (top_pos _ _).ne' (top_pos _ _).ne',log_top,log_top,length]
  linarith [pw_mono hn hb,pw_pos a N,pw_pos 1 N]

lemma height (hb : b ≤ 1) :
    ∀ᶠ N : ℕ in atTop, top b N ≤ N := by
  filter_upwards [grow_ll.nn,tlog.eventually_gt_atTop 0] with N hn hl
  exact (top_mono hn hb).trans_eq (top_eq hl)

lemma sky_root : ∀ᶠ N in atTop, (root N:ℝ)^2 ≤ sky N := by
  filter_upwards [sky_bound,bot_le (by norm_num [zeroCut] : zeroCut ≤ 1)] with N hn he
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr he) _).trans hn.2.1

lemma room (ha : zeroCut ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hd : 0 ≤ d) :
    ∀ᶠ N : ℕ in atTop, Room (sky N) (length N) (top a N) (top b N) (root N) (num d N) := by
  have hp : 0 < a := lt_of_lt_of_le (by norm_num [zeroCut]) ha
  have hg := (((grow_const (by norm_num : (0:ℝ) ≤ 2)).up (by norm_num : (0:ℝ) ≤ 1)).pair
    length_size).mul (grow_num hd)
  filter_upwards [sky_bound,sky_root,test_at hp (d+2),grow_ll.nn,height hb,span (a:=a) hb,
      hg.le (show 1+d < d+2 by linarith),(pw_big zero_lt_one).eventually_ge_atTop 1]
    with N hn hr ht hl he hspan hbig h1
  have hN : (root N:ℝ) ≤ top a N := (Nat.floor_le (top_pos _ _).le).trans (top_mono hl ha)
  refine ⟨hn.1,by unfold length;linarith,top_mono hl hab,he.trans hn.2.2,hN,hr,
    hspan,num_pos _ _,1/pw (d+2) N,ht,?_⟩
  have hq : 0 < (num d N:ℝ) := Nat.cast_pos.mpr (num_pos d N)
  rw [one_div,inv_mul_eq_div,div_le_div_iff₀ (pw_pos _ _) hq,one_mul]
  exact (mul_le_mul_of_nonneg_right (add_le_add_right hspan _) hq.le).trans hbig
end Scale

end DM
end

-- Middle
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k : ℕ} {W : ℕ → ℝ} {P : ℕ → Finset ℕ}

def middle (N M : ℕ) : Prop := 1 ≤ Real.log M ∧ 2*M ≤ N ∧ N ≤ M^2

lemma middle.pos (h : middle N M) : 0 < M := by
  exact Nat.cast_pos.mp (zero_lt_one.trans
    ((Real.log_pos_iff (Nat.cast_nonneg M)).mp (zero_lt_one.trans_le h.1)))

lemma middle.upper (h : middle N M) : 2*M ≤ N := h.2.1

lemma middle.log (h : middle N M) : 1 ≤ Real.log M := h.1

lemma middle.broad (h : middle N M) : (N:ℝ) ≤ (M:ℝ)^2 := by exact_mod_cast h.2.2

lemma grow.short (hf : grow a f) :
    ∀ᶠ N in atTop, ∀ M, middle N M → f N ≤ M := by
  filter_upwards [hf.sq.lt_nat] with N hn M hm
  exact le_of_sq_le_sq (hn.le.trans hm.broad) (Nat.cast_nonneg _)

lemma tiny_size (hd : 0 < d) :
    ∀ᶠ N in atTop, pw (-d) N ≤ 1/2 ∧ ∀ M, middle N M → 1 ≤ pw (-d) N * M := by
  filter_upwards [(pw_grow (-d)).lt_const (by linarith) (by norm_num : (0:ℝ) < 1/2),
    (pw_grow d).short] with N hn hh
  refine ⟨hn.le,fun M hm => ?_⟩
  rw [pw_neg,one_div,inv_mul_eq_div,le_div_iff₀ (pw_pos d N),one_mul]
  exact hh M hm

lemma grow.short_power (hf : grow a f) (hb : b < 1) :
    ∀ᶠ N in atTop, ∀ M, middle N M → f N ≤ (M:ℝ)^(1-sigma b N) := by
  have hh := hf.sq.vanish_mul (inv_log hb)
  filter_upwards [(hh (-1)).le (by norm_num : (-1:ℝ) < 0),eventually_gt_atTop 0] with N hn he M hm
  rw [pw_zero,mul_one_div,div_le_iff₀ (by positivity),one_mul] at hn
  have hu := Real.rpow_le_rpow (Nat.cast_nonneg _) hm.broad (sub_nonneg.mpr (sig_le b N))
  refine le_of_sq_le_sq (hn.trans (hu.trans_eq ?_)) (by positivity)
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _),mul_comm ((2:ℕ):ℝ),
    Real.rpow_mul_natCast (Nat.cast_nonneg _)]

lemma grow.low (hf : grow a f) (hg : grow b g) (hd : d < 1) (c : ℝ) :
    ∀ᶠ N in atTop, ∀ M, middle N M →
      lowCost M (sigma d N) (f N) (g N) ≤ pw c N := by
  have ht := (hf.mul ((grow_const (by norm_num : (0:ℝ) ≤ 3)).add hg)).dp c
  filter_upwards [ht.short_power hd] with N hn M hm
  have h0 := hm.pos
  rw [lowCost,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact (div_le_iff₀' (pw_pos c N)).mp (hn M hm)
end Scale

end DM
end

-- WindowBudget
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k : ℕ} {W : ℕ → ℝ} {P : ℕ → Finset ℕ}

lemma grow_tol (hf : grow a f) (d b : ℝ) :
    grow (a+a+(d+d)+ -b) (fun N => Window.tol (num b N) (f N) (pw (-d) N)) := by
  have h := (hf.sq.mul (pw_grow d).sq).mul (inv_num b)
  refine h.congr (Eventually.of_forall fun N => ?_)
  rw [Window.tol,pw_neg]
  simp only [div_eq_mul_inv,one_mul,mul_inv_rev,← inv_pow,inv_inv]
  ring

lemma block_invs : grow 1 (fun N => invs (Ioc 0 (N^4))) := by
  refine (((grow_const zero_le_one).up zero_le_one).pair (log_size 4)).of_le ?_
  exact Eventually.of_forall fun _ => ⟨Mark.invs_nn _,invs_harm _⟩

def padCost (a : ℝ) (N : ℕ) := smoothCost (num (200*a) N)
  (length N) (pw (-(40*a)) N) (pw (-(16*a)) N) (invs (Ioc 0 (N^4))) (Mark.expense N (marks N))

lemma padCost_size (ha : 100 ≤ a) :
    ∀ᶠ N in atTop, padCost a N ≤ pw (-(12*a)) N := by
  have h1 := (pw_grow (-(16*a))).mul expense_size
  have h2 := ((grow_tol length_size (40*a) (200*a)).left (by norm_num : (0:ℝ) ≤ 2)).mul block_invs
  have h3 := (pw_grow (-(40*a))).left (by norm_num : (0:ℝ) ≤ 16)
  have h4 := (h2.add h3).dp (-(16*a))
  apply (h1.add h4).le
  rw [max_lt_iff,sub_lt_iff_lt_add,max_lt_iff]
  constructor
  · linarith
  constructor <;> linarith

lemma pad (ha : 100 ≤ a) : ∀ᶠ N in atTop, ∀ M, middle N M →
    Mark.Pad N (num (200*a) N) M (marks N) (length N) (pw (-(12*a)) N) := by
  filter_upwards [padCost_size ha,tiny_size (d:=40*a) (by linarith),tlog.eventually_gt_atTop 0]
    with N hh ht hn M hm
  refine ⟨num_pos _ _,hm.pos,hm.upper,?_,pw (-(40*a)) N,pw (-(16*a)) N,
    pw_pos _ _,ht.1,ht.2 _ hm,pw_pos _ _,hh⟩
  rw [length,pw_one hn]
  linarith

lemma headroom (ha : 100 ≤ a) : ∀ᶠ N in atTop,
    1 + 16*num (200*a) N ≤ pw (220*a) N ∧
    num (9*a) N * num (200*a) N ≤ num (220*a) N := by
  have h1 := grow_num (by linarith : 0 ≤ 200*a)
  have h2 := grow_num (by linarith : 0 ≤ 9*a)
  have h3 := (grow_const zero_le_one).add (h1.left (by norm_num : (0:ℝ) ≤ 16))
  filter_upwards [h3.le (show max 0 (200*a) < 220*a by rw [max_lt_iff];constructor <;> linarith),
    (h2.mul h1).le (show 9*a+200*a < 220*a by linarith)] with N hn he
  exact ⟨hn,by exact_mod_cast he.trans (pw_num (220*a) N)⟩
end Scale

end DM
end

-- Measuring
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k : ℕ} {W : ℕ → ℝ} {P : ℕ → Finset ℕ}

def refCost (N : ℕ) := Real.exp (3*invs (small (root N)))
def shiftMax (a : ℝ) := pw (220*a)
def refErr (a : ℝ) := pw (-(16*a))
def charge (a : ℝ) := pw (-(12*a))
def saving := pw (-1/100)

lemma ref_size : grow (3*zeroCut) refCost :=
  ((invs_at (by norm_num [zeroCut] : 0 < zeroCut)).mul 3).exp

lemma regular (a : ℝ) : ∀ᶠ N in atTop, ∀ M, middle N M →
    RegularBlock M (root N) N (sigma highMark N) (refCost N) (shiftMax a N) (refErr a N) := by
  have hh := ref_size.low (pw_grow (220*a)) (d:=highMark)
    (by norm_num [highMark]) (-(16*a))
  filter_upwards [hh,grow_ll.nn] with N he hl M hm
  have h0 := sig_le highMark N
  exact ⟨flat_rate (small_primes _) (sig_nn (by norm_num [highMark]) hl)
    h0 (fun _ hp => root_test hl hp) N,(Real.exp_pos _).le,hm.pos,hm.upper,h0,he _ hm⟩

lemma roof_safe (a : ℝ) (ha : 0 ≤ a) : ∀ᶠ N in atTop,
    roof N + 16 * num a N ≤ 10 * sky N ∧ roof N ≤ 32*sky N ∧
    (N:ℝ)^2 + 16 + 16*num a N ≤ roof N := by
  filter_upwards [(grow_num ha).lt_nat,eventually_ge_atTop 20] with N hn hN
  have hh : (20:ℝ) ≤ N := by exact_mod_cast hN
  have ht := pow_le_pow_right₀ (show (1:ℝ) ≤ N from by linarith) (by decide : 3 ≤ 4)
  have hu : (N:ℝ)^2 + 16 +16*num a N ≤ (N:ℝ)^3 := by
    have h1 := mul_le_mul_of_nonneg_right hh (sq_nonneg (N:ℝ))
    nlinarith
  unfold roof sky
  exact ⟨by linarith [sq_nonneg (N:ℝ)],by linarith [show 0 ≤ (N:ℝ)^4 from by positivity],hu⟩

lemma reference (ha : 100 ≤ a) (hd : 0 ≤ d) :
    ∀ᶠ N in atTop, ∀ M, middle N M →
      Mark.Reference N (num d N) (root N) M (sigma highMark N)
        (shiftMax a N) (sky N) (roof N) (refCost N) (refErr a N) := by
  have hz : 0 < zeroCut := by norm_num [zeroCut]
  have hh : grow (-(220*a)) (fun N => 60*(1/shiftMax a N)) := by
    refine ((pw_grow _).left (by norm_num : (0:ℝ) ≤ 60)).congr (Eventually.of_forall ?_)
    intro N
    rw [pw_neg];rfl
  filter_upwards [regular a,sky_bound,sky_root,roof_safe _ hd,(grow_num hd).le_bot hz,
    allowance hz (220*a),(pw_grow (220*a)).le_bot hz,hh.le (show -(220*a) < -(16*a) by linarith)]
    with N hreg hs hr hu hq ht hc he M hm
  exact ⟨hreg _ hm,hm.log,(by exact_mod_cast hm.upper : 2*(M:ℝ) ≤ N).trans hs.2.2,hs.1,
    Nat.cast_le.mp hq,hr,hu.2.1,pw_pos _ _,ht,one_div_le_one_div_of_le (pw_pos _ _) hc,he⟩
end Scale

end DM
end

-- Resources
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k : ℕ} {W : ℕ → ℝ} {P : ℕ → Finset ℕ}

lemma measured (ha : 100 ≤ a) : ∀ᶠ N in atTop, ∀ M, middle N M →
    pw (-501/1000) N ≤ invs (roughBlock (root N) M) ∧ invs (roughBlock (root N) M) ≤ 2 := by
  have hl := density_ge (a:=5005/10000) (by norm_num [zeroCut])
  have ht := ((pw_grow (-(16*a))).left (by norm_num : (0:ℝ) ≤ 4)).le
    (show -(16*a) < -(5005/10000) from by linarith)
  have hv := (pw_grow (-(16*a))).lt_const (by linarith) zero_lt_one
  have he := arbitrary (by norm_num : (-501:ℝ)/1000 < -(5005/10000)) 4
  filter_upwards [regular a,hl,ht,hv,he] with N h hh hu hx hy M hm
  have hk := (h _ hm).mass (pw_pos _ _).le
  have hs := density_max (root N)
  have hc := Mark.density_pos (small_primes (root N))
  have hlo := mul_le_mul_of_nonneg_left Window.dy_ge hc.le
  have hup := mul_le_mul_of_nonneg_left Window.dy_le hc.le
  unfold refErr at hk
  exact ⟨by linarith only [(abs_le.mp hk).1,hlo,hu,hy,hh],
    by linarith only [(abs_le.mp hk).2,hs,hup,hx]⟩

lemma price (hw : primeMass W) (hd : 200 ≤ d) (ha : 100 ≤ a) :
    ∀ᶠ N in atTop, ∀ M, middle N M →
      2*allCost W d (220*a) N + num (9*a) N*(charge a N+charge a N) ≤
        saving N * invs (roughBlock (root N) M) := by
  have h1 := (all_cost hw hd (show 0 ≤ 220*a by linarith)).left (by norm_num : (0:ℝ) ≤ 2)
  have h2 := (grow_num (show 0 ≤ 9*a by linarith)).mul
    ((pw_grow (-(12*a))).pair (pw_grow (-(12*a))))
  have h3 := (h1.add h2).le (show max (-519/1000) (9*a+ -(12*a)) < -1/100+ -501/1000 by
    rw [max_lt_iff];constructor <;> linarith)
  filter_upwards [h3,measured ha] with N ht hs M hm
  rw [pw_add] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (hs _ hm).1 (pw_pos _ _).le)

def accuracy (a : ℝ) := pw (-(8*a))

lemma cover (ha : 100 ≤ a) :
    ∀ᶠ N in atTop, ∀ M, middle N M →
      0 < invs (roughBlock (root N) M) ∧ saving N ≤ 1 ∧ refErr a N ≤ accuracy a N ∧
      saving N * invs (roughBlock (root N) M) < num (9*a) N * accuracy a N := by
  filter_upwards [measured ha,grow_ll.nn,(pw_big (show 0 < a by linarith)).eventually_gt_atTop 2]
    with N he hn ht M hm
  have hh : saving N ≤ 1 := (pw_mono hn (by norm_num : (-1:ℝ)/100 ≤ 0)).trans_eq (pw_zero _)
  have hu := he _ hm
  have hv := (pw_pos _ _).trans_le hu.1
  refine ⟨hv,hh,pw_mono hn (by linarith),?_⟩
  have hg := (mul_le_of_le_one_left hv.le hh).trans hu.2
  refine (hg.trans_lt ht).trans_le (le_trans ?_ (mul_le_mul_of_nonneg_right
    (pw_num _ _) (pw_pos _ _).le))
  rw [accuracy,← pw_add,show 9*a+ -(8*a) = a by ring]
end Scale

end DM
end
