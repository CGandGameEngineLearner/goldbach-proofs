import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup034

-- Select
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k : ℕ} {W : ℕ → ℝ} {P : ℕ → Finset ℕ}

def select (a : ℝ) (W : ℕ → ℝ) (N : ℕ) := onRough W (bottom a N)
def sigma (a : ℝ) (N : ℕ) := 1-pw (-a) N

lemma select_pos (h : PosMul W) (a : ℝ) (N : ℕ) : PosMul (select a W N) :=
  onRough_mul h _

lemma select_at (W : ℕ → ℝ) (h : ∀ p ∈ P N, p.Prime ∧ bottom a N < p) :
    pop (P N) (select a W N) = pop (P N) W := by
  refine sum_congr rfl fun p hp => ?_
  rw [select,onRough_val _ _ (h p hp).1.pos,ite_eq_left
    ((rough_prime (h p hp).1).mpr (h p hp).2)]

lemma select_belt (hw : primeMass W) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    line (c-b) (fun N => pop (belt b c N) (select a W N)) := by
  refine (belt_at hw (ha.trans_le hab) hbc).congr ?_
  filter_upwards [grow_ll.nn] with N hn
  exact (select_at (P:=belt b c) W (fun p hp =>
    ⟨(mem_belt.mp hp).2,(bot_mono hn hab).trans_lt (mem_belt.mp hp).1.1⟩)).symm

lemma select_market (hw : primeMass W) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    line (1-b) (fun N => pop (Mark.market (bottom a N) N (belt a b N)) (select a W N)) := by
  refine (high_at hw (ha.trans_le hab) hb).congr ?_
  filter_upwards [grow_ll.nn] with N hn
  rw [market_eq hn hab]
  exact (select_at (P:=high b) W (fun p hp =>
    ⟨(mem_high.mp hp).2,(bot_mono hn hab).trans_lt (mem_high.mp hp).1.1⟩)).symm

lemma Base.event_field (h : Base J W c) (ha : 0 < a) (hb : a ≤ 1) :
    ∀ᶠ N in atTop, Mark.Field (bottom a N) N (select a W N) := by
  filter_upwards [(bottom_big ha).eventually_ge_atTop J,bot_le hb] with N hn he
  exact h.field hn he

lemma pool (hab : a ≤ b) (hc : c ≤ 1) :
    ∀ᶠ N in atTop, Mark.Pool (bottom a N) N (belt b c N) := by
  filter_upwards [grow_ll.nn,bot_le hc] with N hn he
  exact ⟨fun _ hp => (mem_belt.mp hp).2,fun _ hp =>
    (bot_mono hn hab).trans_lt (mem_belt.mp hp).1.1,
    fun _ hp => (mem_belt.mp hp).1.2.trans he⟩

lemma apart (h : a ≤ b) :
    ∀ᶠ N in atTop, Disjoint (belt b c N) (belt d a N) := by
  filter_upwards [grow_ll.nn] with N hn
  exact disjoint_left.mpr fun _ h1 h2 =>
    (mem_belt.mp h1).1.1.not_ge ((mem_belt.mp h2).1.2.trans (bot_mono hn h))

lemma sig (a : ℝ) (N : ℕ) : 1 - sigma a N = pw (-a) N := sub_sub_cancel _ _

lemma sig_le (a : ℝ) (N : ℕ) : sigma a N ≤ 1 := sub_le_self _ (pw_pos _ _).le

lemma sig_nn (ha : 0 ≤ a) (hN : 0 ≤ ll N) : 0 ≤ sigma a N :=
  sub_nonneg.mpr ((pw_mono hN (neg_nonpos.mpr ha)).trans_eq (pw_zero _))

lemma sig_test (h : p ≤ bottom a N) (hp : 0 < p) :
    Real.log p*(1-sigma a N) ≤ 1 := by
  have hh := Real.log_le_log (Nat.cast_pos.mpr hp)
    ((Nat.cast_le.mpr h).trans (Nat.floor_le (top_pos _ _).le))
  rw [log_top] at hh
  rw [sig,pw_neg,mul_one_div,div_le_one (pw_pos _ _)]
  exact hh

lemma belt_test (h : b ≤ c) (hn : 0 ≤ ll N) (hp : p ∈ belt a b N) :
    Real.log p*(1-sigma c N) ≤ 1 :=
  sig_test ((mem_belt.mp hp).1.2.trans (bot_mono hn h)) (mem_belt.mp hp).2.pos
end Scale

end DM
end

-- Expiry
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k : ℕ} {W : ℕ → ℝ} {P : ℕ → Finset ℕ}

lemma top_at (ha : 0 < Real.log N) (a : ℝ) :
    (N:ℝ)^(1-sigma a N) = top (1-a) N := by
  have hn := ((Real.log_pos_iff (Nat.cast_nonneg _)).mp ha)
  rw [Real.rpow_def_of_pos (by linarith : 0 < (N:ℝ)),sig,top,pw_sub,pw_one ha,pw_neg,mul_one_div]

lemma vanish.mul (hf : vanish f) (hg : grow b g) : vanish (fun N => f N*g N) := by
  intro a
  exact ((hf (a-b)).mul hg).up (by linarith)

lemma grow.vanish_mul (hf : grow a f) (hg : vanish g) : vanish (fun N => f N*g N) := by
  intro b
  exact (hf.mul (hg (b-a))).up (by linarith)

lemma vanish.add (hf : vanish f) (hg : vanish g) : vanish (fun N => f N+g N) :=
  fun a => (hf a).pair (hg a)

lemma vanish.of_le (hf : vanish f) (h : ∀ᶠ N in atTop, 0 ≤ g N ∧ g N ≤ f N) : vanish g :=
  fun _ => (hf _).of_le h

lemma inv_top (ha : 0 < a) : vanish (fun N => 1/top a N) := by
  intro b c _
  filter_upwards [tall ha (-c)] with N hn
  rw [pw_neg,div_lt_iff₀ (pw_pos _ _)] at hn
  exact ⟨div_nonneg zero_le_one (top_pos _ _).le,(div_le_iff₀' (top_pos _ _)).mpr hn.le⟩

lemma inv_log (ha : a < 1) : vanish (fun N => 1/(N:ℝ)^(1-sigma a N)) := by
  intro b
  exact (inv_top (sub_pos.mpr ha) b).congr ((tlog.eventually_gt_atTop 0).mono
    fun _ h => by rw [top_at h])

lemma inv_nat : vanish (fun N => 1/(N:ℝ)) := by
  intro a
  exact (inv_top zero_lt_one a).congr ((tlog.eventually_gt_atTop 0).mono
    fun _ h => by rw [top_eq h])

lemma grow.lt_nat (h : grow a f) : ∀ᶠ N : ℕ in atTop, f N < N := by
  filter_upwards [h.tall zero_lt_one,tlog.eventually_gt_atTop 0] with N hu hn
  rwa [top_eq hn] at hu

lemma grow.le_bot (h : grow a f) (hb : 0 < b) : ∀ᶠ N : ℕ in atTop, f N ≤ bottom b N := by
  filter_upwards [(h.add (grow_const zero_le_one)).tall hb] with N hu
  have he : top b N < (bottom b N:ℝ)+1 := Nat.lt_floor_add_one _
  linarith

lemma grow.le_sqrt (h : grow a f) (hb : 0 < b) : ∀ᶠ N : ℕ in atTop, f N ≤ Real.sqrt (bottom b N) := by
  filter_upwards [h.sq.le_bot hb] with N hu
  exact Real.le_sqrt_of_sq_le hu

lemma grow.as_pow (h : grow a f) (ha : a < b) :
    ∀ᶠ N : ℕ in atTop, f N ≤ Real.log N ^ b := by
  filter_upwards [h.le ha,tlog.eventually_gt_atTop 0] with N hu he
  rwa [← pw_eq he]
end Scale

end DM
end

-- Estimating
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k : ℕ} {W : ℕ → ℝ} {P : ℕ → Finset ℕ}

open Mark

lemma pitch_line (hw : primeMass W) (ha : 0 < a) (hb : a ≤ b) :
    line ((174*(b-a)+24*(b-a))/210) (fun N =>
      (174*pop (belt a b N) (select a W N)+24*invs (belt a b N)+720/Real.log (top a N))/210 +
      576*squares (belt a b N)) := by
  have h1 := (select_belt hw ha le_rfl hb).mul 174
  have h2 := (belt_invs ha hb).mul 24
  have h3 : line 0 (fun N => 720/Real.log (top a N)) := by
    refine line.zero (by norm_num : (0:ℝ) ≤ 720) ?_
    filter_upwards [(pw_big ha).eventually_ge_atTop 1] with N he
    rw [log_top,abs_of_nonneg (by have := pw_pos a N;positivity : (0:ℝ) ≤ 720/pw a N)]
    exact div_le_self (by norm_num) he
  have h4 := (squares_zero (belt a b)).mul 576
  simpa only [mul_zero,add_zero] using ((((h1.add h2).add h3).div 210).add h4)

lemma pitch_size (hw : primeMass W) (ha : 0 < a) (hb : a ≤ b) (hd : d < 1) :
    grow ((174*(b-a)+24*(b-a))/210) (fun N =>
      pitch N (belt a b N) (select a W N) (sigma d N) (top a N)) := by
  have h1 := (pitch_line hw ha hb).exp
  have h2 := ((belt_invs ha hb).mul 24).exp.vanish_mul (inv_log hd)
  refine h1.pair ?_
  simpa only [mul_one_div] using h2 ((174*(b-a)+24*(b-a))/210)

lemma outside_size (hw : primeMass W) (ha : 0 < a) (hb : a ≤ b) (hc : b ≤ 1) :
    grow (1-b) (fun N => outsideCost (bottom a N) N (belt a b N) (select a W N)) := by
  have h1 := select_market hw ha hb hc
  have h2 := (squares_zero (fun N => market (bottom a N) N (belt a b N))).mul 288
  simpa only [outsideCost,mul_zero,add_zero] using (h1.add h2).exp

lemma burden_size (hk : 0 < k) : grow 96 (fun N => burden (N^k)) := by
  simpa only [burden,mul_one] using ((power_at hk).mul 96).exp

def zeroCut : ℝ := 1/2
def highCut : ℝ := 98/100
def lowMark : ℝ := 992/1000
def highMark : ℝ := 999/1000

def root (N : ℕ) := bottom zeroCut N
def marks := belt lowMark highMark
def sieve := belt zeroCut highCut
def core (W : ℕ → ℝ) := select zeroCut W
def spent (W : ℕ → ℝ) (d : ℝ) (N : ℕ) :=
  due N (root N) (sieve N) (core W N) (pw d N) (sigma highMark N) (top zeroCut N)

lemma spent_size (hw : primeMass W) (hd : 200 ≤ d) :
    grow (473/1000) (spent W d) := by
  have h1 : 0 < zeroCut := by norm_num [zeroCut]
  have h2 : zeroCut ≤ highCut := by norm_num [zeroCut,highCut]
  have hp := pitch_size (d:=highMark) hw h1 h2 (by norm_num [highMark])
  have hr := outside_size hw h1 h2 (by norm_num [highCut])
  have hq := (burden_size (show 0 < 2 by decide)).dp d
  exact ((hp.mul hr).up (by norm_num [highCut,zeroCut] : _ ≤ (473:ℝ)/1000)).pair
    (hq.up (by linarith))
end Scale

end DM
end

-- Costing
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k : ℕ} {W : ℕ → ℝ} {P : ℕ → Finset ℕ}

def length (N : ℕ) := 16*pw 1 N
def spread (a : ℝ) (N : ℕ) := Bins.budget (num a N)
def allCost (W : ℕ → ℝ) (d a : ℝ) (N : ℕ) :=
  dualPrice (num a N) (length N) (top lowMark N) (top highMark N) (spent W d N)

lemma belt_slow (ha : 0 < a) (hab : a ≤ b) : grow 0 (fun N => invs (belt a b N)) :=
  (belt_invs ha hab).grow (Eventually.of_forall fun _ => Mark.invs_nn _)

lemma inv_mark : grow 0 (fun N => invs (marks N)) :=
  belt_slow (by norm_num [lowMark]) (by norm_num [lowMark,highMark])

lemma inv_root : grow 0 (fun N => invs (small (root N))) :=
  (invs_at (by norm_num [zeroCut] : 0 < zeroCut)).grow (Eventually.of_forall fun _ => Mark.invs_nn _)

lemma spread_size (ha : 0 ≤ a) : grow 0 (spread a) :=
  (grow_const (by norm_num : (0:ℝ) ≤ 2)).pair ((grow_num ha).log
    (Eventually.of_forall fun _ => by exact_mod_cast num_pos _ _))

lemma length_size : grow 1 length := (pw_grow 1).left (by norm_num)

lemma inv_length : grow (-1) (fun N => 3/length N) := by
  refine ((pw_grow (-1)).left (by norm_num : (0:ℝ) ≤ 3/16)).congr (Eventually.of_forall ?_)
  intro N
  rw [length,pw_neg];ring

lemma grant_size (ha : 0 ≤ a) : grow (1-lowMark) (fun N =>
    grant (num a N) (length N) (top lowMark N) (top highMark N)) := by
  have hs := (spread_size ha).sq
  have ht := (length_size.left (by norm_num : (0:ℝ) ≤ 16)).mul hs
  have hu := ((grow_const zero_le_one).up (show (0:ℝ) ≤ 1+(0+0) by norm_num)).pair ht
  have hh := (inv_mark.left (by norm_num : (0:ℝ) ≤ 16)).dp lowMark
  refine ((hh.mul hu).up (show 0-lowMark+(1+(0+0)) ≤ 1-lowMark by linarith)).congr ?_
  exact Eventually.of_forall fun N => by rw [grant,log_top];rfl

lemma all_cost (hw : primeMass W) (hd : 200 ≤ d) (ha : 0 ≤ a) :
    grow (-519/1000) (allCost W d a) := by
  apply ((inv_length.mul (spent_size hw hd)).mul (grant_size ha)).up
  norm_num [lowMark]

lemma log_size (k : ℕ) : grow 1 (fun N => Real.log (↑(N^k) : ℝ)) := by
  refine (grow_log.left (Nat.cast_nonneg k)).congr (Eventually.of_forall ?_)
  intro N
  rw [Nat.cast_pow,Real.log_pow]

lemma expense_size : grow 98 (fun N => Mark.expense N (marks N)) := by
  have h := ((log_size 4).left (by norm_num : (0:ℝ) ≤ 32)).mul inv_mark
  exact (h.mul (h.mul (burden_size (k:=4) (by decide)))).up (by norm_num)
end Scale

end DM
end

-- Sparse
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {J k : ℕ} {W : ℕ → ℝ} {P : ℕ → Finset ℕ}

lemma unit_lower (hy : x ≤ 1/2) :
    -x - 2*x^2 ≤ Real.log (1-x) := by
  have he : 0 < 1-x := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos he)
  rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ he]
  nlinarith [mul_le_mul_of_nonneg_right hy (sq_nonneg x)]

lemma density_lo {S : Finset ℕ} (hp : primes S) :
    Real.exp ((-1)*invs S - 2*squares S) ≤ Sift.density S := by
  rw [invs,squares,mul_sum,mul_sum,← sum_sub_distrib,Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun p hh => ?_)
  have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast (hp p hh).two_le
  have hx : 1/(p:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hp'
  rw [← Real.le_log_iff_exp_le (by linarith : (0:ℝ) < 1-1/(p:ℝ))]
  exact le_trans (le_of_eq (by ring)) (unit_lower hx)

lemma density_hi {S : Finset ℕ} (hp : primes S) :
    Sift.density S ≤ Real.exp ((-1)*invs S) := by
  rw [invs,mul_sum,Real.exp_sum]
  refine prod_le_prod₀ ?_ (fun p _ => ?_)
  · intro p hh
    exact sub_nonneg.mpr (div_le_self zero_le_one (by exact_mod_cast (hp p hh).pos))
  exact le_trans (le_of_eq (by ring)) (Real.add_one_le_exp _)

lemma inv_density : grow zeroCut (fun N => 1/Sift.density (small (root N))) := by
  have h1 := invs_at (by norm_num [zeroCut] : 0 < zeroCut)
  have h2 := (squares_zero (fun N => small (root N))).mul 2
  have h3 := (h1.add h2).exp
  rw [mul_zero,add_zero] at h3
  refine h3.of_le (Eventually.of_forall ?_)
  intro N
  let s := small (root N)
  have hh := density_lo (small_primes (root N))
  refine ⟨div_nonneg zero_le_one (Mark.density_pos (small_primes _)).le,?_⟩
  refine (one_div_le_one_div_of_le (Real.exp_pos _) hh).trans_eq ?_
  rw [one_div,← Real.exp_neg]
  change Real.exp (-((-1)*invs s - 2*squares s)) = Real.exp (invs s+2*squares s)
  congr 1;ring

lemma density_ge (ha : zeroCut < a) :
    ∀ᶠ N in atTop, pw (-a) N ≤ Sift.density (small (root N)) := by
  filter_upwards [inv_density.le ha] with N h
  have hp := Mark.density_pos (small_primes (root N))
  rw [pw_neg,div_le_iff₀ (pw_pos _ _),mul_comm]
  rwa [div_le_iff₀ hp] at h

lemma density_max (n : ℕ) : Sift.density (small n) ≤ 1 := by
  refine (density_hi (small_primes n)).trans (Real.exp_le_one_iff.mpr ?_)
  simpa only [neg_one_mul,neg_nonpos] using Mark.invs_nn (small n)

lemma invs_harm (N : ℕ) : invs (Ioc 0 N) ≤ 1+Real.log N := by
  rw [invs,← Mark.vs]
  simpa only [one_div,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    using harmonic_le_one_add_log N
end Scale

end DM
end
