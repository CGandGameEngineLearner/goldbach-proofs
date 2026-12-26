import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup032

-- Tiers
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

lemma grow_log : grow 1 (fun N => Real.log N) :=
  (pw_grow _).congr ((tlog.eventually_gt_atTop 0).mono fun _ h => pw_one h)

lemma grow_ll : grow 0 ll := by
  intro b hb
  have h : 0 < b/2 := half_pos hb
  filter_upwards [tlog.eventually_gt_atTop 0,ll_top.eventually_ge_atTop 0,
    arbitrary (show b/2 < b by linarith) (1/(b/2))] with N hn hh ht
  rw [pw_eq hn (b/2)] at ht
  exact ⟨hh,(Real.log_le_rpow_div hn.le h).trans (by rw [div_mul_eq_mul_div,one_mul] at ht;exact ht.le)⟩

lemma grow_num (ha : 0 ≤ a) : grow a (fun N => (num a N:ℝ)) := by
  refine ((pw_grow a).pair ((grow_const (a:=1) (by norm_num)).up ha)).of_le ?_
  exact Eventually.of_forall fun _ => ⟨Nat.cast_nonneg _,(Nat.ceil_lt_add_one (pw_pos _ _).le).le⟩

lemma inv_num (a : ℝ) : grow (-a) (fun N => 1/(num a N:ℝ)) := by
  refine (pw_grow _).of_le (Eventually.of_forall fun N => ⟨by positivity,?_⟩)
  rw [pw_neg]
  exact one_div_le_one_div_of_le (pw_pos a N) (pw_num _ _)

lemma grow.log (hf : grow a f) (h1 : ∀ᶠ N in atTop, 1 ≤ f N) :
    grow 0 (fun N => Real.log (f N)) := by
  let b := max 1 (a+1)
  have hb : a < b := lt_of_lt_of_le (by linarith : a < a+1) (le_max_right _ _)
  have h0 : 0 ≤ b := zero_le_one.trans (le_max_left _ _)
  refine (grow_ll.left h0).of_le ?_
  filter_upwards [hf.le hb,h1] with N hn hN
  exact ⟨Real.log_nonneg hN,(Real.log_le_log (zero_lt_one.trans_le hN) hn).trans_eq (log_pw _ _)⟩

lemma grow.bounded (hc : 0 ≤ c) (h : ∀ᶠ N : ℕ in atTop, 0 ≤ f N ∧ f N ≤ c) :
    grow 0 f := (grow_const hc).of_le h

lemma grow.pow (hf : grow a f) (k : ℕ) : grow (k*a) (fun N => f N^k) := by
  induction k with
  | zero => simpa using grow_const (a:=1) (by norm_num)
  | succ k ih => simpa only [pow_succ,Nat.cast_succ,add_mul,one_mul] using ih.mul hf

lemma grow.lt_const (hf : grow a f) (ha : a < 0) (hb : 0 < b) :
    ∀ᶠ N in atTop, f N < b := by
  filter_upwards [(hf.left (show 0 ≤ 1/b from by positivity)).lt ha] with N hn
  rw [pw_zero,div_mul_eq_mul_div,one_mul,div_lt_iff₀ hb,one_mul] at hn
  exact hn

lemma grow.lt_scaled (hf : grow a f) (ha : a < b) (hc : 0 < c) :
    ∀ᶠ N in atTop, f N < c * pw b N := by
  filter_upwards [(hf.left (show 0 ≤ 1/c from by positivity)).lt ha] with N hn
  rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀' hc] at hn
  exact hn

lemma tall (hc : 0 < c) (a : ℝ) : ∀ᶠ N : ℕ in atTop, pw a N < top c N := by
  filter_upwards [(grow_ll.left (le_max_left 0 a)).lt hc,grow_ll.nn] with N hn hh
  exact Real.exp_lt_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_right 0 a) hh).trans_lt hn)

lemma grow.tall (hf : grow a f) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, f N < top c N := by
  filter_upwards [hf.le (show a < a+1 by linarith),Scale.tall hc (a+1)] with N hn he
  exact hn.trans_lt he
end Scale

end DM
end

-- Lines
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

def line (a : ℝ) (f : ℕ → ℝ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, |f N - a*ll N| ≤ C

lemma line.zero (hc : 0 ≤ c) (hg : ∀ᶠ N in atTop, |f N| ≤ c) : line 0 f := by
  exact ⟨c,hc,hg.mono fun _ h => by simpa using h⟩

lemma line.const (c : ℝ) : line 0 (fun _ => c) :=
  line.zero (abs_nonneg c) (Eventually.of_forall fun _ => le_rfl)

lemma line.congr (h : line a f) (he : ∀ᶠ N in atTop, f N = g N) : line a g := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,he] with N hh ht
  rwa [← ht]

lemma line.add (h1 : line a f) (h2 : line b g) :
    line (a+b) (fun N => f N+g N) := by
  obtain ⟨C,hC,h⟩ := h1
  obtain ⟨D,hD,h'⟩ := h2
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [h,h'] with N hh ht
  rw [show f N+g N-(a+b)*ll N = (f N-a*ll N)+(g N-b*ll N) from by ring]
  exact (abs_add_le ..).trans (add_le_add hh ht)

lemma line.sub (h1 : line a f) (h2 : line b g) :
    line (a-b) (fun N => f N-g N) := by
  obtain ⟨C,hC,h⟩ := h1
  obtain ⟨D,hD,h'⟩ := h2
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [h,h'] with N hh ht
  rw [show f N-g N-(a-b)*ll N = (f N-a*ll N)-(g N-b*ll N) from by ring]
  exact (abs_sub ..).trans (add_le_add hh ht)

lemma line.mul (h1 : line a f) (b : ℝ) : line (b*a) (fun N => b*f N) := by
  obtain ⟨C,hC,h⟩ := h1
  refine ⟨|b| * C,by positivity,?_⟩
  filter_upwards [h] with N hh
  rw [mul_assoc,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

lemma line.div (h1 : line a f) (b : ℝ) : line (a/b) (fun N => f N/b) := by
  simpa only [one_div,inv_mul_eq_div] using h1.mul (1/b)

lemma line.abs (hf : line a f) : grow 0 (fun N => |f N|) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ((grow_const hC).pair (grow_ll.left (abs_nonneg a))).of_le ?_
  filter_upwards [h,grow_ll.nn] with N hh hn
  refine ⟨abs_nonneg _,?_⟩
  have ht := abs_sub_le (f N) (a*ll N) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg hn] at ht
  exact ht.trans (add_le_add_left hh _)

lemma line.grow (hf : line a f) (hn : ∀ᶠ N in atTop, 0 ≤ f N) : grow 0 f :=
  hf.abs.of_le (hn.mono (fun _ h => ⟨h,le_abs_self _⟩))

lemma line.exp (hf : line a f) : Scale.grow a (fun N => Real.exp (f N)) := by
  obtain ⟨C,_,h⟩ := hf
  intro b hb
  filter_upwards [arbitrary hb (Real.exp C),h] with N hu hh
  refine ⟨(Real.exp_pos _).le,le_trans ?_ hu.le⟩
  rw [pw,← Real.exp_add,Real.exp_le_exp]
  linarith [(abs_le.mp hh).2]

lemma line.lower (hf : line a f) (hb : b < a) :
    ∀ᶠ N : ℕ in atTop, pw b N ≤ Real.exp (f N) := by
  obtain ⟨C,_,h⟩ := hf
  filter_upwards [arbitrary hb (Real.exp C),h] with N hu hh
  rw [pw,pw,← Real.exp_add,Real.exp_lt_exp] at hu
  rw [pw,Real.exp_le_exp]
  linarith [(abs_le.mp hh).1]
end Scale

end DM
end

-- Pricing
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

lemma line_id : line 1 ll := ⟨0,le_rfl,Eventually.of_forall fun _ => by simp⟩

lemma line_pow {k : ℕ} (hk : 0 < k) : line 1 (fun N => ll (N^k)) := by
  refine ⟨|Real.log k|,abs_nonneg _,?_⟩
  filter_upwards [tlog.eventually_gt_atTop 0] with N hN
  rw [ll,Nat.cast_pow,Real.log_pow,Real.log_mul (by positivity) hN.ne',one_mul,
    ll,add_sub_cancel_right]

lemma bot_sq (ha : 0 < a) :
    ∀ᶠ N in atTop, top a N ≤ (bottom a N:ℝ)^2 := by
  filter_upwards [(bottom_big ha).eventually_ge_atTop 2] with N hn
  have hh : (2:ℝ) ≤ bottom a N := by exact_mod_cast hn
  have he : top a N < (bottom a N:ℝ) + 1 := Nat.lt_floor_add_one _
  nlinarith

lemma line_bot (ha : 0 < a) : line a (fun N => ll (bottom a N)) := by
  refine ⟨Real.log 2,Real.log_nonneg (by norm_num),?_⟩
  filter_upwards [bot_sq ha,(tlog.comp (bottom_big ha)).eventually
    (eventually_gt_atTop 0),(bottom_big ha).eventually_gt_atTop 0] with N ht hh hn
  change 0 < Real.log (bottom a N) at hh
  have h1 := Real.log_le_log (top_pos _ _) ht
  rw [log_top,Real.log_pow,Nat.cast_ofNat] at h1
  have h2 := Real.log_le_log (pw_pos _ _) h1
  rw [Real.log_mul (by norm_num) hh.ne',log_pw] at h2
  have h3 := Real.log_le_log (by exact_mod_cast hn : 0 < (bottom a N:ℝ))
    (show (bottom a N:ℝ) ≤ top a N from Nat.floor_le (top_pos _ _).le)
  rw [log_top] at h3
  have h4 := Real.log_le_log hh h3
  rw [log_pw] at h4
  rw [ll,abs_le]
  constructor <;> linarith [Real.log_two_gt_d9]

variable {W : ℕ → ℝ}

lemma prime_at (hw : primeMass W) {F : ℕ → ℕ} (hf : Tendsto F atTop atTop)
    (hl : line a (fun n => ll (F n))) : line a (fun n => pop (small (F n)) W) := by
  obtain ⟨C,hC,h⟩ := hw
  obtain ⟨D,hD,hd⟩ := hl
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hf.eventually h,hd] with N hh he
  exact (abs_sub_le _ _ _).trans (add_le_add hh he)

lemma small_at (hw : primeMass W) (ha : 0 < a) :
    line a (fun N => pop (small (bottom a N)) W) :=
  prime_at hw (bottom_big ha) (line_bot ha)

lemma invs_at (ha : 0 < a) : line a (fun N => invs (small (bottom a N))) :=
  small_at ordinary_mass ha

lemma power_at {k : ℕ} (hk : 0 < k) : line 1 (fun N => invs (small (N^k))) :=
  prime_at ordinary_mass (tendsto_pow_atTop hk.ne') (line_pow hk)

lemma squares_zero (P : ℕ → Finset ℕ) : line 0 (fun N => squares (P N)) := by
  obtain ⟨C,hC,h⟩ := square_const
  refine line.zero hC (Eventually.of_forall fun N => ?_)
  rw [abs_of_nonneg (show 0 ≤ squares (P N) from sum_nonneg fun _ _ => by positivity)]
  exact h _
end Scale

end DM
end

-- Bands
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Scale
open Sound Sift

variable {N M n p r q : ℕ} {x y z u v a b c d A B : ℝ} {f g h : ℕ → ℝ}

variable {W : ℕ → ℝ}

def belt (a b : ℝ) (N : ℕ) := band (top a N) (top b N)
def high (a : ℝ) (N : ℕ) := band (top a N) N

lemma mem_belt : p ∈ belt a b N ↔ (bottom a N < p ∧ p ≤ bottom b N) ∧ p.Prime := by
  rw [belt,band,mem_filter,mem_Ioc];rfl

lemma mem_high : p ∈ high a N ↔ (bottom a N < p ∧ p ≤ N) ∧ p.Prime := by
  rw [high,band,mem_filter,mem_Ioc,Nat.floor_natCast];rfl

lemma top_mono (hN : 0 ≤ ll N) (hab : a ≤ b) : top a N ≤ top b N :=
  Real.exp_le_exp.mpr (pw_mono hN hab)

lemma bot_mono (hN : 0 ≤ ll N) (hab : a ≤ b) : bottom a N ≤ bottom b N :=
  Nat.floor_mono (top_mono hN hab)

lemma top_eq (hN : 0 < Real.log N) : top 1 N = N := by
  have hh := (Real.log_pos_iff (Nat.cast_nonneg _)).mp hN
  rw [top,pw_one hN,Real.exp_log (by linarith)]

lemma bot_le (hb : b ≤ 1) : ∀ᶠ N in atTop, bottom b N ≤ N := by
  filter_upwards [grow_ll.nn,tlog.eventually_gt_atTop 0] with N hn hu
  exact (bot_mono hn hb).trans_eq (by rw [bottom,top_eq hu,Nat.floor_natCast])

lemma band_diff (z y : ℝ) : band z y = small ⌊y⌋₊ \ small ⌊z⌋₊ := by
  ext p
  rw [band,mem_filter,mem_Ioc,Finset.mem_sdiff,mem_small,mem_small]
  simp only [not_and,not_le]
  tauto

lemma band_pop (W : ℕ → ℝ) (h : ⌊z⌋₊ ≤ ⌊y⌋₊) :
    pop (band z y) W = pop (small ⌊y⌋₊) W - pop (small ⌊z⌋₊) W := by
  rw [band_diff,pop,pop,pop]
  exact sum_sdiff_eq_sub (fun p hp => mem_small.mpr
    ⟨(mem_small.mp hp).1,(mem_small.mp hp).2.trans h⟩)

lemma belt_at (hw : primeMass W) (ha : 0 < a) (hab : a ≤ b) :
    line (b-a) (fun N => pop (belt a b N) W) := by
  refine ((small_at hw (ha.trans_le hab)).sub (small_at hw ha)).congr ?_
  filter_upwards [grow_ll.nn] with N hn
  exact (band_pop W (z:=top a N) (y:=top b N) (bot_mono hn hab)).symm

lemma belt_invs (ha : 0 < a) (hab : a ≤ b) : line (b-a) (fun N => invs (belt a b N)) :=
  belt_at ordinary_mass ha hab

lemma high_at (hw : primeMass W) (ha : 0 < a) (hb : a ≤ 1) :
    line (1-a) (fun N => pop (high a N) W) := by
  refine ((prime_at hw tendsto_id line_id).sub (small_at hw ha)).congr ?_
  filter_upwards [bot_le hb] with N hn
  rw [high,band_pop W (by rw [Nat.floor_natCast];exact hn),Nat.floor_natCast]
  rfl

lemma market_eq (hN : 0 ≤ ll N) (hab : a ≤ b) :
    Mark.market (bottom a N) N (belt a b N) = high b N := by
  ext p
  rw [Mark.market,Finset.mem_sdiff,mem_belt,mem_high,band,mem_filter,mem_Ioc,Nat.floor_natCast,
    Nat.floor_natCast]
  have he := bot_mono hN hab
  exact ⟨fun ⟨⟨⟨hl,hu⟩,hp⟩,hn⟩ => ⟨⟨lt_of_not_ge (fun h => hn ⟨⟨hl,h⟩,hp⟩),hu⟩,hp⟩,
    fun ⟨⟨hl,hu⟩,hp⟩ => ⟨⟨⟨he.trans_lt hl,hu⟩,hp⟩,fun h => hl.not_ge h.1.2⟩⟩
end Scale

end DM
end
