import Conjectures.TriangleLogSaving.Is2.Z10Ripple

section PartMixed
noncomputable section
namespace Extend
open Shape Quarter Finset BH04
open scoped Classical
variable {K l m n : ℕ} {F y : ℝ}

def quoteD (K l n : ℕ) (F : ℝ) :=
  level K l 0 * Real.exp (chip*ledge K n) * priceD K n F
def restD (K j : ℕ) (y : ℝ) := max 0 (y - ledge K j)
lemma quoteD_pos (K l n : ℕ) (F : ℝ) : 0 < quoteD K l n F :=
  mul_pos (mul_pos (level_pos ..) (Real.exp_pos _)) (priceD_pos ..)
lemma quoteD_mono {F' : ℝ} (hh : F ≤ F') (K l n : ℕ) :
    quoteD K l n F ≤ quoteD K l n F' :=
  mul_le_mul_of_nonneg_left (priceD_mono hh K n) (mul_pos (level_pos ..) (Real.exp_pos _)).le
lemma quoteD_eq (K l n : ℕ) (F : ℝ) :
    quoteD K l n F = Real.exp ((1/4+6*chip)*ledge K l+chip*ledge K n+0.249997*(ledge K n+F)) := by
  rw [quoteD,level,priceD,←Real.exp_add,←Real.exp_add];congr 1;ring

set_option maxHeartbeats 800000 in
lemma quote_odds (h : Strong K) (hl : 1 ≤ l) (hp : 2*(m:ℝ)+10 ≤ chip*blockL K)
    (hm : 100 ≤ (m:ℝ)*chip) (n : ℕ) (F : ℝ) :
    (wager K 0 ^ l * (2^(2*m*l)*(2*(2^l*(3*priceD K n F)))) / quoteD K l n F) ^ (2*m)
      ≤ odds K (l+n) := by
  have ht := level_pos K l 0
  have hu := priceD_pos K n F
  have hh := Real.exp_pos (chip*ledge K n)
  have he : wager K 0 ^ l * (2^(2*m*l)*(2*(2^l*(3*priceD K n F)))) / quoteD K l n F =
      (wager K 0 ^ l * (2^(2*m*l)*(2*(2^l*3))) / level K l 0) /
        Real.exp (chip*ledge K n) := by unfold quoteD;field_simp
  rw [he]
  apply le_trans _ (show Real.exp (-chip*ledge K (l+n))^(2*m) ≤ odds K (l+n) by
    rw [odds,←Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_right hm (h.large (l+n)),h.large (l+n)])
  apply pow_le_pow_left₀ (by unfold wager;positivity)
  apply (div_le_div_of_nonneg_right (wager_tilt h hl hp 0) hh.le).trans_eq
  rw [←Real.exp_sub,ledge_add];congr 1;ring

namespace ArrayP
variable (a : ArrayP K)
def combined (ω : a.Toss) (l n : ℕ) (b : Bool) (y : ℝ) :=
  ∑ J ∈ grade a.d l, a.rand ω J * observe K n b (y-Real.log (a.number J))
def mixedTest (n : ℕ) (b : Bool) (y : ℝ) (J : a.Row) :=
  a.sign J * observe K n b (y-Real.log (a.number J))
def control (l n : ℕ) (b : Bool) (ω : a.Toss) :=
  ∀ t ∈ mesh K (l+n), |a.combined ω l n b (Real.log t)| ≤
    quoteD K l n (restD K (l+n) (Real.log t))

lemma combined_eq (ω : a.Toss) (l n : ℕ) (b : Bool) (y : ℝ) :
    a.combined ω l n b y = noise a.d a.q l (a.mixedTest n b y) ω := by
  rw [combined,noise];refine sum_congr rfl fun J _ => ?_
  rw [rand,mixedTest];ring

lemma mixed_high (h : Fit K) (hl : 1 ≤ l) (n : ℕ) (b : Bool) (hf : 0 ≤ F)
    (hy : y ≤ ledge K (l+n)+F) :
    High a.q (odds K (l+n)) (fun ω => |a.combined ω l n b y| ≤ quoteD K l n F) := by
  obtain ⟨m,hm,hp⟩ := a.scale.depth
  have hh : a.close (a.mixedTest n b y) l (1/liftR K 0^l) := by
    intro i _ j _
    simp only [liftR,zero_mul,Real.exp_zero,one_pow,div_one,one_mul]
    exact sub_le_self _ (by positivity)
  have ht (J) (hj : J ∈ a.active (a.mixedTest n b y) l) :
      |a.mixedTest n b y J| ≤ 3*priceD K n F := by
    have hu := (a.num_window (mem_filter.mp hj).1).1
    rw [ledge_add] at hy
    rw [mixedTest,abs_mul,a.sign_abs,one_mul];exact observe_price h hf (by linarith) b
  obtain ⟨ha,hN⟩ := liftR_le a.scale le_rfl rho_pos.le
  have hs : 0 < liftR K 0 := zero_lt_one.trans_le ha
  have hb := priceD_pos K n F
  simp only [a.combined_eq]
  exact (a.toRecord.chance a.q01 a.single_cap (by positivity) hh ha hN
    (by rw [one_div,inv_mul_cancel₀ (pow_ne_zero _ hs.ne')]) (by positivity) ht
    (wager_one a.scale rho_pos.le) (fun i => (a.rate i).2.trans (wager_cost a.scale 0 _))
    (quoteD_pos ..) m).weaken (quote_odds a.scale hl hp hm n F)

lemma control_high (h : Fit K) (hl : 1 ≤ l) (n : ℕ) (b : Bool) :
    High a.q ((1/100:ℝ)^(l+n)) (a.control l n b) := by
  refine (high_fin a.q01 (mesh K (l+n)) (P:=fun t ω => |a.combined ω l n b (Real.log t)| ≤
    quoteD K l n (restD K (l+n) (Real.log t))) (fun t _ => a.mixed_high h hl n b
      (le_max_left ..) ?_)).weaken (a.scale.grid_cost (by omega : 1 ≤ l+n))
  unfold restD
  linarith [le_max_right 0 (Real.log t - ledge K (l+n))]

lemma all_control (h : Fit K) (b : Bool) :
    High a.q (1/90) (fun ω => ∀ l, 1 ≤ l → ∀ n, a.control l n b ω) := by
  have hh (l : ℕ) (hl : 1 ≤ l) :
      High a.q (((1/100:ℝ)^l)*(100/99)) (fun ω => ∀ n, a.control l n b ω) :=
    high_geom a.q01 (fun i => by rw [←pow_add]; exact a.control_high h hl i b)
  have hu := high_geom a.q01 (b:=1/100*(100/99)) (P:=fun i ω => ∀ n, a.control (i+1) n b ω)
    (fun i => by rw [mul_right_comm,←pow_succ'];exact hh (i+1) (by omega))
  refine (hu.weaken (by norm_num : (1/100*(100/99):ℝ)*(100/99) ≤ 1/90)).map ?_
  rintro ω hw (_|l) hl
  · omega
  · exact hw l
end ArrayP
end Extend
end
end PartMixed

section PartRounding
noncomputable section
namespace Extend
open Shape Quarter BH04 Finset
open scoped Classical
variable {K l n : ℕ} {y F : ℝ}

def roundLog (y : ℝ) := Real.log (⌊Real.exp y⌋₊:ℝ)
lemma roundLog_exp (hy : 0 ≤ y) : Real.exp (roundLog y) = (⌊Real.exp y⌋₊:ℝ) :=
  Real.exp_log (by exact_mod_cast Nat.floor_pos.mpr (Real.one_le_exp_iff.mpr hy))
lemma roundLog_le (hy : 0 ≤ y) : roundLog y ≤ y := by
  rw [←Real.exp_le_exp,roundLog_exp hy];exact Nat.floor_le (Real.exp_pos _).le
lemma roundLog_gap (hy : 0 ≤ y) : y-roundLog y ≤ 2/Real.exp y := by
  let x := Real.exp y
  let m : ℝ := ⌊x⌋₊
  have hm : 1 ≤ m := by unfold m x;exact_mod_cast (show 1 ≤ ⌊Real.exp y⌋₊ from Nat.floor_pos.mpr (Real.one_le_exp_iff.mpr hy))
  have hx : x < m+1 := Nat.lt_floor_add_one x
  have hp := Real.exp_pos y
  apply le_trans _ (show 1/m ≤ 2/x from (div_le_div_iff₀ (by linarith) hp).mpr (by linarith))
  have hh := Real.add_one_le_exp (y-roundLog y)
  rw [Real.exp_sub,roundLog_exp hy] at hh
  change y-roundLog y+1 ≤ x/m at hh
  have hv : y-roundLog y+1 ≤ 1/m+1 := hh.trans
    (by rw [div_add_one (by linarith : m ≠ 0),add_comm 1 m];exact div_le_div_of_nonneg_right hx.le (by linarith))
  linarith

lemma grid_exact (b : Bool) (K n : ℕ) (hy : 0 ≤ y) {j : ℕ} (hj : (0:ℝ) < j) :
    onGrid K n b (y-Real.log j) = onGrid K n b (roundLog y-Real.log j) := by
  rw [onGrid,onGrid]
  refine sum_congr rfl fun i hi => ?_
  have hp : (0:ℝ) < i := by exact_mod_cast zone_pos hi
  rw [response,response,Real.exp_sub,Real.exp_sub,Real.exp_log hp,Real.exp_log hj,
    Real.exp_sub,Real.exp_sub,Real.exp_log hp,Real.exp_log hj,roundLog_exp hy,
    readout_floor,readout_floor b ((⌊Real.exp y⌋₊:ℝ)/j/i),Nat.floor_div_natCast,
    Nat.floor_div_natCast,Nat.floor_div_natCast,Nat.floor_div_natCast,Nat.floor_natCast]

lemma observation_round (h : Fit K) (b : Bool) (hy : ledge K (l+n) ≤ y)
    {j : ℕ} (hj : (0:ℝ) < j) (hw : ledge K l ≤ Real.log j) :
    |observe K n b (y-Real.log j) - observe K n b (roundLog y-Real.log j)| ≤
      12*Real.exp (-ledge K l) := by
  have hy0 := (h.toStrong.large _).trans hy
  rw [observe,observe,grid_exact b K n hy0 hj,add_sub_add_left_eq_sub]
  rcases Nat.eq_zero_or_pos n with he|he
  · subst n;simp only [onAir,wet_zero,zero_mul,MeasureTheory.integral_zero,sub_zero,abs_zero]
    positivity
  have hh := sub_nonneg.mpr (roundLog_le hy0)
  have ha := air_move h n b hh (by rw [ledge_add];linarith :
    y-Real.log j ≤ ledge K n + (y-ledge K (l+n)))
  rw [show y-Real.log j-(y-roundLog y) = roundLog y-Real.log j by ring] at ha
  apply ha.trans
  have ht := thin_pos K n
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (thin_le h.toStrong he) (by norm_num : (0:ℝ) ≤ 6))
    (mul_le_mul_of_nonneg_left (roundLog_gap hy0) (Real.exp_pos _).le)
    (by positivity) (by positivity)).trans
  rw [show ∀ A B C : ℝ, 6*A*(B*(2/C)) = 12*(A*B/C) from fun A B C => by ring,
    ←Real.exp_add,←Real.exp_sub,ledge_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp,chip];linarith [h.toStrong.large n]

namespace ArrayP
variable (a : ArrayP K)
lemma combined_round (h : Fit K) (hl : 1 ≤ l) (hf : 0 ≤ F) (hy : ledge K (l+n) ≤ y)
    (ω : a.Toss) (b : Bool) :
    |a.combined ω l n b y - a.combined ω l n b (roundLog y)| ≤ quoteD K l n F := by
  rw [combined,combined,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun J hj => show |a.rand ω J * observe K n b (y-Real.log (a.number J)) -
      a.rand ω J * observe K n b (roundLog y-Real.log (a.number J))| ≤ 12*Real.exp (-ledge K l) by
    rw [←mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (a.rand_le ..)).trans
      (observation_round h b hy (a.num_pos J) (a.num_window hj).1))).trans
  rw [sum_const,nsmul_eq_mul]
  have ht := a.scale.long hl
  have hv : 12 ≤ Real.exp (0.01*ledge K l) := by linarith [Real.add_one_le_exp (0.01*ledge K l)]
  apply (mul_le_mul (a.layer_size hl) (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le)
    (by positivity) (by positivity)).trans
  rw [quoteD_eq,←Real.exp_add,←Real.exp_add,Real.exp_le_exp,chip]
  linarith [a.scale.large n]
end ArrayP
end Extend
end
end PartRounding

section PartUniform
noncomputable section
namespace Extend.ArrayP
open Shape Quarter Finset
open scoped Classical
variable {K l n : ℕ} {y F : ℝ} (a : ArrayP K)

lemma combined_tail (h : Fit K) (hl : 1 ≤ l) (hy : 6*ledge K (l+n) ≤ y)
    (hu : y ≤ ledge K (l+n)+F) (ω : a.Toss) (b : Bool) :
    |a.combined ω l n b y| ≤ quoteD K l n F := by
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun J _ => show |a.rand ω J * observe K n b (y-Real.log (a.number J))| ≤
      6*bounty K n by
    rw [abs_mul];exact (mul_le_of_le_one_left (abs_nonneg _) (a.rand_le ..)).trans (observe_le h ..))).trans
  rw [sum_const,nsmul_eq_mul]
  have ht := a.scale.long hl
  have hv : 6 ≤ Real.exp (0.01*ledge K l) := by linarith [Real.add_one_le_exp (0.01*ledge K l)]
  apply (mul_le_mul (a.layer_size hl) (mul_le_mul_of_nonneg_right hv (bounty_pos ..).le)
    (mul_nonneg (by norm_num) (bounty_pos ..).le) (by positivity)).trans
  rw [quoteD_eq,bounty,←Real.exp_add,←Real.exp_add,Real.exp_le_exp,chip]
  rw [ledge_add] at hu hy
  linarith [a.scale.large n]

lemma empty_grade : grade a.d 0 = {∅} := by
  ext s
  rw [grade_eq,mem_singleton]
  constructor
  · intro hs
    by_contra hn
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    have h1 := single_le_sum (f:=a.d) (fun _ _ => Nat.zero_le _) hi
    have h2 := a.pos i
    omega
  rintro rfl;simp

lemma combined_zero (ω : a.Toss) (n : ℕ) (b : Bool) (y : ℝ) :
    a.combined ω 0 n b y = observe K n b y := by
  simp [combined,a.empty_grade,Record.number,rand,sign]
lemma combined_low (h : Fit K) (ω : a.Toss) (b : Bool) (hy : y < ledge K (l+n)) :
    a.combined ω l n b y = 0 := by
  rw [ledge_add] at hy
  exact sum_eq_zero fun J hj => by
    rw [observe_low h b (by linarith [(a.num_window hj).1] :
      y-Real.log (a.number J) < ledge K n),mul_zero]

variable {a} {ω : a.Toss} {b : Bool}
lemma combined_bound (h : Fit K) (hl : 1 ≤ l) (hh : a.control l n b ω)
    (hf : 0 ≤ F) (hy : y ≤ ledge K (l+n)+F) :
    |a.combined ω l n b y| ≤ 2*quoteD K l n F := by
  have hp := quoteD_pos K l n F
  rcases lt_or_ge y (ledge K (l+n)) with h0|h0
  · rw [a.combined_low h ω b h0,abs_zero];positivity
  rcases le_total (6*ledge K (l+n)) y with h1|h1
  · linarith [a.combined_tail h hl h1 hy ω b]
  have h2 := (a.scale.large _).trans h0
  have hm : ⌊Real.exp y⌋₊ ∈ mesh K (l+n) :=
    mem_Icc.mpr ⟨Nat.zero_le _,Nat.floor_mono (Real.exp_le_exp.mpr h1)⟩
  have h3 : restD K (l+n) (roundLog y) ≤ F :=
    max_le hf (by linarith [roundLog_le h2])
  have ha : |a.combined ω l n b (roundLog y)| ≤ quoteD K l n F :=
    (hh _ hm).trans (quoteD_mono h3 ..)
  have hb := (add_le_add (a.combined_round h hl hf h0 ω b) ha).trans_eq (two_mul _).symm
  simpa only [sub_add_cancel] using (abs_add_le ..).trans hb
end Extend.ArrayP
end
end PartUniform

section PartPaint
noncomputable section
namespace Extend.ArrayP
open Shape Quarter Finset BH04 PowerSeries
open scoped Classical
variable {K l n : ℕ} (a : ArrayP K)

def ink (ω : a.Toss) (i : a.key) := val (-etaE a.q i ω) * atom (Real.log (a.p i))
def canvas (ω : a.Toss) := ∏ i, (1+mon (a.d i) (a.ink ω i))
def sketch (ω : a.Toss) := ∑ i, lg (mon (a.d i) (a.ink ω i))
def drawn (ω : a.Toss) (l : ℕ) := PowerSeries.coeff l (a.canvas ω)
def blend (ω : a.Toss) (l n : ℕ) := a.drawn ω l * frame K n
def stroke (ω : a.Toss) (l : ℕ) : Ribbon (ledge K l) (ceilL K l) where
  index := ↥(grade a.d l)
  amp := fun i => a.rand ω i.val
  site := fun i => Real.log (a.number i.val)
  support := fun i => a.num_window i.prop

lemma ink_norm (ω : a.Toss) (i : a.key) (t : ℝ) :
    ‖a.ink ω i t‖ = |etaE a.q i ω| := by
  rw [ink,Pi.mul_apply,norm_mul,atom_norm,mul_one,Shape.val,Complex.norm_real,Real.norm_eq_abs,abs_neg]
lemma sketch_const (ω : a.Toss) : constantCoeff (a.sketch ω) = 0 := by
  rw [sketch,map_sum]
  exact sum_eq_zero fun i _ => lg_const (mon_const (Nat.ne_of_gt (a.pos i)) _)
lemma canvas_const (ω : a.Toss) : constantCoeff (a.canvas ω) = 1 := by
  rw [canvas,map_prod]
  exact prod_eq_one fun i _ => by rw [map_add,map_one,mon_const (Nat.ne_of_gt (a.pos i)),add_zero]
lemma drawn_zero (ω : a.Toss) : a.drawn ω 0 = 1 := by
  rw [drawn,coeff_zero_eq_constantCoeff,a.canvas_const]
lemma sketch_ex (ω : a.Toss) : ex (a.sketch ω) = a.canvas ω := by
  rw [sketch,ex_sum _ _ (fun i _ => lg_const (mon_const (Nat.ne_of_gt (a.pos i)) _))]
  exact prod_congr rfl fun i _ => ex_log (mon_const (Nat.ne_of_gt (a.pos i)) _)

lemma ink_prod (ω : a.Toss) (J : a.Row) :
    (∏ i ∈ J, a.ink ω i) = val (a.rand ω J) * atom (Real.log (a.number J)) := by
  ext t : 1
  rw [Finset.prod_apply,a.rand_eq,a.number_log]
  simp only [ink,Pi.mul_apply,Shape.val,prod_mul_distrib,Complex.ofReal_prod,atom_prod]
lemma mon_prod (ω : a.Toss) (J : a.Row) :
    (∏ i ∈ J, mon (a.d i) (a.ink ω i)) = mon (∑ i ∈ J, a.d i) (∏ i ∈ J, a.ink ω i) := by
  simp only [mon,prod_mul_distrib,map_prod,prod_pow_eq_pow_sum]
lemma drawn_eq (ω : a.Toss) (l : ℕ) :
    a.drawn ω l = ∑ J ∈ grade a.d l, val (a.rand ω J) * atom (Real.log (a.number J)) := by
  rw [drawn,canvas,prod_one_add,map_sum]
  simp_rw [a.mon_prod,read_mon,a.ink_prod]
  rw [←sum_filter]
  congr 1;ext J;simp [grade,eq_comm]

lemma stroke_signal (ω : a.Toss) (l : ℕ) : (a.stroke ω l).signal = a.drawn ω l := by
  rw [a.drawn_eq,←sum_attach (grade a.d l)]
  rfl
lemma stroke_scan (ω : a.Toss) (l : ℕ) (b : Bool) (x : ℝ) :
    (a.stroke ω l).scan (readout b) x = a.total ω l b x := by
  rw [total,←sum_attach (grade a.d l)]
  refine sum_congr rfl fun J _ => ?_
  change a.rand ω J.val * readout b (x * Real.exp (-Real.log (a.number J.val))) = _
  rw [Real.exp_neg,Real.exp_log (a.num_pos _),div_eq_mul_inv]
lemma drawn_supp (ω : a.Toss) (l : ℕ) :
    Supp (ledge K l) (ceilL K l) (a.drawn ω l) := by
  rw [a.drawn_eq]
  exact Supp.sum _ _ fun J hj => ((encl_atom _).supp.mono (a.num_window hj).1 (a.num_window hj).2).smul _
lemma blend_supp (h : Fit K) (ω : a.Toss) (l n : ℕ) :
    Supp (ledge K (l+n)) (ceilL K (l+n)) (a.blend ω l n) := by
  rw [ledge_add,ceil_add]
  exact (a.drawn_supp ω l).mul (frame_encl h n).supp
end Extend.ArrayP
end
end PartPaint
