import Conjectures.TriangleLogSaving.Is2.Z09Displace
import Conjectures.TriangleLogSaving.Is2.Z02Pulse
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z30Reads

section PartRipple
noncomputable section
namespace Extend
open Shape Quarter MeasureTheory
open scoped Classical
variable {x y a : ℝ} {K n : ℕ}

def ripple (a x : ℝ) := carrier a x * alt x
def evenPair (a x : ℝ) := ripple a x + ripple a (x+1)
lemma evenPair_range (ha : 12 ≤ Real.exp a) (he : evenPair a x ≠ 0) :
    Real.exp a / 4 ≤ x ∧ x ≤ Real.exp a := by
  by_cases h : carrier a x = 0
  · have hv : carrier a (x+1) ≠ 0 := by intro hv;exact he (by simp [evenPair,ripple,h,hv])
    obtain ⟨h1,h2⟩ := carrier_supp hv
    constructor <;> linarith
  obtain ⟨h1,h2⟩ := carrier_supp h
  exact ⟨by linarith,h2⟩
lemma evenPair_bound (ha : 12 ≤ Real.exp a) (x : ℝ) :
    |evenPair a x| ≤ 320 / Real.exp a ^ 2 := by
  by_cases hh : evenPair a x = 0
  · rw [hh,abs_zero];positivity
  have ht := (evenPair_range ha hh).1
  have hx : 0 < x := by linarith
  rw [evenPair,ripple,ripple,alt_step hx.le,mul_neg,←sub_eq_add_neg,←sub_mul,abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) (alt_bound _)).trans
  apply (carrier_lip a hx).trans
  apply (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 20)
    (by positivity) (pow_le_pow_left₀ (by positivity) ht 2)).trans_eq
  field_simp;ring

lemma ripple_bound (ha : 12 ≤ Real.exp a) : |∫ x, ripple a x| ≤ 320 / Real.exp a := by
  by_cases hi : Integrable (ripple a)
  · have hu : Integrable (evenPair a) := hi.add (hi.comp_add_right 1)
    have he : (∫ x, evenPair a x) = 2*(∫ x, ripple a x) := by
      unfold evenPair
      rw [integral_add hi (hi.comp_add_right 1),integral_add_right_eq_self,two_mul]
    have hh := (abs_integral_le_integral_abs ..).trans
      (clipped_mass hu (by linarith : Real.exp a/4 ≤ Real.exp a) (by positivity)
        (evenPair_bound ha) fun _ h => evenPair_range ha h)
    rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
    have hv : (Real.exp a - Real.exp a/4) * (320/Real.exp a^2) = (3/4)*(320/Real.exp a) :=
      by field_simp;ring
    linarith [abs_nonneg (∫ x, ripple a x)]
  rw [integral_undef hi,abs_zero];positivity

lemma ripple_eq (y T : ℝ) :
    (∫ u, win (u-T) * alt (Real.exp (y-u))) = ∫ x, ripple (y-T) x := by
  have he : (∫ x, ripple (y-T) x) = ∫ x in Set.Ioi (0:ℝ), ripple (y-T) x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have hh : ¬0 < x := hx
      simp [ripple,carrier,hh]).symm
  rw [he,←integral_comp_exp,←integral_sub_left_eq_self
    (fun u => win (u-T) * alt (Real.exp (y-u))) volume y]
  congr 1;ext x : 1
  rw [ripple,carrier,ite_eq_left (Real.exp_pos _),Real.log_exp,smul_eq_mul,
    show y-(y-x) = x by ring,show y-x-T = y-T-x by ring]
  have hp := Real.exp_pos x
  field_simp

lemma first_alt (h : Fit K) (hy : 0.9999*blockL K ≤ y-blockL K) :
    |∫ u, wet K 1 u * alt (Real.exp (y-u))| ≤ 320 := by
  have he : (∫ u, wet K 1 u * alt (Real.exp (y-u))) =
      sizeW K * (∫ x, ripple (y-blockL K) x) := by
    rw [←ripple_eq y (blockL K),←integral_const_mul]
    congr 1;ext u : 1;rw [wet_one,mul_assoc]
  have hv := h.vast
  have hs : sizeW K ≤ Real.exp (y-blockL K) := Real.exp_le_exp.mpr
    (by unfold alpha chip;linarith)
  have ha : 12 ≤ Real.exp (y-blockL K) := by linarith [Real.add_one_le_exp (y-blockL K)]
  rw [he,abs_mul,abs_of_pos (sizeW_pos _)]
  exact (mul_le_mul hs (ripple_bound ha) (abs_nonneg _) (Real.exp_pos _).le).trans_eq
    (mul_div_cancel₀ _ (Real.exp_pos _).ne')
end Extend
end
end PartRipple

section PartCenter
noncomputable section
namespace Extend
open Shape Quarter MeasureTheory Finset
open scoped Classical
variable {K n : ℕ} {x y : ℝ}

def offset (K n : ℕ) := (∑ m ∈ zone K n, dry K n m) + ∫ u, wet K n u
def cycleGrid (K n : ℕ) (y : ℝ) := ∑ m ∈ zone K n, dry K n m * alt (Real.exp (y-Real.log m))
def cycleAir (K n : ℕ) (y : ℝ) := ∫ u, wet K n u * alt (Real.exp (y-u))
lemma offset_eq (h : Fit K) (n : ℕ) : frame K n 0 = (offset K n:ℂ) := by
  have he : Shape.average volume (wet K n) id = fluid K n :=
    (fluid_loc h.toStrong n).inverse (fluid_int h n)
  rw [frame_eq,paper_repr h.toStrong,←he]
  simp [Shape.average,Shape.val,atom,osc,wave_sum,integral_complex_ofReal,offset]
lemma offset_le (h : Fit K) (n : ℕ) :
    |offset K n| ≤ 3 * Real.exp (5*chip * ledge K n) := by
  have ht := frame_bound h.rh h.toStrong n 0
  rw [offset_eq h] at ht
  simpa using ht

lemma on_top (h : Fit K) (hy : ceilL K n ≤ y) : observe K n true y = offset K n := by
  have hv (u : ℝ) (hu : u ≤ y) : response true y u = 1 := by
    change prefixTest (Real.exp (y-u)) = 1
    exact ite_eq_left (Real.one_le_exp_iff.mpr (sub_nonneg.mpr hu))
  rw [observe,offset,onAir,onGrid]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [hv _ ((zone_log hi).2.trans hy),mul_one]
  congr 1;ext u : 1
  by_cases hu : wet K n u = 0
  · simp [hu]
  rw [hv _ ((wet_out h n u hu).2.trans hy),mul_one]

lemma parity_eq (h : Fit K) (n : ℕ) (y : ℝ) :
    observe K n false y = offset K n / 2 + cycleGrid K n y + cycleAir K n y := by
  have hg : cycleGrid K n y = onGrid K n false y - (∑ m ∈ zone K n, dry K n m)/2 := by
    rw [cycleGrid,onGrid,sum_div,←sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    simp only [alt,response,readout,Bool.false_eq_true,↓reduceIte];ring
  have ha : cycleAir K n y = onAir K n false y - (∫ u, wet K n u)/2 := by
    have hi : Integrable (fun u => wet K n u / 2) := (wet_int h n).div_const _
    rw [cycleAir,onAir,←integral_div,←integral_sub (air_int h n false y) hi]
    congr 1;ext u : 1
    simp only [alt,response,readout,Bool.false_eq_true,↓reduceIte];ring
  rw [observe,offset,hg,ha];ring

lemma alt_eq (hx : 0 ≤ x) : alt x = -tooth x + 2*tooth (x/2) := by
  have h1 := Endpoint.flaw_id x hx 1
  have h2 := Endpoint.flaw_id (x/2) (by positivity) 1
  rw [alt,digit];unfold tooth;linarith

lemma cycleGrid_eq (K n : ℕ) (y : ℝ) :
    cycleGrid K n y =
      -(∑ m ∈ zone K n, dry K n m * tooth (Real.exp y / m)) +
        2*(∑ m ∈ zone K n, dry K n m * tooth (Real.exp y / 2 / m)) := by
  rw [cycleGrid,←sum_neg_distrib,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  have hp : (0:ℝ) < m := by exact_mod_cast zone_pos hm
  rw [Real.exp_sub,Real.exp_log hp,alt_eq (by positivity),
    show Real.exp y/(m:ℝ)/2 = Real.exp y/2/m by ring];ring

lemma cycleAir_bound (h : Fit K) (n : ℕ) (y : ℝ) : |cycleAir K n y| ≤ thick K n := by
  have hi : Integrable (fun u => wet K n u * alt (Real.exp (y-u))) :=
    (wet_int h n).mul_bdd (alt_meas.comp (by fun_prop :
       Measurable fun u : ℝ => Real.exp (y-u))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => (Real.norm_eq_abs _).le.trans (alt_bound _))
  apply (abs_integral_le_integral_abs ..).trans
  apply le_trans _ (wet_mass h n)
  exact integral_mono hi.abs (wet_int h n).abs fun u =>
    (abs_mul ..).le.trans (mul_le_of_le_one_right (abs_nonneg _) (alt_bound _))
end Extend
end
end PartCenter

section PartTransition
noncomputable section
namespace Extend
open Shape Quarter Finset
open scoped Classical
variable {K n : ℕ} {y F : ℝ}

lemma cycleGrid_bound (h : Fit K) (hn : 1 ≤ n) (hl : 1.9999*ledge K n ≤ y)
    (hu : y ≤ 2.0001*ledge K n) :
    |cycleGrid K n y| ≤ 3*Real.exp (0.499*ledge K n) := by
  have ht := h.toStrong.long hn
  have hz : near K n (Real.exp y) := by
    rw [near,Real.exp_le_exp,Real.exp_le_exp];constructor <;> linarith
  have hz' : near K n (Real.exp y/2) := by
    have hp : Real.exp y/2 = Real.exp (y-Real.log 2) := by
      rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ) < 2)]
    rw [hp,near,Real.exp_le_exp,Real.exp_le_exp]
    constructor <;> linarith [Real.log_two_lt_d9,Real.log_pos (by norm_num : (1:ℝ) < 2)]
  rw [cycleGrid_eq]
  apply (abs_add_le ..).trans
  rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [dry_saw h.toStrong h.crit hn hz,dry_saw h.toStrong h.crit hn hz']

lemma cycleAir_near (h : Fit K) (hn : 1 ≤ n) (hl : 1.9999*ledge K n ≤ y) :
    |cycleAir K n y| ≤ Real.exp (0.499*ledge K n) := by
  have ht := h.toStrong.long hn
  rcases hn.eq_or_lt with he|he
  · subst n
    have h1 : ledge K 1 = blockL K := by simp [ledge]
    exact (first_alt h (by linarith : 0.9999*blockL K ≤ y-blockL K)).trans
      (by linarith [Real.add_one_le_exp (0.499*ledge K 1)])
  apply (cycleAir_bound h n y).trans
  have hm : 2*blockL K ≤ ledge K n := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 2 ≤ n by omega)) h.toScale.Lpos.le
  rw [thick,Real.exp_le_exp,alpha,chip];linarith

lemma observe_transition (h : Fit K) (hn : 1 ≤ n)
    (hl : 0.9999*ledge K n ≤ F) (hu : F ≤ 1.0001*ledge K n) (b : Bool) :
    |observe K n b (ledge K n+F)| ≤ priceD K n F := by
  have ht := h.toStrong.long hn
  have hf : 0 ≤ F := by linarith
  have hv : 1.9999*ledge K n ≤ ledge K n+F := by linarith
  have hu' : ledge K n+F ≤ 2.0001*ledge K n := by linarith
  have hj : ceilL K n ≤ ledge K n+F := by
    have hg := h.toStrong.ceil_small n
    unfold dust at hg
    linarith
  have he : Real.exp (0.499*ledge K n) ≤ baseD K n F := Real.exp_le_exp.mpr (by linarith)
  have ho : |offset K n| ≤ 3*baseD K n F :=
    (offset_le h n).trans (mul_le_mul_of_nonneg_left (le_trans
      (Real.exp_le_exp.mpr (by unfold chip;linarith)) he) (by norm_num))
  have hp := baseD_pos K n F
  apply le_trans _ (absorbD h.toStrong hn hf)
  cases b
  · rw [parity_eq h]
    apply (abs_add_le ..).trans
    apply le_trans (add_le_add_left (abs_add_le ..) _)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [cycleGrid_bound h hn hv hu',cycleAir_near h hn hv,hp,ho,he]
  rw [on_top h hj];linarith

lemma priceD_mono {F' : ℝ} (hh : F ≤ F') (K n : ℕ) :
    priceD K n F ≤ priceD K n F' := Real.exp_le_exp.mpr (by linarith)
theorem frame_read (h : Fit K) (hn : 1 ≤ n) (_hf : 0 ≤ F)
    (hy : y ≤ ledge K n + F) (b : Bool) : |observe K n b y| ≤ priceD K n F := by
  rcases lt_or_ge y (ledge K n) with hl|hl
  · rw [observe_low h b hl,abs_zero];exact (priceD_pos ..).le
  refine le_trans ?_ (priceD_mono (by linarith : y-ledge K n ≤ F) K n)
  rcases le_total (y-ledge K n) (0.9999*ledge K n) with hh|hh
  · exact observe_med h hn (by linarith) hh b (by linarith)
  rcases le_total (y-ledge K n) (1.0001*ledge K n) with hu|hu
  · simpa only [add_sub_cancel] using observe_transition h hn hh hu b
  exact observe_far h hn hu b y

lemma observe_price (h : Fit K) (hf : 0 ≤ F)
    (hy : y ≤ ledge K n + F) (b : Bool) : |observe K n b y| ≤ 3*priceD K n F := by
  rcases Nat.eq_zero_or_pos n with he|he
  · subst n
    rw [observe_zero h]
    exact (readout_bound b (Real.exp_pos _).le).trans
      (le_mul_of_one_le_right (by norm_num) (Real.one_le_exp_iff.mpr
        (by linarith [h.toStrong.large 0])))
  exact (frame_read h he hf hy b).trans (le_mul_of_one_le_left (priceD_pos ..).le (by norm_num))
end Extend
end
end PartTransition

section PartNarrow
noncomputable section
namespace Extend.ArrayP
open Finset Shape Quarter BH04
open scoped Classical
variable {K l : ℕ} (a : ArrayP K)

abbrev Row := Finset a.key
abbrev Toss := a.key → Bool
def sign (J : a.Row) := (-1:ℝ)^J.card
def rand (ω : a.Toss) (J : a.Row) := a.sign J * ∏ i ∈ J, etaE a.q i ω
lemma rand_eq (ω : a.Toss) (J : a.Row) :
    a.rand ω J = ∏ i ∈ J, -etaE a.q i ω := by rw [prod_neg,rand,sign]
lemma sign_abs (J : a.Row) : |a.sign J| = 1 := by simp [sign]
lemma eta_bound (ω : a.Toss) (i : a.key) : |etaE a.q i ω| ≤ 1 := by
  have ⟨h1,h2⟩ := a.q01 i
  rw [etaE,abs_le];split <;> constructor <;> linarith
lemma rand_le (ω : a.Toss) (J : a.Row) : |a.rand ω J| ≤ 1 := by
  rw [rand,abs_mul,a.sign_abs,one_mul,abs_prod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => a.eta_bound ω i)).trans_eq (by simp)

def short (l : ℕ) (ω : a.Toss) := ∀ x y : ℝ, 0 ≤ x → x ≤ y →
    y * Real.exp (-(1/liftR K rho^l)) ≤ x →
    |∑ J ∈ grade a.d l, if x < (a.number J:ℝ) ∧ (a.number J:ℝ) ≤ y then a.rand ω J else 0|
      ≤ level K l rho

lemma endpoints (l : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ∃ k ∈ mesh K l, ∀ J ∈ grade a.d l, (a.number J:ℝ) ≤ x ↔ a.number J ≤ k := by
  refine ⟨min ⌊x⌋₊ ⌊input K l⌋₊,mem_Icc.mpr ⟨Nat.zero_le _,min_le_right ..⟩,?_⟩
  intro J hJ
  rw [le_min_iff,and_iff_left (Nat.le_floor (a.span_high hJ)),Nat.le_floor_iff hx]

def subtest (u v : ℕ) (J : a.Row) :=
  if u < a.number J ∧ a.number J ≤ v then a.sign J else 0
lemma short_prob (hl : 1 ≤ l) :
    High a.q ((1/100:ℝ)^l) (a.short l) := by
  let s := mesh K l ×ˢ mesh K l
  let P (uv : ℕ × ℕ) (ω : a.Toss) := a.close (a.subtest uv.1 uv.2) l (1/liftR K rho^l) →
    |noise a.d a.q l (a.subtest uv.1 uv.2) ω| ≤ level K l rho
  have hh (uv) (_ : uv ∈ s) : High a.q (odds K l) (P uv) := by
    by_cases hc : a.close (a.subtest uv.1 uv.2) l (1/liftR K rho^l)
    · have hu (i : a.Row) (_ : i ∈ a.active (a.subtest uv.1 uv.2) l) :
          |a.subtest uv.1 uv.2 i| ≤ 3 := by unfold subtest;split <;> simp [sign_abs]
      exact (a.test_high hl rho_pos.le le_rfl hc hu).map fun _ hw _ => hw
    · exact high_true a.q01 (odds_pos ..).le fun _ hi => False.elim (hc hi)
  refine ((high_fin a.q01 s hh).weaken (a.scale.mesh_cost hl rfl)).map ?_
  intro ω hw x y hx hxy hy
  obtain ⟨u,hu,heu⟩ := a.endpoints l x hx
  obtain ⟨v,hv,hev⟩ := a.endpoints l y (hx.trans hxy)
  have he (J) (hJ : J ∈ grade a.d l) :
      (x < (a.number J:ℝ) ∧ (a.number J:ℝ) ≤ y) ↔ u < a.number J ∧ a.number J ≤ v := by
    rw [←not_le,heu J hJ,hev J hJ,not_le]
  have hm (J) (hJ : J ∈ a.active (a.subtest u v) l) :
      x < (a.number J:ℝ) ∧ (a.number J:ℝ) ≤ y := by
    obtain ⟨hi,hj⟩ := mem_filter.mp hJ
    exact (he J hi).mpr (by by_contra hn; exact hj (ite_eq_right hn))
  have hc : a.close (a.subtest u v) l (1/liftR K rho^l) := by
    intro i hi j hj
    have hv := mul_le_mul_of_nonneg_right (hm i hi).2 (Real.exp_pos (-(1/liftR K rho^l))).le
    nlinarith only [hv,(hm j hj).1,hy,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(1/liftR K rho^l)))
      (a.num_pos i).le]
  refine le_trans (le_of_eq ?_) (hw (u,v) (mem_product.mpr ⟨hu,hv⟩) hc)
  apply congrArg (fun x : ℝ => |x|)
  exact sum_congr rfl fun i hi => by simp only [he i hi,subtest,rand,ite_mul,zero_mul]

lemma all_short : High a.q (1/99) (fun ω => ∀ l, 1 ≤ l → a.short l ω) := by
  have hh := high_geom a.q01 (b:=1/100) (P:=fun i => a.short (i+1))
    (fun i => by rw [←pow_succ'];exact a.short_prob (by omega))
  refine (hh.weaken (by norm_num : (1/100:ℝ)*(100/99) ≤ 1/99)).map ?_
  rintro ω hw (_|l) hl
  · omega
  · exact hw l
end Extend.ArrayP
end
end PartNarrow

section PartBroad
noncomputable section
namespace Extend.ArrayP
open Shape Finset Quarter BH04
open scoped Classical
variable {K l : ℕ} (a : ArrayP K)

def total (ω : a.Toss) (l : ℕ) (b : Bool) (x : ℝ) :=
  ∑ J ∈ grade a.d l, a.rand ω J * readout b (x / a.number J)
def broad (b : Bool) (l : ℕ) (ω : a.Toss) := ∀ x : ℝ, 0 ≤ x → x ≤ input K l →
  |a.total ω l b x| ≤ level K l 0
def wholeTest (b : Bool) (n : ℕ) (J : a.Row) :=
  a.sign J * readout b ((n/a.number J:ℕ):ℝ)

lemma whole_bound (b : Bool) (n : ℕ) (J : a.Row) :
    |a.wholeTest b n J| ≤ 3 := by
  rw [wholeTest,abs_mul,a.sign_abs,one_mul];exact readout_bound b (by positivity)
lemma whole_eq (b : Bool) (ω : a.Toss) (x : ℝ) (l : ℕ) :
    a.total ω l b x = noise a.d a.q l (a.wholeTest b ⌊x⌋₊) ω := by
  rw [total,noise]
  refine sum_congr rfl fun J _ => ?_
  rw [wholeTest,rand,readout_floor b (x/a.number J),Nat.floor_div_natCast];ring

lemma broad_prob (hl : 1 ≤ l) (b : Bool) : High a.q ((1/100:ℝ)^l) (a.broad b l) := by
  have hh (n : ℕ) (_ : n ∈ mesh K l) :
      High a.q (odds K l) (fun ω => |noise a.d a.q l (a.wholeTest b n) ω| ≤ level K l 0) := by
    apply a.test_high hl le_rfl rho_pos.le _ (fun i _ => a.whole_bound ..)
    intro i _ j _
    simp only [liftR,zero_mul,Real.exp_zero,one_pow,div_one,one_mul]
    exact sub_le_self _ (by positivity)
  refine ((high_fin a.q01 _ hh).weaken (a.scale.grid_cost hl)).map ?_
  intro ω hw x hx hu
  rw [a.whole_eq];exact hw _ (mem_Icc.mpr ⟨Nat.zero_le _,Nat.floor_mono hu⟩)
lemma all_broad (b : Bool) : High a.q (1/99) (fun ω => ∀ l, 1 ≤ l → a.broad b l ω) := by
  have hh := high_geom a.q01 (b:=1/100) (P:=fun i => a.broad b (i+1))
    (fun i => by rw [←pow_succ'];exact a.broad_prob (by omega) b)
  refine (hh.weaken (by norm_num : (1/100:ℝ)*(100/99) ≤ 1/99)).map ?_
  rintro ω hw (_|l) hl
  · omega
  · exact hw l

lemma layer_size (hl : 1 ≤ l) : ((grade a.d l).card:ℝ) ≤ Real.exp (1.1*ledge K l) := by
  have h0 := a.scale.long hl
  have h1 : Real.exp (1.05*ledge K l) ≥ capR K ^ l := by
    rw [capR,←Real.exp_nat_mul,ge_iff_le,Real.exp_le_exp,ledge]
    calc
      _ ≤ (l:ℝ)*(1.05*blockL K) := by gcongr;linarith [a.scale.vast]
      _ = _ := by ring
  have hm : Set.MapsTo a.number (↑(grade a.d l)) (↑(Icc 1 ⌊capR K ^ l⌋₊)) := by
    intro s hs
    refine mem_Icc.mpr ⟨by exact_mod_cast a.num_pos s, Nat.le_floor ?_⟩
    exact (a.num_le a.single_cap s).trans_eq (by rw [Record.wt,grade_eq.mp hs])
  have ht : (grade a.d l).card ≤ ⌊capR K^l⌋₊ * 2^l := by
    rw [card_eq_sum_card_fiberwise hm]
    exact (sum_le_sum (s:=Icc 1 ⌊capR K^l⌋₊) (fun n _ => a.colored l n)).trans_eq
      (by rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel])
  have hu : (l:ℝ)*100 ≤ ledge K l := mul_le_mul_of_nonneg_left (by linarith [a.scale.vast]) (by positivity)
  have hw := capR_pos K
  apply (Nat.cast_le (α:=ℝ) |>.mpr ht).trans
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply (mul_le_mul ((Nat.floor_le (by positivity)).trans h1) (power_two l)
    (by positivity) (by positivity)).trans
  rw [←Real.exp_add,Real.exp_le_exp];linarith

lemma wide_tail (hl : 1 ≤ l) (ω : a.Toss) (b : Bool) {x : ℝ} (hx : 0 ≤ x) :
    |a.total ω l b x| ≤ 3*Real.exp (1.1*ledge K l) := by
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans (sum_le_sum (fun i _ => show |a.rand ω i * readout b (x/a.number i)| ≤ 3 by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (a.rand_le ..)).trans
      (readout_bound b (by positivity)))) ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (a.layer_size hl) (by norm_num)
end Extend.ArrayP
end
end PartBroad

section PartJumps
noncomputable section
namespace Extend.ArrayP
open Shape Finset Quarter BH04
open scoped Classical
variable {K l : ℕ} {a : ArrayP K} {ω : a.Toss} {x δ F : ℝ}

lemma jump_tilt (hx : 0 ≤ x) (hd : 0 ≤ δ) (he : δ ≤ 1/liftR K rho^l) (hh : a.short l ω) :
    |∑ J ∈ grade a.d l, a.rand ω J * jumps δ (x / a.number J)| ≤
      x/Real.exp (ledge K l) * level K l rho := by
  let U := x/Real.exp (ledge K l)
  have hp := Real.exp_pos (ledge K l)
  have hu : 0 ≤ U := by unfold U;positivity
  have h1 : (∑ J ∈ grade a.d l, a.rand ω J * jumps δ (x / a.number J)) =
      ∑ j ∈ Ioc 0 ⌊U⌋₊, ∑ J ∈ grade a.d l,
        if (x/j)*Real.exp (-δ) < a.number J ∧ (a.number J:ℝ) ≤ x/j then a.rand ω J else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun J hJ => ?_
    have hn := a.num_pos J
    have hm : x/(a.number J:ℝ) ≤ U := div_le_div_of_nonneg_left hx hp (a.span_low hJ)
    rw [jumps_sum hd (by positivity) hm,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' : (0:ℝ) < j := by exact_mod_cast (mem_Ioc.mp hj).1
    simp only [mul_ite,mul_one,mul_zero,div_mul_eq_mul_div,
      div_lt_iff₀ hn,div_lt_iff₀ hj',le_div_iff₀ hn,le_div_iff₀ hj',mul_comm (j:ℝ)]
  rw [h1]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _j ∈ Ioc 0 ⌊U⌋₊, level K l rho := by
      refine sum_le_sum fun j hj => hh _ _ (by positivity) ?_ ?_
      · exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd))
      · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg he)) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le hu) (level_pos ..).le


lemma prefix_tilt (hx : 0 ≤ x) (hd : 0 ≤ δ) (he : δ ≤ 1/liftR K rho^l) (hh : a.short l ω) :
    |a.total ω l true x - a.total ω l true (x*Real.exp (-δ))| ≤ level K l rho := by
  have hu := mul_le_of_le_one_right hx (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd))
  have hv := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg he)) hx
  apply le_trans (le_of_eq ?_) (hh _ _ (by positivity) hu hv)
  apply congrArg (fun t : ℝ => |t|)
  rw [total,total,←sum_sub_distrib]
  refine sum_congr rfl fun J _ => ?_
  simp only [readout,↓reduceIte,prefixTest,le_div_iff₀ (a.num_pos J),one_mul]
  split_ifs <;> first | ring1 | grind

lemma digit_tilt (hx : 0 ≤ x) (hd : 0 ≤ δ) (he : δ ≤ 1/liftR K rho^l) (hh : a.short l ω) :
    |a.total ω l false x - a.total ω l false (x*Real.exp (-δ))| ≤
      3*(x/Real.exp (ledge K l)) * level K l rho := by
  let u (y : ℝ) := ∑ J ∈ grade a.d l, a.rand ω J * jumps δ (y / a.number J)
  have hE : a.total ω l false x - a.total ω l false (x*Real.exp (-δ)) = u x - 2*u (x/2) := by
    unfold total u
    rw [mul_sum,←sum_sub_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun J _ => ?_
    simp only [readout,Bool.false_eq_true,↓reduceIte,digit,jumps,
      div_mul_eq_mul_div,show x/2/(a.number J:ℝ) = x/a.number J/2 by ring]
    ring
  rw [hE]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (add_le_add (jump_tilt hx hd he hh) (mul_le_mul_of_nonneg_left (jump_tilt
    (by positivity : 0 ≤ x/2) hd he hh) (by norm_num : (0:ℝ) ≤ 2))).trans
  have hp := mul_nonneg (div_nonneg hx (Real.exp_pos (ledge K l)).le) (level_pos K l rho).le
  rw [show x/2/Real.exp (ledge K l) = x/Real.exp (ledge K l)/2 by ring]
  linarith
end Extend.ArrayP
end
end PartJumps
