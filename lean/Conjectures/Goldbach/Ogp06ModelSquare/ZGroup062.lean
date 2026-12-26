import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup061

-- SampleRates
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Cal
open Sift Scale Twin Center ArithmeticFunction
open OGP.Shift (indices)
variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

variable {χ : DirichletCharacter ℂ N} {α : ℕ → ℂ}

lemma sample_form (F : Form N k χ α) (hn : ¬CM α) (hC : 0 < C) (l : ℤ) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℕ, (H:ℝ) ≤ C*X → X ≤ H →
      |sample (wt k α) l X - X * mean (wt k α)| ≤ H * Scale.pw (-1) H := by
  obtain ⟨D,d,hD,ht⟩ := effective_range F hn
  filter_upwards [(pw_big (by norm_num : (0:ℝ) < 3)).eventually ht,
    (((pw_grow 3).pow d).left hC.le).lt_nat,sample_ready (wt k α) l,
    ((grow_const hD.le).dp 3).le (by norm_num : (0:ℝ)-3 < -2)]
    with H hh hd hs hp X he hx
  refine hs _ (fun _ _ _ => rfl) _ _ ?_
  have h1 := le_of_mul_le_mul_left (hd.le.trans he) hC
  have h2 := wt_sum_bound (X:=X) (hh X h1).1
  rw [mean_eq F hn,mul_comm (X:ℝ),
    ← show Icc 1 X = Ioc 0 X by ext;rw [mem_Icc,mem_Ioc];omega]
  refine h2.trans ?_
  rw [mul_comm D, mul_div_assoc]
  exact mul_le_mul (Nat.cast_le.mpr hx) hp (div_nonneg hD.le (pw_pos _ _).le) (Nat.cast_nonneg _)

lemma sample_front (hw : Tame J κ Z W) (h1 : Tame J κ Z (fun _ => 1))
    (hs : ∀ p : ℕ, p.Prime → Summable (localW p W)) (l : ℤ) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℕ, 0 < X → X ≤ H → ∀ w, l.natAbs ≤ w → w ≤ Scale.bottom grain H →
      |sample (front W w) l X - X * euler (small w) W| ≤ H * Scale.pw (-1) H := by
  filter_upwards [smooth_sum hw h1 hs (-2),sample_ready W l]
    with H ht hr X hx hx' w hw' he
  exact hr _ (fun _ hn hd => front_equal (hd.trans hw') hn _) _ _ (ht X hx hx' w he)
end Cal

end DM
end

-- Calibration
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Cal
open Sift Scale Twin Center ArithmeticFunction
open OGP.Shift (indices)
variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def rate0 := -((56:ℝ)/10000)
def rate1 := -((52:ℝ)/10000)

lemma mul_close {s t : ℝ} (hx : 0 ≤ x) (hs : |s-x*c| ≤ u) (ht : |t-x*y| ≤ u)
    (hz : |s-z*t| ≤ (1+|z|)*u) :
    x * |z*y-c| ≤ (1+|z|)*(2*u) := by
  rw [← abs_of_nonneg hx,← abs_mul,
    show x*(z*y-c) = (s-x*c) - (s-z*t) - z*(t-x*y) by ring]
  refine (abs_sub ..).trans ((add_le_add (d:=|z| * u) ((abs_sub ..).trans (add_le_add hs hz)) ?_).trans_eq ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg z)
  · ring

lemma div_close (hx : 0 < x) (hc : 0 ≤ C) (he : 0 < y) (hv : v ≤ C*x)
    (hz : x * |z*y-c| ≤ (1+|z|)*(2*(v*u))) (hu : 0 ≤ u)
    (hy : y⁻¹ ≤ D) :
    |z-c/y| ≤ (1+|z|)*(2*C*u*D) := by
  have h1 : |z*y-c| ≤ (1+|z|)*(2*C*u) := by
    refine le_of_mul_le_mul_left (hz.trans ?_) hx
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hv hu) (by norm_num : (0:ℝ) ≤ 2))
        (by positivity : 0 ≤ 1+|z|)).trans_eq ?_
    ring
  rw [← mul_div_cancel_right₀ z he.ne',← sub_div,abs_div,abs_of_pos he,div_eq_mul_inv]
  have hn : 0 ≤ (1+|z|)*(2*C*u) := by positivity
  refine (mul_le_mul h1 hy (by positivity) hn).trans_eq ?_
  rw [mul_div_cancel_right₀ z he.ne',mul_assoc]

lemma close_scale (hC : 0 < C) :
    ∀ᶠ H : ℕ in atTop, 2*C*Scale.pw rate0 H*Scale.pw fee H ≤ Scale.pw rate1 H ∧
      Scale.pw (-1) H ≤ Scale.pw rate0 H ∧ Scale.pw rate1 H ≤ 1/2 := by
  have h := ((pw_grow rate0).left (by positivity : 0 ≤ 2*C)).mul (pw_grow fee)
  filter_upwards [h.le (by norm_num [rate0,rate1,fee] : rate0+fee < rate1),grow_ll.nn,
    neg_tiny (by norm_num : 0 < (52:ℝ)/10000) (by norm_num : (0:ℝ) < 1/2)]
    with H hh ht he
  exact ⟨hh,pw_mono ht (by norm_num [rate0]),he⟩

lemma absorb_scalar (hx : x ≤ 1/2) (hu : 1 ≤ u) (hy : |y| ≤ u)
    (hz : |z-y| ≤ (1+|z|)*x) :
    1+|z| ≤ 4*u ∧ |z-y| ≤ (4*u)*x := by
  have h1 : 1+|z| ≤ 4*u := by
    have h2 := hz.trans (mul_le_mul_of_nonneg_left hx (by positivity))
    have h3 := abs_add_le (z-y) y
    rw [sub_add_cancel] at h3
    linarith
  have hx' : 0 ≤ x := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hz) (by positivity)
  exact ⟨h1,hz.trans (mul_le_mul_of_nonneg_right h1 hx')⟩
end Cal

end DM
end

-- Calibrated
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Cal
open Sift Scale Twin Center ArithmeticFunction
open OGP.Shift (indices)
variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def stable (H : ℕ) (z y : ℝ) :=
  1+|z| ≤ 4 * Scale.pw (2*fee) H ∧ |z-y| ≤ 4 * Scale.pw (2*fee) H * Scale.pw rate1 H

lemma calibrate (W : ℕ → ℝ) (hC : 0 < C) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℕ, 0 < X → (H:ℝ) ≤ C*X →
      ∀ l w z, matched W (fun _ => 1) l H X w z →
        |sample W l X - X * mean W| ≤ H * Scale.pw (-1) H →
        |sample (front W w) l X - X * euler (small w) W| ≤ H * Scale.pw (-1) H →
        0 < euler (small w) W → (euler (small w) W)⁻¹ ≤ Scale.pw fee H →
        stable H z (mean W / euler (small w) W) := by
  filter_upwards [close_scale hC,grow_ll.nn,(pw_big (by norm_num [fee] : 0 < fee)).eventually_ge_atTop
    |mean W|] with H hh hl hm X hx he l w z hz hs ht hp hi
  have hu := mul_le_mul_of_nonneg_left hh.2.1 (Nat.cast_nonneg H)
  have h1 := mul_close (Nat.cast_nonneg X) (hs.trans hu) (ht.trans hu) (test_one hz)
  have h2 := div_close (Nat.cast_pos.mpr hx) hC.le hp he h1 (pw_pos _ _).le hi
  refine absorb_scalar hh.2.2 ?_ ?_ (h2.trans (mul_le_mul_of_nonneg_left hh.1 (by positivity)))
  · exact (pw_zero H).symm.le.trans (pw_mono hl (by norm_num [fee]))
  · rw [abs_div,abs_of_pos hp,div_eq_mul_inv,two_mul,pw_add]
    exact mul_le_mul hm hi (by positivity) (pw_pos _ _).le

def rate2 := -((4:ℝ)/1000)

lemma final_budget :
    ∀ᶠ H : ℕ in atTop, 4 * Scale.pw (2*fee) H * (H*Scale.pw rate0 H) +
      (4 * Scale.pw (2*fee) H * Scale.pw rate1 H) * (2*(H*Scale.pw fee H)) ≤ H * Scale.pw rate2 H := by
  have h1 := (pw_grow (2*fee)).left (by norm_num : (0:ℝ) ≤ 4)
  have h2 := (h1.mul (pw_grow rate0)).add
    ((h1.mul (pw_grow rate1)).mul ((pw_grow fee).left (by norm_num : (0:ℝ) ≤ 2)))
  filter_upwards [h2.le (by norm_num [rate0,rate1,rate2,fee] :
      max (2*fee+rate0) (2*fee+rate1+fee) < rate2)] with H hh
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg H))

lemma adjust {A B : ℂ} (hs : stable H z y)
    (ha : ‖A - (z:ℂ)*B‖ ≤ (1+|z|)*(H*Scale.pw rate0 H))
    (hb : ‖B‖ ≤ 2*(H*Scale.pw fee H)) :
    ‖A - (y:ℂ)*B‖ ≤ 4 * Scale.pw (2*fee) H * (H*Scale.pw rate0 H) +
      (4 * Scale.pw (2*fee) H * Scale.pw rate1 H) * (2*(H*Scale.pw fee H)) := by
  rw [show A - (y:ℂ)*B = (A - (z:ℂ)*B) + (↑(z-y):ℂ)*B by push_cast;ring]
  refine (norm_add_le ..).trans (add_le_add (ha.trans (mul_le_mul_of_nonneg_right hs.1
    (mul_nonneg (Nat.cast_nonneg _) (pw_pos _ _).le))) ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul hs.2 hb (norm_nonneg _) ((abs_nonneg _).trans hs.2)
end Cal

end DM
end

-- NaturalModel
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Cal
open Sift Scale Twin Center ArithmeticFunction
open OGP.Shift (indices)
variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def claim (W V : ℕ → ℝ) (l : ℤ) (H X w : ℕ) :=
  ∀ f, Dom V f →
    ‖corr W l X f - ((mean W / euler (small w) W:ℝ):ℂ) * corr (front W w) l X f‖ ≤
      H * Scale.pw rate2 H

lemma combine (hw : Tame J κ Z W) (hv : Tame J κ Z V) (h1 : Tame J κ Z (fun _ => 1))
    (hb : Base j (onRough W j) c) (h : Control J κ l x y u) (hl : l ≠ 0)
    (hr : Robust V) (hs : ∀ p : ℕ, p.Prime → Summable (localW p W)) (hC : 0 < C)
    (hm : ∀ᶠ H : ℕ in atTop, ∀ X : ℕ, (H:ℝ) ≤ C*X → X ≤ H →
      |sample W l X - X * mean W| ≤ H * Scale.pw (-1) H) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ H : ℕ in atTop, ∀ X : ℕ, 0 < X → (H:ℝ) ≤ C*X → ShiftBox H X l →
      ∀ w : ℕ, Scale.pw K H ≤ w → w ≤ Scale.bottom grain H → claim W V l H X w := by
  obtain ⟨K,hk,ht⟩ := second_compare hw hv hb h hl hr
  obtain ⟨R,_,hq⟩ := second_compare hw h1 hb h hl unit_robust
  refine ⟨max K R,hk.trans (le_max_left _ _),?_⟩
  filter_upwards [ht,hq,hm,sample_front hw h1 hs l,euler_inv hw.toPosMul hs,
    calibrate W hC,accounts hw hv hb h hl 0,final_budget,tlog.eventually_gt_atTop 0,
    (pw_big (zero_lt_one.trans_le hk)).eventually_ge_atTop J]
    with H hh he hu hf hi hc ha hd hp hj X hx hX hb' w hw' hy f hV
  have hlt : X ≤ H := by have := hb'.2.1;omega
  have hrt : w ≤ root H := hy.trans (bot_mono ha.ll (by norm_num [grain,zeroCut]))
  have hk' := (pw_mono ha.ll (le_max_left _ _)).trans hw'
  have hr' := (pw_mono ha.ll (le_max_right _ _)).trans hw'
  have hwJ : J ≤ w := Nat.cast_le.mp (hj.trans hk')
  have hwL := shift_small hb' ha.ll hp hk hk'
  have h2 := hc X hx hX l w _ (he X hb' w hr' hrt) (hu X hX hlt)
    (hf X hx hlt w hwL hy) (hi w hy).1 (hi w hy).2
  exact (adjust h2 (hh X hb' w hk' hrt f hV) (front_norm ha hb' hwJ hrt hV)).trans hd

theorem natural_model {χ : DirichletCharacter ℂ N} {α : ℕ → ℂ} (F : Form N k χ α)
    (hn : ¬CM α) (hl : l ≠ 0) (hv : Profile V) (hr : Robust V) (hC : 0 < C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ H : ℕ in atTop, ∀ X : ℕ, 0 < X → (H:ℝ) ≤ C*X → ShiftBox H X l →
      ∀ w : ℕ, Scale.pw K H ≤ w → w ≤ Scale.bottom grain H → claim (wt k α) V l H X w := by
  obtain ⟨j,c,hb⟩ := Scale.make F hn
  obtain ⟨J,κ,Z,_,hw,hv',h1⟩ := prepare (form_profile F) hv j
  obtain ⟨x,y,u,h⟩ := choose_control hl hw.pos (by linarith [hw.tiny]) J
  exact combine hw hv' h1 hb h hl hr (fun _ => F.local_summable) hC (sample_form F hn hC l)
end Cal

end DM
end

-- OuterScale
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Cal
open Sift Scale Twin Center ArithmeticFunction
open OGP.Shift (indices)
variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def capC (l : ℤ) : ℝ := 32*(l.natAbs:ℝ)
def pad (l : ℤ) (x : ℝ) : ℕ := 32*(l.natAbs*⌊x⌋₊)

lemma capC_pos (hl : l ≠ 0) : 0 < capC l := by
  have := Int.natAbs_pos.mpr hl
  unfold capC;positivity

lemma pad_big (hl : l ≠ 0) : Tendsto (pad l) atTop atTop := by
  have hp := Int.natAbs_pos.mpr hl
  exact tendsto_atTop_mono (fun x => (Nat.le_mul_of_pos_left ⌊x⌋₊ hp).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 32))) tendsto_nat_floor_atTop

lemma pad_eq (l : ℤ) (x : ℝ) : (pad l x:ℝ) = capC l * (⌊x⌋₊:ℝ) := by
  simp only [pad,capC,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]

lemma padded (hl : l ≠ 0) (hx : 1 ≤ x) (he : (l.natAbs:ℝ) ≤ Real.log (pad l x)) :
    ShiftBox (pad l x) ⌊x⌋₊ l := by
  have hp := Int.natAbs_pos.mpr hl
  have hx' := (Nat.one_le_floor_iff x).mpr hx
  refine ⟨hl,?_,dvd_mul_of_dvd_right (dvd_mul_right _ _) _,he⟩
  have hq := Nat.le_mul_of_pos_left ⌊x⌋₊ hp
  have hr := Nat.le_mul_of_pos_right l.natAbs hx'
  unfold pad
  omega

lemma pad_range (hl : l ≠ 0) (hx : 1 ≤ x) :
    x ≤ pad l x ∧ (pad l x:ℝ) ≤ capC l * x := by
  have hp := Int.natAbs_pos.mpr hl
  refine ⟨?_,by rw [pad_eq];exact mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith : 0 ≤ x)) (capC_pos hl).le⟩
  have h1 : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff x).mpr hx
  have h2 : (32:ℝ)*⌊x⌋₊ ≤ pad l x := by
    exact_mod_cast Nat.mul_le_mul_left 32 (Nat.le_mul_of_pos_left ⌊x⌋₊ hp)
  linarith [Nat.lt_floor_add_one x]

lemma pad_log (hl : l ≠ 0) (hx : 1 ≤ x) (hc : capC l ≤ x) (he : 2 ≤ Real.log x) :
    Real.log x ≤ Real.log (pad l x) ∧ Real.log (pad l x) ≤ (Real.log x)^2 := by
  have hp : 0 < x := by linarith
  obtain ⟨h1,h2⟩ := pad_range hl hx
  refine ⟨Real.log_le_log hp h1,?_⟩
  have h3 := Real.log_le_log (hp.trans_le h1)
    (h2.trans (mul_le_mul_of_nonneg_right hc hp.le))
  rw [Real.log_mul hp.ne' hp.ne'] at h3
  nlinarith
end Cal

end DM
end

-- OuterBounds
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Cal
open Sift Scale Twin Center ArithmeticFunction
open OGP.Shift (indices)
variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def exponent := (1-3*Real.sqrt 3/(2*Real.pi))/50

lemma target_rate (hδ : 0 < δ) : rate2 ≤ 1-1-exponent+δ := by
  have hh : (17:ℝ)/10 ≤ Real.sqrt 3 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have he : (4:ℝ)/5 ≤ 3*Real.sqrt 3/(2*Real.pi) := by
    rw [le_div_iff₀ (by positivity : 0 < 2*Real.pi)]
    linarith [Real.pi_lt_d2]
  unfold rate2 exponent
  linarith

lemma outer_cost (hl : l ≠ 0) (hx : 1 ≤ x) (he : 2 ≤ Real.log x)
    (hd : Real.log x ≤ Real.log (pad l x)) (hδ : 0 < δ) :
    pad l x * Scale.pw rate2 (pad l x) ≤ capC l*x*Real.log x ^ (1-1-exponent+δ) := by
  have hp : 0 < Real.log x := by linarith
  refine mul_le_mul (pad_range hl hx).2 ?_ (pw_pos _ _).le
    (mul_nonneg (capC_pos hl).le (by linarith))
  rw [pw_eq (hp.trans_le hd)]
  exact (Real.rpow_le_rpow_of_nonpos hp hd (by norm_num [rate2])).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (target_rate hδ))

lemma outer_cut (hk : 1 ≤ K) (hb : 2*(K+1) ≤ y) :
    ∀ᶠ H : ℕ in atTop, ∀ x : ℝ, 2 ≤ Real.log x → Real.log x ≤ Real.log H →
      Real.log H ≤ (Real.log x)^2 →
      Scale.pw K H ≤ ⌊Real.log x ^ y⌋₊ ∧ ⌊Real.log x ^ y⌋₊ ≤ Scale.bottom grain H := by
  have ht := (pw_grow K).pair ((grow_const zero_le_one).up (by linarith : (0:ℝ) ≤ K))
  filter_upwards [ht.le (by linarith : K < K+1),(pw_grow y).le_bot grain_pos]
    with H hh hl x he hx hr
  have hp : 0 < Real.log H := by linarith
  have hp' : 0 < Real.log x := by linarith
  constructor
  · have h1 : Scale.pw (K+1) H ≤ Real.log x ^ (2*(K+1)) := by
      rw [pw_eq hp,Real.rpow_mul hp'.le,Real.rpow_two]
      exact Real.rpow_le_rpow hp.le hr (by linarith)
    have h2 := hh.trans (h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hb))
    linarith [Nat.lt_floor_add_one (Real.log x ^ y)]
  · rw [pw_eq hp] at hl
    exact Nat.cast_le.mp ((Nat.floor_le (by positivity : 0 ≤ Real.log x ^ y)).trans
      ((Real.rpow_le_rpow hp'.le hx (by linarith : 0 ≤ y)).trans hl))
end Cal

end DM
end

-- TestForm
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Cal
open Sift Scale Twin Center ArithmeticFunction
open OGP.Shift (indices)
variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

def clipped (x : ℝ) (n : ℕ) := ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ x),
  p^(n.factorization p)

lemma clipped_eq (hx : 0 ≤ x) (hn : 0 < n) :
    clipped x n = part (small ⌊x⌋₊) n := by
  unfold clipped part powers
  refine prod_subset (f:=fun p => p ^ (n.factorization p)) ?_ ?_
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    exact mem_small.mpr ⟨(Nat.mem_primeFactors.mp h1).1,Nat.le_floor h2⟩
  · intro p hp he
    obtain ⟨hp,hw⟩ := mem_small.mp hp
    have hd : ¬p ∣ n := fun h => he (mem_filter.mpr
      ⟨hp.mem_primeFactors h hn.ne',(Nat.cast_le.mpr hw).trans (Nat.floor_le hx)⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hd,pow_zero]

def mult (g : ℕ → ℂ) := ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → g (m*n) = g m*g n

lemma to_dom (hv : PosMul V) (hg : mult g) (hb : ∀ n, 0 < n → ‖g n‖ ≤ V n) :
    (∀ n, 0 < n → g n = 0) ∨ ∃ f, Dom V f ∧ ∀ n, 0 < n → g n = f n := by
  by_cases he : ∀ n, 0 < n → g n = 0
  · exact Or.inl he
  push Not at he
  obtain ⟨n,hn,hn'⟩ := he
  have h1 : g 1 = 1 := by
    apply mul_left_cancel₀ hn'
    rw [← hg _ _ hn Nat.one_pos (Nat.coprime_one_right _),mul_one,mul_one]
  refine Or.inr ⟨fun n => if n = 0 then 0 else g n,⟨?_,by simp [h1],?_⟩,
    fun _ h => (ite_eq_right h.ne').symm⟩
  · intro n
    by_cases h : n = 0
    · simpa only [ite_eq_left h,norm_zero] using hv.nn n
    · rw [ite_eq_right h];exact hb n (Nat.pos_of_ne_zero h)
  · intro a b he
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    rw [ite_eq_right (mul_ne_zero ha hb),ite_eq_right ha,ite_eq_right hb]
    exact hg a b (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) he

def model (W : ℕ → ℝ) (x : ℝ) (n : ℕ) :=
  (mean W * ∏ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime,
    ((1-1/(p:ℝ)) * ∑' j : ℕ, W (p^j)/(p:ℝ)^j)⁻¹) * W (clipped x n)

def difference (W : ℕ → ℝ) (l : ℤ) (X : ℕ) (x : ℝ) (g : ℕ → ℂ) :=
  ∑ n ∈ indices l X, ((W n - model W x n:ℝ):ℂ) * g (move l n)

lemma difference_eq (W : ℕ → ℝ) (hx : 0 ≤ x) (he : ∀ n, 0 < n → g n = f n) (l : ℤ) (X : ℕ) :
    difference W l X x g = corr W l X f - ((mean W / euler (small ⌊x⌋₊) W:ℝ):ℂ) *
      corr (front W ⌊x⌋₊) l X f := by
  unfold difference corr dotSum
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  have h1 : 0 < n := (mem_Icc.mp (mem_filter.mp hn).1).1
  have h2 : 0 < move l n := by have := (mem_filter.mp hn).2;unfold move;omega
  simp only [model,clipped_eq hx h1,he _ h2,euler_model,front,Complex.ofReal_sub,Complex.ofReal_mul,
    sub_mul,mul_assoc]
end Cal

end DM
end

-- RealModel
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Cal
open Sift Scale Twin Center ArithmeticFunction
open OGP.Shift (indices)
variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma claim.apply (hc : claim W V l H X ⌊x⌋₊) (hp : 0 ≤ x) (hv : PosMul V) (hg : mult g)
    (hb : ∀ n, 0 < n → ‖g n‖ ≤ V n) :
    ‖difference W l X x g‖ ≤ H * Scale.pw rate2 H := by
  rcases to_dom hv hg hb with h|⟨f,hf,he⟩
  · have hz : difference W l X x g = 0 := by
      refine sum_eq_zero fun n hn => ?_
      have he : 0 < move l n := by have := (mem_filter.mp hn).2;unfold move;omega
      rw [h _ he,mul_zero]
    rw [hz,norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (pw_pos _ _).le
  rw [difference_eq W hp he]
  exact hc f hf

def result (W V : ℕ → ℝ) (l : ℤ) :=
  ∃ B₀ : ℝ, ∀ B ε : ℝ, B₀ ≤ B → 0 < ε → ∃ K X₀ : ℝ, 0 < K ∧
    ∀ (X : ℝ) (g : ℕ → ℂ), X₀ ≤ X → mult g → (∀ n : ℕ, 0 < n → ‖g n‖ ≤ V n) →
      ‖difference W l ⌊X⌋₊ (Real.log X ^ B) g‖ ≤ K*X*Real.log X ^ (1-1-exponent+ε)

lemma export_claim (hl : l ≠ 0) (hv : PosMul V) (hk : 1 ≤ K)
    (hh : ∀ᶠ H : ℕ in atTop, ∀ X : ℕ, 0 < X → (H:ℝ) ≤ capC l*X → ShiftBox H X l →
      ∀ w : ℕ, Scale.pw K H ≤ w → w ≤ Scale.bottom grain H → claim W V l H X w) :
    result W V l := by
  refine ⟨2*(K+1),?_⟩
  intro B ε hb he
  have ht : ∀ᶠ x : ℝ in atTop, ∀ g, mult g → (∀ n, 0 < n → ‖g n‖ ≤ V n) →
      ‖difference W l ⌊x⌋₊ (Real.log x ^ B) g‖ ≤ capC l*x*Real.log x ^ (1-1-exponent+ε) := by
    have hd := pad_big hl
    filter_upwards [hd.eventually hh,hd.eventually (outer_cut hk hb),eventually_ge_atTop 1,
      eventually_ge_atTop (capC l),Real.tendsto_log_atTop.eventually_ge_atTop 2,
      hd.eventually (tlog.eventually_ge_atTop l.natAbs)] with x h1 h2 hx hc ha hs g hg hV
    obtain ⟨h3,h4⟩ := pad_log hl hx hc ha
    obtain ⟨h5,h6⟩ := h2 x ha h3 h4
    have hm := h1 ⌊x⌋₊ ((Nat.one_le_floor_iff x).mpr hx) (pad_eq l x).le
      (padded hl hx hs) _ h5 h6
    have hp : 0 < Real.log x := by linarith
    exact (hm.apply (x:=Real.log x ^ B) (by positivity) hv hg hV).trans
      (outer_cost hl hx ha h3 he)
  obtain ⟨x,hx⟩ := eventually_atTop.mp ht
  exact ⟨capC l,x,capC_pos hl,fun X g hX => hx X hX g⟩

theorem real_model {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
    {α β : ℕ → ℂ} (F : Form N k χ α) (hn : ¬CM α) (hl : l ≠ 0) (G : Form M j ψ β) :
    result (wt k α) (wt j β) l := by
  obtain ⟨K,hK,hh⟩ := natural_model F hn hl (form_profile G) (robust_form G) (capC_pos hl)
  exact export_claim hl (form_profile G).toPosMul hK hh
end Cal

end DM
end
