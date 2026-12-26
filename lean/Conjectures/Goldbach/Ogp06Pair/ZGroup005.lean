import Conjectures.Goldbach.Ogp06Pair.ZGroup004

-- PartnerSample
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma shifted_mean (V : ℕ → ℝ) (X w : ℕ) (l : ℤ) :
    pairing (front (fun _ => 1) w) V l X = Cal.sample V (-l) (move l X) := by
  refine sum_bij (fun n _ => move l n) (fun _ h => swapped h) ?_ ?_ ?_
  · intro n hn m hm he
    rw [← undo (mem_filter.mp hn).2,he,undo (mem_filter.mp hm).2]
  · intro m hm
    refine ⟨move (-l) m,?_,?_⟩
    · simp only [indices,mem_filter,mem_Icc,move] at *
      omega
    simpa only [neg_neg] using undo (l:=-l) (mem_filter.mp hm).2
  intro n _
  simp only [front,one_mul]

lemma shifted_size (hC : 0 < C) (hx : ShiftBox H X l) (hs : 2*l.natAbs < X)
    (he : (H:ℝ) ≤ C * X) :
    0 < move l X ∧ move l X ≤ H ∧ (H:ℝ) ≤ (2*C)*move l X := by
  have h := hx.2.1
  have hh : X ≤ 2*move l X := by unfold move;omega
  refine ⟨by omega,by unfold move;omega,he.trans ?_⟩
  rw [mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh) hC.le

lemma small_sync (hb : Base J (onRough V J) c) (hv : 0 < v) (he : v ≤ grain) :
    ∀ᶠ H : ℕ in atTop, ∀ w, J ≤ w → w ≤ Scale.bottom v H →
    ∃ z, sync V v H w z ∧ 1+|z| ≤ Scale.pw (1/4) H := by
  have ht := (grow_const (by norm_num : (0:ℝ) ≤ 1)).add
    (((invs_at hv).mul 2).exp.left hb.pos.le)
  have hh : max 0 (2*v) < 1/4 := by
    unfold grain at he
    exact max_lt (by norm_num) (by linarith)
  filter_upwards [outer_law hb hv he,basic_law hv he,ht.le hh,grow_ll.nn]
    with H hf hg hE hl w hJ hw
  obtain ⟨z,hz,he',hL⟩ := hf _ hJ hw
  have h := uni_lower (small_primes w)
  have hp := pos_of_mul_pos_left (zero_lt_one.trans_le h) (Real.exp_pos _).le
  have hd : 0 ≤ z / uni (small w) := div_nonneg hz hp.le
  have ha := mul_le_mul_of_nonneg_left h hb.pos.le
  rw [mul_one,mul_comm (uni _),← mul_assoc] at ha
  have hr : 1 + |z / uni (small w)| ≤ Scale.pw (1/4) H := by
    rw [abs_of_nonneg hd]
    refine le_trans (add_le_add_right ((div_le_iff₀ hp).mpr (he'.trans ha)) 1) ?_
    exact (add_le_add_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (invs_mono (small_sub hw)) (by norm_num))) hb.pos.le) _).trans hE
  refine ⟨z / uni (small w),⟨hd,?_,fun Q =>
    ⟨by rw [div_mul_cancel₀ _ hp.ne'];exact hL _,hg _ hw Q⟩⟩,hr⟩
  rw [abs_of_nonneg hd] at hr
  exact (le_add_of_nonneg_left zero_le_one).trans (hr.trans (pw_mono hl (by norm_num)))
end Duo

end DM
end

-- Anchor
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma scalar_budget (hC : 0 < C) :
    ∀ᶠ H : ℕ in atTop, ∀ Y : ℕ, 0 < Y → (H:ℝ) ≤ C * Y →
      ∀ s t c e z : ℝ, 1+|z| ≤ Scale.pw (1/4) H →
      |s-(Y:ℝ)*c| ≤ bill H (-1) → |t-(Y:ℝ)*e| ≤ bill H (-1) →
      |s-z*t| ≤ bill H (-2) → |z*e-c| ≤ Scale.pw (-(1/2)) H := by
  have hb := ((pw_grow (1/4)).mul (pw_grow (-1))).left
    (by positivity : (0:ℝ) ≤ 2*C)
  filter_upwards [grow_ll.nn,hb.le (by norm_num : (1:ℝ)/4 + -1 < -(1/2))]
    with H hh ha Y hY he s t c e z hz hs ht hu
  have hs' : |s-z*t| ≤ (1+|z|)*bill H (-1) :=
    (hu.trans (bill_mono hh (by norm_num : (-2:ℝ) ≤ -1))).trans
      (le_mul_of_one_le_left (bill_nn _ _) (le_add_of_nonneg_right (abs_nonneg z)))
  have hd := mul_close (Nat.cast_nonneg Y) hs ht hs'
  refine le_of_mul_le_mul_left (hd.trans ?_) (Nat.cast_pos.mpr hY)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg Y))
  unfold bill
  refine (mul_le_mul hz (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he (pw_pos (-1) H).le) (by norm_num : (0:ℝ) ≤ 2))
    (mul_nonneg (by norm_num) (bill_nn H (-1))) (pw_pos _ _).le).trans_eq ?_
  ring

def anchored (V : ℕ → ℝ) (H w : ℕ) (z : ℝ) :=
    |z * euler (small w) V - mean V| ≤ Scale.pw (-(1/2)) H

lemma anchor (hC : 0 < C) (l : ℤ) (hg : Tame J κ Z V) (h1 : Tame J κ Z (fun _ => 1))
    (hs : moments V) (hm : ∀ᶠ H : ℕ in atTop, ∀ Y : ℕ, (H:ℝ) ≤ 2*C*Y → Y ≤ H →
      |Cal.sample V (-l) Y - Y * mean V| ≤ bill H (-1)) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℕ, ShiftBox H X l → 2*l.natAbs < X → (H:ℝ) ≤ C * X →
      ∀ w, l.natAbs ≤ w → w ≤ Scale.bottom grain H → ∀ z, 1+|z| ≤ Scale.pw (1/4) H →
      |pairing (front (fun _ => 1) w) V l X -
        z * pairing (front (fun _ => 1) w) (front V w) l X| ≤ bill H (-2) →
      anchored V H w z := by
  filter_upwards [scalar_budget (show 0 < 2*C by positivity),hm,sample_front hg h1 hs (-l)]
    with H hh hf ht X hx hb he w hw hw' z hz hc
  obtain ⟨hy,hy',hu⟩ := shifted_size hC hx hb he
  rw [shifted_mean,shifted_mean] at hc
  exact hh _ hy hu _ _ _ _ _ hz (hf _ hu hy') (ht _ hy hy' w (by rwa [Int.natAbs_neg]) hw') hc
end Duo

end DM
end

-- FirstModel
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma dom_form (hg : Weight V) : Dom V (fun n => (V n:ℂ)) := by
  refine ⟨fun n => ?_,by rw [hg.one,Complex.ofReal_one],fun m n h => ?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hg.pos n)]
  rw [hg.mul m n h,Complex.ofReal_mul]

lemma real_corr (W V : ℕ → ℝ) (l : ℤ) (X : ℕ) :
    corr W l X (fun n => (V n:ℂ)) = (pairing W V l X:ℂ) := by
  simp only [corr,dotSum,pairing,Complex.ofReal_sum,Complex.ofReal_mul]

lemma first_model (hg : Weight V) (h : claim W V l H X w) :
    |pairing W V l X - (mean W / euler (small w) W) *
      pairing (front W w) V l X| ≤ bill H rate2 := by
  have hh := h _ (dom_form hg)
  rwa [real_corr,real_corr,← Complex.ofReal_mul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at hh

lemma scale_small (hw : PosMul W) (hs : moments W) :
    ∀ᶠ H : ℕ in atTop, ∀ w, w ≤ Scale.bottom grain H →
      0 < euler (small w) W ∧ |mean W / euler (small w) W| ≤ Scale.pw (1/4) H := by
  filter_upwards [euler_inv hw hs,grow_ll.nn,
    (pw_big (by norm_num [Cal.fee] : 0 < Cal.fee)).eventually_ge_atTop |mean W|]
    with H hh hl hm w he
  obtain ⟨hp,hi⟩ := hh w he
  refine ⟨hp,?_⟩
  rw [abs_div,abs_of_pos hp,div_eq_mul_inv]
  refine (mul_le_mul hm hi (by positivity) (pw_pos _ _).le).trans ?_
  rw [← pw_add]
  exact pw_mono hl (by norm_num [Cal.fee])

lemma first_two {a b d e r : ℝ} (hh : 0 ≤ ll H) (ha : |a| ≤ Scale.pw (1/4) H)
    (hz : |z| ≤ Scale.pw 1 H) (hb : |b-a*d| ≤ bill H rate2) (hd : |d-z*e| ≤ bill H (-2))
    (he : |e-r| ≤ bill H (-3)) : |b-a*(z*r)| ≤ 3*bill H rate2 := by
  have h' : |d-z*r| ≤ bill H (-2) + bill H (-2) := by
    refine (abs_sub_le _ (z*e) _).trans (add_le_add hd ?_)
    rw [← mul_sub,abs_mul]
    exact (mul_le_mul hz he (abs_nonneg _) (pw_pos _ _).le).trans_eq
      (by rw [bill_mul,show (1:ℝ)+ -3 = -2 by norm_num])
  refine (abs_sub_le _ (a*d) _).trans ?_
  rw [← mul_sub,abs_mul]
  refine (add_le_add hb (mul_le_mul ha h' (abs_nonneg _) (pw_pos _ _).le)).trans ?_
  rw [mul_add,bill_mul]
  linarith only [bill_mono hh (by norm_num [rate2] : (1:ℝ)/4 + -2 ≤ rate2)]
end Duo

end DM
end

-- MainTail
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma far (ht : controlled U) (hv : 0 < v) :
    ∀ᶠ H : ℕ in atTop, |run U (Scale.bottom v H + 1)-infinite U| ≤ Scale.pw (-(1/2)) H := by
  have hu : Tendsto (fun H => Scale.bottom v H + 1) atTop atTop :=
    tendsto_atTop_mono (fun H => Nat.le_succ _) (bottom_big hv)
  have hm : 0 ≤ 4608*normBound U := by unfold normBound;positivity
  have hg := (grow_const hm).vanish_mul (inv_top hv)
  filter_upwards [hu.eventually ht.discount,(hg (-1)).le (by norm_num : (-1:ℝ) < -(1/2))]
    with H hh he
  have hs : Scale.top v H ≤ ((Scale.bottom v H + 1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  rw [mul_one_div] at he
  exact hh.trans ((div_le_div_of_nonneg_left hm (top_pos _ _) hs).trans he)

def amplitudeMain (W V : ℕ → ℝ) (l : ℤ) :=
    mean W * mean V * infinite (ratio W V l)

lemma align (W V : ℕ → ℝ) (l : ℤ) (w : ℕ) (z x : ℝ) (he : 0 < euler (small w) V) :
    mean W / euler (small w) W * (z * (x*volume W V l (small w))) =
      x * (mean W * ((z*euler (small w) V) * run (ratio W V l) (w+1))) := by
  rw [ratio_run,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  have he' : euler (small w) V * (euler (small w) V)⁻¹ = 1 := mul_inv_cancel₀ he.ne'
  linear_combination -(mean W * (euler (small w) W)⁻¹ * z * x * volume W V l (small w)) * he'

lemma main_cost (hu : controlled U) {b : ℝ} (hb : |b-c| ≤ Scale.pw (-(1/2)) H)
    (hr : |run U n - infinite U| ≤ Scale.pw (-(1/2)) H) (d : ℝ) :
    |d * (b*run U n) - d*c*infinite U| ≤
    (|d| * (normBound U + |c|)) * Scale.pw (-(1/2)) H := by
  rw [mul_assoc d c,← mul_sub,abs_mul,mul_assoc |d|]
  refine mul_le_mul_of_nonneg_left ((abs_sub_le _ (c*run U n) _).trans ?_) (abs_nonneg _)
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,add_mul,mul_comm (normBound U)]
  exact add_le_add (mul_le_mul hb (hu.run_le n) (abs_nonneg _) (pw_pos _ _).le)
    (mul_le_mul_of_nonneg_left hr (abs_nonneg _))
end Duo

end DM
end

-- MainAlign
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma end_cost (hr : controlled (ratio W V l)) (hv : 0 < v) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℕ, X ≤ H → ∀ z, anchored V H (Scale.bottom v H) z →
    0 < euler (small (Scale.bottom v H)) V →
    |mean W / euler (small (Scale.bottom v H)) W * (z * (X*volume W V l (small (Scale.bottom v H)))) -
      X*amplitudeMain W V l| ≤ bill H rate2 := by
  have hm : 0 ≤ |mean W| * (normBound (ratio W V l) + |mean V|) := by
    unfold normBound;positivity
  have hh := ((pw_grow (-(1/2))).left hm).le (by norm_num [rate2] : -(1/2:ℝ) < rate2)
  filter_upwards [far hr hv,hh] with H hL hc X hX z hz he
  rw [align W V l _ z X he,← mul_sub,abs_mul,Nat.abs_cast]
  exact mul_le_mul (Nat.cast_le.mpr hX)
    ((main_cost hr (show |z*euler _ V - mean V| ≤ _ from hz) hL (mean W)).trans hc)
    (abs_nonneg _) (Nat.cast_nonneg _)

def target (W V : ℕ → ℝ) (l : ℤ) (H X : ℕ) :=
    |pairing W V l X - X * amplitudeMain W V l| ≤ 4 * bill H rate2

lemma assemble (hg : Weight V) (hh : 0 ≤ ll H) (ha : |mean W / euler (small w) W| ≤
    Scale.pw (1/4) H) (ht : sync V v H w z) (h : claim W V l H X w)
    (h2 : |pairing (front W w) V l X - z * pairing (front W w) (front V w) l X| ≤
      bill H (-2))
    (h3 : |pairing (front W w) (front V w) l X - X * volume W V l (small w)| ≤
      bill H (-3))
    (h4 : |mean W / euler (small w) W * (z*(X * volume W V l (small w))) -
      X * amplitudeMain W V l| ≤ bill H rate2) : target W V l H X := by
  have hz : |z| ≤ Scale.pw 1 H := (abs_of_nonneg ht.1).trans_le ht.2.1
  have hu := first_two hh ha hz (first_model hg h) h2 h3
  exact (abs_sub_le ..).trans ((add_le_add hu h4).trans_eq (by ring))
end Duo

end DM
end

-- Bridge
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma select_cut (hc : Control J κ l x y u) :
    ∃ v : ℝ, 0 < v ∧ v ≤ grain ∧ v ≤ y ∧ u < 1 + -v := by
  have hh : 0 < min grain (min y (1-u)) :=
    lt_min grain_pos (lt_min hc.ypos (sub_pos.mpr hc.thin))
  obtain ⟨v,hv,he⟩ := exists_between hh
  obtain ⟨ha,hb⟩ := lt_min_iff.mp he
  obtain ⟨hy,hu⟩ := lt_min_iff.mp hb
  exact ⟨v,hv,ha.le,hy.le,by linarith⟩

def bridged (W V : ℕ → ℝ) (l : ℤ) (v : ℝ) (H X w : ℕ) :=
    ∃ z, sync V v H w z ∧ anchored V H w z ∧
    |pairing (front W w) V l X - z * pairing (front W w) (front V w) l X| ≤
      bill H (-2)

lemma bridge (hw : Tame J κ Z W) (hg : Tame J κ Z V) (h1 : Tame J κ Z (fun _ => 1))
    (hb : Base j (onRough V j) c) (hc : Control J κ l x y u)
    (hv : 0 < v) (he : v ≤ grain) (hy : v ≤ y) (hu : u < 1 + -v)
    (hC : 0 < C) (hs : moments V)
    (hm : ∀ᶠ H : ℕ in atTop, ∀ Y : ℕ, (H:ℝ) ≤ 2*C*Y → Y ≤ H →
      |Cal.sample V (-l) Y - Y * mean V| ≤ bill H (-1)) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℕ, ShiftBox H X l → 2*l.natAbs < X → (H:ℝ) ≤ C * X →
      bridged W V l v H X (Scale.bottom v H) := by
  filter_upwards [compare_model hw hg h1 hc hv he hy hu,
    compare_model h1 hg h1 hc hv he hy hu,anchor hC l hg h1 hs hm,small_sync hb hv he,
    (bottom_big hv).eventually_ge_atTop j,(bottom_big hv).eventually_ge_atTop l.natAbs,
    grow_ll.nn] with H hW hU ha hS hj hl hh X hx hX he'
  obtain ⟨z,hz,hz'⟩ := hS _ hj le_rfl
  exact ⟨z,hz,ha _ hx hX he' _ hl (bot_mono hh he) z hz' (hU _ le_rfl z hz _ hx),
    hW _ le_rfl z hz _ hx⟩

def integerLaw (W V : ℕ → ℝ) (l : ℤ) (C : ℝ) :=
  ∀ᶠ H : ℕ in atTop, ∀ X : ℕ, ShiftBox H X l → 2*l.natAbs < X → (H:ℝ) ≤ C * X →
      target W V l H X
end Duo

end DM
end

-- IntegerLaw
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma joint_law (hw : Tame J κ Z W) (hg : Tame J κ Z V) (h1 : Tame J κ Z (fun _ => 1))
    (hV : Weight V) (hl : l ≠ 0) (hc : Control J κ l x y u) (hv : 0 < v)
    (he : v ≤ grain) (hy : v ≤ y) (hs : moments W) (ht : moments V)
    (hp : ∀ᶠ H : ℕ in atTop, ∀ X : ℕ, ShiftBox H X l → 2*l.natAbs < X → (H:ℝ) ≤ C * X →
      bridged W V l v H X (Scale.bottom v H))
    (hd : ∀ᶠ H : ℕ in atTop, ∀ X : ℕ, 0 < X → (H:ℝ) ≤ C*X → ShiftBox H X l →
      ∀ w : ℕ, Scale.pw K H ≤ w → w ≤ Scale.bottom grain H → claim W V l H X w) :
    integerLaw W V l C := by
  have hr := ratio_control hl hw.toProfile hg.toProfile hs ht
  unfold integerLaw
  filter_upwards [hp,hd,(pw_grow K).le_bot hv,front_volume hl hw hg h1 hs ht hc hv he hy,
    scale_small hw.toPosMul hs,euler_inv hg.toPosMul ht,end_cost hr hv,grow_ll.nn]
    with H hp hd hk hf ha hb hend hh X hx hX hC
  have hu := bot_mono hh he
  have h0 : X ≤ H := by have := hx.2.1;omega
  obtain ⟨z,hz,hz',hc'⟩ := hp X hx hX hC
  exact assemble hV hh (ha _ hu).2 hz (hd X (by omega) hC hx _ hk hu)
    hc' (hf _ hx _ le_rfl) (hend _ h0 _ hz' (hb _ hu).1)

theorem integer_pair {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
    {α β : ℕ → ℂ} (F : Form N k χ α) (hn : ¬CM α) (hl : l ≠ 0)
    (G : Form M j ψ β) (hn' : ¬CM β) (hC : 0 < C) :
    integerLaw (wt k α) (wt j β) l C := by
  obtain ⟨K,_,hd⟩ := natural_model F hn hl (form_profile G) (robust_form G) hC
  obtain ⟨r,c,hb⟩ := Scale.make G hn'
  obtain ⟨J,κ,Z,_,hw,hg,h1⟩ := prepare (form_profile F) (form_profile G) r
  obtain ⟨x,y,u,hc⟩ := choose_control hl hw.pos (by linarith [hw.tiny]) J
  obtain ⟨v,hv,he,hy,hu⟩ := select_cut hc
  have ht : moments (wt j β) := fun _ => G.local_summable
  have hm := sample_form G hn' (show 0 < 2*C by positivity) (-l)
  exact joint_law hw hg h1 G.weights hl hc hv he hy (fun _ => F.local_summable) ht
    (bridge hw hg h1 hb hc hv he hy hu hC ht hm) hd
end Duo

end DM
end

-- RealLimit
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

lemma last_unit (c : ℝ) : ∀ᶠ H : ℕ in atTop, |c| ≤ bill H rate2 := by
  filter_upwards [((pw_grow (-rate2)).left (abs_nonneg c)).lt_nat] with H hh
  rw [pw_neg,← div_eq_mul_one_div,div_lt_iff₀ (pw_pos _ _)] at hh
  exact hh.le

lemma unround {s : ℝ} (hx : 0 ≤ x) (he : |c| ≤ bill H rate2)
    (hs : |s-(⌊x⌋₊:ℝ)*c| ≤ 4*bill H rate2) : |s-x*c| ≤ 5*bill H rate2 := by
  have hu : |(⌊x⌋₊:ℝ)-x| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hx))]
    linarith [Nat.lt_floor_add_one x]
  refine (abs_sub_le s (⌊x⌋₊*c) _).trans ?_
  rw [← sub_mul,abs_mul]
  refine (add_le_add hs (mul_le_mul hu he (abs_nonneg _) zero_le_one)).trans_eq ?_
  ring

def realLaw (W V : ℕ → ℝ) (l : ℤ) :=
  ∀ ε : ℝ, 0 < ε → ∃ K X₀ : ℝ, 0 < K ∧ ∀ x : ℝ, X₀ ≤ x →
    |pairing W V l ⌊x⌋₊ - x * mean W * mean V * infinite (ratio W V l)| ≤
      K*x*Real.log x ^ (-Cal.exponent+ε)

lemma continuous_range (hl : l ≠ 0) (h : integerLaw W V l (capC l)) :
    realLaw W V l := by
  intro ε hε
  have he := pad_big hl
  have hh : ∀ᶠ x : ℝ in atTop,
      |pairing W V l ⌊x⌋₊ - x * mean W * mean V * infinite (ratio W V l)| ≤
      5*capC l*x*Real.log x ^ (-Cal.exponent+ε) := by
    filter_upwards [he.eventually h,he.eventually (last_unit (amplitudeMain W V l)),
      tendsto_nat_floor_atTop.eventually_gt_atTop (2*l.natAbs),eventually_ge_atTop 1,
      eventually_ge_atTop (capC l),Real.tendsto_log_atTop.eventually_ge_atTop 2,
      he.eventually (tlog.eventually_ge_atTop l.natAbs)] with x hi hu hf hx hc ha hs
    have hb := hi _ (padded hl hx hs) hf (pad_eq _ _).le
    have ho := outer_cost hl hx ha (pad_log hl hx hc ha).1 hε
    rw [sub_self,zero_sub] at ho
    rw [show x*mean W*mean V*infinite (ratio W V l) = x * amplitudeMain W V l by
      unfold amplitudeMain;ring]
    refine (unround (zero_le_one.trans hx) hu hb).trans ?_
    exact (mul_le_mul_of_nonneg_left ho (by norm_num : (0:ℝ) ≤ 5)).trans_eq (by ring)
  obtain ⟨x₀,hh'⟩ := eventually_atTop.mp hh
  exact ⟨5*capC l,x₀,mul_pos (by norm_num) (capC_pos hl),hh'⟩
end Duo

end DM
end

-- Joint
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Duo
open Sift Scale Twin Center Cal ArithmeticFunction
open OGP.Shift (indices)

variable {H X Y J k j i n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v c z : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ}

theorem completed {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
    {α β : ℕ → ℂ} (F : Form N k χ α) (hn : ¬CM α) (hl : l ≠ 0)
    (G : Form M j ψ β) (hn' : ¬CM β) :
    Summable (fun p => |ratio (wt k α) (wt j β) l p - 1|) ∧
      realLaw (wt k α) (wt j β) l := by
  have hr := ratio_control hl (form_profile F) (form_profile G)
    (fun _ => F.local_summable) (fun _ => G.local_summable)
  exact ⟨hr.sums,continuous_range hl (integer_pair F hn hl G hn' (capC_pos hl))⟩
end Duo

end DM
end
