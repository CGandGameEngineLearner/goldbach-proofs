import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup054
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup058

-- Rise
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

open Sound (invs)
open ASingle.TI (Lg)

lemma fourth_size : ∃ C, grow C (fun H => fourth (H^2)) := by
  obtain ⟨D,_,h⟩ := tau_harmonic 4
  have ht := line_pow (by norm_num : 0 < 2)
  refine ⟨(D+1)*1,((ht.mul (D+1)).exp).of_le ?_⟩
  filter_upwards [(tendsto_pow_atTop (by decide : 2 ≠ 0)).eventually
    (h.le (show D < D+1 by linarith))] with H hh
  exact ⟨fourth_nn _,hh⟩

lemma reserve_size : grow 1 (fun H => reserve H (witness H)) := by
  have h := belt_slow (by norm_num : (0:ℝ)<3/4) (by norm_num : (3:ℝ)/4 ≤ 7/8)
  have h1 := (grow_const (show (0:ℝ) ≤ 1 by norm_num)).add
    (grow_log.left (by norm_num : (0:ℝ) ≤ 32))
  exact ((grow_const (show (0:ℝ) ≤ 2 by norm_num)).add
    (h1.mul h.sq)).up (by norm_num)

lemma witness_cap (hu : highMark ≤ u) :
    ∀ᶠ H : ℕ in atTop, ((witness H).card:ℝ) ≤ Scale.top u H := by
  filter_upwards [grow_ll.nn] with H hh
  have he : witness H ⊆ Ioc 0 (Scale.bottom u H) := by
    intro p hp
    have h := mem_belt.mp hp
    exact mem_Ioc.mpr ⟨h.2.pos,h.1.2.trans (bot_mono hh ((by norm_num [highMark] :
      7/8 ≤ highMark).trans hu))⟩
  have hc := card_le_card he
  rw [Nat.card_Ioc,Nat.sub_zero] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (top_pos _ _).le)

lemma witness_set (hh : 0 ≤ ll H) (hw : w ≤ root H)
    (he : Scale.bottom (7/8) H ≤ H) : witness H ⊆ Ioc w H := by
  intro p hp
  have h := mem_belt.mp hp
  exact mem_Ioc.mpr ⟨(hw.trans (bot_mono hh (by norm_num [zeroCut] :
    zeroCut ≤ 3/4))).trans_lt h.1.1,h.1.2.trans he⟩

lemma log_plus (hy : Y ≤ H) (hh : 1 ≤ Real.log H) : Lg (Y+1) ≤ 3*Real.log H := by
  have h1 : 0 < (H:ℝ) := by
    have h2 := (Real.log_pos_iff (Nat.cast_nonneg H)).mp (by linarith : 0 < Real.log H)
    linarith
  have h2 : 1 ≤ (H:ℝ) := by exact_mod_cast Nat.cast_pos.mp h1
  have he : (↑(Y+1):ℝ) ≤ 2*H := by
    push_cast
    linarith [show (Y:ℝ) ≤ H from Nat.cast_le.mpr hy]
  have hu := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by norm_num) h1.ne'] at hu
  unfold Lg
  linarith [Real.log_two_lt_d9]

def fees (u D B : ℝ) (H : ℕ) := 3*Real.log H *
  (4*(Scale.pw D H)^4 * (Scale.top u H^10/H) +
   ((Scale.pw D H)^4 * fourth (H^2)^2 * reserve H (witness H))/Scale.pw B H)

lemma fee_limit (hu : u < 1) (D A : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ grow A (fees u D B) := by
  obtain ⟨C,hc⟩ := fourth_size
  have hu' := (((pw_grow D).pow 4).left (by norm_num : (0:ℝ) ≤ 4)).vanish_mul
    (top_over hu 10)
  have h1 := ((((pw_grow D).pow 4).mul hc.sq).mul reserve_size)
  let B := max 1 ((4:ℕ)*D+(C+C)+1-(A-1))
  refine ⟨B,le_max_left _ _,?_⟩
  have hh := (h1.dp B).up (show (4:ℕ)*D+(C+C)+1-B ≤ A-1 by
    have := le_max_right (1:ℝ) ((4:ℕ)*D+(C+C)+1-(A-1))
    unfold B;linarith)
  exact ((grow_log.left (show (0:ℝ) ≤ 3 by norm_num)).mul
    ((hu' (A-1)).pair hh)).up (by linarith)
end Center

end DM
end

-- Deep
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

open ASingle.TI (bil Lg)

lemma reserve_nn (hH : 0 < H) (P : Finset ℕ) : 0 ≤ reserve H P := by
  have := Real.log_nonneg (show 1 ≤ (H:ℝ) by exact_mod_cast hH)
  unfold reserve
  positivity

lemma total_nn (hH : 0 < H) (R w : ℕ) (C : ℝ) (P : Finset ℕ) : 0 ≤ total H R w C P := by
  have := reserve_nn hH P
  unfold total gain edgeErr
  positivity

lemma total_fee (hH : 0 < H) (hcap : ((witness H).card:ℝ) ≤ Scale.top u H) (hw : Scale.pw K H ≤ w)
    (D : ℝ) :
    total H (Scale.bottom u H) w (Scale.pw D H) (witness H) ≤
      (H:ℝ)^2 * (4*(Scale.pw D H)^4 * (Scale.top u H^10/H) +
        ((Scale.pw D H)^4 * fourth (H^2)^2 * reserve H (witness H))/Scale.pw K H) := by
  have hz : (0:ℝ) < H := by exact_mod_cast hH
  have he : (Scale.bottom u H:ℝ) ≤ Scale.top u H := Nat.floor_le (top_pos _ _).le
  have hx := top_pos u H
  have ht := reserve_nn hH (witness H)
  unfold total gain edgeErr
  rw [mul_add]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ (Scale.top u H)^2 * (4*H*((Scale.pw D H)^4 * (Scale.top u H)^8)) := by gcongr
      _ = _ := by field_simp
  · refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ht (pw_pos K H) hw)
      (by positivity : 0 ≤ (H:ℝ)^2*((Scale.pw D H)^4 * fourth (H^2)^2))).trans_eq ?_
    ring

lemma Data.deep (h : Data (Scale.bottom u H) w (Scale.pw D H) l (witness H) S T W V)
    (hH : 0 < H) (hl : 1 ≤ Real.log H) (hw : Scale.pw K H ≤ w) (he : Y ≤ H)
    (hr : Scale.bottom u H ≤ H) (hs : witness H ⊆ Ioc w H)
    (hc : ((witness H).card:ℝ) ≤ Scale.top u H) (ha : fees u D K H ≤ Scale.pw (x+x) H)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖ASingle.TI.bil (Y+1) 0 (witness H) f g (rows S T W V l)‖ ≤ H * Scale.pw x H := by
  have hh := (h.bil hr hH hs he hf hg).trans (mul_le_mul (log_plus he hl)
    (total_fee hH hc hw D) (total_nn hH _ _ _ _) (by linarith))
  apply le_of_sq_le_sq _ (mul_nonneg (Nat.cast_nonneg _) (pw_pos _ _).le)
  rw [mul_pow,pow_two (Scale.pw x H),← pw_add]
  rw [mul_left_comm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left ha (sq_nonneg _))

theorem rows_small (hu : highMark ≤ u) (hu' : u < 1) (D x : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ H : ℕ in atTop,
      ∀ w : ℕ, Scale.pw K H ≤ w → w ≤ root H → ∀ Y, Y ≤ H →
        ∀ l S T W V, Data (Scale.bottom u H) w (Scale.pw D H) l (witness H) S T W V →
        ∀ f g : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
          ‖bil (Y+1) 0 (witness H) f g (rows S T W V l)‖ ≤ H * Scale.pw x H := by
  obtain ⟨K,hK,h⟩ := fee_limit hu' D (x+x-1)
  refine ⟨K,hK,?_⟩
  filter_upwards [h.le (show x+x-1 < x+x by linarith),witness_cap hu,bot_le hu'.le,
    bot_le (by norm_num : (7:ℝ)/8 ≤ 1),grow_ll.nn,tlog.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with H hh hc hr hb hl ht hp w hw hw' Y he l S T W V hd f g hf hg
  exact hd.deep hp ht hw he hr (witness_set hl hw' hb) hc hh hf hg
end Center

end DM
end

-- Inversion
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

open ArithmeticFunction

def coeff (W : ℕ → ℝ) (n : ℕ) :=
  ∑ d ∈ n.divisors, (moebius d:ℝ) * W (n/d)

lemma invert (W : ℕ → ℝ) (hn : 0 < n) : ∑ d ∈ n.divisors, coeff W d = W n := by
  refine ((sum_eq_iff_sum_mul_moebius_eq (f:=coeff W) (g:=W)).mpr ?_) n hn
  intro m _
  rw [Nat.sum_divisorsAntidiagonal (fun i j => (moebius i:ℝ) * W j)]
  rfl

lemma coef_le (hW : ∀ n, 0 < n → |W n| ≤ C) (n : ℕ) :
    |coeff W n| ≤ C*tau n := by
  rw [coeff,tau,mul_comm C,← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
  obtain ⟨hd,h⟩ := Nat.mem_divisors.mp hi
  rw [abs_mul]
  have he : |(moebius i:ℝ)| ≤ 1 := by
    rw [← Int.cast_abs]
    exact_mod_cast (abs_moebius_le_one (n:=i))
  exact (mul_le_of_le_one_left (abs_nonneg _) he).trans (hW _ (Mark.pos_div (Nat.pos_of_ne_zero h) hd))

lemma coef_data (hW : ∀ n, 0 < n → |W n| ≤ C) (R : ℕ) (P : Finset ℕ) :
    Coefs R C (sm R P) (coeff W) :=
  ⟨filter_subset _ _,(abs_nonneg _).trans (hW 1 Nat.one_pos),fun n _ => coef_le hW n⟩

lemma smooth_mono (hn : 0 < n) (hd : d ∣ n) (hs : smoothOn P n) : smoothOn P d := by
  intro p hp
  obtain ⟨ht,he,_⟩ := Nat.mem_primeFactors.mp hp
  exact hs (ht.mem_primeFactors (dvd_trans he hd) hn.ne')

lemma hits_divisors (hp : primes P) (hn : 0 < n) (hr : part P n ≤ R) :
    Mark.hits (sm R P) n = (part P n).divisors := by
  ext d
  rw [Mark.hits,mem_filter,Nat.mem_divisors]
  have hu := part_pos hp n
  constructor
  · rintro ⟨he,hd⟩
    have hh := part_sub hp hp (Subset.rfl) hn hd
    rw [part_id hp (sm_pos he) (mem_filter.mp he).2] at hh
    exact ⟨hh,hu.ne'⟩
  · rintro ⟨hd,_⟩
    exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos hd hu,
      (Nat.le_of_dvd hu hd).trans hr⟩,smooth_mono hu hd (part_smooth hp _)⟩,
      dvd_trans hd (part_dvd hp n)⟩

def sumAt (S : Finset ℕ) (W : ℕ → ℝ) (n : ℕ) := ∑ d ∈ Mark.hits S n, W d

lemma sumAt_eq (hp : primes P) (hn : 0 < n) (hr : part P n ≤ R) (W : ℕ → ℝ) :
    sumAt (sm R P) (coeff W) n = W (part P n) := by
  rw [sumAt,hits_divisors hp hn hr,invert W (part_pos hp _)]

def avg (S : Finset ℕ) (V : ℕ → ℝ) := ∑ b ∈ S, V b / b

lemma Coefs.avg_le (h : Coefs R C S W) (hr : R ≤ H) :
    |avg S W| ≤ C * fourth (H^2) := by
  have hs := h.large (hr.trans (Nat.le_self_pow (by decide : 2 ≠ 0) H))
  rw [avg,fourth,Sound.pop,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (le_trans (sum_le_sum fun d hd => ?_)
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => mul_nonneg h.nn (by positivity))))
  rw [abs_div,Nat.abs_cast,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((h.bound d hd).trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (tau_lb (h.pos hd)) (by decide : 4 ≠ 0)) h.nn)) (Nat.cast_nonneg _)

lemma Coefs.sumAt_le (h : Coefs R C S W) (hn : 0 < n) :
    |sumAt S W n| ≤ C*tau n^2 := by
  have hs : Mark.hits S n ⊆ n.divisors :=
    fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hn.ne'⟩
  have he := sum_le_sum (g:=fun _ => C*tau n) (s:=Mark.hits S n) (fun d hd =>
    (h.bound d (mem_filter.mp hd).1).trans (mul_le_mul_of_nonneg_left
      (tau_mono hn (mem_filter.mp hd).2) h.nn))
  rw [sum_const,nsmul_eq_mul] at he
  exact (abs_sum_le_sum_abs ..).trans (he.trans ((mul_le_mul_of_nonneg_right
    (show ((Mark.hits S n).card:ℝ) ≤ tau n from Nat.cast_le.mpr (card_le_card hs))
    (mul_nonneg h.nn (tau_nn _))).trans_eq (by ring)))

end Center

end DM
end

-- Projector
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

def linear (S T : Finset ℕ) (W V : ℕ → ℝ) (n : ℕ) :=
  sumAt S W n * (sumAt T V n - avg T V)

def main (R : ℕ) (P Q : Finset ℕ) (W V : ℕ → ℝ) (n : ℕ) :=
  W (part P n) * (V (part Q n) - avg (sm R Q) (coeff V))

def truncation (R : ℕ) (P Q : Finset ℕ) (W V : ℕ → ℝ) :=
  linear (sm R P) (sm R Q) (coeff W) (coeff V)

lemma project (hp : primes P) (hq : primes Q) (hn : 0 < n) (ha : part P n ≤ R)
    (hb : part Q n ≤ R) (W V : ℕ → ℝ) :
    truncation R P Q W V n = main R P Q W V n := by
  rw [truncation,linear,sumAt_eq hp hn ha,sumAt_eq hq hn hb,main]

lemma rows_eq (S T : Finset ℕ) (W V : ℕ → ℝ) (hn : (n:ℤ) = (p:ℤ)*t-l) :
    rows S T W V l p t = linear S T W V n := by
  have he (d : ℕ) : solves l p d t ↔ d ∣ n := by
    rw [solves,← hn,Int.natCast_dvd_natCast]
  have hf (Q : Finset ℕ) (U : ℕ → ℝ) :
      sumAt Q U n = ∑ d ∈ Q, U d * bit (solves l p d t) := by
    simp only [sumAt,Mark.hits,sum_filter,bit,he,mul_ite,mul_one,mul_zero]
  rw [linear,hf,hf,avg,← sum_sub_distrib,sum_mul,rows,sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by rw [tensor,kernel];dsimp only;ring

def ceiling (H : ℕ) (C : ℝ) := C^2 * (1+fourth (H^2))

lemma ceiling_nn (H : ℕ) (C : ℝ) : 0 ≤ ceiling H C :=
  mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one (fourth_nn _))

lemma main_le (hp : primes P) (hq : primes Q) (hr : R ≤ H)
    (hw : ∀ n, 0 < n → |W n| ≤ C) (hv : ∀ n, 0 < n → |V n| ≤ C) (n : ℕ) :
    |main R P Q W V n| ≤ ceiling H C := by
  rw [main,abs_mul]
  have hu := hw _ (part_pos hp n)
  have he := (coef_data hv R Q).avg_le hr
  refine (mul_le_mul hu ((abs_sub ..).trans (add_le_add (hv _ (part_pos hq n)) he))
    (abs_nonneg _) ((abs_nonneg _).trans hu)).trans_eq ?_
  unfold ceiling;ring

lemma linear_le (h : Coefs R C S W) (h' : Coefs R C T V) (hr : R ≤ H)
    (hn : 0 < n) : |linear S T W V n| ≤ ceiling H C * tau n ^ 4 := by
  have h1 := h.sumAt_le hn
  have ht := one_le_pow₀ (tau_lb hn) (n:=2)
  have h2 := (h'.avg_le hr).trans (le_mul_of_one_le_right
    (mul_nonneg h.nn (fourth_nn _)) ht)
  rw [linear,abs_mul]
  refine (mul_le_mul h1 ((abs_sub ..).trans (add_le_add (h'.sumAt_le hn) h2))
    (abs_nonneg _) ((abs_nonneg _).trans h1)).trans_eq ?_
  unfold ceiling;ring
end Center

end DM
end

-- Extract
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

open OGP.Shift (indices)
open Mark (hits)

def divide (P : Finset ℕ) (f : ℕ → ℂ) (t : ℕ) := f t / ((hits P t).card + 1:ℂ)
def pick (P : Finset ℕ) (f : ℕ → ℂ) (n : ℕ) :=
  ∑ p ∈ hits P n, f p * divide P f (n/p)

lemma divide_le (P : Finset ℕ) (hf : ∀ n, ‖f n‖ ≤ 1) (t : ℕ) : ‖divide P f t‖ ≤ 1 := by
  rw [divide,norm_div,← Nat.cast_succ,Complex.norm_natCast,Nat.cast_succ]
  exact (div_le_iff₀ (by positivity)).mpr ((hf t).trans (by linarith [Nat.cast_nonneg (α:=ℝ) (hits P t).card]))

lemma pick_le (hp : primes P) (hf : ∀ n, ‖f n‖ ≤ 1) (hn : 0 < n) (hu : n ≤ H) :
    ‖pick P f n‖ ≤ 2*Real.log H := by
  have he := (Mark.card hn hp).trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (Nat.cast_le.mpr hu)) (by norm_num))
  refine le_trans ?_ he
  rw [← mul_one ((hits P n).card:ℝ),← nsmul_eq_mul,← sum_const]
  refine norm_sum_le_of_le _ fun p _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (divide_le P hf _)

lemma pick_zero (h : clearOf P n) (f : ℕ → ℂ) : pick P f n = 0 := by
  have he : hits P n = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun p h' => h p (mem_filter.mp h').1 (mem_filter.mp h').2
  rw [pick,he,sum_empty]

lemma peel_once (hp : primes P) (he : ∀ p ∈ P, ¬p^2 ∣ n) (ht : p ∈ hits P n) :
    p.Coprime (n/p) ∧ (hits P n).card = (hits P (n/p)).card+1 := by
  obtain ⟨hh,hd⟩ := mem_filter.mp ht
  have hc : p.Coprime (n/p) := by
    apply (hp p hh).coprime_iff_not_dvd.mpr
    intro h
    exact he p hh (by rw [pow_two,← Nat.mul_div_cancel' hd]; exact Nat.mul_dvd_mul_left p h)
  have hm := hits_sum hp hc
  rw [Nat.mul_div_cancel' hd,hits_p hp (hp _ hh),ite_eq_left hh,card_singleton,add_comm] at hm
  exact ⟨hc,hm⟩

lemma pick_eq (hp : primes P) (he : ∀ p ∈ P, ¬p^2 ∣ n)
    (hf : ∀ a b, Nat.Coprime a b → f (a*b) = f a * f b) :
    pick P f n = if clearOf P n then 0 else f n := by
  split
  next h => exact pick_zero h f
  next h =>
    unfold clearOf at h
    push Not at h
    obtain ⟨p,hp',hd⟩ := h
    have h0 : 0 < (hits P n).card := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp',hd⟩⟩
    have hz : ((hits P n).card:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    calc
      _ = ∑ _ ∈ hits P n, f n / ((hits P n).card:ℂ) := by
        refine sum_congr rfl fun q hq => ?_
        obtain ⟨hc,he⟩ := peel_once hp he hq
        rw [divide,← mul_div_assoc,← hf _ _ hc,Nat.mul_div_cancel' (mem_filter.mp hq).2]
        rw [show ((hits P n).card:ℂ) = ((hits P (n/q)).card:ℂ)+1 by exact_mod_cast he]
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hz]
end Center

end DM
end

-- Unshift
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

open OGP.Shift (indices)
open ASingle.TI (bil endpt)

def direct (P : Finset ℕ) (l : ℤ) (X : ℕ) := (indices l X).filter (fun n => ¬clearOf P (move l n))
def reverse (P : Finset ℕ) (l : ℤ) (X : ℕ) :=
  (indices (-l) (move l X)).filter (fun n => ¬clearOf P n)

lemma transpose (l : ℤ) (X : ℕ) (f g : ℕ → ℂ) (E : ℕ → Prop) :
    dotSum ((indices l X).filter (fun n => E (move l n))) l f g =
      ∑ m ∈ (indices (-l) (move l X)).filter E, f m * g (move (-l) m) := by
  refine sum_nbij' (move l) (move (-l)) ?_ ?_ ?_ ?_ ?_
  · exact fun n hn => mem_filter.mpr ⟨swapped (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩
  · intro n hn
    obtain ⟨hn,ht⟩ := mem_filter.mp hn
    have he : move l (move (-l) n) = n := by
      have := (mem_filter.mp hn).2
      unfold move;omega
    refine mem_filter.mpr ⟨?_,by rw [he];exact ht⟩
    simp only [indices,mem_filter,mem_Icc,move] at *
    omega
  · exact fun n hn => undo (mem_filter.mp (mem_filter.mp hn).1).2
  · intro n hn
    have := (mem_filter.mp (mem_filter.mp hn).1).2
    unfold move;omega
  intro n hn
  rw [undo (mem_filter.mp (mem_filter.mp hn).1).2,mul_comm]

lemma transpose_pick (hp : ∀ p ∈ P, l.natAbs < p) (X : ℕ) (f g : ℕ → ℂ) :
    dotSum (indices l X) l (pick P f) g =
      ∑ m ∈ Ioc 0 (move l X), pick P f m * g (move (-l) m) := by
  have he := transpose l X (pick P f) g (fun _ => True)
  simp only [filter_true] at he
  rw [he]
  refine sum_subset ?_ ?_
  · intro n hn
    exact mem_Ioc.mpr (mem_Icc.mp (mem_filter.mp hn).1)
  intro n hn he
  obtain ⟨hn,ht⟩ := mem_Ioc.mp hn
  have hh : clearOf P n := by
    intro p hx hd
    have := (hp p hx).trans_le (Nat.le_of_dvd hn hd)
    exact he (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,ht⟩,by omega⟩)
  rw [pick_zero hh,zero_mul]

lemma reverse_sub (hx : ShiftBox H X l) (P : Finset ℕ) : reverse P l X ⊆ Icc 1 H := by
  have hh := hx.2.1
  exact (filter_subset _ _).trans ((filter_subset _ _).trans
    (Icc_subset_Icc_right (show move l X ≤ H by unfold move;omega)))

lemma bil_eq (hp : ∀ p ∈ P, l.natAbs < p)
    (X : ℕ) (S T : Finset ℕ) (W V : ℕ → ℝ) (f : ℕ → ℂ) :
    dotSum (indices l X) l (pick P f) (fun n => (linear S T W V n:ℂ)) =
      bil (move l X + 1) 0 P f (divide P f) (rows S T W V l) := by
  rw [transpose_pick hp]
  simp only [pick,sum_mul]
  rw [Mark.sum_hits (fun p hh => Nat.zero_le _ |>.trans_lt (hp p hh)) _
    (fun m p t => f p * divide P f t * (linear S T W V (move (-l) m):ℂ)),bil]
  refine sum_congr rfl fun p he => ?_
  rw [endpt,Nat.add_sub_cancel,Nat.sub_zero,Mark.vs]
  refine sum_congr rfl fun t ht => ?_
  have hh := (hp p he).trans_le (Nat.le_mul_of_pos_right p (mem_Ioc.mp ht).1)
  have hz : (move (-l) (p*t):ℤ) = (p:ℤ)*t-l := by
    unfold move;rw [Nat.cast_mul];omega
  rw [rows_eq S T W V hz]
end Center

end DM
end

-- Fault
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Center
open Sift Scale Twin

variable {H X Y J k j n m p q r t a b d e N M R w A B : ℕ} {P Q S T : Finset ℕ} {l : ℤ}
  {D C L K Z δ κ σ x y u v : ℝ} {W V U : ℕ → ℝ} {f g : ℕ → ℂ} {E F : ℕ → Prop}

def fault (l : ℤ) (u : ℝ) (H n : ℕ) :=
  ¬short highMark u H n ∨ ¬Sift.clean (Scale.bottom (3/4) H) (move l n)

lemma fault_rare (hu : highMark < u) (l : ℤ) : sparse l (fault l u) := by
  intro x
  have h1 := (scarce_part (by norm_num [highMark] : 0 < highMark) hu x).left l
  have h2 := (scarce_square (by norm_num : (0:ℝ) < 3/4) x).right l
  exact h1.union h2

lemma sparse_cost {G : ℕ → ℕ → Prop} (he : sparse l G) (x : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ S, scope H l S → (∀ n ∈ S, G H n) →
      ∑ n ∈ S, tau n ^ 4 ≤ H*Scale.pw x H := by
  obtain ⟨C,_,h⟩ := tau_harmonic 8
  let D := x+x-(C+1)
  filter_upwards [he (D-1) D (by linarith),h.le (show C < C+1 by linarith)] with H hh ht S hs hu
  have ha := hh S hs hu
  have hb := (harmonic_full hs.1 (tau_mul 8).nn).trans
    (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
  have hc : (∑ n ∈ S, tau n ^ 4)^2 ≤ S.card * ∑ n ∈ S, (tau n ^ 4)^2 :=
    sq_sum_le_card_mul_sum_sq
  simp only [← pow_mul,show (4:ℕ)*2 = 8 by decide] at hc
  apply le_of_sq_le_sq _ (mul_nonneg (Nat.cast_nonneg _) (pw_pos _ _).le)
  refine hc.trans ((mul_le_mul ha hb (sum_nonneg (fun _ _ => by positivity))
    (mul_nonneg (Nat.cast_nonneg _) (pw_pos _ _).le)).trans_eq ?_)
  rw [mul_mul_mul_comm,← pw_add,mul_pow,← pow_two,pow_two (Scale.pw x H),← pw_add]
  rw [show D+(C+1) = x+x by unfold D;ring]

def faultFee (D : ℝ) (H : ℕ) := (1+2*Real.log H)*ceiling H (Scale.pw D H)

lemma ceiling_size (D : ℝ) : ∃ A, grow A (fun H => ceiling H (Scale.pw D H)) := by
  obtain ⟨C,hc⟩ := fourth_size
  exact ⟨_,(pw_grow D).sq.mul ((grow_const zero_le_one).add hc)⟩

lemma fault_size (D : ℝ) : ∃ A, grow A (faultFee D) := by
  obtain ⟨C,hc⟩ := ceiling_size D
  exact ⟨_,((grow_const zero_le_one).add
    (grow_log.left (by norm_num : (0:ℝ) ≤ 2))).mul hc⟩

lemma fault_cost (hu : highMark < u) (D x : ℝ) (l : ℤ) :
    ∀ᶠ H : ℕ in atTop, ∀ S, scope H l S → (∀ n ∈ S, fault l u H n) →
      ∑ n ∈ S, faultFee D H * tau n ^ 4 ≤ H*Scale.pw x H := by
  obtain ⟨C,hc⟩ := fault_size D
  filter_upwards [sparse_cost (fault_rare hu l) (x-(C+1)),hc.le (show C < C+1 by linarith)]
    with H hh he S hs ht
  rw [← mul_sum]
  refine (mul_le_mul he (hh S hs ht) (sum_nonneg (fun _ _ => by positivity))
    (pw_pos _ _).le).trans_eq ?_
  rw [mul_left_comm,← pw_add,add_sub_cancel]
end Center

end DM
end
