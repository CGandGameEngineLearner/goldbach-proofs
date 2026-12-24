import Conjectures.SunTwentyFour.TailGapDichotomyAndDiagonal.Arithmetic

namespace Tail24
open Finset ComplexConjugate
open scoped Classical
noncomputable section

def wave (x : ℝ) : ℂ := Complex.exp (Complex.I * (↑(2*Real.pi*x):ℂ))

@[simp] lemma wave_zero : wave 0=1 := by simp [wave]

@[simp] lemma wave_norm (x : ℝ) : ‖wave x‖=1 := by
  rw [wave,mul_comm,Complex.norm_exp_ofReal_mul_I]

lemma wave_add (x y : ℝ) : wave (x+y)=wave x * wave y := by
  simp only [wave,mul_add,Complex.ofReal_add,Complex.exp_add]

lemma wave_mul (x : ℝ) (n : ℕ) : wave (x*n)=(wave x)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,mul_add,mul_one,wave_add,ih,pow_succ]

lemma wave_conj (x : ℝ) : conj (wave x)=wave (-x) := by
  rw [wave,wave,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,mul_neg,
    Complex.ofReal_neg,neg_mul,mul_neg]

lemma wave_int (x : ℝ) : wave x=1 ↔ ∃ n : ℤ, x=n := by
  unfold wave
  rw [Complex.exp_eq_one_iff]
  push_cast
  have hn : 2*(Real.pi:ℂ)*Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n,?_⟩
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast]
    apply mul_right_cancel₀ hn
    linear_combination h
  · rintro ⟨n,rfl⟩
    exact ⟨n,by push_cast;ring⟩

lemma wave_nat (n : ℕ) : wave n=1 := (wave_int _).mpr ⟨n,by simp⟩

lemma wave_lip (x : ℝ) : ‖wave x-1‖ ≤ 8*|x| := by
  rw [wave,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_trans (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num : (0:ℝ)≤2))
  rw [abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi),abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith [Real.pi_lt_four,abs_nonneg x]

lemma wave_diff (x y : ℝ) : ‖wave x-wave y‖ ≤ 8*|x-y| := by
  have h : wave x-wave y=(wave (x-y)-1)*wave y := by rw [sub_mul,← wave_add,sub_add_cancel,one_mul]
  rw [h,norm_mul,wave_norm,mul_one]
  exact wave_lip _

lemma wave_low_pos {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) : 4*x ≤ ‖wave x-1‖ := by
  rw [wave,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  have h := Real.mul_le_sin (x:=2*Real.pi*x/2) (by positivity)
    (by nlinarith [Real.pi_pos])
  have he : 2/Real.pi*(2*Real.pi*x/2)=2*x := by field_simp
  rw [he] at h
  exact le_trans (by linarith) (le_abs_self _)

lemma wave_low {x : ℝ} (hx : |x| ≤ 1/2) : 4*|x| ≤ ‖wave x-1‖ := by
  have h := wave_low_pos (abs_nonneg x) hx
  rcases le_total 0 x with he|he
  · rw [abs_of_nonneg he] at h ⊢; exact h
  · rw [abs_of_nonpos he,← wave_conj,← map_one (starRingEnd ℂ),← map_sub] at h
    simpa only [RCLike.norm_conj,abs_of_nonpos he] using h
end
end Tail24
namespace Tail24
open Finset ComplexConjugate
open scoped Classical
noncomputable section

lemma wave_ratio {q : ℕ} (hq : 0<q) (x y : ℕ) :
    wave (((x:ℝ)-y)/q)=1 ↔ (x:ZMod q)=(y:ZMod q) := by
  rw [wave_int,← sub_eq_zero]
  have h : ((q:ℤ) ∣ (x:ℤ)-y) ↔ (x:ZMod q)-y=0 := by
    rw [int_dvd];push_cast;rfl
  rw [← h]
  have hq' : (q:ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    rw [div_eq_iff hq',mul_comm] at ha
    exact_mod_cast ha
  · rintro ⟨a,ha⟩
    refine ⟨a,(div_eq_iff hq').mpr ?_⟩
    rw [mul_comm]
    exact_mod_cast ha

def charAt (q k x : ℕ) := wave ((k:ℝ)/q*x)

lemma char_mul (q k x y : ℕ) :
    charAt q k x * conj (charAt q k y) = wave (((x:ℝ)-y)/q)^k := by
  rw [charAt,charAt,wave_conj,← wave_add,← wave_mul]
  congr 1
  ring

lemma char_orth {q : ℕ} (hq : 0<q) (x y : ℕ) :
    ∑ k ∈ range q, charAt q k x * conj (charAt q k y) =
      if (x:ZMod q)=(y:ZMod q) then (q:ℂ) else 0 := by
  simp_rw [char_mul]
  split
  next he => simp [(wave_ratio hq x y).mpr he]
  next he =>
    have hn := sub_ne_zero.mpr (mt (wave_ratio hq x y).mp he)
    apply mul_right_cancel₀ hn
    rw [geom_sum_mul,zero_mul,← wave_mul,div_mul_cancel₀ _ (by positivity),sub_eq_zero]
    exact (wave_int _).mpr ⟨(x:ℤ)-y,by push_cast;rfl⟩

lemma sphere_sum {α : Type} (s : Finset α) (f : α → ℂ) :
    (↑(‖∑ t ∈ s, f t‖^2) : ℂ) = ∑ a ∈ s, ∑ b ∈ s, f a * conj (f b) := by
  rw [Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_mul]
  simp_rw [mul_sum]

lemma parse {α : Type} {q : ℕ} (hq : 0<q) (s : Finset α) (f : α → ℕ) (w : α → ℂ) :
    (↑(∑ k ∈ range q, ‖∑ a ∈ s, w a * charAt q k (f a)‖^2) : ℂ) =
      (q:ℂ)*∑ a ∈ s, ∑ b ∈ s, if (f a:ZMod q)=(f b:ZMod q) then w a*conj (w b) else 0 := by
  rw [Complex.ofReal_sum]
  simp_rw [sphere_sum]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro b _
  calc
    _ = (w a * conj (w b)) * ∑ k ∈ range q, charAt q k (f a) * conj (charAt q k (f b)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [map_mul]
      ring
    _ = _ := by rw [char_orth hq];split <;> ring

lemma parse_plain {α : Type} {q : ℕ} (hq : 0<q) (s : Finset α) (f : α → ℕ) :
    ∑ k ∈ range q, ‖∑ a ∈ s, charAt q k (f a)‖^2 =
    (q:ℝ) * ∑ a ∈ s, ((s.filter (fun b => (f b:ZMod q)=(f a:ZMod q))).card:ℝ) := by
  apply Complex.ofReal_injective
  have h := parse hq s f (fun _ => 1)
  simp only [one_mul,map_one] at h
  rw [h,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
  congr 1
  apply sum_congr rfl
  intro a _
  simp [eq_comm]

lemma parse_full {q : ℕ} (hq : 0<q) (w : ℕ → ℂ) :
    ∑ k ∈ range q, ‖∑ a ∈ range q, w a * charAt q k a‖^2 =
    (q:ℝ)*∑ a ∈ range q, ‖w a‖^2 := by
  apply Complex.ofReal_injective
  rw [parse hq (range q) (fun i => i) w,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
  congr 1
  apply sum_congr rfl
  intro a ha
  rw [sum_eq_single_of_mem a ha]
  · simp [Complex.mul_conj']
  · intro b hb hba
    have h : (a:ZMod q) ≠ (b:ZMod q) := by
      intro he
      have e := congrArg ZMod.val he
      rw [ZMod.val_cast_of_lt (mem_range.mp ha),ZMod.val_cast_of_lt (mem_range.mp hb)] at e
      exact hba e.symm
    simp [h]
end
end Tail24

namespace Tail24
open Finset ComplexConjugate
open scoped Classical
noncomputable section

lemma char_add (q k a b : ℕ) : charAt q k (a+b)=charAt q k a*charAt q k b := by
  simp only [charAt,Nat.cast_add,mul_add,wave_add]

@[simp] lemma char_norm (q k a : ℕ) : ‖charAt q k a‖=1 := wave_norm _

lemma char_symm (q k a : ℕ) : charAt q k a = charAt q a k := by
  unfold charAt
  congr 1
  ring

lemma char_cancel (q k a : ℕ) : charAt q k a * conj (charAt q k a) = 1 := by
  simp [Complex.mul_conj']

lemma char_eq {q : ℕ} (hq : 0<q) (k : ℕ) {a b : ℕ}
    (h : (a:ZMod q)=(b:ZMod q)) : charAt q k a=charAt q k b := by
  have he : charAt q k a*conj (charAt q k b)=1 := by rw [char_mul,(wave_ratio hq a b).mpr h,one_pow]
  have hn : conj (charAt q k b) ≠ 0 := right_ne_zero_of_mul_eq_one (char_cancel q k b)
  exact mul_right_cancel₀ hn (he.trans (char_cancel q k b).symm)

def chirp (q r k x : ℕ) := charAt q r (x^2)*conj (charAt q k x)
def gauss (q r k : ℕ) := ∑ x ∈ range q, chirp q r k x

lemma chirp_shift (q r k x y : ℕ) : chirp q r k (x+y)*conj (chirp q r k y) =
    chirp q r k x * charAt q y (2*r*x) := by
  have hm : charAt q r (2*x*y)=charAt q y (2*r*x) := by
    unfold charAt
    congr 1
    push_cast
    ring
  unfold chirp
  rw [add_sq,char_add,char_add,hm,char_add,map_mul,map_mul,starRingEnd_self_apply]
  calc
    _ = charAt q r (x^2)*conj (charAt q k x)*charAt q y (2*r*x)*
        (charAt q r (y^2)*conj (charAt q r (y^2)))*(charAt q k y*conj (charAt q k y)) := by ring
    _ = _ := by rw [char_cancel,char_cancel,mul_one,mul_one]

lemma gauss_translate {q : ℕ} (hq : 0<q) (r k y : ℕ) :
    ∑ x ∈ range q, chirp q r k (x+y)=gauss q r k := by
  have hp (x : ℕ) : chirp q r k (x+q)=chirp q r k x := by
    rw [chirp,chirp,char_eq hq r (a:=(x+q)^2) (b:=x^2) (by simp),
      char_eq hq k (a:=x+q) (b:=x) (by simp)]
  induction y with
  | zero => simp [gauss]
  | succ y ih =>
    have he := sum_range_sub (fun x => chirp q r k (x+y)) q
    rw [sum_sub_distrib,zero_add,Nat.add_comm q y,hp,sub_self,sub_eq_zero] at he
    rw [← ih,← he]
    apply sum_congr rfl
    intro x _
    rw [show x+y.succ=x+1+y by omega]

lemma gauss_identity {q : ℕ} (hq : 0<q) (r k : ℕ) :
    (↑(‖gauss q r k‖^2):ℂ) =
      ∑ x ∈ range q with q ∣ 2*r*x, chirp q r k x * (q:ℂ) := by
  rw [Complex.ofReal_pow,← Complex.mul_conj']
  calc
    _ = ∑ y ∈ range q, ∑ x ∈ range q, chirp q r k (x+y)*conj (chirp q r k y) := by
      simp_rw [← sum_mul,gauss_translate hq]
      rw [← mul_sum,← map_sum]
      rfl
    _ = _ := by
      rw [sum_comm,sum_filter]
      apply sum_congr rfl
      intro x _
      simp_rw [chirp_shift,← mul_sum]
      have ho := char_orth hq (2*r*x) 0
      simp only [show ∀ j, charAt q j 0=1 by intro j;simp [charAt],
        map_one,mul_one,Nat.cast_zero,ZMod.natCast_eq_zero_iff] at ho
      rw [ho]
      split <;> simp

lemma gauss_sq {q r : ℕ} (hq : 0<q) (hc : r.Coprime q) (k : ℕ) :
    ‖gauss q r k‖^2 ≤ 2*(q:ℝ) := by
  let T := (range q).filter (fun x => q ∣ 2*r*x)
  have ht : T.card ≤ 2 := by
    apply le_trans _ (card_le_two (a:=0) (b:=q/2))
    apply card_le_card
    intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    have hd : q ∣ 2*x := hc.symm.dvd_of_dvd_mul_left (by rw [show r*(2*x)=2*r*x by ring];exact h2)
    obtain ⟨l,hl⟩ := hd
    have hh := mem_range.mp h1
    have hlt : l<2 := by
      by_contra! h
      have := Nat.mul_le_mul_left q h
      omega
    simp only [mem_insert,mem_singleton]
    interval_cases l <;> simp at hl <;> omega
  have h := norm_sum_le T (fun x => chirp q r k x * (q:ℂ))
  rw [show ∑ x ∈ T, chirp q r k x * (q:ℂ) = (↑(‖gauss q r k‖^2):ℂ) from
    (gauss_identity hq r k).symm] at h
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖gauss q r k‖),norm_mul,chirp,
    RCLike.norm_conj,char_norm,one_mul,Complex.norm_natCast,sum_const,nsmul_eq_mul] at h
  apply h.trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)

lemma square_expand {q : ℕ} (hq : 0<q) (r x : ℕ) :
    ∑ k ∈ range q, gauss q r k * charAt q k x = (q:ℂ)*charAt q r (x^2) := by
  simp only [gauss,chirp,sum_mul]
  rw [sum_comm]
  have h (a : ℕ) : ∑ k ∈ range q, charAt q r (a^2)*conj (charAt q k a)*charAt q k x =
      charAt q r (a^2)*(if (x:ZMod q)=(a:ZMod q) then (q:ℂ) else 0) := by
    rw [← char_orth hq,mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  simp_rw [h]
  rw [sum_eq_single_of_mem (x % q) (mem_range.mpr (Nat.mod_lt _ hq))]
  · have e := ZMod.natCast_mod x q
    rw [e,ite_eq_left rfl,char_eq hq r (b:=x^2) (by rw [Nat.cast_pow,e,Nat.cast_pow]),mul_comm]
  · intro a ha he
    have hne : (x:ZMod q)≠(a:ZMod q) := by
      intro e
      have hh := congrArg ZMod.val e
      rw [ZMod.val_natCast,ZMod.val_cast_of_lt (mem_range.mp ha)] at hh
      exact he hh.symm
    rw [ite_eq_right hne,mul_zero]
end
end Tail24

namespace Tail24
open Finset ComplexConjugate
open scoped Classical
noncomputable section

lemma wave_short {x : ℝ} (hx : |x| ≤ 3/4) : |x| ≤ ‖wave x-1‖ := by
  by_cases h : |x| ≤ 1/2
  · exact le_trans (by linarith [abs_nonneg x]) (wave_low h)
  rcases le_total 0 x with he|he
  · rw [abs_of_nonneg he] at *
    have h1 : |x-1| ≤ 1/2 := by rw [abs_le];constructor <;> linarith
    have e : wave (x-1)=wave x := by
      have h2 : wave (-1)=1 := (wave_int _).mpr ⟨-1,by norm_num⟩
      rw [sub_eq_add_neg,wave_add,h2,mul_one]
    have hl := wave_low h1
    rw [e] at hl
    linarith [neg_le_abs (x-1)]
  · rw [abs_of_nonpos he] at *
    have h1 : |x+1| ≤ 1/2 := by rw [abs_le];constructor <;> linarith
    have e : wave (x+1)=wave x := by
      have h2 : wave 1=1 := (wave_int _).mpr ⟨1,by norm_num⟩
      rw [wave_add,h2,mul_one]
    have hl := wave_low h1
    rw [e] at hl
    linarith [le_abs_self (x+1)]

def phase (b c : ℝ) (l x : ℕ) := wave (b*((l:ℝ)+x)^2+c*((l:ℝ)+x))
def vel (b c : ℝ) (l x : ℕ) := b*(2*((l:ℝ)+x)+1)+c
def quadSum (l N : ℕ) (b c : ℝ) := ∑ x ∈ range N, phase b c l x

lemma phase_step (b c : ℝ) (l x : ℕ) :
    phase b c l (x+1)-phase b c l x =
      phase b c l x * (wave (vel b c l x)-1) := by
  rw [mul_sub,mul_one,phase,phase,← wave_add,vel]
  congr 2
  push_cast
  ring

lemma quad_triv (l N : ℕ) (b c : ℝ) : ‖quadSum l N b c‖ ≤ N := by
  unfold quadSum
  simpa [phase] using norm_sum_le (range N) (phase b c l)

lemma quad_abel {l N : ℕ} {b c d : ℝ} (hd : 0<d)
    (hv : ∀ x ≤ N, d ≤ |vel b c l x| ∧ |vel b c l x| ≤ 3/4) :
    ‖quadSum l N b c‖ ≤ 2/d + N*(16*|b|/d^2) := by
  let w (x : ℕ) := wave (vel b c l x)-1
  let F (x : ℕ) := phase b c l x / w x
  let E (x : ℕ) := phase b c l (x+1)*((w x-w (x+1))/(w x*w (x+1)))
  have lo (x : ℕ) (hx : x ≤ N) : d ≤ ‖w x‖ := (hv x hx).1.trans (wave_short (hv x hx).2)
  have nz (x : ℕ) (hx : x ≤ N) : w x ≠ 0 := norm_pos_iff.mp (hd.trans_le (lo x hx))
  have ident (x : ℕ) (hx : x ∈ range N) :
      phase b c l x = (F (x+1)-F x)-E x := by
    have h0 := nz x (mem_range.mp hx).le
    have h1 := nz (x+1) (mem_range.mp hx)
    have he : phase b c l (x+1)-phase b c l x=phase b c l x*w x := phase_step _ _ _ _
    dsimp only [F,E]
    field_simp
    linear_combination -w (x+1)*he
  have fb (x : ℕ) (hx : x ≤ N) : ‖F x‖ ≤ 1/d := by
    rw [show F x=phase b c l x/w x from rfl,norm_div,phase,wave_norm]
    exact one_div_le_one_div_of_le hd (lo x hx)
  have eb (x : ℕ) (hx : x ∈ range N) : ‖E x‖ ≤ 16*|b|/d^2 := by
    dsimp only [E]
    rw [norm_mul,phase,wave_norm,one_mul,norm_div,norm_mul]
    refine div_le_div₀ (by positivity) ?_ (by positivity)
      (show d^2 ≤ ‖w x‖*‖w (x+1)‖ by
        rw [sq]
        exact mul_le_mul (lo x (mem_range.mp hx).le) (lo (x+1) (mem_range.mp hx)) hd.le (norm_nonneg _))
    dsimp only [w]
    rw [sub_sub_sub_cancel_right]
    apply (wave_diff _ _).trans
    rw [show vel b c l x-vel b c l (x+1) = -(2*b) by unfold vel;push_cast;ring,abs_neg,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact le_of_eq (by ring)
  unfold quadSum
  rw [sum_congr rfl ident,sum_sub_distrib,sum_range_sub]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · apply (norm_sub_le _ _).trans
    apply le_trans (add_le_add (fb N le_rfl) (fb 0 (Nat.zero_le N)))
    exact le_of_eq (by ring)
  · apply (norm_sum_le _ _).trans
    simpa using sum_le_sum eb
end
end Tail24
namespace Tail24
open Finset ComplexConjugate
open scoped Classical
noncomputable section

lemma drift {l N B q : ℕ} {b : ℝ} (hB : 0<B) (hl : l+N ≤ B) (hq : 0<q)
    (hb : |b| *(16*B*q) ≤ 1) {x : ℕ} (hx : x ≤ N) :
    |b*(2*((l:ℝ)+x)+1)| ≤ 1/(4*q:ℝ) := by
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*((l:ℝ)+x)+1),le_div_iff₀ (by positivity)]
  apply le_trans _ hb
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have he : 2*((l:ℝ)+x)+1 ≤ 4*(B:ℝ) := by exact_mod_cast (by omega : 2*(l+x)+1 ≤ 4*B)
  apply le_trans (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 4*(q:ℝ)))
  exact le_of_eq (by ring)

lemma off_axis {l N B q : ℕ} {b c : ℝ} (hB : 0<B) (hl : l+N ≤ B) (hq : 0<q)
    (hb : |b| *(16*B*q) ≤ 1) (hc : 1/(q:ℝ) ≤ |c|) (hc' : |c| ≤ 1/2) :
    ‖quadSum l N b c‖ ≤ 8/|c| := by
  have hq' : (1:ℝ)≤q := by exact_mod_cast hq
  have hc0 : 0 < |c| := lt_of_lt_of_le (by positivity) hc
  have huv (x : ℕ) (hx : x ≤ N) :
      |c|/2 ≤ |vel b c l x| ∧ |vel b c l x| ≤ 3/4 := by
    have h := drift hB hl hq hb hx
    have hh : 1/(4*q:ℝ) ≤ |c|/4 := by convert div_le_div_of_nonneg_right hc (by norm_num : (0:ℝ)≤4) using 1;ring
    unfold vel
    rw [add_comm]
    constructor
    · have h1 := abs_add_le (c+b*(2*((l:ℝ)+x)+1)) (-(b*(2*((l:ℝ)+x)+1)))
      rw [add_neg_cancel_right,abs_neg] at h1
      linarith
    · linarith [abs_add_le c (b*(2*((l:ℝ)+x)+1))]
  apply (quad_abel (by positivity) huv).trans
  have he : 16*(N:ℝ)*|b| ≤ |c| := by
    apply le_trans _ hc
    rw [le_div_iff₀ (by positivity)]
    have ht : (N:ℝ) ≤ B := by exact_mod_cast (by omega : N≤B)
    apply le_trans _ hb
    nlinarith only [mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ |b| *q)]
  field_simp
  linarith
end
end Tail24
namespace Tail24
open Finset ComplexConjugate
open scoped Classical
noncomputable section

lemma central {L N B q : ℕ} {b : ℝ} (hL : 0<L) (hl : L+N ≤ B) (hq : 0<q)
    (hb : |b| *(16*B*q) ≤ 1) :
    ‖quadSum L N b 0‖*(|b| *L^2) ≤ 18*(B:ℝ) := by
  have hB : 0<B := by omega
  have hBN : (N:ℝ) ≤ B := by exact_mod_cast (by omega : N≤B)
  have hBL : (L:ℝ) ≤ B := by exact_mod_cast (by omega : L≤B)
  by_cases h : b=0
  · simp [h]
  have hp := abs_pos.mpr h
  have hv (x : ℕ) (hx : x≤N) :
      |b| *L ≤ |vel b 0 L x| ∧ |vel b 0 L x| ≤ 3/4 := by
    rw [vel,add_zero]
    constructor
    · rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*((L:ℝ)+x)+1)]
      gcongr
      linarith [Nat.cast_nonneg (α:=ℝ) x]
    · apply (drift hB hl hq hb hx).trans
      rw [div_le_iff₀ (by positivity)]
      linarith [show (1:ℝ)≤q by exact_mod_cast hq]
  apply le_trans (mul_le_mul_of_nonneg_right (quad_abel (by positivity) hv) (by positivity))
  calc
    _ = 2*(L:ℝ)+16*N := by field_simp
    _ ≤ _ := by linarith

def adjust (q k : ℕ) : ℝ := if 2*k ≤ q then (k:ℝ)/q else (k:ℝ)/q-1

lemma adjust_eq (q k x : ℕ) : wave (adjust q k*x) = charAt q k x := by
  unfold adjust charAt
  split
  · rfl
  · rw [sub_mul,one_mul,sub_eq_add_neg,wave_add,← wave_conj,wave_nat,map_one,mul_one]

lemma adjust_size {q k : ℕ} (hk : 0<k) (hle : k<q) :
    1/(q:ℝ) ≤ |adjust q k| ∧ |adjust q k| ≤ 1/2 ∧
    8/|adjust q k| ≤ 8*(q:ℝ)*((k:ℝ)⁻¹+((q-k:ℕ):ℝ)⁻¹) := by
  have hq : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  have hp : (0:ℝ)<k := by exact_mod_cast hk
  have ht : (0:ℝ)<q-k := by exact_mod_cast (by omega : (0:ℤ)<(q:ℤ)-k)
  rw [Nat.cast_sub hle.le,adjust]
  split
  next h =>
    rw [abs_of_pos (by positivity : (0:ℝ)<k/q)]
    have h1 : (1:ℝ)≤k := by exact_mod_cast hk
    have h2 : 2*(k:ℝ)≤q := by exact_mod_cast h
    refine ⟨div_le_div_of_nonneg_right h1 hq.le,(div_le_iff₀ hq).mpr (by linarith),?_⟩
    rw [mul_add]
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    exact le_of_eq (by field_simp)
  next h =>
    rw [show (k:ℝ)/q-1 = -(((q:ℝ)-k)/q) by field_simp;ring,abs_neg,abs_of_pos (by positivity)]
    have h1 : (1:ℝ)≤q-k := by
      have : (k:ℝ)+1≤q := by exact_mod_cast hle
      linarith
    have h2 : (q:ℝ)<2*k := by exact_mod_cast (not_le.mp h)
    refine ⟨div_le_div_of_nonneg_right h1 hq.le,(div_le_iff₀ hq).mpr (by linarith),?_⟩
    rw [mul_add,add_comm]
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    exact le_of_eq (by field_simp)
end
end Tail24

namespace Tail24
open Finset ComplexConjugate
open scoped Classical
noncomputable section

def harm (q : ℕ) := ∑ k ∈ range q, (k:ℝ)⁻¹

lemma harm_nn (q : ℕ) : 0 ≤ harm q := by unfold harm;positivity

lemma shifted_phase (l x q k : ℕ) (b : ℝ) :
    phase b (adjust q k) l x = wave (b*((l:ℝ)+x)^2)*charAt q k (l+x) := by
  rw [phase,wave_add,← adjust_eq,Nat.cast_add]

lemma quad_expand {q : ℕ} (hq : 0<q) (r l N : ℕ) (b : ℝ) :
    (q:ℂ)*quadSum l N ((r:ℝ)/q+b) 0 =
      ∑ k ∈ range q, gauss q r k * quadSum l N b (adjust q k) := by
  unfold quadSum
  simp_rw [mul_sum]
  rw [sum_comm (s:=range q)]
  apply sum_congr rfl
  intro x _
  simp_rw [shifted_phase,mul_left_comm (gauss q r _) (wave _),← mul_sum,square_expand hq]
  rw [phase,zero_mul,add_zero,add_mul,wave_add,charAt]
  push_cast
  ring

lemma harm_flip (q : ℕ) :
    ∑ k ∈ Ico 1 q, ((q-k:ℕ):ℝ)⁻¹ = ∑ k ∈ Ico 1 q, (k:ℝ)⁻¹ := by
  refine sum_bij (fun k _ => q-k) ?_ ?_ ?_ (by intros;rfl)
  · intro a ha
    rw [mem_Ico] at *
    omega
  · intro a ha b hb he
    rw [mem_Ico] at ha hb
    omega
  · intro a ha
    rw [mem_Ico] at ha
    exact ⟨q-a,mem_Ico.mpr (by omega),by omega⟩

lemma expansion_bound {l N B q r : ℕ} {b : ℝ} (hB : 0<B) (hl : l+N ≤ B) (hq : 0<q)
    (hc : r.Coprime q) (hb : |b| * (16*B*q) ≤ 1) :
    (q:ℝ)*‖quadSum l N ((r:ℝ)/q+b) 0‖^2 ≤
      4*‖quadSum l N b 0‖^2 + 1024*(q:ℝ)^2*harm q^2 := by
  have hg (k : ℕ) : ‖gauss q r k‖ ≤ Real.sqrt (2*q:ℝ) :=
    Real.le_sqrt_of_sq_le (gauss_sq hq hc k)
  have hs : ∑ k ∈ range q, ‖quadSum l N b (adjust q k)‖ ≤
      ‖quadSum l N b 0‖+16*q*harm q := by
    rw [← sum_range_add_sum_Ico _ (show 1≤q from hq),sum_range_one,show adjust q 0=0 by simp [adjust]]
    apply add_le_add le_rfl
    have h (k : ℕ) (hk : k ∈ Ico 1 q) :
        ‖quadSum l N b (adjust q k)‖ ≤ 8*(q:ℝ)*((k:ℝ)⁻¹+((q-k:ℕ):ℝ)⁻¹) := by
      obtain ⟨h1,h2,h3⟩ := adjust_size (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
      exact (off_axis hB hl hq hb h1 h2).trans h3
    apply le_trans (sum_le_sum h)
    rw [← mul_sum,sum_add_distrib,harm_flip,harm,← sum_range_add_sum_Ico _ (show 1≤q from hq),
      sum_range_one,Nat.cast_zero,inv_zero,zero_add]
    exact le_of_eq (by ring)
  have ht : (q:ℝ)*‖quadSum l N ((r:ℝ)/q+b) 0‖ ≤
      Real.sqrt (2*q:ℝ)*(‖quadSum l N b 0‖+16*q*harm q) := by
    conv => lhs; lhs; rw [← Complex.norm_natCast q]
    rw [← norm_mul,quad_expand hq]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _))
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hg _) (norm_nonneg _)
  have hh := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at hh
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<q)
  nlinarith only [hh,mul_nonneg (Nat.cast_nonneg (α:=ℝ) q)
    (sq_nonneg (‖quadSum l N b 0‖-16*q*harm q))]
end
end Tail24
namespace Tail24
open Finset ComplexConjugate
open scoped Classical
noncomputable section

lemma cross_aux {B q H u v X Y : ℝ} (hb : 0<B) (hq : 0<q) (hB : q≤16*B)
    (hh : 1≤H) (hu : 0≤u) (hu' : u≤B) (hv : 0≤v) (hv' : v≤B)
    (hx : q*X^2 ≤ 4*u^2+1024*q^2*H^2)
    (hy : q*Y^2 ≤ 4*v^2+1024*q^2*H^2) :
    X^2*Y^2 ≤ 16*(u^2*B^2/q^2)+300000000*B^2*H^4 := by
  have h0 : 0 ≤ H := by linarith
  have hv2 := pow_le_pow_left₀ hv hv' 2
  have hu2 := pow_le_pow_left₀ hu hu' 2
  have hq2 := pow_le_pow_left₀ hq.le hB 2
  have h2 : H^2 ≤ H^4 := pow_le_pow_right₀ hh (by decide)
  have hxu : u^2*H^2 ≤ B^2*H^4 := mul_le_mul hu2 h2 (sq_nonneg _) (sq_nonneg _)
  have hxv : v^2*H^2 ≤ B^2*H^4 := mul_le_mul hv2 h2 (sq_nonneg _) (sq_nonneg _)
  have hxq : q^2*H^4 ≤ (16*B)^2*H^4 := mul_le_mul_of_nonneg_right hq2 (by positivity)
  have he := mul_le_mul hx hy (by positivity) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < q^2 by positivity)
  rw [mul_add,mul_left_comm (q^2) 16,mul_div_cancel₀ _ (by positivity)]
  nlinarith only [he,mul_le_mul_of_nonneg_left hv2 (sq_nonneg u),
    mul_le_mul_of_nonneg_left hxu (sq_nonneg q),mul_le_mul_of_nonneg_left hxv (sq_nonneg q),
    mul_le_mul_of_nonneg_left hxq (sq_nonneg q),show 0 ≤ q^2*B^2*H^4 by positivity]
end
end Tail24

namespace Tail24
open Finset
open scoped Classical
noncomputable section

lemma arc_pair {A L B q r : ℕ} {b : ℝ} (hL : 0<L) (hA : 1≤A) (hB : B=A*L)
    (hq : 0<q) (hQ : q≤16*B) (hc : r.Coprime q) (hb : |b| * (16*B*q) ≤ 1) :
    ‖quadSum L (B-L) ((r:ℝ)/q+b) 0‖^2 * ‖quadSum 0 L ((r:ℝ)/q+b) 0‖^2 ≤
      16*(1+72*(A:ℝ)^2)^2 * B^4 / ((q:ℝ)^2*(1+|b| * (4*B^2))^2) +
      300000000*(B:ℝ)^2*(1+harm (16*B))^4 := by
  have hbl : L≤B := by rw [hB]; exact Nat.le_mul_of_pos_left _ hA
  have hbp : 0<B := by omega
  have hp := harm_nn (16*B)
  have hh : harm q ≤ 1+harm (16*B) := by
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    exact sum_le_sum_of_subset_of_nonneg (range_mono hQ) (by intros; positivity)
  have hlin : (L:ℝ)≤B := by exact_mod_cast hbl
  have hl' := (quad_triv L (B-L) b 0).trans (show ((B-L:ℕ):ℝ)≤ B by exact_mod_cast Nat.sub_le B L)
  have h1 : ‖quadSum L (B-L) b 0‖*(1+|b| * (4*B^2)) ≤ (1+72*(A:ℝ)^2)*B := by
    have e := central (N:=B-L) hL (by omega : L+(B-L)≤B) hq hb
    have hbr : (B:ℝ)=A*L := by exact_mod_cast hB
    rw [mul_add,mul_one,add_mul,one_mul]
    apply add_le_add hl'
    calc
      _ = 4*(A:ℝ)^2*(‖quadSum L (B-L) b 0‖*(|b| * L^2)) := by rw [hbr]; ring
      _ ≤ 4*(A:ℝ)^2*(18*B) := by gcongr
      _ = _ := by ring

  have base (l N : ℕ) (hl : l+N≤B) :
      (q:ℝ)*‖quadSum l N ((r:ℝ)/q+b) 0‖^2 ≤
        4*‖quadSum l N b 0‖^2 + 1024*(q:ℝ)^2*(1+harm (16*B))^2 := by
    apply (expansion_bound hbp hl hq hc hb).trans
    have hh0 := harm_nn q
    gcongr
  apply (cross_aux (by exact_mod_cast hbp : (0:ℝ)<B) (by exact_mod_cast hq : (0:ℝ)<q)
    (by exact_mod_cast hQ) (by linarith : (1:ℝ) ≤ 1+harm (16*B))
    (norm_nonneg _) hl' (norm_nonneg _) ((quad_triv 0 L b 0).trans hlin)
    (base L (B-L) (by omega)) (base 0 L (by omega))).trans
  refine add_le_add ?_ le_rfl
  rw [le_div_iff₀ (by positivity)]
  have hz := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 2)
    (by positivity : (0:ℝ)≤16*B^2)
  convert hz using 1
  · field_simp
  · ring
end
end Tail24

namespace Tail24
open Finset
open scoped Classical
noncomputable section

def zetaC (e : ℝ) : ℝ := ∑' n : ℕ, ((n:ℝ)^e)⁻¹

lemma zeta_pos {e : ℝ} (he : 1<e) : 0 < zetaC e :=
  (Real.summable_nat_rpow_inv.mpr he).tsum_pos (fun _ => by positivity) 1 (by norm_num)

lemma zeta_sum {e : ℝ} (he : 1<e) (s : Finset ℕ) :
    ∑ n ∈ s, ((n:ℝ)^e)⁻¹ ≤ zetaC e :=
  (Real.summable_nat_rpow_inv.mpr he).sum_le_tsum s (by intros;positivity)

lemma shift_sum {e : ℝ} (he : 1<e) (s : Finset ℕ) (x : ℝ) :
    ∑ n ∈ s, ((1+|(n:ℝ)-x|)^e)⁻¹ ≤ 2*zetaC e := by
  let F (n : ℕ) := ⌊|(n:ℝ)-x|⌋₊+1
  have hpos (n : ℕ) : 0 < (F n:ℝ) := by unfold F;positivity
  have hle (n : ℕ) : (F n:ℝ) ≤ 1+|(n:ℝ)-x| := by
    unfold F
    push_cast
    linarith [Nat.floor_le (abs_nonneg ((n:ℝ)-x))]
  have key (t : Finset ℕ) (h : Set.InjOn F ↑t) :
      ∑ n ∈ t, ((1+|(n:ℝ)-x|)^e)⁻¹ ≤ zetaC e := by
    apply le_trans _ (zeta_sum he (t.image F))
    rw [sum_image h]
    apply sum_le_sum
    intro n _
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by have := hpos n;positivity)
      (Real.rpow_le_rpow (hpos n).le (hle n) (by linarith))
  have inj (a b : ℕ) (hab : F a=F b) :
      |(a:ℝ)-x| < |(b:ℝ)-x|+1 ∧ |(b:ℝ)-x| < |(a:ℝ)-x|+1 := by
    unfold F at hab
    have h := Nat.succ.inj hab
    have h1 := Nat.lt_floor_add_one |(a:ℝ)-x|
    have h2 := Nat.floor_le (abs_nonneg ((a:ℝ)-x))
    rw [h] at h1 h2
    constructor <;> linarith [Nat.lt_floor_add_one |(b:ℝ)-x|,Nat.floor_le (abs_nonneg ((b:ℝ)-x))]
  have near (a b : ℕ) (h : (a:ℝ)<b+1) : a ≤ b := by exact_mod_cast (Nat.lt_succ_iff.mp (by exact_mod_cast h : a<b+1))
  rw [← sum_filter_add_sum_filter_not s (fun n : ℕ => x≤n),two_mul]
  apply add_le_add <;> apply key
  · intro a ha b hb heq
    obtain ⟨h1,h2⟩ := inj a b heq
    rw [abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp ha).2),abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp hb).2)] at h1 h2
    exact Nat.le_antisymm (near _ _ (by linarith)) (near _ _ (by linarith))
  · intro a ha b hb heq
    obtain ⟨h1,h2⟩ := inj a b heq
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge (mem_filter.mp ha).2)),
      abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge (mem_filter.mp hb).2))] at h1 h2
    exact Nat.le_antisymm (near _ _ (by linarith)) (near _ _ (by linarith))

lemma harm_le {Q : ℕ} {a : ℝ} (ha : 0<a) :
    harm Q ≤ (Q:ℝ)^a * zetaC (1+a) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (zeta_sum (show 1<1+a by linarith) (range Q)) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  rcases k.eq_zero_or_pos with rfl|hp
  · simp
    positivity
  have hp' : (0:ℝ)<k := by positivity
  rw [Real.rpow_add hp',Real.rpow_one]
  calc
    _ = (k:ℝ)^a*((k:ℝ)*(k:ℝ)^a)⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp'.le
      (by exact_mod_cast (mem_range.mp hk).le) ha.le) (by positivity)
end
end Tail24

namespace Tail24
open Finset
open scoped Classical
noncomputable section

def loss (h : ℕ) (θ : ℝ) := ‖wave (θ*h)-1‖^2

lemma loss_le (h : ℕ) (θ : ℝ) : loss h θ ≤ 4 := by
  have h1 := norm_sub_le (wave (θ*h)) 1
  rw [wave_norm,norm_one] at h1
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (by norm_num)

lemma loss_shift {q K N h : ℕ} {b : ℝ} (_hN : 0<N) (hq : 0<q) (hK : 0<K)
    (hd : ∀ q : ℕ, 0<q → q≤K → q ∣ h) (hh : h*K ≤ N) (r : ℕ) :
    loss h ((r:ℝ)/q+b) ≤
      64*((q:ℝ)*(1+|b| * N)/K)^((1:ℝ)/20) := by
  have hq' : (1:ℝ)≤q := by exact_mod_cast hq
  have hK' : (0:ℝ)<K := by positivity
  let x := (q:ℝ)*(1+|b| * N)/K
  by_cases hx : 1 ≤ x
  · apply (loss_le _ _).trans
    change (4:ℝ)≤64*x^((1:ℝ)/20)
    linarith [Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/20)]
  have hqk : q≤K := by
    have hu := (div_lt_iff₀ hK').mp (lt_of_not_ge hx)
    have hl : (q:ℝ)≤K := by nlinarith [show 0≤(q:ℝ) * |b| * N by positivity]
    exact_mod_cast hl
  have h0 : 0≤x := by unfold x;positivity
  have he : |b*(h:ℝ)| ≤ x := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) h)]
    apply (le_div_iff₀ hK').mpr
    have hhn : (h:ℝ)*K ≤ N := by exact_mod_cast hh
    nlinarith only [mul_le_mul_of_nonneg_left hhn (abs_nonneg b),hq',
      mul_le_mul_of_nonneg_right hq' (by positivity : (0:ℝ)≤|b| * N)]
  have hw : wave (((r:ℝ)/q+b)*h)=wave (b*h) := by
    obtain ⟨u,hu⟩ := hd q hq hqk
    rw [add_mul,wave_add,show (r:ℝ)/q*h=((r*u:ℕ):ℝ) by rw [hu];push_cast;field_simp,wave_nat,one_mul]
  rw [loss,hw]
  apply (pow_le_pow_left₀ (norm_nonneg _) (wave_lip _) 2).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one h0 (le_of_not_ge hx)
    (by norm_num : (1:ℝ)/20≤1)) (by norm_num : (0:ℝ)≤64))
  nlinarith [abs_nonneg (b*(h:ℝ))]

lemma approx {N Q k : ℕ} (hN : 0<N) (hQ : 0<Q) (hk : k<N) :
    ∃ q ∈ Icc 1 Q, ∃ r ∈ range (q+1), r.Coprime q ∧
      |(k:ℝ)/N-(r:ℝ)/q| * (Q*q:ℝ) ≤ 1 := by
  obtain ⟨z,hz,hq⟩ := Real.exists_rat_abs_sub_le_and_den_le ((k:ℝ)/N) hQ
  have h := z.den_pos
  have hd : (0:ℝ)<z.den := by positivity
  have hq' : (1:ℝ)≤Q := by exact_mod_cast hQ
  rw [Rat.cast_def] at hz
  have h1 : |(k:ℝ)/N-z.num/z.den| * z.den < 1 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hz hd.le)
    field_simp
    linarith
  conv at h1 => lhs; rhs; rw [← abs_of_pos hd]
  rw [← abs_mul,sub_mul,div_mul_cancel₀ _ hd.ne',abs_lt] at h1
  have hu : (k:ℝ)/N ≤ 1 := (div_le_one (by positivity : (0:ℝ)<N)).mpr (by exact_mod_cast hk.le)
  have hn : (-1:ℝ) < z.num := by linarith [show 0≤(k:ℝ)/N*z.den by positivity]
  have hh : (z.num:ℝ)<z.den+1 := by linarith [mul_le_mul_of_nonneg_right hu hd.le]
  have hn' : (0:ℤ)≤z.num := by
    have : (-1:ℤ)<z.num := by exact_mod_cast hn
    omega
  have hh' : z.num<(z.den:ℤ)+1 := by exact_mod_cast hh
  refine ⟨z.den,mem_Icc.mpr ⟨h,hq⟩,z.num.natAbs,mem_range.mpr (by omega),z.reduced,?_⟩
  have he : (z.num.natAbs:ℝ)=z.num := by
    simpa only [Int.cast_natCast] using congrArg (fun a : ℤ => (a:ℝ)) (Int.natAbs_of_nonneg hn')
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_right hz (by positivity))
  field_simp
  linarith
end
end Tail24

namespace Tail24
open Finset
open scoped Classical
noncomputable section

def f0 (a : ℕ) := a^4+(a+6)^2
def Hsum (P : ℕ) (θ : ℝ) := ∑ a ∈ range P, wave (θ*(2*f0 a:ℕ))

lemma dbl_hits {q P : ℕ} (hq : 0<q) (hQ : q≤P^10) (a : ℕ) :
    (((range P).filter (fun b : ℕ => (↑(2*f0 b:ℕ):ZMod q)=↑(2*f0 a:ℕ))).card:ℝ) *
      (q:ℝ)^((1:ℝ)/10) ≤ 32*P := by
  let m := q / q.gcd 2
  have he : m * q.gcd 2 = q := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have h2 : q.gcd 2 ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
  have hm : 0 < m := by nlinarith
  have hle : m ≤ q := Nat.div_le_self _ _
  have inc : (range P).filter (fun b : ℕ => (↑(2*f0 b:ℕ):ZMod q)=↑(2*f0 a:ℕ)) ⊆
      hits P m (head (a:ZMod m)) := by
    intro b hb
    obtain ⟨hx,hy⟩ := mem_filter.mp hb
    have ht := (ZMod.natCast_eq_natCast_iff _ _ _).mp hy
    have hh : f0 b ≡ f0 a [MOD m] := Nat.ModEq.cancel_left_div_gcd hq ht
    refine mem_filter.mpr ⟨hx,?_⟩
    have ha := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh
    unfold f0 at ha
    unfold head
    push_cast at ha
    exact ha
  have hv : (q:ℝ)^((1:ℝ)/10) ≤ 2*(m:ℝ)^((1:ℝ)/10) := by
    have h : (q:ℝ) ≤ 2*m := by exact_mod_cast (by nlinarith : q≤2*m)
    apply (Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ)≤1/10)).trans
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (1:ℝ)/10 ≤ 1)
  apply le_trans (mul_le_mul (Nat.cast_le.mpr (card_le_card inc)) hv (by positivity) (by positivity))
  linarith [hits_bound hm (hle.trans hQ) (head (a:ZMod m))]

lemma f0_bound {P a : ℕ} (hp : 6≤P) (ha : a<P) : 2*f0 a ≤ 10*P^4 := by
  have ht : (a+6)^2 ≤ (2*P)^2 := Nat.pow_le_pow_left (by omega) _
  have hq : P^2 ≤ P^4 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold f0
  nlinarith [Nat.pow_le_pow_left ha.le 4]

lemma head_near {P : ℕ} (hp : 6≤P) (θ b : ℝ) (hb : |b| * (16*P^6) ≤ 1) :
    ‖Hsum P (θ+b)‖ ≤ ‖Hsum P θ‖+5 := by
  have ht := norm_add_le (Hsum P θ) (Hsum P (θ+b)-Hsum P θ)
  rw [add_sub_cancel] at ht
  apply ht.trans
  refine add_le_add le_rfl ?_
  unfold Hsum
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hu (a : ℕ) (ha : a ∈ range P) :
      ‖wave ((θ+b)*(2*f0 a:ℕ))-wave (θ*(2*f0 a:ℕ))‖ ≤ 8 * |b| * (10*P^4) := by
    apply (wave_diff _ _).trans
    rw [add_mul,add_sub_cancel_left,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (2*f0 a)),← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast f0_bound hp (mem_range.mp ha)) (by positivity)
  apply (sum_le_sum hu).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  have hh : (P:ℝ)^5 ≤ (P:ℝ)^6 := by exact_mod_cast Nat.pow_le_pow_right (by omega : 0<P) (by decide : 5≤6)
  nlinarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg b),hb]

lemma head_energy {q P : ℕ} (hq : 0<q) (hQ : q≤P^10) :
    (∑ r ∈ range q, ‖Hsum P ((r:ℝ)/q)‖^2)*(q:ℝ)^((1:ℝ)/10) ≤ 32*q*(P:ℝ)^2 := by
  have h := parse_plain hq (range P) (fun a => 2*f0 a)
  change (∑ r ∈ range q, ‖Hsum P ((r:ℝ)/q)‖^2) = _ at h
  rw [h,mul_assoc,sum_mul]
  have hh := sum_le_sum (s:=range P) (fun a _ => dbl_hits hq hQ a)
  apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma pad_aux {q P : ℕ} (hq : 0<q) (hQ : q≤P^10) (hp : 1≤P) (g : ℕ → ℝ)
    (hg : g q=g 0) (hg' : (∑ i ∈ range q, g i^2)*(q:ℝ)^((1:ℝ)/10) ≤ 32*q*(P:ℝ)^2) :
    (∑ r ∈ range (q+1), (g r+5)^2)*(q:ℝ)^((1:ℝ)/10) ≤ 256*q*(P:ℝ)^2 := by
  let f (r : ℕ) := (g r+5)^2
  have h0 : f q=f 0 := by unfold f;rw [hg]
  have hq' : (q:ℝ)^((1:ℝ)/10) ≤ P := by
    apply le_trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hQ : (q:ℝ) ≤ (P:ℝ)^10)
      (by norm_num : (0:ℝ)≤1/10))
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have h1 : f 0 ≤ ∑ r ∈ range q, f r := single_le_sum (f:=f) (fun i _ => sq_nonneg (g i+5)) (mem_range.mpr hq)
  have h2 : ∑ r ∈ range q, f r ≤ ∑ r ∈ range q, (2*g r^2+50) := by
    apply sum_le_sum
    intro r _
    unfold f
    linarith only [sq_nonneg (g r-5)]
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at h2
  change (∑ r ∈ range (q+1), f r)*_ ≤ _
  rw [sum_range_succ,h0]
  have hh : (q:ℝ)^((1:ℝ)/10) ≤ (P:ℝ)^2 := hq'.trans (by
    nlinarith [show (1:ℝ)≤P by exact_mod_cast hp])
  have hs := add_le_add h2 (h1.trans h2)
  linarith only [mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ)≤(q:ℝ)^((1:ℝ)/10)),
    hg',mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) q),
    show 0 ≤ (q:ℝ)*P^2 by positivity]

lemma padded_energy {q P : ℕ} (hq : 0<q) (hQ : q≤P^10) (hp : 1≤P) :
    (∑ r ∈ range (q+1), (‖Hsum P ((r:ℝ)/q)‖+5)^2)*(q:ℝ)^((1:ℝ)/10) ≤ 256*q*(P:ℝ)^2 := by
  apply pad_aux hq hQ hp (fun r => ‖Hsum P ((r:ℝ)/q)‖) _ (head_energy hq hQ)
  have he : Hsum P 1=Hsum P 0 := by simp only [Hsum,one_mul,zero_mul,wave_nat,wave_zero]
  simp only [Nat.cast_zero,zero_div,div_self (by positivity : (q:ℝ)≠0),he]
end
end Tail24

namespace Tail24
open Finset
open scoped Classical
noncomputable section

def amp (P q r : ℕ) := (‖Hsum P ((r:ℝ)/q)‖+5)^2
def kernel (x : ℝ) := (x^((39:ℝ)/20))⁻¹
def mass (P N q r k : ℕ) :=
  amp P q r * kernel q * kernel (1+|(k:ℝ)-(r:ℝ)/q*N|)

lemma mass_nn (P N q r k : ℕ) : 0 ≤ mass P N q r k := by
  unfold mass amp kernel
  positivity

lemma denom_mass {P q : ℕ} (hq : 0<q) (hQ : q≤P^10) (hp : 1≤P) :
    ∑ r ∈ range (q+1), amp P q r * kernel q ≤
      256*(P:ℝ)^2*((q:ℝ)^((21:ℝ)/20))⁻¹ := by
  have hq' : (0:ℝ)<q := by positivity
  rw [← sum_mul,kernel,← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  have hb : (∑ r ∈ range (q+1), amp P q r)*(q:ℝ)^((1:ℝ)/10) ≤ 256*q*(P:ℝ)^2 :=
    padded_energy hq hQ hp
  have he := mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ)≤(q:ℝ)^((19:ℝ)/20))
  rw [mul_assoc,← Real.rpow_add hq',show (1:ℝ)/10+19/20=21/20 by norm_num] at he
  apply he.trans
  rw [show (39:ℝ)/20=1+19/20 by norm_num,Real.rpow_add hq',Real.rpow_one]
  exact le_of_eq (by ring)

def zBudget := 512*zetaC (39/20)*zetaC (21/20)

lemma mass_bound {P Q : ℕ} (hQ : Q≤P^10) (hp : 1≤P) (N : ℕ) :
    ∑ k ∈ range N, ∑ q ∈ Icc 1 Q, ∑ r ∈ range (q+1), mass P N q r k ≤ zBudget*P^2 := by
  have h1 := zeta_pos (by norm_num : (1:ℝ)<39/20)
  have h2 := zeta_pos (by norm_num : (1:ℝ)<21/20)
  have row (q : ℕ) (hq : q ∈ Icc 1 Q) :
      ∑ k ∈ range N, ∑ r ∈ range (q+1), mass P N q r k ≤
        2*zetaC (39/20)*(256*(P:ℝ)^2)*((q:ℝ)^((21:ℝ)/20))⁻¹ := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hq
    rw [sum_comm,mul_assoc (2*zetaC _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (denom_mass hl (hu.trans hQ) hp) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro r _
    unfold mass
    rw [← mul_sum,mul_comm (2*zetaC _)]
    exact mul_le_mul_of_nonneg_left (shift_sum (by norm_num : (1:ℝ)<39/20) (range N) ((r:ℝ)/q*N))
      (by unfold amp kernel;positivity)
  rw [sum_comm]
  apply (sum_le_sum row).trans
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (zeta_sum (by norm_num : (1:ℝ)<21/20) (Icc 1 Q)) (by positivity))
  unfold zBudget
  exact le_of_eq (by ring)

lemma kernel_fold {x : ℝ} (hx : 0<x) : x^((1:ℝ)/20)/x^2 = kernel x := by
  rw [kernel,← Real.rpow_neg hx.le,show -((39:ℝ)/20)=1/20-(2:ℕ) by norm_num,Real.rpow_sub hx,
    Real.rpow_natCast]

lemma reshuffle {D J T q K : ℝ} (hJ : 0<J) (hq : 0<q) (hK : 0<K) :
    (64*(q*J/K)^((1:ℝ)/20))*T*(D/(q^2*J^2)) =
      (64*D/K^((1:ℝ)/20))*(T*kernel q*kernel J) := by
  rw [Real.div_rpow (by positivity) hK.le,Real.mul_rpow hq.le hJ.le,
    ← kernel_fold hq,← kernel_fold hJ]
  ring
end
end Tail24
namespace Tail24
open Finset
open scoped Classical
noncomputable section

def energy (P L B h : ℕ) (θ : ℝ) :=
  loss h θ * ‖Hsum P θ‖^2 *
   (‖quadSum L (B-L) θ 0‖^2 * ‖quadSum 0 L θ 0‖^2)

def fee (B : ℕ) := 300000000*(B:ℝ)^2*(1+harm (16*B))^4
def peak (A B : ℕ) := 16*(1+72*(A:ℝ)^2)^2 * B^4

lemma nonneg_fee (B : ℕ) : 0≤fee B := by unfold fee;positivity

lemma split_energy {x t u v w y z : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : x≤4) (h2 : x≤w) (h3 : t≤y) (h4 : z≤u+v) :
    x*t*z ≤ w*y*u+4*t*v := by
  apply (mul_le_mul_of_nonneg_left h4 (mul_nonneg hx ht)).trans
  rw [mul_add]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (mul_le_mul h2 h3 ht (hx.trans h2)) hu
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 ht) hv

lemma energy_point {P L B A N K h k : ℕ} (hp : 6≤P) (hl : L=P^6) (hA : 1≤A)
    (hB : B=A*L) (hN : N=4*B^2) (hK : 0<K)
    (hd : ∀ q : ℕ, 0<q → q≤K → q ∣ h) (hh : h*K ≤ N) (hk : k<N) :
    energy P L B h ((k:ℝ)/N) ≤
      64*peak A B/(K:ℝ)^((1:ℝ)/20)*
        (∑ q ∈ Icc 1 (16*B), ∑ r ∈ range (q+1), mass P N q r k) +
       4*‖Hsum P ((k:ℝ)/N)‖^2*fee B := by
  have hL : 0<L := by rw [hl];positivity
  have hbl : L≤B := by rw [hB];exact Nat.le_mul_of_pos_left _ hA
  have hb' : 0<B := hL.trans_le hbl
  have hn : 0<N := by rw [hN];positivity
  obtain ⟨q,hq,r,hr,hc,hb⟩ := approx hn (by positivity : 0<16*B) hk
  obtain ⟨hq1,hq2⟩ := mem_Icc.mp hq
  let b := (k:ℝ)/N-(r:ℝ)/q
  have he : (k:ℝ)/N=(r:ℝ)/q+b := by unfold b;ring
  have hq0 : 0<q := hq1
  have hv : |b| * (16*B*q) ≤ 1 := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hb
  have hw : |b| * (16*P^6) ≤ 1 := by
    apply le_trans _ hv
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg b)
    exact_mod_cast (by rw [← hl];nlinarith : 16*P^6≤16*B*q)
  have hsum : mass P N q r k ≤ ∑ i ∈ Icc 1 (16*B), ∑ j ∈ range (i+1), mass P N i j k := by
    apply le_trans _ (single_le_sum (f:=fun i => ∑ j ∈ range (i+1), mass P N i j k)
      (fun i _ => sum_nonneg (fun j _ => mass_nn _ _ _ _ _)) hq)
    exact single_le_sum (f:=fun j => mass P N q j k) (fun j _ => mass_nn P N q j k) hr

  have hs : |(k:ℝ)-(r:ℝ)/q*N|=|b| * N := by
    have hid : (k:ℝ)-(r:ℝ)/q*N=b*N := by
      unfold b
      rw [sub_mul,div_mul_cancel₀ _ (by positivity)]
    rw [hid,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N)]
  have hs' : |b| * (4*B^2:ℝ)=|b| * N := by rw [hN];push_cast;rfl
  have ht := arc_pair hL hA hB hq0 hq2 hc hv
  rw [hs'] at ht
  have h1 := split_energy (u:=peak A B / ((q:ℝ)^2*(1+|b| * N)^2)) (by unfold loss; positivity : 0 ≤ loss h ((r:ℝ)/q+b))
    (sq_nonneg _) (by unfold peak;positivity) (nonneg_fee B)
    (loss_le h _) (loss_shift hn hq0 hK hd hh r (b:=b))
    (pow_le_pow_left₀ (norm_nonneg _) (head_near hp ((r:ℝ)/q) b hw) 2) ht
  rw [reshuffle (J:=1+|b| * N) (q:=q) (K:=K) (by positivity) (by positivity) (by positivity)] at h1
  unfold energy
  rw [he]
  apply h1.trans
  refine add_le_add ?_ le_rfl
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by unfold peak;positivity))
  rw [mass,hs]
  exact le_rfl
end
end Tail24

namespace Tail24
open Finset ComplexConjugate
open scoped Classical
noncomputable section

abbrev Trip := ℕ × ℕ × ℕ
def domain (P L B : ℕ) := range P ×ˢ range (B-L) ×ˢ range L
def score (L : ℕ) (t : Trip) := 2*f0 t.1 + (L+t.2.1)^2 + t.2.2^2

def countR (P L B N x : ℕ) := ((domain P L B).filter
    (fun t : Trip => (score L t:ZMod N)=(x:ZMod N))).card

def specR (P L B N k : ℕ) := ∑ t ∈ domain P L B, charAt N k (score L t)

lemma specR_eq (P L B N k : ℕ) :
    specR P L B N k = Hsum P ((k:ℝ)/N)*quadSum L (B-L) ((k:ℝ)/N) 0*quadSum 0 L ((k:ℝ)/N) 0 := by
  unfold Hsum quadSum specR domain
  rw [sum_product, mul_assoc, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [sum_product,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [score,char_add]
  simp only [phase,charAt,Nat.cast_add,Nat.cast_pow,Nat.cast_zero,zero_add,zero_mul,add_zero]
  ring

lemma specR_inv {N : ℕ} (hN : 0<N) (P L B x : ℕ) :
    ∑ k ∈ range N, conj (specR P L B N k) * charAt N x k =
      (N:ℂ)*(countR P L B N x:ℂ) := by
  simp only [specR,map_sum,sum_mul]
  rw [sum_comm,mul_comm]
  have e (t : Trip) :
      ∑ k ∈ range N, conj (charAt N k (score L t)) * charAt N x k =
        if (score L t:ZMod N)=(x:ZMod N) then (N:ℂ) else 0 := by
    simp_rw [mul_comm (conj _),char_symm N x _,char_orth hN]
    simp [eq_comm]
  simp_rw [e]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

lemma full_head {P N : ℕ} (hp : 6≤P) (hN : 10*P^4<N) :
    ∑ k ∈ range N, ‖Hsum P ((k:ℝ)/N)‖^2 = (N:ℝ)*P := by
  have h := parse_plain (by omega : 0<N) (range P) (fun a => 2*f0 a)
  change (∑ k ∈ range N, ‖Hsum P ((k:ℝ)/N)‖^2) = _ at h
  rw [h]
  have hi : StrictMono (fun a => 2*f0 a) := by
    intro a b h
    unfold f0
    dsimp only
    gcongr
  have he (a : ℕ) (ha : a ∈ range P) :
      (range P).filter (fun b : ℕ => (↑(2*f0 b:ℕ):ZMod N)=↑(2*f0 a:ℕ))={a} := by
    ext b
    simp only [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hb,hb'⟩
      have ht := congrArg ZMod.val hb'
      rw [ZMod.val_cast_of_lt ((f0_bound hp (mem_range.mp hb)).trans_lt hN),
        ZMod.val_cast_of_lt ((f0_bound hp (mem_range.mp ha)).trans_lt hN)] at ht
      exact hi.injective ht
    · rintro rfl
      exact ⟨ha,rfl⟩
  congr 1
  apply Eq.trans (b:=∑ _a ∈ range P, (1:ℝ))
  · apply sum_congr rfl
    intro a ha
    rw [he a ha,card_singleton,Nat.cast_one]
  · simp
end
end Tail24
namespace Tail24
open Finset ComplexConjugate
open scoped Classical
noncomputable section

def diffR (P L B N h x : ℕ) := (countR P L B N (x+h):ℝ)-countR P L B N x

lemma trans_parse {N : ℕ} (hn : 0<N) (P L B h : ℕ) :
    (N:ℝ)*(∑ x ∈ range N, (diffR P L B N h x)^2) =
    ∑ k ∈ range N, energy P L B h ((k:ℝ)/N) := by
  let w (k : ℕ) := conj (specR P L B N k)*(charAt N k h-1)
  have inv (x : ℕ) : ∑ k ∈ range N, w k*charAt N x k =
      (N:ℂ)*(diffR P L B N h x:ℂ) := by
    rw [diffR,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_natCast,mul_sub,
      ← specR_inv hn,← specR_inv hn,← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    unfold w
    rw [char_symm N (x+h),char_symm N x,char_add]
    ring
  have modw (k : ℕ) : ‖w k‖^2 = energy P L B h ((k:ℝ)/N) := by
    unfold w
    rw [energy,loss,norm_mul,RCLike.norm_conj,specR_eq,norm_mul,norm_mul,charAt]
    ring
  have hu := parse_full hn w
  simp_rw [inv,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,modw,← mul_sum] at hu
  apply mul_left_cancel₀ (by positivity : (N:ℝ)≠0)
  rw [← mul_assoc,← sq]
  exact hu

lemma spectral {P L B A N K h : ℕ} (hp : 6≤P) (hl : L=P^6) (hA : 1≤A)
    (hB : B=A*L) (hN : N=4*B^2) (hK : 0<K) (hQ : 16*B≤P^10) (hn : 10*P^4<N)
    (hd : ∀ q : ℕ, 0<q → q≤K → q ∣ h) (hh : h*K ≤ N) :
    (N:ℝ)*(∑ x ∈ range N, (diffR P L B N h x)^2) ≤
      64*peak A B/(K:ℝ)^((1:ℝ)/20)*(zBudget*P^2) + 4*(N*P:ℝ)*fee B := by
  rw [trans_parse (by omega)]
  apply (sum_le_sum (fun k hk => energy_point hp hl hA hB hN hK hd hh (mem_range.mp hk))).trans
  rw [sum_add_distrib,← mul_sum,← sum_mul,← mul_sum,full_head hp hn]
  exact add_le_add (mul_le_mul_of_nonneg_left (mass_bound hQ (by omega) N) (by unfold peak; positivity)) le_rfl
end
end Tail24

namespace Tail24
open Finset
open scoped Classical
noncomputable section

def tailC := (1+zetaC (1+1/80))^4
def budget (A : ℕ) := 64*(1+72*(A:ℝ)^2)^2*zBudget + 300000000*tailC

lemma small_harm {P Q K : ℕ} (hp : 1≤P) (hQ : Q≤P^10) (hk : K≤P) :
    (1+harm Q)^4*(K:ℝ)^((1:ℝ)/20) ≤ tailC*P := by
  have h1 : (1:ℝ)≤P := by exact_mod_cast hp
  have h2 : (0:ℝ)<P := by linarith
  have hz := zeta_pos (by norm_num : (1:ℝ)<1+1/80)
  have hv : (Q:ℝ)^((1:ℝ)/80) ≤ (P:ℝ)^((1:ℝ)/8) := by
    apply le_trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hQ : (Q:ℝ) ≤ (P:ℝ)^10)
      (by norm_num : (0:ℝ)≤1/80))
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have hd : 1+harm Q ≤ (1+zetaC (1+1/80))*(P:ℝ)^((1:ℝ)/8) := by
    rw [add_mul,one_mul,mul_comm (zetaC _)]
    exact add_le_add (Real.one_le_rpow h1 (by norm_num))
      ((harm_le (by norm_num : (0:ℝ)<1/80)).trans (mul_le_mul_of_nonneg_right hv hz.le))
  have hh := harm_nn Q
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hd 4)
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hk : (K:ℝ)≤P) (by norm_num : (0:ℝ)≤1/20))
    (by positivity) (by positivity))
  rw [mul_pow,mul_assoc,← Real.rpow_mul_natCast h2.le,← Real.rpow_add h2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1:ℝ)/8*(4:ℕ)+1/20≤1)

lemma variance {P L B A N K h : ℕ} (hp : 6≤P) (hl : L=P^6) (hA : 1≤A)
    (hB : B=A*L) (hN : N=4*B^2) (hK : 0<K) (hQ : 16*B≤P^10) (hn : 10*P^4<N)
    (hk : K≤P) (hd : ∀ q : ℕ, 0<q → q≤K → q ∣ h) (hh : h*K ≤ N) :
    ∑ x ∈ range N, (diffR P L B N h x)^2 ≤
      budget A / (K:ℝ)^((1:ℝ)/20) * N * P^2 := by
  have hn' : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  apply le_of_mul_le_mul_left _ hn'
  apply (spectral hp hl hA hB hN hK hQ hn hd hh).trans
  have hnp : (N:ℝ)=4*B^2 := by exact_mod_cast hN
  have hr : 0 < (K:ℝ)^((1:ℝ)/20) := by positivity
  have ht := small_harm (by omega : 1≤P) hQ hk
  apply le_of_mul_le_mul_right _ hr
  unfold fee peak budget
  rw [hnp]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ)≤(B:ℝ)^4)]
end
end Tail24

namespace Tail24
open Finset
open scoped Classical
noncomputable section

abbrev Residues (m : ℕ) := ZMod m × ZMod m × ZMod m

def rotate {m : ℕ} (t : Residues m) : Residues m := (t.1,t.2.1+t.2.2,t.2.2-t.2.1)
def colors (m n : ℕ) [NeZero m] := (loc (n:ZMod m)).image rotate

lemma color_eq {m n : ℕ} [NeZero m] {t : Residues m} (ht : t ∈ colors m n) :
    2*head t.1 + t.2.1^2 + t.2.2^2 = 2*n := by
  obtain ⟨⟨a,z,w⟩,h,rfl⟩ := mem_image.mp ht
  have he : head a+z^2+w^2=n := (mem_filter.mp h).2
  dsimp only [rotate]
  linear_combination 2*he

lemma two_fiber {m : ℕ} [NeZero m] (z w : ZMod m)
    (h1 : 2*z=2*w) (h2 : (2*z.val)/m=(2*w.val)/m) : z=w := by
  have he : ((↑(2*z.val:ℕ):ZMod m))=↑(2*w.val:ℕ) := by simpa using h1
  have h := congrArg ZMod.val he
  rw [ZMod.val_natCast,ZMod.val_natCast] at h
  apply ZMod.val_injective
  have hx := Nat.mod_add_div (2*z.val) m
  have hy := Nat.mod_add_div (2*w.val) m
  rw [h,h2] at hx
  omega

lemma color_count (m n : ℕ) [NeZero m] :
    (loc (n:ZMod m)).card ≤ (colors m n).card*2 := by
  rw [← card_range 2,← card_product]
  refine card_le_card_of_injOn (fun t => (rotate t,(2*t.2.1.val)/m)) ?_ ?_
  · intro t ht
    exact mem_product.mpr ⟨mem_image_of_mem _ ht,mem_range.mpr
      ((Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr (by have := t.2.1.val_lt;omega))⟩
  · rintro ⟨a,z,w⟩ _ ⟨a',z',w'⟩ _ he
    simp only [Prod.mk.injEq,rotate] at he
    have hz : z=z' := two_fiber z z' (by linear_combination he.1.2.1-he.1.2.2) he.2
    have hw : w=w' := by linear_combination he.1.2.1-hz
    exact Prod.ext he.1.1 (Prod.ext hz hw)

def window (P L B m N n J : ℕ) := ((range J) ×ˢ domain P L B).filter
  (fun t => (score L t.2:ZMod N)=↑(2*n+t.1*m:ℕ))

lemma window_card (P L B m N n J : ℕ) :
    (window P L B m N n J).card =
      ∑ j ∈ range J, countR P L B N (2*n+j*m) := by
  unfold countR
  rw [← card_sigma]
  refine card_bij (fun t _ => ⟨t.1,t.2⟩) ?_ ?_ ?_
  · intro t ht
    obtain ⟨h1,h2⟩ := mem_filter.mp ht
    exact mem_sigma.mpr ⟨(mem_product.mp h1).1,mem_filter.mpr ⟨(mem_product.mp h1).2,h2⟩⟩
  · rintro ⟨x,u⟩ _ ⟨y,v⟩ _ h
    simpa using h
  · rintro ⟨j,t⟩ h
    obtain ⟨hj,ht⟩ := mem_sigma.mp h
    exact ⟨(j,t),mem_filter.mpr ⟨mem_product.mpr ⟨hj,(mem_filter.mp ht).1⟩,(mem_filter.mp ht).2⟩,rfl⟩

def tile {m : ℕ} (r : ZMod m) (k : ℕ) := r.val+k*m

lemma tile_lt {m : ℕ} [NeZero m] {k T : ℕ} (r : ZMod m) (h : k<T) :
    tile r k < T*m := by
  have he := Nat.mul_le_mul_right m (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at he
  unfold tile
  have := r.val_lt
  omega

lemma tile_inj {m : ℕ} [NeZero m] (r : ZMod m) : Function.Injective (tile r) := by
  intro a b h
  exact Nat.eq_of_mul_eq_mul_right (NeZero.pos m) (Nat.add_left_cancel h)

@[simp] lemma tile_mod {m : ℕ} [NeZero m] (r : ZMod m) (k : ℕ) :
    (tile r k : ZMod m)=r := by simp [tile]

def label (m L : ℕ) (t : ℕ × Trip) : Residues m := (t.2.1,↑(L+t.2.2.1:ℕ),t.2.2.2)

lemma score_mod {m n L : ℕ} [NeZero m] (t : Trip)
    (h : label m L (0,t) ∈ colors m n) : (score L t:ZMod m)=↑(2*n:ℕ) := by
  have he := color_eq h
  unfold label head at he
  unfold score f0
  push_cast at he ⊢
  exact he
end
end Tail24

namespace Tail24
open Finset
open scoped Classical
noncomputable section

def root (n a v : ℕ) := Nat.sqrt (2*n-(2*f0 a+v^2))

def raiseU {m : ℕ} (r : ZMod m) (n a v i : ℕ) :=
  root n a v+1 + tile (r-(↑(root n a v+1:ℕ):ZMod m)) i

lemma raise_label {m : ℕ} [NeZero m] (r : ZMod m) (n a v i : ℕ) :
    (raiseU r n a v i:ZMod m)=r := by
  rw [raiseU,Nat.cast_add,tile_mod,add_sub_cancel]

lemma root_bound {P L B m n T a v i : ℕ} [NeZero m] (r : ZMod m)
    (hp : 6≤P) (hL : 10*P^4 ≤ L^2) (hn : 2*L^2≤n) (hn' : 8*n≤B^2)
    (hT : 4*T*m≤B) (ha : a<P) (hv : v<L) (hi : i<T) :
    L ≤ raiseU r n a v i ∧ raiseU r n a v i < B ∧
      2*n ≤ 2*f0 a+(raiseU r n a v i)^2+v^2 ∧
      2*f0 a+(raiseU r n a v i)^2+v^2 < 2*n+4*B*T*m := by
  let d := root n a v
  let u := raiseU r n a v i
  have hv' := Nat.pow_le_pow_left hv.le 2
  have hf := (f0_bound hp ha).trans hL
  have hl : L^2≤2*n-(2*f0 a+v^2) := by omega
  have hh : d^2 ≤ 2*n-(2*f0 a+v^2) := Nat.sqrt_le' _
  have hs : 2*n-(2*f0 a+v^2) < (d+1)^2 := Nat.lt_succ_sqrt' _
  have hd := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp (hl.trans_lt hs)
  have ht := tile_lt (r-(↑(d+1:ℕ):ZMod m)) hi
  have hu : d+1≤u := Nat.le_add_right _ _
  have hu' : u≤d+T*m := by
    change d+1+tile (r-(↑(d+1:ℕ):ZMod m)) i ≤ _
    omega
  have hhs : 2*f0 a+d^2+v^2 ≤ 2*n := by omega
  have hdt : 2*d ≤ B := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (by linarith only [hn',show d^2≤2*n by omega])
  have hub : u < B := by linarith only [hdt,hu',hT,hu]
  refine ⟨(show L ≤ u by omega),hub,?_,?_⟩
  · have := Nat.pow_le_pow_left hu 2
    change 2*n≤2*f0 a+u^2+v^2
    omega
  · have hm := NeZero.pos m
    have ht' : 0<B*T*m := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hm
    have hsub : (u:ℤ)-d ≤ (T:ℤ)*m := sub_le_iff_le_add.mpr (by exact_mod_cast (show u≤T*m+d by omega))
    have hsum : (u:ℤ)+d≤2*B := by exact_mod_cast (by omega : u+d≤2*B)
    have hs' : u^2 ≤ d^2+2*B*T*m := by
      have hmul := mul_le_mul hsub hsum (by positivity) (by positivity)
      zify
      nlinarith only [hmul]
    change 2*f0 a+u^2+v^2 < 2*n+4*B*T*m
    linarith only [hhs,ht',hs']

def cube (P L m T : ℕ) := range (P/m) ×ˢ range (L/m) ×ˢ range T

def place {m : ℕ} (r : Residues m) (L n : ℕ) (t : Trip) : Trip :=
  let a := tile r.1 t.1
  let v := tile r.2.2 t.2.1
  (a,raiseU r.2.1 n a v t.2.2-L,v)

lemma cube_size {P L B m n T N : ℕ} [NeZero m] (r : Residues m) (hr : r ∈ colors m n)
    (hp : 6≤P) (hL : 10*P^4 ≤ L^2) (hn : 2*L^2≤n) (hn' : 8*n≤B^2) (hT : 4*T*m≤B) :
    (cube P L m T).card ≤ ((window P L B m N n (4*B*T)).filter
      (fun t => label m L t = r)).card := by
  let pos (t : Trip) := place r L n t
  let send (t : Trip) := ((score L (pos t)-2*n)/m,pos t)
  have ok (t : Trip) (ht : t ∈ cube P L m T) :
      pos t ∈ domain P L B ∧ label m L (0,pos t) = r ∧
      2*n ≤ score L (pos t) ∧ score L (pos t) < 2*n+4*B*T*m ∧
      L+(pos t).2.1=raiseU r.2.1 n (pos t).1 (pos t).2.2 t.2.2 := by
    let a := tile r.1 t.1
    let v := tile r.2.2 t.2.1
    let u := raiseU r.2.1 n a v t.2.2
    obtain ⟨hx,hy⟩ := mem_product.mp ht
    obtain ⟨hy,hz⟩ := mem_product.mp hy
    have ha : a<P := (tile_lt _ (mem_range.mp hx)).trans_le (Nat.div_mul_le_self _ _)
    have hv : v<L := (tile_lt _ (mem_range.mp hy)).trans_le (Nat.div_mul_le_self _ _)
    obtain ⟨h1,h2,h3,h4⟩ := root_bound r.2.1 hp hL hn hn' hT ha hv (mem_range.mp hz)
    change L ≤ u at h1
    change u < B at h2
    have he := Nat.add_sub_of_le h1
    refine ⟨mem_product.mpr ⟨mem_range.mpr ha,mem_product.mpr
      ⟨mem_range.mpr (show u-L<B-L by omega),mem_range.mpr hv⟩⟩,?_,?_,?_,he⟩
    · change ((a:ZMod m),↑(L+(u-L):ℕ),(v:ZMod m))=r
      rw [he]
      dsimp only [u,a,v]
      rw [raise_label,tile_mod,tile_mod]
    · change 2*f0 a+(L+(u-L))^2+v^2 ≥ 2*n
      rw [he];exact h3
    · change 2*f0 a+(L+(u-L))^2+v^2 < _
      rw [he];exact h4
  apply card_le_card_of_injOn send
  · intro t ht
    obtain ⟨ha,hb,hc,hd,_⟩ := ok t ht
    have hmod := score_mod (pos t) (by rw [hb];exact hr : label m L (0,pos t) ∈ colors m n)
    have he : m ∣ score L (pos t)-2*n := (ZMod.natCast_eq_zero_iff _ _).mp
      (by rw [Nat.cast_sub hc,hmod,sub_self])
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr
      ((Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr (by omega)),ha⟩,?_⟩,hb⟩
    change (score L (pos t):ZMod N)=↑(2*n+(score L (pos t)-2*n)/m*m:ℕ)
    rw [Nat.div_mul_cancel he,Nat.add_sub_of_le hc]
  · intro t ht s hs h
    have he : pos t=pos s := congrArg Prod.snd h
    have ha : t.1=s.1 := tile_inj r.1 (congrArg Prod.fst he)
    have hb : t.2.1=s.2.1 := tile_inj r.2.2 (congrArg (fun X => X.2.2) he)
    have hx := (ok t ht).2.2.2.2
    rw [he,(ok s hs).2.2.2.2] at hx
    unfold raiseU at hx
    have hi : s.2.2=t.2.2 := tile_inj _ (Nat.add_left_cancel hx)
    exact Prod.ext ha (Prod.ext hb hi.symm)
end
end Tail24

namespace Tail24
open Finset
open scoped Classical
noncomputable section

lemma close_of_count {P L B N n : ℕ} {δ : ℝ} (hp : 6≤P) (hl : 10*P^4≤L^2)
    (hL : L≤B) (hN : N=4*B^2) (hn' : 8*n≤B^2) (hL' : (L:ℝ) ≤ δ*Real.sqrt n)
    (h : 0<countR P L B N (2*n)) : Diag δ n := by
  obtain ⟨⟨a,i,v⟩,ht⟩ := card_pos.mp h
  obtain ⟨hdom,he⟩ := mem_filter.mp ht
  obtain ⟨ha,hiv⟩ := mem_product.mp hdom
  obtain ⟨hi,hv⟩ := mem_product.mp hiv
  have ha' : a<P := mem_range.mp ha
  have hi' : i<B-L := mem_range.mp hi
  have hv' : v<L := mem_range.mp hv
  let u := L+i
  have hu : u<B := by unfold u;omega
  have hvb : v<B := by omega
  have hx : 2*f0 a+u^2+v^2<N := by
    have h1 := (f0_bound hp ha').trans (hl.trans (Nat.pow_le_pow_left hL 2))
    have h2 := Nat.pow_lt_pow_left hu (by decide : 2≠0)
    have h3 := Nat.pow_lt_pow_left hvb (by decide : 2≠0)
    omega
  have he' : 2*f0 a+u^2+v^2=2*n := by
    change (↑(2*f0 a+u^2+v^2:ℕ):ZMod N)=↑(2*n:ℕ) at he
    have e := congrArg ZMod.val he
    rw [ZMod.val_cast_of_lt hx,ZMod.val_cast_of_lt (by omega : 2*n<N)] at e
    exact e
  have mod2 (x : ℕ) : x^2 % 2=x % 2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h]
  let z := (u-v)/2
  have eu : u=2*z+v := by
    unfold z
    have huv : v≤u := by unfold u;omega
    have := mod2 u
    have := mod2 v
    omega
  refine ⟨a,z,z+v,?_,by omega,?_⟩
  · rw [eu] at he'
    unfold f0 at he'
    nlinarith only [he']
  · rw [Nat.cast_add,add_sub_cancel_left]
    exact le_trans (by exact_mod_cast hv'.le) hL'

lemma sqrt_gate {A L n : ℕ} {δ : ℝ} (hδ : 0<δ) (hA : 1 ≤ δ^2*A) (hn : A*L^2≤n) :
    (L:ℝ) ≤ δ * Real.sqrt n := by
  have hh : (A:ℝ)*L^2 ≤ n := by exact_mod_cast hn
  have hv : (L:ℝ)^2 ≤ (δ*Real.sqrt n)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (sq_nonneg δ))
    linarith only [mul_le_mul_of_nonneg_right hA (sq_nonneg (L:ℝ))]
  exact le_of_sq_le_sq hv (by positivity)
end
end Tail24

namespace Tail24
open Finset
open scoped Classical
noncomputable section

lemma floor_lower {m x : ℕ} [NeZero m] (h : m≤x) : x≤2*(x/m)*m := by
  have hm := NeZero.pos m
  have ht := Nat.lt_div_mul_add (a:=x) hm
  have he : 1≤x/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa)
  linarith only [ht,Nat.mul_le_mul_right m he]

lemma count_many {P L B m n N : ℕ} [NeZero m]
    (hp : 6≤P) (hL : 10*P^4 ≤ L^2) (hn : 2*L^2≤n) (hn' : 8*n≤B^2)
    (hT : 4*m≤B) (hm : m≤P) (hl : m≤L) :
    (loc (n:ZMod m)).card*(P*L) ≤ 8*m^2*(window P L B m N n (4*B)).card := by
  have hw : (colors m n).card * (cube P L m 1).card ≤ (window P L B m N n (4*B*1)).card :=
    many_fibers _ _ (label m L) _ (fun r hr =>
      cube_size r hr hp hL hn hn' (by simpa using hT))
  simp only [mul_one,cube,card_product,card_range] at hw
  apply le_trans (Nat.mul_le_mul (color_count m n) (Nat.mul_le_mul (floor_lower hm) (floor_lower hl)))
  apply le_trans _ (Nat.mul_le_mul_left _ hw)
  exact le_of_eq (by ring)

lemma window_lower {P L B m n N A : ℕ} [NeZero m] {c : ℝ} (_hc : 0≤c)
    (hp : 6≤P) (hL : 10*P^4 ≤ L^2) (hn : 2*L^2≤n) (hn' : 8*n≤B^2)
    (hT : 4*m≤B) (hm : m≤P) (hl : m≤L) (hB : B=A*L)
    (hsol : c * (m:ℝ)^2 ≤ ((loc (n:ZMod m)).card:ℝ)) :
    (4*(B:ℝ))*(c*P) ≤ 32*A * ∑ j ∈ range (4*B), (countR P L B N (2*n+j*m):ℝ) := by
  rw [← Nat.cast_sum,← window_card]
  have h1 : ((loc (n:ZMod m)).card:ℝ)*(P*L:ℝ) ≤ 8*(m:ℝ)^2*(window P L B m N n (4*B)).card := by
    exact_mod_cast count_many (N:=N) hp hL hn hn' hT hm hl
  have hv := (mul_le_mul_of_nonneg_right hsol (by positivity : 0≤(P:ℝ)*L)).trans h1
  have hbr : (B:ℝ)=A*L := by exact_mod_cast hB
  rw [hbr]
  apply le_of_mul_le_mul_left _ (show 0<(m:ℝ)^2 by have := NeZero.pos m;positivity)
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) A)]

lemma local_charge {P L B m n N A : ℕ} [NeZero m] {c : ℝ} (hc : 0≤c)
    (hp : 6≤P) (hL : 10*P^4 ≤ L^2) (hn : 2*L^2≤n) (hn' : 8*n≤B^2)
    (hT : 4*m≤B) (hm : m≤P) (hl : m≤L) (hB : B=A*L)
    (hsol : c * (m:ℝ)^2 ≤ ((loc (n:ZMod m)).card:ℝ))
    (hzero : countR P L B N (2*n)=0) :
    4*(B:ℝ)*(c*P)^2 ≤ (32*(A:ℝ))^2 * ∑ j ∈ range (4*B), diffR P L B N (j*m) (2*n)^2 := by
  have hb : 0<B := by have := NeZero.pos m;omega
  have h0 := window_lower (N:=N) hc hp hL hn hn' hT hm hl hB hsol
  have ht := pow_le_pow_left₀ (by positivity) h0 2
  rw [mul_pow (4*(B:ℝ)),mul_pow (32*(A:ℝ))] at ht
  have hs := sq_sum_le_card_mul_sum_sq (s:=range (4*B))
    (f:=fun j => (countR P L B N (2*n+j*m):ℝ))
  rw [card_range,Nat.cast_mul,Nat.cast_ofNat] at hs
  simp only [diffR,hzero,Nat.cast_zero,sub_zero]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<4*B)
  apply le_trans _ (le_of_eq (mul_left_comm ((32*(A:ℝ))^2) (4*(B:ℝ)) _))
  rw [← mul_assoc,← sq]
  exact ht.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
end
end Tail24

namespace Tail24
open Finset
open scoped Classical
noncomputable section

lemma exceptions {P L B m N A K : ℕ} [NeZero m] {c : ℝ} (hc : 0≤c)
    (hp : 6≤P) (hL : 10*P^4 ≤ L^2) (hT : 4*m≤B) (hm : m≤P) (hl : m≤L)
    (hB : B=A*L) (hK : 0<K) (hN : N=4*B^2) (hA : 1≤A) (hP : L=P^6)
    (hQ : 16*B ≤ P^10) (hkm : K*m≤B) (hk : K≤P)
    (hmod : ∀ q : ℕ, 0<q → q≤K → q ∣ m)
    (s : Finset ℕ) (hs : ∀ n ∈ s, 2*L^2≤n ∧ 8*n≤B^2 ∧ countR P L B N (2*n)=0 ∧
      c*(m:ℝ)^2 ≤ ((loc (n:ZMod m)).card:ℝ)) :
    (s.card:ℝ)*c^2 ≤ (32*(A:ℝ))^2*(budget A/(K:ℝ)^((1:ℝ)/20))*N := by
  have hb : 0<B := by have := NeZero.pos m; omega
  have hlb : L≤B := by rw [hB]; exact Nat.le_mul_of_pos_left _ hA
  have hn : 10*P^4<N := by have := Nat.pow_le_pow_left hlb 2; nlinarith
  have point (n : ℕ) (h : n ∈ s) :
      4*(B:ℝ)*(c*P)^2 ≤ (32*(A:ℝ))^2 * ∑ j ∈ range (4*B), diffR P L B N (j*m) (2*n)^2 := by
    obtain ⟨h1,h2,h3,h4⟩ := hs n h
    exact local_charge hc hp hL h1 h2 hT hm hl hB h4 h3
  have row (j : ℕ) (hj : j ∈ range (4*B)) :
      ∑ n ∈ s, diffR P L B N (j*m) (2*n)^2 ≤ budget A/(K:ℝ)^((1:ℝ)/20)*N*P^2 := by
    have hd : ∀ q : ℕ, 0<q → q≤K → q ∣ j*m :=
      fun q hq h => dvd_mul_of_dvd_right (hmod q hq h) j
    have hh : j*m*K≤N := by
      rw [hN,show j*m*K=j*(K*m) by ring,show 4*B^2=4*B*B by ring]
      exact Nat.mul_le_mul (mem_range.mp hj).le hkm
    apply le_trans _ (variance hp hP hA hB hN hK hQ hn hk hd hh)
    apply sum_le_sum_of_injOn (fun n => 2*n)
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) h
    · intro x hx
      obtain ⟨n,hn',rfl⟩ := mem_image.mp hx
      have := (hs n hn').2.1
      apply mem_range.mpr
      omega
    · exact fun _ _ => le_rfl
    · exact fun _ _ _ => sq_nonneg _
  have ht := sum_le_sum point
  rw [sum_const,nsmul_eq_mul,← mul_sum,sum_comm] at ht
  have he := ht.trans (mul_le_mul_of_nonneg_left (sum_le_sum row) (sq_nonneg _))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at he
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<4*B*P^2)
  convert he using 1 <;> ring
end
end Tail24

namespace Tail24
open Finset
open scoped Classical
noncomputable section

lemma size_choice (A D : ℕ) (hA : 1≤A) (hd : 1≤D) :
    ∃ X0 : ℕ, 1≤X0 ∧ ∀ X : ℕ, X0≤X → ∃ P : ℕ, D≤P ∧
      8*X≤(A*P^6)^2 ∧ (A*P^6)^2≤32768*X := by
  refine ⟨(A*D^6)^2+1,by omega,?_⟩
  intro X hX
  have hex : ∃ p : ℕ, 8*X ≤ (A*p^6)^2 := by
    refine ⟨8*X,?_⟩
    have hx : 1 ≤ 8*X := by omega
    have h1 : 8*X ≤ (8*X)^6 := Nat.le_self_pow (by decide : 6≠0) _
    apply le_trans h1
    apply le_trans (Nat.le_mul_of_pos_left _ hA)
    exact Nat.le_self_pow (by decide) _
  let P := Nat.find hex
  have h : 8*X ≤ (A*P^6)^2 := Nat.find_spec hex
  have hgt : D<P := by
    by_contra! hle
    have he : (A*P^6)^2≤(A*D^6)^2 := by gcongr
    omega
  have hprev : (A*(P-1)^6)^2<8*X :=
    lt_of_not_ge (Nat.find_min hex (show P-1<P by omega))
  refine ⟨P,hgt.le,h,?_⟩
  calc
    _ ≤ (A*(2*(P-1))^6)^2 := by gcongr;omega
    _ = 4096*(A*(P-1)^6)^2 := by ring
    _ ≤ _ := by omega

lemma choose_K {η c : ℝ} (A : ℕ) (hc : 0<c) (hη : 0<η) :
    ∃ K : ℕ, 0<K ∧ (32*(A:ℝ))^2*(budget A/(K:ℝ)^((1:ℝ)/20)) ≤
      η/262144*(c/(K:ℝ)^((1:ℝ)/80))^2 := by
  let d := (32*(A:ℝ))^2*budget A
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (262144*d/(η*c^2)))
  have hk' : (0:ℝ)<k := (le_max_left _ _).trans_lt hk
  have kh := (div_lt_iff₀ (by positivity : (0:ℝ)<η*c^2)).mp ((le_max_right _ _).trans_lt hk)
  have hkNat : 0<k := by exact_mod_cast hk'
  refine ⟨k^80,by positivity,?_⟩
  rw [Nat.cast_pow,← Real.rpow_natCast_mul hk'.le,← Real.rpow_natCast_mul hk'.le,
    show (↑(80:ℕ):ℝ)*(1/20)=(↑(4:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    show (↑(80:ℕ):ℝ)*(1/80)=1 by norm_num,Real.rpow_one]
  have h1 : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by exact_mod_cast hk')
  have h2 : (k:ℝ)≤(k:ℝ)^2 := by nlinarith
  have he := kh.trans_le (mul_le_mul_of_nonneg_right h2 (by positivity))
  unfold d at he
  field_simp
  linarith only [he]
end
end Tail24

namespace Tail24
open Finset
open scoped Classical
noncomputable section

lemma short_range {A L X : ℕ} {η : ℝ} (hA : 2≤A) (_hη : 0<η)
    (ha : 65536 ≤ η*A) (hx : (A*L)^2 ≤ 32768*X) :
    ((A*L^2:ℕ):ℝ) ≤ η/2*X := by
  have ha' : (0:ℝ)<A := by positivity
  have hh : ((A:ℝ)*L)^2 ≤ 32768*X := by exact_mod_cast hx
  rw [Nat.cast_mul,Nat.cast_pow]
  apply le_of_mul_le_mul_left _ ha'
  linarith only [hh,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) X)]

lemma select_A {η δ : ℝ} (hη : 0<η) (hδ : 0<δ) :
    ∃ A : ℕ, 2≤A ∧ 65536≤η*A ∧ 1≤δ^2*A := by
  obtain ⟨A,hA⟩ := exists_nat_gt (max 2 (max (65536/η) (1/δ^2)))
  rw [max_lt_iff,max_lt_iff] at hA
  exact ⟨A,by exact_mod_cast hA.1.le,by linarith [(div_lt_iff₀ hη).mp hA.2.1],
    by linarith [(div_lt_iff₀ (by positivity : 0<δ^2)).mp hA.2.2]⟩

theorem complete_coverage : Cover := by
  intro δ η hδ hη
  obtain ⟨A,hA,ha,hd⟩ := select_A hη hδ
  obtain ⟨c,hc,hcommon⟩ := common_levels (by norm_num : (0:ℝ)<1/80)
  obtain ⟨K,hK,hk⟩ := choose_K A hc hη
  obtain ⟨m,hm,hmod,hmain⟩ := hcommon K hK
  let : NeZero m := hm
  let D := 6+16*A+K*m+4*m+K+m
  obtain ⟨X0,h0,hx⟩ := size_choice A D (by omega) (by unfold D;omega)
  refine ⟨X0,h0,?_⟩
  intro X hX
  obtain ⟨P,hP,hlo,hhi⟩ := hx X hX
  unfold D at hP
  let L := P^6
  let B := A*L
  let N := 4*B^2
  have hp : 6≤P := by omega
  have hpl : P≤L := Nat.le_self_pow (by decide : 6≠0) _
  have hlb : L≤B := Nat.le_mul_of_pos_left _ (by omega)
  have hb : 8*X ≤ B^2 := hlo
  have hl : 10*P^4 ≤ L^2 := by
    have hp8 : 10≤P^8 := by
      exact (show 10≤6^8 by decide).trans (Nat.pow_le_pow_left hp _)
    apply (Nat.mul_le_mul_right _ hp8).trans
    unfold L
    exact le_of_eq (by ring)
  have hq : 16*B≤P^10 := by
    have h4 : 16*A≤P^4 := (by omega : 16*A≤P).trans (Nat.le_self_pow (by decide : 4≠0) _)
    unfold B L
    rw [← mul_assoc,show P^10=P^4*P^6 by ring]
    exact Nat.mul_le_mul_right _ h4
  let C := c/(K:ℝ)^((1:ℝ)/80)
  have hC : 0<C := by unfold C;positivity
  let E := (Icc 1 X).filter (fun n => n % 24=23 ∧ ¬Diag δ n)
  let S := E.filter fun n => A*L^2≤n
  have good (n : ℕ) (hn : n ∈ S) :
      2*L^2≤n ∧ 8*n≤B^2 ∧ countR P L B N (2*n)=0 ∧
      C*(m:ℝ)^2 ≤ ((loc (n:ZMod m)).card:ℝ) := by
    obtain ⟨hn,ht⟩ := mem_filter.mp hn
    obtain ⟨hi,hz,hno⟩ := mem_filter.mp hn
    have hu := (mem_Icc.mp hi).2
    have hm' : 8*n≤B^2 := by omega
    refine ⟨(Nat.mul_le_mul_right _ hA).trans ht,hm',?_,hmain n hz⟩
    by_contra! h
    exact hno (close_of_count hp hl hlb rfl hm' (sqrt_gate hδ hd ht) (Nat.pos_of_ne_zero h))
  have hbound := exceptions hC.le hp hl (by omega : 4*m≤B) (by omega) (by omega)
    (show B=A*L from rfl) hK (show N=4*B^2 from rfl) (by omega) rfl hq
    (by omega) (by omega) hmod S good
  have hsmall : (S.card:ℝ) ≤ η/2*X := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hC)
    apply hbound.trans
    apply le_trans (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) N))
    have hn : (N:ℝ)≤131072*X := by
      have h : B^2≤32768*X := hhi
      exact_mod_cast (by unfold N;omega : N≤131072*X)
    change η/262144*C^2*N ≤ _
    apply le_trans (mul_le_mul_of_nonneg_left hn (by positivity : 0≤η/262144*C^2))
    exact le_of_eq (by ring)
  have sub : E ⊆ range (A*L^2) ∪ S := by
    intro n hn
    rcases lt_or_ge n (A*L^2) with h|h
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,h⟩)
  have hh := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at hh
  change (E.card:ℝ) ≤ η*X
  have hs : (E.card:ℝ)≤((A*L^2:ℕ):ℝ)+S.card := by exact_mod_cast hh
  linarith only [hs,hsmall,short_range (L:=L) hA hη ha hhi]

theorem result : Frozen := finish complete_coverage
end
end Tail24

theorem Conjectures.SunTwentyFour.TailGapDichotomyAndDiagonal : (by
  classical
  let A : ℕ → Prop := fun n =>
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧ IsSquare x ∧ IsSquare (x + 24 * y)
  exact
    A 47 ∧
    (∀ x y z w : ℕ,
      47 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 → z ≤ w → IsSquare x → IsSquare (x + 24 * y) →
      z + 3 ≤ w) ∧
    (∀ D : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ X0 : ℕ, 1 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
      c * (X : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => n % 24 = 23 ∧ A n ∧
          ∀ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 → z ≤ w →
            IsSquare x → IsSquare (x + 24 * y) → z + D < w)).card : ℝ)) ∧
    (∀ δ η : ℝ, 0 < δ → 0 < η → ∃ X0 : ℕ, 1 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
      (((Finset.Icc 1 X).filter (fun n => n % 24 = 23 ∧
        ¬ ∃ a z w : ℕ,
          n = a ^ 4 + (a + 6) ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧
          (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p ∣ a ^ 2 ∧ p ∣ (a + 6) ∧ p ∣ z ∧ p ∣ w)) ∧
          (w : ℝ) - (z : ℝ) ≤ δ * Real.sqrt (n : ℝ))).card : ℝ) ≤
        η * (X : ℝ))) := by
  exact Tail24.result
