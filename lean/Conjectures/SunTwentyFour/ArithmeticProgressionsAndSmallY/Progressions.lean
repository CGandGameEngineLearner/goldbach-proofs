import Mathlib

section
namespace Tail24
open Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

lemma int_dvd {m : ℕ} {z : ℤ} : (m:ℤ) ∣ z ↔ (z : ZMod m) = 0 := by
  simpa [Int.modEq_iff_dvd,eq_comm] using (ZMod.intCast_eq_intCast_iff 0 z m).symm

lemma quadratic_lift (A b c x₀ : ℤ) (h0 : (p:ℤ) ∣ c*x₀^2+b*x₀-A)
    (hu : (2*(c:(ZMod p))*x₀+b : (ZMod p)) ≠ 0) (j : ℕ) :
    ∃ x : ℤ, (p:ℤ)^(j+1) ∣ c*x^2+b*x-A ∧ (x:(ZMod p)) = x₀ := by
  induction j with
  | zero => exact ⟨x₀,by simpa using h0,rfl⟩
  | succ j ih =>
    obtain ⟨x,⟨e,he⟩,hx⟩ := ih
    let v : (ZMod p) := -(e:(ZMod p))/(2*(c:(ZMod p))*x₀+b)
    let u : ℤ := v.val
    have hv : (u:(ZMod p)) = v := by simp [u]
    have he' : (p:ℤ) ∣ e+u*(2*c*x+b) := by
      apply int_dvd.mpr
      push_cast
      rw [hv,hx]
      unfold v
      rw [div_mul_cancel₀ _ hu,← sub_eq_add_neg,sub_self]
    refine ⟨x+(p:ℤ)^(j+1)*u,?_,?_⟩
    · have hd : (p:ℤ) ∣ e+u*(2*c*x+b)+p^(j+1)*c*u^2 :=
        dvd_add he' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_pow_self _ (Nat.succ_ne_zero j)) _) _)
      rw [pow_succ (p:ℤ) (j+1)]
      convert mul_dvd_mul_left ((p:ℤ)^(j+1)) hd using 1
      linear_combination he
    · push_cast
      simp [hx]

lemma odd_root (hp : p ≠ 2) {A : ℤ} {x : (ZMod p)} (hx : x ≠ 0) (h : x^2=(A:(ZMod p))) (k : ℕ) :
    IsSquare (A:ZMod (p^(k+1))) := by
  have ht : (2:(ZMod p)) ≠ 0 := by
    have hq : Nat.Prime p := Fact.out
    have hn : ¬ p ∣ 2 := fun e => hp ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp e).symm
    simpa using (ZMod.natCast_eq_zero_iff _ _).not.mpr hn
  obtain ⟨u,hu,_⟩ := quadratic_lift (p:=p) A 0 1 (x.val:ℤ)
    (int_dvd.mpr (by simp [h])) (by simp [ht,hx]) k
  have he : ((p^(k+1):ℕ):ℤ) ∣ (u^2-A) := by simpa using hu
  have hh := int_dvd.mp he
  push_cast at hh
  exact ⟨(u : ZMod (p^(k+1))),by rw [← sq];exact (sub_eq_zero.mp hh).symm⟩

lemma binary_root {A : ℤ} (h : (A:ZMod 8)=1) (k : ℕ) :
    IsSquare (A:ZMod (2^(k+1))) := by
  have h1 : ((8:ℕ):ℤ) ∣ A-1 := int_dvd.mpr (by simp [h])
  obtain ⟨a,ha⟩ := h1
  obtain ⟨x,hx,_⟩ := quadratic_lift (p:=2) a 1 2 a
    (by norm_num) (by norm_num; rw [show (4:ZMod 2)=0 by decide];simp) k
  have he : ((2^(k+1):ℕ):ℤ) ∣ (1+4*x)^2-A := by
    push_cast
    norm_num at ha hx
    convert dvd_mul_of_dvd_right hx 8 using 1
    linear_combination -ha
  have hh := int_dvd.mp he
  push_cast at hh
  exact ⟨1+4*(x:ZMod (2^(k+1))),by rw [← sq];exact (sub_eq_zero.mp hh).symm⟩
end Tail24
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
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
end

section
namespace SmallY
open Finset
open scoped Classical

section Vand
variable {R : Type} [CommRing R]
def head (x : R) := (x^2-1)^2
def g1 (x y : R) := (x+y)*(x^2+y^2-2)
def g2 (x y z : R) := x^2+y^2+z^2+x*y+x*z+y*z-2
def g3 (x y z w : R) := x+y+z+w

lemma step1 {x y : R} (h : head x=head y) : (y-x)*g1 x y=0 := by
  unfold g1
  unfold head at h
  linear_combination -h

lemma step2 {x y z : R} (h : head x=head y) (h' : head x=head z) :
    (y-x)*(z-x)*(z-y)*g2 x y z=0 := by
  have e : (z-y)*g2 x y z = g1 x z-g1 x y := by unfold g1 g2;ring
  rw [mul_assoc _ (z-y),e]
  linear_combination (y-x)*step1 h' - (z-x)*step1 h

lemma step3 {x y z w : R} (h : head x=head y) (h' : head x=head z) (h'' : head x=head w) :
    (y-x)*(z-x)*(z-y)*(w-x)*(w-y)*(w-z)*g3 x y z w=0 := by
  have e : (w-z)*g3 x y z w = g2 x y w-g2 x y z := by unfold g2 g3;ring
  rw [mul_assoc _ (w-z),e]
  linear_combination (z-x)*(z-y)*step2 h h'' - (w-x)*(w-y)*step2 h h'

lemma step4 {x y z w u : R} (h : head x=head y) (h' : head x=head z)
    (h'' : head x=head w) (h''' : head x=head u) :
    (y-x)*(z-x)*(z-y)*(w-x)*(w-y)*(w-z)*(u-x)*(u-y)*(u-z)*(u-w)=0 := by
  have e : u-w = g3 x y z u-g3 x y z w := by unfold g3;ring
  rw [e]
  generalize hx : y-x = a
  generalize hy : z-x = b
  generalize hz : z-y = c
  generalize hw : w-x = d
  generalize hv : w-y = i
  generalize hu : w-z = j
  generalize hr : u-x = l
  generalize hs : u-y = m
  generalize ht : u-z = n
  have ha := step3 h h' h''
  have hb := step3 h h' h'''
  rw [hx,hy,hz,hw,hv,hu] at ha
  rw [hx,hy,hz,hr,hs,ht] at hb
  linear_combination d*i*j*hb - l*m*n*ha
end Vand

lemma separate {q B x y z w u : ℕ}
    (h1 : x<y) (h2 : y<z) (h3 : z<w) (h4 : w<u) (h5 : u<x+B)
    (h : head (x:ZMod q)=head (y:ZMod q)) (h' : head (x:ZMod q)=head (z:ZMod q))
    (h'' : head (x:ZMod q)=head (w:ZMod q)) (h''' : head (x:ZMod q)=head (u:ZMod q)) : q ≤ B^10 := by
  let d := (y-x)*(z-x)*(z-y)*(w-x)*(w-y)*(w-z)*(u-x)*(u-y)*(u-z)*(u-w)
  have hd : q ∣ d := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    unfold d
    push_cast [Nat.cast_sub (show x≤y by omega),Nat.cast_sub (show x≤z by omega),
      Nat.cast_sub (show y≤z by omega),Nat.cast_sub (show x≤w by omega),
      Nat.cast_sub (show y≤w by omega),Nat.cast_sub (show z≤w by omega),
      Nat.cast_sub (show x≤u by omega),Nat.cast_sub (show y≤u by omega),
      Nat.cast_sub (show z≤u by omega),Nat.cast_sub (show w≤u by omega)]
    exact step4 h h' h'' h'''
  have hd' : 0<d := by unfold d;repeat' first | apply Nat.mul_pos | omega
  apply (Nat.le_of_dvd hd' hd).trans
  unfold d
  rw [show B^10=B*B*B*B*B*B*B*B*B*B by ring]
  gcongr <;> omega
end SmallY
namespace SmallY
open Finset
open scoped Classical

noncomputable def hits (P q : ℕ) (t : ZMod q) := (range P).filter fun x : ℕ => head (x:ZMod q)=t

lemma packed {P q B : ℕ} (t : ZMod q) (hB : 0<B) (hb : B^10<q) (k : ℕ) :
    ((hits P q t).filter fun x => x/B=k).card ≤ 4 := by
  let s := (hits P q t).filter fun x => x/B=k
  by_contra! h
  have h5 : 5 ≤ s.card := h
  obtain ⟨u,hu,hc⟩ := exists_subset_card_eq h5
  let f := u.orderEmbOfFin hc
  have hm (i : Fin 5) : f i / B=k ∧ head (f i:ZMod q)=t := by
    obtain ⟨hi,he⟩ := mem_filter.mp (hu (u.orderEmbOfFin_mem hc i))
    exact ⟨he,(mem_filter.mp hi).2⟩
  have hl : f 4 < f 0+B := by
    have he := Nat.lt_div_mul_add (a:=f 4) hB
    have hh := Nat.div_mul_le_self (f 0) B
    rw [(hm 4).1] at he
    rw [(hm 0).1] at hh
    omega
  apply (not_le_of_gt hb)
  exact separate (f.strictMono (by decide : (0:Fin 5)<1))
    (f.strictMono (by decide : (1:Fin 5)<2)) (f.strictMono (by decide : (2:Fin 5)<3))
    (f.strictMono (by decide : (3:Fin 5)<4)) hl
    ((hm 0).2.trans (hm 1).2.symm) ((hm 0).2.trans (hm 2).2.symm)
    ((hm 0).2.trans (hm 3).2.symm) ((hm 0).2.trans (hm 4).2.symm)

lemma packed_total {P q B : ℕ} (t : ZMod q) (hB : 0<B) (hb : B^10<q) (hle : B≤P) :
    (hits P q t).card*B ≤ 8*P := by
  have hm : Set.MapsTo (fun x => x/B) ↑(hits P q t) ↑(range (P/B+1)) := by
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hx).1).le))
  rw [card_eq_sum_card_fiberwise hm]
  apply le_trans (Nat.mul_le_mul_right _ (sum_le_sum (fun k _ => packed (P:=P) t hB hb k)))
  rw [sum_const,smul_eq_mul,card_range]
  nlinarith [Nat.div_mul_le_self P B]

lemma hits_bound {P q : ℕ} (hq : 0<q) (hle : q ≤ P^10) (t : ZMod q) :
    ((hits P q t).card:ℝ)*(q:ℝ)^((1:ℝ)/10) ≤ 16*P := by
  by_cases h1 : q=1
  · subst q
    have hc : (hits P 1 t).card ≤ P := (card_filter_le _ _).trans (card_range _).le
    simp only [Nat.cast_one,Real.one_rpow,mul_one]
    exact_mod_cast (show (hits P 1 t).card ≤ 16*P by omega)
  have hex : ∃ r : ℕ, q ≤ r^10 := ⟨P,hle⟩
  obtain ⟨B,hB⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    norm_num at this
    omega)
  have hub := Nat.find_spec hex
  rw [hB] at hub
  have hpos : 0<B := by
    by_contra! hh
    have : B=0 := by omega
    rw [this] at hub
    norm_num at hub
    omega
  have hlt : B^10<q := lt_of_not_ge (Nat.find_min hex (show B < Nat.find hex by omega))
  have hle' := (Nat.pow_lt_pow_iff_left (by decide : 10 ≠ 0)).mp (hlt.trans_le hle)
  have hr : (q:ℝ)^((1:ℝ)/10) ≤ (B+1:ℝ) := by
    have hcast : (q:ℝ) ≤ (B+1:ℝ)^10 := by exact_mod_cast hub
    apply le_trans (Real.rpow_le_rpow (by positivity) hcast (by norm_num : (0:ℝ) ≤ 1/10))
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have hh : ((hits P q t).card:ℝ)*B ≤ 8*P := by exact_mod_cast packed_total t hpos hlt hle'.le
  have hpos' : (1:ℝ) ≤ B := by exact_mod_cast hpos
  nlinarith [Nat.cast_nonneg (α:=ℝ) (hits P q t).card]
end SmallY
end

section
namespace SmallY
open Finset Tail24
open scoped Classical

def f0 (a t : ℕ) := a^4*(1+(6*t^2+t)^2)
def soluble (a r d : ℕ) := ∃ t z w : ℕ, f0 a t + z^2 + w^2 ≡ r [MOD d]

lemma oddSol {p a : ℕ} [Fact p.Prime] (hp : p ≠ 2) (ha : a = 1 ∨ a = 2)
    (r k : ℕ) : soluble a r (p^(k+1)) := by
  have h2 : (2:ZMod p) ≠ 0 := by
    have hq : Nat.Prime p := Fact.out
    have hn : ¬ p ∣ 2 := fun e => hp ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp e).symm
    simpa using (ZMod.natCast_eq_zero_iff _ _).not.mpr hn
  have hA : (a:ZMod p) ≠ 0 := by rcases ha with rfl|rfl <;> simp [h2]
  have ht : ∃ t : ℕ, (r:ZMod p) - f0 a t ≠ 0 := by
    by_contra! hn
    apply pow_ne_zero 4 hA
    have e := hn 0
    have f := hn 1
    have g := hn 2
    unfold f0 at e f g
    push_cast at e f g
    linear_combination 64*e - 69*f + 5*g
  obtain ⟨t,ht⟩ := ht
  obtain ⟨x,y,he⟩ := ZMod.sq_add_sq p ((r:ZMod p) - f0 a t)
  have aux (u v : ZMod p) (hu : u ≠ 0) (e : u^2+v^2=(r:ZMod p)-f0 a t) :
      soluble a r (p^(k+1)) := by
    let b : ℤ := (r:ℤ)-f0 a t-(v.val:ℤ)^2
    have hb : u^2=(b:ZMod p) := by
      simp only [b,Int.cast_sub,Int.cast_pow,Int.cast_natCast,ZMod.natCast_zmod_val]
      linear_combination e
    obtain ⟨z,hz⟩ := odd_root hp hu hb k
    refine ⟨t,z.val,v.val,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
    simp only [b,Int.cast_sub,Int.cast_pow,Int.cast_natCast] at hz
    push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination -hz
  by_cases hx : x ≠ 0
  · exact aux x y hx he
  push Not at hx
  exact aux y x (fun hy => ht (by simpa [hx,hy] using he.symm)) (by rw [add_comm,he])


lemma local_compat {a t s z x w y q : ℕ} (ht : t ≡ s [MOD q]) (hz : z ≡ x [MOD q])
    (hw : w ≡ y [MOD q]) : f0 a t + z^2 + w^2 ≡ f0 a s + x^2 + y^2 [MOD q] := by
  unfold f0
  exact (((Nat.ModEq.refl _).mul ((Nat.ModEq.refl _).add
    ((((Nat.ModEq.refl _).mul (ht.pow 2)).add ht).pow 2))).add (hz.pow 2)).add (hw.pow 2)

lemma by_prime {a r : ℕ} (ha : a = 1 ∨ a = 2)
    (hb : ∀ k, soluble a r (2^(k+1))) (q : ℕ) (hq : 0<q) : soluble a r q := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨0,0,0,by unfold Nat.ModEq;omega⟩
  | prime_pow p n hp hn =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    by_cases he : p=2
    · rw [he]; exact hb k
    have : Fact p.Prime := ⟨hp⟩
    exact oddSol he ha r k
  | coprime u v hu hv co ih jh =>
    obtain ⟨s,x,y,e⟩ := ih (by omega)
    obtain ⟨t,z,w,f⟩ := jh (by omega)
    obtain ⟨S,hS,hS'⟩ := Nat.chineseRemainder co s t
    obtain ⟨X,hX,hX'⟩ := Nat.chineseRemainder co x z
    obtain ⟨Y,hY,hY'⟩ := Nat.chineseRemainder co y w
    exact ⟨S,X,Y,(Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨(local_compat hS hX hY).trans e,(local_compat hS' hX' hY').trans f⟩⟩
end SmallY

namespace SmallY
open Tail24

lemma evenSol {r a t z d : ℕ} (hc : r ≡ f0 a t + z^2 + d^2 [MOD 8*d^2])
    (k : ℕ) : soluble a r (2^(k+1)) := by
  obtain ⟨m,hm⟩ := Nat.modEq_iff_dvd.mp hc.symm
  push_cast at hm
  obtain ⟨x,hx⟩ := binary_root (A:=1+8*m)
    (by push_cast;rw [show (8:ZMod 8) = 0 by decide];simp) k
  let R := ZMod (2^(k+1))
  have he : (r:ℤ)=f0 a t+(z:ℤ)^2+(d:ℤ)^2*(1+8*m) := by linear_combination hm
  have h := congrArg (fun i : ℤ => (i:R)) he
  dsimp only [R] at h
  refine ⟨t,z,d*x.val,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  push_cast at h hx ⊢
  rw [ZMod.natCast_zmod_val,h,hx]
  ring

lemma choose_two (r : ℕ) (h : ¬16 ∣ r) :
    ∃ a : ℕ, (a=1 ∨ a=2) ∧ ∀ k, soluble a r (2^(k+1)) := by
  rw [Nat.dvd_iff_mod_eq_zero] at h
  have aux (a t z d : ℕ) (ha : a=1 ∨ a=2) (_hd : 0<d)
      (e : r % (8*d^2)=(f0 a t + z^2 + d^2) % (8*d^2)) :
      ∃ a : ℕ, (a=1 ∨ a=2) ∧ ∀ k, soluble a r (2^(k+1)) :=
    ⟨a,ha,evenSol (t:=t) (z:=z) e⟩
  rcases show r % 8 = 0 ∨ r % 8 = 1 ∨ r % 8 = 2 ∨ r % 8 = 3 ∨ r % 8 = 4 ∨
      r % 8 = 5 ∨ r % 8 = 6 ∨ r % 8 = 7 by omega with e|e|e|e|e|e|e|e
  · by_cases hh : r % 32 = 8
    · exact aux 2 1 2 2 (by decide) (by decide) (by norm_num [f0];omega)
    · exact aux 2 0 2 2 (by decide) (by decide) (by norm_num [f0];omega)
  · exact aux 2 0 0 1 (by decide) (by decide) (by norm_num [f0];omega)
  · exact aux 1 0 0 1 (by decide) (by decide) (by norm_num [f0];omega)
  · exact aux 1 0 1 1 (by decide) (by decide) (by norm_num [f0];omega)
  · exact aux 1 1 1 1 (by decide) (by decide) (by norm_num [f0];omega)
  · exact aux 2 0 2 1 (by decide) (by decide) (by norm_num [f0];omega)
  · exact aux 1 0 2 1 (by decide) (by decide) (by norm_num [f0];omega)
  · exact aux 1 1 2 1 (by decide) (by decide) (by norm_num [f0];omega)

lemma local_sol (q r : ℕ) (hq : 1≤q) (h : ¬16 ∣ Nat.gcd q r) :
    ∃ a : ℕ, (a=1 ∨ a=2) ∧ soluble a r q := by
  obtain ⟨s,hs,he⟩ : ∃ s : ℕ, ¬16 ∣ s ∧ s ≡ r [MOD q] := by
    by_cases hr : 16 ∣ r
    · refine ⟨r+q,fun e => h (Nat.dvd_gcd ((Nat.dvd_add_right hr).mp e) hr),?_⟩
      simp [Nat.ModEq]
    exact ⟨r,hr,Nat.ModEq.refl _⟩
  obtain ⟨a,ha,hb⟩ := choose_two s hs
  obtain ⟨t,z,w,hw⟩ := by_prime ha hb q hq
  exact ⟨a,ha,t,z,w,hw.trans he⟩
end SmallY
end

section
namespace SmallY
open Tail24
abbrev ChoiceA := {a : ℕ // a=1 ∨ a=2}
variable (c : ChoiceA)
open Finset
open scoped Classical
noncomputable section

def Hsum (P : ℕ) (θ : ℝ) := ∑ a ∈ range P, wave (θ*(f0 c a:ℕ))

lemma dbl_hits {q P : ℕ} (hq : 0<q) (hQ : q≤P^10) (a : ℕ) :
    (((range P).filter (fun b : ℕ => (↑(f0 c b:ℕ):ZMod q)=↑(f0 c a:ℕ))).card:ℝ) *
      (q:ℝ)^((1:ℝ)/10) ≤ 3072*P := by
  have hc : c.val ^ 4 ≤ 16 := by rcases c.property with h|h <;> rw [h] <;> decide
  let m := q / q.gcd (c.val^4)
  have he : m * q.gcd (c.val^4) = q := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have h2 : q.gcd (c.val^4) ≤ 16 := (Nat.gcd_le_right q
    (pow_pos (show 0<c.val by rcases c.property with h|h <;> omega) 4)).trans hc
  have hm : 0 < m := by nlinarith
  have hle : m ≤ q := Nat.div_le_self _ _
  have inc : ((range P).filter (fun b : ℕ => (↑(f0 c b:ℕ):ZMod q)=↑(f0 c a:ℕ))).card ≤
      (hits (12*P) m (head ((↑(12*a+1:ℕ)):ZMod m))).card := by
    apply card_le_card_of_injOn (fun b => 12*b+1)
    · intro b hb
      obtain ⟨hx,hy⟩ := mem_filter.mp hb
      have ht := (ZMod.natCast_eq_natCast_iff _ _ _).mp hy
      unfold f0 at ht
      have hh : 1+(6*b^2+b)^2 ≡ 1+(6*a^2+a)^2 [MOD m] := Nat.ModEq.cancel_left_div_gcd hq ht
      refine mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hx; dsimp;omega),?_⟩
      have ha := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh
      unfold head
      push_cast at ha ⊢
      linear_combination 576*ha
    · intro x _ y _ e
      dsimp at e
      omega
  have hv : (q:ℝ)^((1:ℝ)/10) ≤ 16*(m:ℝ)^((1:ℝ)/10) := by
    have h : (q:ℝ) ≤ 16*m := by exact_mod_cast (by nlinarith : q≤16*m)
    apply (Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ)≤1/10)).trans
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤16) (by norm_num : (1:ℝ)/10 ≤ 1)
  apply le_trans (mul_le_mul (Nat.cast_le.mpr inc) hv (by positivity) (by positivity))
  have hh := hits_bound hm (hle.trans (hQ.trans (Nat.pow_le_pow_left
    (show P≤12*P by omega) 10))) (head ((↑(12*a+1:ℕ)):ZMod m))
  push_cast at hh ⊢
  linarith only [hh]

lemma f0_bound {P a : ℕ} (_hp : 6≤P) (ha : a<P) : f0 c a ≤ 800*P^4 := by
  have hc : c.val ^ 4 ≤ 16 := by rcases c.property with h|h <;> rw [h] <;> decide
  have ht : (6*a^2+a)^2 ≤ (7*P^2)^2 := Nat.pow_le_pow_left (by nlinarith) _
  have hq : 1 ≤ P^4 := Nat.one_le_pow _ _ (by omega)
  unfold f0
  exact (Nat.mul_le_mul_right _ hc).trans (by nlinarith)
lemma head_near {P : ℕ} (hp : 6≤P) (θ b : ℝ) (hb : |b| * (16*P^6) ≤ 1) :
    ‖Hsum c P (θ+b)‖ ≤ ‖Hsum c P θ‖+400 := by
  have ht := norm_add_le (Hsum c P θ) (Hsum c P (θ+b)-Hsum c P θ)
  rw [add_sub_cancel] at ht
  apply ht.trans
  refine add_le_add le_rfl ?_
  unfold Hsum
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hu (a : ℕ) (ha : a ∈ range P) :
      ‖wave ((θ+b)*(f0 c a:ℕ))-wave (θ*(f0 c a:ℕ))‖ ≤ 8 * |b| * (800*P^4) := by
    apply (wave_diff _ _).trans
    rw [add_mul,add_sub_cancel_left,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (f0 c a)),← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast f0_bound c hp (mem_range.mp ha)) (by positivity)
  apply (sum_le_sum hu).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  have hh : (P:ℝ)^5 ≤ (P:ℝ)^6 := by exact_mod_cast Nat.pow_le_pow_right (by omega : 0<P) (by decide : 5≤6)
  nlinarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg b),hb]

lemma head_energy {q P : ℕ} (hq : 0<q) (hQ : q≤P^10) :
    (∑ r ∈ range q, ‖Hsum c P ((r:ℝ)/q)‖^2)*(q:ℝ)^((1:ℝ)/10) ≤ 3072*q*(P:ℝ)^2 := by
  have h := parse_plain hq (range P) (fun a => f0 c a)
  change (∑ r ∈ range q, ‖Hsum c P ((r:ℝ)/q)‖^2) = _ at h
  rw [h,mul_assoc,sum_mul]
  have hh := sum_le_sum (s:=range P) (fun a _ => dbl_hits c hq hQ a)
  apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma pad_aux {q P : ℕ} (hq : 0<q) (hQ : q≤P^10) (hp : 1≤P) (g : ℕ → ℝ)
    (hg : g q=g 0) (hg' : (∑ i ∈ range q, g i^2)*(q:ℝ)^((1:ℝ)/10) ≤ 3072*q*(P:ℝ)^2) :
    (∑ r ∈ range (q+1), (g r+400)^2)*(q:ℝ)^((1:ℝ)/10) ≤ 1300000*q*(P:ℝ)^2 := by
  let f (r : ℕ) := (g r+400)^2
  have h0 : f q=f 0 := by unfold f;rw [hg]
  have hq' : (q:ℝ)^((1:ℝ)/10) ≤ P := by
    apply le_trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hQ : (q:ℝ) ≤ (P:ℝ)^10)
      (by norm_num : (0:ℝ)≤1/10))
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have h1 : f 0 ≤ ∑ r ∈ range q, f r := single_le_sum (f:=f) (fun i _ => sq_nonneg (g i+400)) (mem_range.mpr hq)
  have h2 : ∑ r ∈ range q, f r ≤ ∑ r ∈ range q, (2*g r^2+320000) := by
    apply sum_le_sum
    intro r _
    unfold f
    linarith only [sq_nonneg (g r-400)]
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
    (∑ r ∈ range (q+1), (‖Hsum c P ((r:ℝ)/q)‖+400)^2)*(q:ℝ)^((1:ℝ)/10) ≤ 1300000*q*(P:ℝ)^2 := by
  apply pad_aux hq hQ hp (fun r => ‖Hsum c P ((r:ℝ)/q)‖) _ (head_energy c hq hQ)
  have he : Hsum c P 1=Hsum c P 0 := by simp only [Hsum,one_mul,zero_mul,wave_nat,wave_zero]
  simp only [Nat.cast_zero,zero_div,div_self (by positivity : (q:ℝ)≠0),he]
end
end SmallY
end

section
namespace SmallY
open Tail24
variable (c : ChoiceA)
open Finset
open scoped Classical
noncomputable section

def amp (P q r : ℕ) := (‖Hsum c P ((r:ℝ)/q)‖+400)^2
def kernel (x : ℝ) := (x^((39:ℝ)/20))⁻¹
def mass (P N q r k : ℕ) :=
  amp c P q r * kernel q * kernel (1+|(k:ℝ)-(r:ℝ)/q*N|)

lemma mass_nn (P N q r k : ℕ) : 0 ≤ mass c P N q r k := by
  unfold mass amp kernel
  positivity

lemma denom_mass {P q : ℕ} (hq : 0<q) (hQ : q≤P^10) (hp : 1≤P) :
    ∑ r ∈ range (q+1), amp c P q r * kernel q ≤
      1300000*(P:ℝ)^2*((q:ℝ)^((21:ℝ)/20))⁻¹ := by
  have hq' : (0:ℝ)<q := by positivity
  rw [← sum_mul,kernel,← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  have hb : (∑ r ∈ range (q+1), amp c P q r)*(q:ℝ)^((1:ℝ)/10) ≤ 1300000*q*(P:ℝ)^2 :=
    padded_energy c hq hQ hp
  have he := mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ)≤(q:ℝ)^((19:ℝ)/20))
  rw [mul_assoc,← Real.rpow_add hq',show (1:ℝ)/10+19/20=21/20 by norm_num] at he
  apply he.trans
  rw [show (39:ℝ)/20=1+19/20 by norm_num,Real.rpow_add hq',Real.rpow_one]
  exact le_of_eq (by ring)

def zBudget := 2600000*zetaC (39/20)*zetaC (21/20)

lemma mass_bound {P Q : ℕ} (hQ : Q≤P^10) (hp : 1≤P) (N : ℕ) :
    ∑ k ∈ range N, ∑ q ∈ Icc 1 Q, ∑ r ∈ range (q+1), mass c P N q r k ≤ zBudget*P^2 := by
  have h1 := zeta_pos (by norm_num : (1:ℝ)<39/20)
  have h2 := zeta_pos (by norm_num : (1:ℝ)<21/20)
  have row (q : ℕ) (hq : q ∈ Icc 1 Q) :
      ∑ k ∈ range N, ∑ r ∈ range (q+1), mass c P N q r k ≤
        2*zetaC (39/20)*(1300000*(P:ℝ)^2)*((q:ℝ)^((21:ℝ)/20))⁻¹ := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hq
    rw [sum_comm,mul_assoc (2*zetaC _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (denom_mass c hl (hu.trans hQ) hp) (by positivity))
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
end SmallY
namespace SmallY
open Tail24
variable (c : ChoiceA)
open Finset
open scoped Classical
noncomputable section

def energy (P L B h : ℕ) (θ : ℝ) :=
  loss h θ * ‖Hsum c P θ‖^2 *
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
    energy c P L B h ((k:ℝ)/N) ≤
      64*peak A B/(K:ℝ)^((1:ℝ)/20)*
        (∑ q ∈ Icc 1 (16*B), ∑ r ∈ range (q+1), mass c P N q r k) +
       4*‖Hsum c P ((k:ℝ)/N)‖^2*fee B := by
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
  have hsum : mass c P N q r k ≤ ∑ i ∈ Icc 1 (16*B), ∑ j ∈ range (i+1), mass c P N i j k := by
    apply le_trans _ (single_le_sum (f:=fun i => ∑ j ∈ range (i+1), mass c P N i j k)
      (fun i _ => sum_nonneg (fun j _ => mass_nn c _ _ _ _ _)) hq)
    exact single_le_sum (f:=fun j => mass c P N q j k) (fun j _ => mass_nn c P N q j k) hr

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
    (pow_le_pow_left₀ (norm_nonneg _) (head_near c hp ((r:ℝ)/q) b hw) 2) ht
  rw [reshuffle (J:=1+|b| * N) (q:=q) (K:=K) (by positivity) (by positivity) (by positivity)] at h1
  unfold energy
  rw [he]
  apply h1.trans
  refine add_le_add ?_ le_rfl
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by unfold peak;positivity))
  rw [mass,hs]
  exact le_rfl
end
end SmallY
end

section
namespace SmallY
open Tail24
variable (c : ChoiceA)
open Finset ComplexConjugate
open scoped Classical
noncomputable section

abbrev Trip := ℕ × ℕ × ℕ
def domain (P L B : ℕ) := range P ×ˢ range (B-L) ×ˢ range L
def score (L : ℕ) (t : Trip) := f0 c t.1 + (L+t.2.1)^2 + t.2.2^2

def countR (P L B N x : ℕ) := ((domain P L B).filter
    (fun t : Trip => (score c L t:ZMod N)=(x:ZMod N))).card

def specR (P L B N k : ℕ) := ∑ t ∈ domain P L B, charAt N k (score c L t)

lemma specR_eq (P L B N k : ℕ) :
    specR c P L B N k = Hsum c P ((k:ℝ)/N)*quadSum L (B-L) ((k:ℝ)/N) 0*quadSum 0 L ((k:ℝ)/N) 0 := by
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
    ∑ k ∈ range N, conj (specR c P L B N k) * charAt N x k =
      (N:ℂ)*(countR c P L B N x:ℂ) := by
  simp only [specR,map_sum,sum_mul]
  rw [sum_comm,mul_comm]
  have e (t : Trip) :
      ∑ k ∈ range N, conj (charAt N k (score c L t)) * charAt N x k =
        if (score c L t:ZMod N)=(x:ZMod N) then (N:ℂ) else 0 := by
    simp_rw [mul_comm (conj _),char_symm N x _,char_orth hN]
    simp [eq_comm]
  simp_rw [e]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

lemma full_head {P N : ℕ} (hp : 6≤P) (hN : 800*P^4<N) :
    ∑ k ∈ range N, ‖Hsum c P ((k:ℝ)/N)‖^2 = (N:ℝ)*P := by
  have h := parse_plain (by omega : 0<N) (range P) (fun a => f0 c a)
  change (∑ k ∈ range N, ‖Hsum c P ((k:ℝ)/N)‖^2) = _ at h
  rw [h]
  have hi : StrictMono (fun a => f0 c a) := by
    intro a b h
    have hc : 0<c.val := by rcases c.property with e|e <;> omega
    dsimp only [f0]
    gcongr
  have he (a : ℕ) (ha : a ∈ range P) :
      (range P).filter (fun b : ℕ => (↑(f0 c b:ℕ):ZMod N)=↑(f0 c a:ℕ))={a} := by
    ext b
    simp only [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hb,hb'⟩
      have ht := congrArg ZMod.val hb'
      rw [ZMod.val_cast_of_lt ((f0_bound c hp (mem_range.mp hb)).trans_lt hN),
        ZMod.val_cast_of_lt ((f0_bound c hp (mem_range.mp ha)).trans_lt hN)] at ht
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
end SmallY
namespace SmallY
open Tail24
variable (c : ChoiceA)
open Finset ComplexConjugate
open scoped Classical
noncomputable section

def diffR (P L B N h x : ℕ) := (countR c P L B N (x+h):ℝ)-countR c P L B N x

lemma trans_parse {N : ℕ} (hn : 0<N) (P L B h : ℕ) :
    (N:ℝ)*(∑ x ∈ range N, (diffR c P L B N h x)^2) =
    ∑ k ∈ range N, energy c P L B h ((k:ℝ)/N) := by
  let w (k : ℕ) := conj (specR c P L B N k)*(charAt N k h-1)
  have inv (x : ℕ) : ∑ k ∈ range N, w k*charAt N x k =
      (N:ℂ)*(diffR c P L B N h x:ℂ) := by
    rw [diffR,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_natCast,mul_sub,
      ← specR_inv c hn,← specR_inv c hn,← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    unfold w
    rw [char_symm N (x+h),char_symm N x,char_add]
    ring
  have modw (k : ℕ) : ‖w k‖^2 = energy c P L B h ((k:ℝ)/N) := by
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
    (hB : B=A*L) (hN : N=4*B^2) (hK : 0<K) (hQ : 16*B≤P^10) (hn : 800*P^4<N)
    (hd : ∀ q : ℕ, 0<q → q≤K → q ∣ h) (hh : h*K ≤ N) :
    (N:ℝ)*(∑ x ∈ range N, (diffR c P L B N h x)^2) ≤
      64*peak A B/(K:ℝ)^((1:ℝ)/20)*(zBudget*P^2) + 4*(N*P:ℝ)*fee B := by
  rw [trans_parse c (by omega)]
  apply (sum_le_sum (fun k hk => energy_point c hp hl hA hB hN hK hd hh (mem_range.mp hk))).trans
  rw [sum_add_distrib,← mul_sum,← sum_mul,← mul_sum,full_head c hp hn]
  exact add_le_add (mul_le_mul_of_nonneg_left (mass_bound c hQ (by omega) N) (by unfold peak; positivity)) le_rfl
end
end SmallY
end

section
namespace SmallY
open Tail24
variable (c : ChoiceA)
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
    (hB : B=A*L) (hN : N=4*B^2) (hK : 0<K) (hQ : 16*B≤P^10) (hn : 800*P^4<N)
    (hk : K≤P) (hd : ∀ q : ℕ, 0<q → q≤K → q ∣ h) (hh : h*K ≤ N) :
    ∑ x ∈ range N, (diffR c P L B N h x)^2 ≤
      budget A / (K:ℝ)^((1:ℝ)/20) * N * P^2 := by
  have hn' : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  apply le_of_mul_le_mul_left _ hn'
  apply (spectral c hp hl hA hB hN hK hQ hn hd hh).trans
  have hnp : (N:ℝ)=4*B^2 := by exact_mod_cast hN
  have hr : 0 < (K:ℝ)^((1:ℝ)/20) := by positivity
  have ht := small_harm (by omega : 1≤P) hQ hk
  apply le_of_mul_le_mul_right _ hr
  unfold fee peak budget
  rw [hnp]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ)≤(B:ℝ)^4)]
end
end SmallY
end

section
namespace SmallY
open Finset
open scoped Classical
noncomputable section

def rs (q r L X : ℕ) := (range X).filter fun t => L+t ≡ r [MOD q]

lemma rs_bound (q r L X : ℕ) (hq : 1≤q) (hx : 2*q≤X) :
    X ≤ 2*q*(rs q r L X).card := by
  have : NeZero q := ⟨by omega⟩
  let d := (↑r - ↑L : ZMod q).val
  have hd : d<q := ZMod.val_lt _
  have hs : (range (X/q)).card ≤ (rs q r L X).card := by
    apply card_le_card_of_injOn (fun i => d+q*i)
    · intro i hi
      have hh := Nat.mul_le_mul_left q (mem_range.mp hi)
      have hlim := Nat.mul_div_le X q
      refine mem_filter.mpr ⟨mem_range.mpr (by dsimp; nlinarith),?_⟩
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simp [d]
    · intro i _ j _ e
      exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel e)
  rw [card_range] at hs
  have := Nat.lt_div_mul_add (a:=X) hq
  nlinarith

def box (q t z w P L : ℕ) : Finset Trip :=
  rs q t 0 P ×ˢ rs q z L L ×ˢ rs q w 0 L

lemma box_bound {q P L : ℕ} (hq : 1≤q) (hP : 2*q≤P) (hl : P≤L) (t z w : ℕ) :
    P*L^2 ≤ (2*q)^3*(box q t z w P L).card := by
  simp only [box,card_product]
  have e := Nat.mul_le_mul (rs_bound q t 0 P hq hP) (Nat.mul_le_mul
    (rs_bound q z L L hq (hP.trans hl)) (rs_bound q w 0 L hq (hP.trans hl)))
  rw [sq]
  exact e.trans_eq (by ring)

lemma box_sub (q t z w P L : ℕ) : box q t z w P L ⊆ domain P L (2*L) := by
  have e : 2*L-L=L := by omega
  simp only [box,domain,e]
  exact product_subset_product (filter_subset _ _)
    (product_subset_product (filter_subset _ _) (filter_subset _ _))

lemma scale_bound {P L : ℕ} (hp : 6≤P) (hl : L=P^6) :
    800*P^4≤L^2 ∧ 16*(2*L)≤P^10 := by
  rw [hl]
  have h1 : 800≤P^8 := by exact (show 800≤6^8 by decide).trans (Nat.pow_le_pow_left hp _)
  have h2 : 32≤P^4 := by exact (show 32≤6^4 by decide).trans (Nat.pow_le_pow_left hp _)
  constructor
  · exact (Nat.mul_le_mul_right (P^4) h1).trans_eq (by ring)
  · rw [show 16*(2*P^6)=32*P^6 by ring]
    exact (Nat.mul_le_mul_right (P^6) h2).trans_eq (by ring)

lemma score_range (c : ChoiceA) {P L : ℕ} (hp : 6≤P) (hl : L=P^6)
    {u : Trip} (hu : u ∈ domain P L (2*L)) :
    1 ≤ score c L u ∧ score c L u < 8*L^2 := by
  simp only [domain,mem_product,mem_range] at hu
  have hf := (f0_bound c hp hu.1).trans (scale_bound hp hl).1
  have hv := Nat.pow_le_pow_left (show L+u.2.1≤2*L by omega) 2
  have hw := Nat.pow_le_pow_left hu.2.2.le 2
  have hL : 0<L := by rw [hl]; positivity
  unfold score
  constructor
  · have : 0<(L+u.2.1)^2 := by positivity
    omega
  · nlinarith

end
end SmallY
end

section
namespace SmallY
open Finset Tail24
open scoped Classical
noncomputable section

lemma moments (c : ChoiceA) {P L : ℕ} (hp : 6≤P) (hl : L=P^6) (s : Finset Trip)
    (hs : s ⊆ domain P L (2*L)) :
    (s.card:ℝ)^2 ≤ ((s.image (score c L)).card:ℝ) *
      (budget 2 * (16*L^2:ℝ) * P^2) := by
  let N := 16*L^2
  let h := 8*L^2
  let T := s.image (score c L)
  let R (x : ℕ) := ((s.filter fun t => score c L t=x).card:ℝ)
  have hL : 0<L := by rw [hl];positivity
  have eN : N=4*(2*L)^2 := by unfold N;ring
  have he : N=h+h := by unfold N h;ring
  have hn : 800*P^4<N := (scale_bound hp hl).1.trans_lt (by unfold N;nlinarith)
  have hsp := variance c hp hl (by decide : 1≤2) rfl eN (by decide : 0<1)
    (scale_bound hp hl).2 hn (by omega) (h:=h)
    (fun q hq hq' => by rw [show q=1 by omega];exact one_dvd _) (by omega)
  rw [Nat.cast_one,Real.one_rpow,div_one] at hsp
  have hx (x : ℕ) (hx : x ∈ T) : x<h := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact (score_range c hp hl (hs hu)).2
  have hT : T ⊆ range N := fun x hu => mem_range.mpr (by have := hx x hu;omega)
  have hh (x : ℕ) (hu : x ∈ T) : R x ^ 2 ≤ (diffR c P L (2*L) N h x)^2 := by
    have hx' := hx x hu
    have hzero : countR c P L (2*L) N (x+h)=0 := by
      unfold countR
      rw [card_eq_zero,filter_eq_empty_iff]
      intro u htu htu'
      have hb : score c L u<h := (score_range c hp hl htu).2
      have e := congrArg ZMod.val htu'
      rw [ZMod.val_cast_of_lt (by omega : score c L u < N),
        ZMod.val_cast_of_lt (by omega : x+h<N)] at e
      omega
    rw [diffR,hzero,Nat.cast_zero,zero_sub,neg_sq]
    apply pow_le_pow_left₀ (by unfold R;positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro u htu
    obtain ⟨h1,h2⟩ := mem_filter.mp htu
    exact mem_filter.mpr ⟨hs h1,by rw [h2]⟩
  have heq : (s.card:ℝ) = ∑ x ∈ T, R x := by
    have e : Set.MapsTo (score c L) ↑s ↑T := fun _ hu => mem_image_of_mem _ hu
    rw [card_eq_sum_card_fiberwise e,Nat.cast_sum]
  have hv := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) R
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hv
  rw [heq]
  apply hv.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (sum_le_sum hh).trans
  apply (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => sq_nonneg _)).trans
  simpa only [N,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hsp
end
end SmallY
end

section
namespace SmallY
open Finset
open scoped Classical
noncomputable section

lemma select_scale (D X : ℕ) (hd : 6≤D) (hx : 8*(D^6)^2≤X) :
    ∃ P : ℕ, D≤P ∧ 8*(P^6)^2≤X ∧ X≤32768*(P^6)^2 := by
  have hex : ∃ p : ℕ, X<8*(p^6)^2 := by
    have hu : X+1≤((X+1)^6)^2 := (Nat.le_self_pow (by decide : 6≠0) _).trans
      (Nat.le_self_pow (by decide) _)
    exact ⟨X+1,by omega⟩
  let p := Nat.find hex
  have h : X<8*(p^6)^2 := Nat.find_spec hex
  have hgt : D<p := by
    by_contra! hle
    exact (not_le_of_gt h) ((show 8*(p^6)^2≤8*(D^6)^2 by gcongr).trans hx)
  have hprev := Nat.find_min hex (show p-1<p by omega)
  refine ⟨p-1,by omega,le_of_not_gt hprev,?_⟩
  calc
    X ≤ 8*(p^6)^2 := h.le
    _ ≤ 8*((2*(p-1))^6)^2 := by gcongr;omega
    _ = _ := by ring

def C0 (q : ℕ) := 32768*(2*(q:ℝ))^6*16*(|budget 2|+1)

lemma lower_size (c : ChoiceA) {q P L X : ℕ} (hq : 1≤q) (hp : 6≤P) (hq' : 2*q≤P)
    (hl : L=P^6) (hx : X≤32768*L^2) (t z w : ℕ) :
    (X:ℝ) ≤ C0 q * ((box q t z w P L).image (score c L)).card := by
  let s := box q t z w P L
  have hpl : P≤L := by rw [hl]; exact Nat.le_self_pow (by decide) _
  have ht : (P:ℝ)*L^2 ≤ (2*(q:ℝ))^3*s.card := by exact_mod_cast box_bound hq hq' hpl t z w
  have he := moments c hp hl s (box_sub q t z w P L)
  have hx' : (X:ℝ) ≤ 32768*(L:ℝ)^2 := by exact_mod_cast hx
  have hb : budget 2≤|budget 2|+1 := by linarith [le_abs_self (budget 2)]
  have hb' : (s.card:ℝ)^2 ≤ ((s.image (score c L)).card:ℝ) *
      ((|budget 2|+1) * (16*L^2:ℝ) * P^2) := he.trans (by gcongr)
  have hr := (pow_le_pow_left₀ (by positivity) ht 2)
  rw [mul_pow ((2*(q:ℝ))^3)] at hr
  have hu := hr.trans (mul_le_mul_of_nonneg_left hb' (by positivity))
  have hL : 0<L := by omega
  apply le_of_mul_le_mul_right _ (by positivity : 0<(P:ℝ)^2*L^2)
  apply (mul_le_mul_of_nonneg_right hx' (by positivity)).trans
  unfold C0
  change _ ≤ _ * ((s.image (score c L)).card:ℝ) * _
  linarith only [hu]

theorem progression : (∀ (Q r : ℕ), 1 ≤ Q → ¬ (16 ∣ Nat.gcd Q r) →
      ∃ c : ℝ, 0 < c ∧ ∃ X0 : ℕ, 1 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
        c * (X : ℝ) ≤
          (((Finset.Icc 1 X).filter (fun n => n ≡ r [MOD Q] ∧
            ∃ a ∈ ({1, 2} : Finset ℕ), ∃ y z w : ℕ,
              n = a ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧ IsSquare (a ^ 2 + 24 * y))).card : ℝ)) := by
  intro q r hq hr
  obtain ⟨a,ha,t,z,w,he⟩ := local_sol q r hq hr
  let c : ChoiceA := ⟨a,ha⟩
  have hc : 0<C0 q := by unfold C0; positivity
  let D := 6+2*q
  refine ⟨(C0 q)⁻¹,by positivity,8*(D^6)^2,by change 0 < _;unfold D;positivity,?_⟩
  intro X hX
  obtain ⟨P,hp,hx,hx'⟩ := select_scale D X (by unfold D;omega) hX
  let L := P^6
  have hp' : 6≤P := by unfold D at hp;omega
  have hu := lower_size c hq hp' (by unfold D at hp;omega) (L:=L) rfl hx' t z w
  rw [inv_mul_le_iff₀ hc]
  apply hu.trans
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
  have hb := score_range c hp' (L:=L) rfl (box_sub q t z w P L hu)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hb.1,hb.2.le.trans hx⟩,?_⟩
  simp only [box,rs,mem_product,mem_filter,mem_range,zero_add] at hu
  refine ⟨(local_compat (a:=a) hu.1.2 hu.2.1.2 hu.2.2.2).trans he,
    a,by simpa using ha,a^2*(6*u.1^2+u.1),u.2.2,L+u.2.1,?_,by omega,?_⟩
  · simp only [score,f0,c];ring
  · exact ⟨a*(12*u.1+1),by ring⟩
end
end SmallY
end
