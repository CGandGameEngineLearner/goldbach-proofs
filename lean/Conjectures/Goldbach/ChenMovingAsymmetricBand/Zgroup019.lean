import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup018
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup014
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup010

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.VanEnd
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Van

open CircleMethod

def phase (x t : ℝ) (u : List ℕ) (j : ℕ) := t*diff log u (x+j)
def value (x t : ℝ) (u : List ℕ) (j : ℕ) := stdExp (phase x t u j)

@[simp] theorem norm_value (x t : ℝ) (u : List ℕ) (j : ℕ) :
    ‖value x t u j‖=1 := norm_stdExp _

theorem conj_std (x : ℝ) : conj (stdExp x)=stdExp (-x) := star_stdExp x

theorem next_value (x t : ℝ) (u : List ℕ) (j h : ℕ) :
    value x t u j * conj (value x t u (j+h)) = value x t (h::u) j := by
  simp only [value,conj_std,←stdExp_add,phase,diff,Nat.cast_add,add_assoc,mul_add,mul_neg,sub_eq_add_neg]

theorem next_phase (x t : ℝ) (u : List ℕ) (j : ℕ) :
    phase x t u (j+1)-phase x t u j=t*inc u (x+j) := by
  simp only [phase,inc,Nat.cast_add,Nat.cast_one,add_assoc,mul_sub]

theorem terminal {R S t x A B : ℝ} {l r : ℕ} {u : List ℕ} (hu : Positive u)
    (ht : 0<t) (hx : 0<x) (hr : 0<R) (hl : R≤x+l)
    (hy : x+r+u.sum≤S) (ha : A≤u.prod) (hb : (u.prod:ℝ)≤B)
    (hh : 0<rateAt t u.length A S)
    (hm : rateAt t u.length A S≤1/2)
    (hn : rateAt t u.length B R≤1/2) :
    ‖∑ j∈Ioc l r,value x t u j‖≤1+1/rateAt t u.length A S := by
  apply norm_sum_Ioc_stdExp_le_kusminLandau (φ:=phase x t u) (k:=0) hh hm
  · intro j hj
    have h₁ := (mem_Ico.mp hj).1
    have h₂ := (mem_Ico.mp hj).2
    have hl' : R≤x+j := hl.trans (by gcongr;omega)
    have hy' : x+j+1+u.sum≤S := by
      rw [add_assoc x _ 1,←Nat.cast_one (R:=ℝ),←Nat.cast_add]
      exact le_trans (by gcongr;omega) hy
    have h := inc_bounds hu ht (hr.trans_le hl') hr hl' hy' ha hb
    rw [next_phase,Int.cast_zero,zero_add,zero_add]
    exact ⟨h.1,(h.2.trans hn).trans (by linarith)⟩
  · right
    intro i hi j _ hij
    have h₁ := (mem_Ico.mp hi).1
    rw [next_phase,next_phase]
    exact mul_le_mul_of_nonneg_left (inc_anti hu (show 0<x by linarith) hij) ht.le

end Van

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.VanSlide
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Van

variable {l r H L : ℕ} {f : ℕ → ℂ}

theorem move_sum (f : ℕ → ℂ) (l r h : ℕ) :
    (∑ i∈Ioc l r,f (i+h))=∑ i∈Ioc (l+h) (r+h), f i := by
  refine sum_bij' (fun i _ => i+h) (fun i _ => i-h) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi; simp only [mem_Ioc] at *;omega
  · intro i hi; simp only [mem_Ioc] at *;omega
  · intro i _;omega
  · intro i hi;rw [mem_Ioc] at hi;omega

theorem range_le (hf : ∀ i, ‖f i‖≤1) (l r : ℕ) :
    ‖∑ i∈Ioc l r,f i‖≤(↑(r-l):ℝ) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (s:=Ioc l r) fun i _ => hf i).trans ?_)
  simp [Nat.card_Ioc]

theorem slide (hf : ∀ i,‖f i‖≤1) (hl : l≤r) (h : ℕ) :
    ‖(∑ i∈Ioc l r,f i) - ∑ i∈Ioc l r, f (i+h)‖ ≤ 2*(h:ℝ) := by
  have he := (sum_Ioc_consecutive f hl (Nat.le_add_right r h)).trans
    (sum_Ioc_consecutive f (Nat.le_add_right l h) (Nat.add_le_add_right hl h)).symm
  rw [move_sum,show (∑ i∈Ioc l r,f i) - ∑ i∈Ioc (l+h) (r+h),f i =
    (∑ i∈Ioc l (l+h),f i)-∑ i∈Ioc r (r+h),f i by linear_combination he]
  refine (norm_sub_le ..).trans (le_trans (add_le_add (range_le hf _ _) (range_le hf _ _)) ?_)
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,two_mul]

theorem average (hf : ∀ i,‖f i‖≤1) (hl : l≤r) (H L : ℕ) :
    (H:ℝ)*‖∑ i∈Ioc l r,f i‖ ≤
    H*(2*((H*L:ℕ):ℝ)) + ‖∑ j∈Ioc l r,∑ i∈range H,f (j+i*L)‖ := by
  rw [sum_comm,←Complex.norm_natCast H,←norm_mul]
  apply le_trans (norm_le_norm_sub_add ..)
  apply add_le_add_left
  have copies {K : Type} [Semiring K] (x : K) : (H:K)*x=∑ _i∈range H,x := by
    rw [sum_const,card_range,nsmul_eq_mul]
  rw [Complex.norm_natCast,copies,copies (2*((H*L:ℕ):ℝ)),←sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  refine (slide hf hl _).trans ?_
  gcongr
  exact (mem_range.mp hi).le

end Van

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.VanPair
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Van

variable {l r H L : ℕ} {A B : ℝ} {f : ℕ → ℕ → ℂ}

def corr (f : ℕ → ℕ → ℂ) (l r i k : ℕ) :=
  ∑ j∈Ioc l r,f j i * conj (f j k)

theorem sym (f : ℕ → ℕ → ℂ) (l r i k : ℕ) :
    ‖corr f l r i k‖=‖corr f l r k i‖ := by
  rw [←RCLike.norm_conj (corr f l r k i)]
  simp only [corr,map_sum,map_mul,starRingEnd_self_apply]
  exact congrArg norm (sum_congr rfl fun j _ => mul_comm ..)

theorem sum_sq (f : ℕ → ℕ → ℂ) (l r H : ℕ) :
    (∑ j∈Ioc l r,‖∑ i∈range H, f j i‖^2 : ℝ) =
      ‖∑ i∈range H,∑ k∈range H,corr f l r i k‖ := by
  have he : (↑(∑ j∈Ioc l r,‖∑ i∈range H, f j i‖^2:ℝ):ℂ) =
      ∑ i∈range H,∑ k∈range H,corr f l r i k := by
    simp only [Complex.ofReal_sum,←eval_pair,map_sum,sum_mul_sum,corr]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [←he,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

theorem avg_sq (hf : ∀ j i, ‖f j i‖≤1)
    (hr : ((r-l:ℕ):ℝ)≤B) (hA : 0≤A)
    (hg : ∀ i k, i<k → k<H → ‖corr f l r i k‖≤A) :
    ‖∑ j∈Ioc l r,∑ i∈range H,f j i‖^2 ≤ B * (H*(B+H*A)) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  refine (sq_sum_le_card_mul_sum_sq ..).trans ?_
  rw [Nat.card_Ioc]
  refine mul_le_mul hr ?_ (by positivity) ((Nat.cast_nonneg _).trans hr)
  rw [sum_sq]
  apply le_trans (norm_sum_le _ _)
  rw [←nsmul_eq_mul,←card_range H,←sum_const,card_range]
  refine sum_le_sum fun i hi => ?_
  apply le_trans (norm_sum_le _ _)
  apply le_trans (b:=∑ k∈range H, ((if i=k then B else 0)+A))
  · apply sum_le_sum
    intro k hk
    rcases lt_trichotomy i k with h|rfl|h
    · simpa [h.ne] using hg i k h (mem_range.mp hk)
    · rw [ite_eq_left rfl]
      refine (range_le (f:=fun j => f j i * conj (f j i)) ?_ l r).trans
        (hr.trans (le_add_of_nonneg_right hA))
      intro j
      rw [norm_mul,RCLike.norm_conj]
      exact mul_le_one₀ (hf _ _) (norm_nonneg _) (hf _ _)
    · rw [sym,ite_eq_right (Ne.symm h.ne),zero_add]
      exact hg _ _ h (mem_range.mp hi)
  · simp [sum_add_distrib,hi]

end Van

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.VanStep
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Van

variable {x t A B : ℝ} {u : List ℕ} {l r H L : ℕ}

def step (H L : ℕ) (B A : ℝ) :=
  2*((H*L:ℕ):ℝ)+√(B*(H*(B+H*A)))/H

theorem step_le (hl : l≤r) (hr : ((r-l:ℕ):ℝ)≤B) (hH : 0<H) (hA : 0≤A)
    (ha : ∀ i h, i<H → L≤h → h≤H*L →
      ‖∑ j∈Ioc (l+i*L) (r+i*L),value x t (h::u) j‖≤A) :
    ‖∑ j∈Ioc l r,value x t u j‖≤ step H L B A := by
  have hf : ∀ j, ‖value x t u j‖≤1 := by simp
  have hg : ∀ i k, i<k → k<H →
      ‖corr (fun j i => value x t u (j+i*L)) l r i k‖≤A := by
    intro i k hik hk
    have h₁ : i*L+L≤k*L := by
      rw [←Nat.succ_mul]
      exact Nat.mul_le_mul_right L hik
    have h₂ := Nat.mul_le_mul_right L hk.le
    apply le_trans _ (ha i (k*L-i*L) (by omega) (by omega) (by omega))
    unfold corr
    rw [←move_sum]
    apply le_of_eq
    apply congrArg norm
    refine sum_congr rfl fun j _ => ?_
    rw [←next_value,show j+i*L+(k*L-i*L)=j+k*L by omega]
  have he := avg_sq (fun i j => hf _) hr hA hg
  have hs := Real.le_sqrt_of_sq_le he
  unfold step
  apply le_of_mul_le_mul_left _ (show 0<(H:ℝ) by positivity)
  rw [mul_add,mul_div_cancel₀ _ (by positivity : (H:ℝ)≠0)]
  exact (average hf hl H L).trans (add_le_add le_rfl hs)

def fee (H L : ℕ) (B α : ℝ) : ℕ → ℝ
  | 0 => 1 + 1/α
  | j+1 => step H L B (fee H L B α j)

theorem fee_nn (H L : ℕ) (B : ℝ) {α : ℝ} (ha : 0<α) (j : ℕ) :
    0≤fee H L B α j := by
  cases j <;> simp only [fee,step] <;> positivity

end Van

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.VanBound
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Van

variable {x t B R S : ℝ} {u : List ℕ} {l r H L k : ℕ}

theorem iter (ht : 0<t) (hx : 0<x) (hr : 0<R) (hH : 0<H) (hL : 0<L)
    (hh : 0<rateAt t k ((L:ℝ)^k) S)
    (hm : rateAt t k ((L:ℝ)^k) S≤1/2)
    (hn : rateAt t k (((H*L:ℕ):ℝ)^k) R≤1/2)
    (j : ℕ) (hu : Positive u)
    (hk : u.length+j=k) (ha : L^u.length≤u.prod) (hb : u.prod≤(H*L)^u.length)
    (hl : l≤r) (h₀ : R≤x+l) (h₁ : x+↑(r+u.sum+2*j*(H*L))≤S)
    (h₂ : ((r-l:ℕ):ℝ)≤B) :
    ‖∑ i∈Ioc l r,value x t u i‖≤fee H L B (rateAt t k ((L:ℝ)^k) S) j := by
  induction j generalizing l r u with
  | zero =>
    rw [Nat.add_zero] at hk
    subst k
    simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.cast_add,←add_assoc] at h₁
    exact terminal hu ht hx hr h₀ h₁ (by exact_mod_cast ha) (by exact_mod_cast hb) hh hm hn
  | succ j ih =>
    refine step_le hl h₂ hH (fee_nn _ _ _ hh _) ?_
    intro i h hi h₃ h₄
    apply ih
    · simp only [Positive,List.mem_cons,forall_eq_or_imp]
      exact ⟨hL.trans_le h₃,hu⟩
    · simp only [List.length_cons];omega
    · rw [List.prod_cons,List.length_cons,pow_succ']
      exact Nat.mul_le_mul h₃ ha
    · rw [List.prod_cons,List.length_cons,pow_succ']
      exact Nat.mul_le_mul h₄ hb
    · omega
    · exact h₀.trans (by gcongr;omega)
    · have h₅ := Nat.mul_le_mul_right L hi.le
      rw [List.sum_cons]
      refine le_trans ?_ h₁
      apply add_le_add le_rfl; apply Nat.cast_le.mpr
      rw [Nat.mul_succ,add_mul,two_mul (H*L)]
      omega
    · simpa only [Nat.add_sub_add_right] using h₂

theorem bound (ht : 0<t) (hx : 0<x) (hr : 0<R) (hH : 0<H) (hL : 0<L)
    (hh : 0<rateAt t k ((L:ℝ)^k) S)
    (hm : rateAt t k ((L:ℝ)^k) S≤1/2)
    (hn : rateAt t k (((H*L:ℕ):ℝ)^k) R≤1/2)
    (hl : l≤r) (h₀ : R≤x+l) (h₁ : x+↑(r+2*k*(H*L))≤S)
    (h₂ : ((r-l:ℕ):ℝ)≤B) :
    ‖∑ i∈Ioc l r,value x t [] i‖≤fee H L B (rateAt t k ((L:ℝ)^k) S) k :=
  iter ht hx hr hH hL hh hm hn k (by simp [Positive]) (zero_add k) (by simp) (by simp)
    hl h₀ (by simpa using h₁) h₂

end Van

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.VanFee
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Van

variable {ι : Type*} {s : Scale ι} {t B R S α : ι → ℝ}
    {H L : ι → ℕ} {k : ℕ} {a b h l c : ℝ}

theorem rateLaw (ht : Rate s t a) (hL : Count s L l) (hR : Rate s R b) (k : ℕ) :
    Rate s (fun i => rateAt (t i) k ((L i:ℝ)^k) (R i)) (a+k*l-(k+1)*b) := by
  have h := s.fixed (show 0<(k.factorial:ℝ) by positivity)
  exact (ht.mul ((hL.rate.pow k).mul (h.div (hR.pow (k+1))))).adjust (by push_cast;ring)

theorem feeRate (hB : Rate s B b) (hH : Count s H h) (hL : Count s L l)
    (hα : Rate s α c) (hb : 0<b) (hc : -b<c) (hh : 0<h) (hm : h+l<b) (k : ℕ) :
    ∃ e<b, Rate s (fun i => fee (H i) (L i) (B i) (α i) k) e := by
  have h₁ := s.fixed (by norm_num : (0:ℝ)<1)
  induction k with
  | zero => exact ⟨_,max_lt hb (by linarith : 0-c<b),h₁.add (h₁.div hα)⟩
  | succ k ih =>
    obtain ⟨e,he,hf⟩ := ih
    have hg := hB.mul (hH.rate.mul (hB.add (hH.rate.mul hf)))
    have hs := ((hg.real (1/2)).div hH.rate)
    have ht := ((hH.mul hL).rate.smul (by norm_num : (0:ℝ)<2)).add hs
    simp only [fee,step,sqrt_eq_rpow]
    refine ⟨_,?_,ht⟩
    · refine max_lt hm ?_
      rcases le_total b (h+e) with h'|h'
      · rw [max_eq_right h'];linarith
      · rw [max_eq_left h'];linarith

end Van

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.VanRates
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Van

variable {ι : Type*} {s : Scale ι} {t B R S α : ι → ℝ}
    {H L : ι → ℕ} {k : ℕ} {a b h l c : ℝ}

theorem params (ha : 0<a) (hb : 0<b) :
    ∃ (k : ℕ) (l h : ℝ), 0≤l ∧ 0<h ∧ h+l<b ∧
      -b<a+k*l-(k+1)*b ∧ a+k*l-(k+1)*b<0 ∧ a+k*(h+l)-(k+1)*b<0 := by
  by_cases hc : a<b
  · refine ⟨0,0,b/2,le_rfl,?_⟩
    push_cast
    constructor <;> [linarith; constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]]
  obtain ⟨k,hk⟩ := exists_nat_gt (a/b)
  have hk' := (div_lt_iff₀ hb).mp hk
  have hp : 0<(k:ℝ) := (by positivity : 0<a/b).trans hk
  let t := (a-b/2)/(k:ℝ)
  let y := b/4/(k:ℝ)
  have ht : (k:ℝ)*t=a-b/2 := mul_div_cancel₀ _ hp.ne'
  have hy : (k:ℝ)*y=b/4 := mul_div_cancel₀ _ hp.ne'
  refine ⟨k,b-t,y,?_,by unfold y;positivity,?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hp
    linarith
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith
  all_goals linarith

def Estimate (R B t E : ℝ) :=
  ∀ (x : ℝ) (l r : ℕ),0<x → l≤r → R≤x+l → x+r≤B →
    ‖∑ j∈Ioc l r,value x t [] j‖≤E

theorem small (ht : Rate s t a) (hR : Rate s R b) (hB : Rate s B b)
    (ha : 0<a) (hb : 0<b) :
    ∃ e<b,∀ᶠ i in s.l,Estimate (R i) (B i) (t i) (s.X i ^ e) := by
  obtain ⟨k,l,h,hl,hh,hm,h₀,h₁,h₂⟩ := params ha hb
  have hH := (s.rpower h).integer hh.le
  have hL := (s.rpower l).integer hl
  have hS := hB.smul (by norm_num : (0:ℝ)<2)
  have hα := rateLaw ht hL hS k
  have hβ := rateLaw ht (hH.mul hL) hR k
  obtain ⟨e,he,hf⟩ := feeRate hB hH hL hα hb h₀ hh hm k
  obtain ⟨e',he',he''⟩ := exists_between he
  have hsmall := (hH.mul hL).rate.smul (show (0:ℝ)<↑(2*k+1:ℕ) by positivity)
  have hhalf := s.fixed (by norm_num : (0:ℝ)<1/2)
  refine ⟨e',he'',?_⟩
  filter_upwards [ht.pos,hR.pos,hH.pos,hL.pos,hα.pos,hα.lt hhalf h₁,hβ.lt hhalf h₂,
    hsmall.lt hB hm,hf.lt (s.rpower e') he'] with i hi hr hp hq ha' hm' hn' hv hf'
  intro x l' r hx hl' h₁' h₂'
  refine le_trans (bound hi hx hr hp hq ha' hm'.le hn'.le hl' h₁' ?_ ?_) hf'.le
  · simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at hv ⊢
    have hu : (0:ℝ)≤(⌈s.X i ^ h+1⌉₊:ℝ)*(⌈s.X i ^ l+1⌉₊:ℝ) := by positivity
    linarith
  · exact le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) (by linarith)

end Van

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.VanUniform
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Van

variable {ι : Type*} {s : Scale ι} {t B R S α : ι → ℝ}
    {H L : ι → ℕ} {k : ℕ} {a b h l c : ℝ}

theorem variablePow (ht : Tendsto t s.l (𝓝 a)) :
    Rate s (fun i => s.X i ^ (t i)) a := by
  constructor
  · filter_upwards [s.rate.pos] with i hi
    exact rpow_pos_of_pos hi _
  apply ht.congr'
  filter_upwards [s.high] with i hi
  rw [log_rpow (by linarith : 0< s.X i),mul_div_cancel_right₀ _ (log_pos hi).ne']

theorem uniform (ha : 0<a) (hb : 0<b) (c : ℝ) :
    ∃ ε : ℝ,0<ε ∧ ∃ Y : ℝ,∀ X t : ℝ,Y≤X → 0<t → log t/log X∈Set.Icc a c →
      Estimate (X^(b-ε)) (X^(b+ε)) t (X^(b-ε)) := by
  by_contra! h
  let δ := fun n : ℕ => 1/((n:ℝ)+1)
  choose X t hx ht ht' hf using fun n : ℕ => h (δ n) (by unfold δ;positivity) (n:ℝ)
  have hs : Tendsto X atTop atTop := tendsto_atTop_mono hx tendsto_natCast_atTop_atTop
  have hδ : Tendsto δ atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_div_atTop _
  obtain ⟨a',h₁,f,h₂,h₃⟩ := isCompact_Icc.tendsto_subseq
    (x:=fun n => log (t n)/log (X n)) ht'
  let s : Scale ℕ := ⟨atTop,X ∘ f,hs.comp h₂.tendsto_atTop⟩
  have hv : Rate s (t ∘ f) a' := ⟨Eventually.of_forall fun i => ht _,h₃⟩
  have hr : Rate s (fun i => s.X i ^ (b-δ (f i))) b :=
    variablePow (by simpa using (hδ.comp h₂.tendsto_atTop).const_sub b)
  have hB : Rate s (fun i => s.X i ^ (b+δ (f i))) b :=
    variablePow (by simpa using (hδ.comp h₂.tendsto_atTop).const_add b)
  obtain ⟨e,he,hl⟩ := small hv hr hB (ha.trans_le h₁.1) hb
  obtain ⟨i,hi,hi'⟩ := (hl.and ((s.rpower e).lt hr he)).exists
  exact hf (f i) fun x l r hk hl' hy hz => (hi _ _ _ hk hl' hy hz).trans hi'.le

end Van

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.VanWave
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Van

open CircleMethod
variable {L R B E x z : ℝ} {m : ℤ} {l r : ℕ}

theorem identity (hL : 0<L) (m : ℤ) (x : ℝ) (j : ℕ) :
    wave m (log (x+j)/L)=value x (m/(2*π*L)) [] j := by
  simp only [value,phase,diff,stdExp_def,wave]
  congr 1
  push_cast
  have hp := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have hl := Complex.ofReal_ne_zero.mpr hL.ne'
  field_simp

theorem norms (T : Finset ℕ) (f : ℕ → ℝ) (m : ℤ) :
    ‖∑ j∈T,wave m (f j)‖=‖∑ j∈T,wave (m.natAbs:ℤ) (f j)‖ := by
  rcases le_total 0 m with h|h
  · rw [Int.natCast_natAbs,abs_of_nonneg h]
  · rw [Int.natCast_natAbs,abs_of_nonpos h,←RCLike.norm_conj]
    simp only [map_sum,wave,←Complex.exp_conj,map_mul,map_intCast,Complex.conj_I,
      Complex.conj_ofReal,Int.cast_neg,neg_mul,mul_neg]

theorem wave_bound (hL : 0<L) (he : Estimate R B (|(m:ℝ)|/(2*π*L)) E)
    (hx : 0<x) (hl : l≤r) (h₀ : R≤x+l) (h₁ : x+r≤B) :
    ‖∑ j∈Ioc l r,wave m (log (x+j)/L)‖≤E := by
  rw [norms]
  simp only [identity hL,Int.natCast_natAbs, Int.cast_abs]
  exact he _ _ _ hx hl h₀ h₁

theorem index_bound (hL : 0<L) (he : Estimate R B (|(m:ℝ)|/(2*π*L)) E)
    (hl : l≤r) (h₀ : R≤(l:ℝ)+1) (h₁ : (r:ℝ)+1≤B) :
    ‖∑ j∈Ioc l r,wave m (log (j+1:ℕ)/L)‖≤E := by
  simpa only [Nat.cast_add,Nat.cast_one,add_comm] using
    wave_bound hL he (by norm_num : (0:ℝ)<1) hl (by linarith) (by linarith)

theorem move_bound (he : Estimate R B (|(m:ℝ)|/(2*π)) E)
    (hz : 0<z) (hz' : z<1) (h₀ : R≤1/z-1) (h₁ : 1/z-1+r≤B) :
    ‖∑ j∈range r,wave m (move z j)‖≤E := by
  have hx := sub_pos.mpr ((one_lt_div hz).mpr hz')
  have h : Estimate R B (|(m:ℝ)|/(2*π*1)) E := by simpa using he
  have hw := wave_bound zero_lt_one h hx (Nat.zero_le r) (by simpa using h₀) h₁
  simp only [div_one] at hw
  rw [←mul_one E,←wave_unit m (log z)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  rw [←norm_mul,sum_mul]
  apply congrArg norm
  refine sum_bij' (fun j _ => j+1) (fun j _ => j-1) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [mem_range,mem_Ioc] at *;omega
  · intro j hj; simp only [mem_range,mem_Ioc] at *;omega
  · intro j _;omega
  · intro j hj;rw [mem_Ioc] at hj;omega
  · intro j _
    rw [←wave_add,←log_mul (by positivity) hz.ne',move]
    congr 2
    push_cast
    field_simp
    ring

end Van

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.GramSchur
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Gram

variable {F : Finset ℤ} {a b : ℤ → ℂ} {W : ℤ → ℤ → ℝ} {A P E : ℝ}

theorem schur (ha : ∀ m∈F, (∑ n∈F,W m n * ‖a n‖^2)≤E)
    (hs : ∀ m n,W m n=W n m) (hp : ∀ m n,0≤W m n) (b : ℤ → ℂ) :
    (∑ m∈F,∑ n∈F,(‖b m‖*‖a m‖)*(‖b n‖*‖a n‖)*W m n) ≤ mass F b * E := by
  have h : (∑ m∈F,∑ n∈F,‖b m‖^2*(W m n*‖a n‖^2))≤ mass F b*E := by
    rw [mass,sum_mul]
    apply sum_le_sum
    intro m hm
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (ha m hm) (by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2 by norm_num)
  rw [two_mul (mass F b*E)]
  refine le_trans ?_ (add_le_add h h)
  conv_rhs => arg 2;rw [sum_comm]
  rw [←sum_add_distrib,mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [←sum_add_distrib,mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [hs n m]
  linarith only [mul_nonneg (hp m n) (sq_nonneg (‖b m‖*‖a n‖-‖b n‖*‖a m‖))]

def near (Q : ℕ) (m : ℤ) := Icc (m-Q) (m+Q)

theorem near_count (Q : ℕ) (m : ℤ) : (near Q m).card=2*Q+1 := by
  rw [near,Int.card_Icc]
  omega

theorem far {Q : ℕ} {m n : ℤ} (h : n∉near Q m) : (Q:ℤ)< |m-n| := by
  simp only [near,mem_Icc] at h
  rw [lt_abs]
  omega

theorem near_mass (ha : Budget F A P a) (Q : ℕ) (m : ℤ) :
    (∑ n∈F ∩ near Q m,‖a n‖^2) ≤ (2*(Q:ℝ)+1)*P^2 := by
  calc
    _ ≤ ∑ _n∈F ∩ near Q m,P^2 := sum_le_sum fun n hn =>
      pow_le_pow_left₀ (norm_nonneg _) (ha.max n (mem_inter.mp hn).1) _
    _ ≤ ∑ _n∈near Q m,P^2 := sum_le_sum_of_subset_of_nonneg inter_subset_right (by intros;positivity)
    _ = _ := by rw [sum_const,near_count,nsmul_eq_mul];push_cast;rfl

end Gram

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.GramKernel
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Gram

variable {F : Finset ℤ} {a b : ℤ → ℂ} {A P E : ℝ}
  {J Q : ℕ} {x : ℕ → ℝ}

def link (J : ℕ) (x : ℕ → ℝ) (m n : ℤ) := ∑ j∈range J, wave (m-n) (x j)

def bill (Q J : ℕ) (A P E : ℝ) := J*((2*(Q:ℝ)+1)*P^2)+E*A

def Sparse (F : Finset ℤ) (Q J : ℕ) (x : ℕ → ℝ) (E : ℝ) :=
  ∀ m∈F,∀ n∈F,(Q:ℤ)< |m-n| → ‖link J x m n‖≤E

theorem sym (J : ℕ) (x : ℕ → ℝ) (m n : ℤ) :
    ‖link J x m n‖ = ‖link J x n m‖ := by
  rw [←RCLike.norm_conj (link J x n m)]
  simp only [link,map_sum,←wave_diff,map_mul,starRingEnd_self_apply]
  exact congrArg norm (sum_congr rfl fun _ _ => mul_comm ..)

theorem row (ha : Budget F A P a) (hs : Sparse F Q J x E) (he : 0≤E) {m : ℤ} (hm : m∈F) :
    (∑ n∈F,‖link J x m n‖*‖a n‖^2) ≤ bill Q J A P E := by
  let W := near Q m
  unfold bill
  rw [←sum_sdiff (show F ∩ W ⊆ F from inter_subset_left),add_comm,show F \ (F ∩ W) = F \ W by ext;simp]
  apply add_le_add
  · apply le_trans _ (mul_le_mul_of_nonneg_left (near_mass ha Q m) (Nat.cast_nonneg J))
    rw [mul_sum]
    refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    unfold link
    refine (norm_sum_le _ _).trans ?_
    simp [wave_unit]
  · have h : (∑ n∈F\W,‖a n‖^2) ≤ A :=
      (sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros;positivity)).trans ha.l2
    apply le_trans _ (mul_le_mul_of_nonneg_left h he)
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    exact mul_le_mul_of_nonneg_right (hs _ hm _ (mem_sdiff.mp hn).1
      (far (mem_sdiff.mp hn).2)) (sq_nonneg _)

theorem expand (F : Finset ℤ) (a b : ℤ → ℂ) (J : ℕ) (x : ℕ → ℝ) :
    (∑ j∈range J,‖poly F (fun m => b m*a m) (x j)‖^2) =
      ‖∑ m∈F,∑ n∈F, (b m*a m*conj (b n*a n))*link J x m n‖ := by
  have h (y : ℝ) (m n : ℤ) :
      b m*a m*wave m y*conj (b n*a n*wave n y) =
        (b m*a m*conj (b n*a n))*wave (m-n) y := by
    rw [map_mul,←wave_diff];ring
  have he : (↑(∑ j∈range J,‖poly F (fun m => b m*a m) (x j)‖^2:ℝ):ℂ) =
      ∑ m∈F,∑ n∈F, (b m*a m*conj (b n*a n))*link J x m n := by
    simp only [Complex.ofReal_sum,←eval_pair,poly,map_sum,sum_mul_sum,h]
    simp only [link,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_comm
  rw [←he, Complex.norm_real,Real.norm_of_nonneg (by positivity)]

end Gram

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.GramDual
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Gram

variable {F : Finset ℤ} {a b : ℤ → ℂ} {A P E : ℝ}
  {J Q : ℕ} {x : ℕ → ℝ}

theorem direct (ha : Budget F A P a) (hs : Sparse F Q J x E) (he : 0≤E)
    (b : ℤ → ℂ) :
    (∑ j∈range J,‖poly F (fun m => b m*a m) (x j)‖^2) ≤ mass F b * bill Q J A P E := by
  rw [expand]
  apply le_trans _ (schur (a:=a) (W:=fun m n => ‖link J x m n‖) (F:=F) (fun _ h => row ha hs he h) (sym J x) (fun _ _ => norm_nonneg _) b)
  apply le_trans (norm_sum_le _ _)
  refine sum_le_sum fun m _ => ?_
  apply le_trans (norm_sum_le _ _)
  exact sum_le_sum fun n _ => by simp only [norm_mul,RCLike.norm_conj];exact le_rfl

def tensor (a : ℤ → ℂ) (J : ℕ) (x : ℕ → ℝ) (v : ℕ → ℂ) (m : ℤ) :=
  ∑ j∈range J,v j*(a m*wave m (x j))

theorem diagonal (F : Finset ℤ) (a : ℤ → ℂ) (J : ℕ) (x : ℕ → ℝ) (v : ℕ → ℂ) :
    mass F (tensor a J x v) =
      ‖∑ j∈range J,v j * poly F (fun m => conj (tensor a J x v m)*a m) (x j)‖ := by
  have ht : (↑(mass F (tensor a J x v)):ℂ) =
      ∑ j∈range J,v j * poly F (fun m => conj (tensor a J x v m)*a m) (x j) := by
    simp only [mass,Complex.ofReal_sum,←eval_pair,poly,mul_sum]
    rw [sum_comm (s:=range J)]
    apply sum_congr rfl
    intro m _
    conv_lhs => arg 1;unfold tensor
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [←ht,Complex.norm_real,Real.norm_of_nonneg (by unfold mass;positivity)]

theorem dual (ha : Budget F A P a) (hs : Sparse F Q J x E) (he : 0≤E) (v : ℕ → ℂ) :
    mass F (tensor a J x v) ≤ (∑ j∈range J,‖v j‖^2)*bill Q J A P E := by
  let b := fun m => conj (tensor a J x v m)
  have hm : mass F b=mass F (tensor a J x v) := by simp [b,mass]
  have hd := direct ha hs he b
  rw [hm] at hd
  have hn : 0≤ mass F (tensor a J x v) := by unfold mass;positivity
  rcases hn.eq_or_lt with h|h
  · have hA := le_trans (show 0≤ mass F a by unfold mass;positivity) ha.l2
    rw [←h];unfold bill;positivity
  apply le_of_mul_le_mul_left _ h
  conv_lhs => rw [←sq,diagonal]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _)
  simp only [norm_mul]
  apply le_trans (sum_mul_sq_le_sq_mul_sq ..)
  rw [mul_left_comm (mass _ _) _ (bill ..)]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

end Gram

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.GramBound
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Gram

variable {F : Finset ℤ} {a b : ℤ → ℂ} {A P E : ℝ}
  {J Q : ℕ} {x : ℕ → ℝ}
variable {c : ℕ → ℂ} {h z u : ℝ} {N : ℕ}

def energy (F : Finset ℤ) (a : ℤ → ℂ) (J : ℕ) (x : ℕ → ℝ) (u : ℝ) :=
  ∑ j∈range J,‖poly F a (u+x j)‖^2

theorem plane (ha : Budget F A P a) (hs : Sparse F Q J x E) (he : 0≤E) (hc : ∀ j,‖c j‖=1)
    (b : ℤ → ℂ) (u : ℝ) :
    mass F (rightWeight F b a (range J) c x u) ≤
      energy F b J x u * bill Q J A P E := by
  have hd := dual ha hs he (fun j => conj (c j*poly F b (u+x j)))
  simpa only [RCLike.norm_conj,norm_mul,hc,one_mul,mass,rightWeight,tensor,energy] using hd

theorem samples (ha : Budget F A P a) (hs : Sparse F Q J x E) (he : 0≤E) (hc : ∀ j,‖c j‖=1)
    (hb : band F h) (hh : 0<h) (hm : h*N=2*π)
    (b : ℤ → ℂ) (u : ℝ) (v : ℕ → ℝ) (hv : ∀ n∈range N,v n∈slot h n) :
    (∑ n∈range N, ‖foldSum F b a (range J) c x u (v n)‖^2) ≤
      (3*N)*(energy F b J x u * bill Q J A P E) := by
  have ht := sample_right F b a (range J) c x hb hh hm u v hv
  rw [←middle,middle_eq,←hm] at ht
  apply le_of_mul_le_mul_left _ hh
  apply ht.trans
  rw [show (h*(3*N*_) : ℝ) = 3*(h*N*(energy F b J x u*bill Q J A P E)) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (plane ha hs he hc b u) (by positivity)) (by norm_num)

theorem from_wave {R B z : ℝ} (hz : 0<z) (hz' : z<1)
    (h₀ : R≤1/z-1) (h₁ : 1/z-1+J≤B)
    (hv : ∀ m∈F,∀ n∈F,(Q:ℤ)< |m-n| →
      Van.Estimate R B (|((m-n:ℤ):ℝ)|/(2*π)) E) :
    Sparse F Q J (move z) E :=
  fun _ hm _ hn h => Van.move_bound (hv _ hm _ hn h) hz hz' h₀ h₁

end Gram

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.KernelWave
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Kernel

def seq (N : ℕ) (x : ℝ) := ∑ j∈range N,wave j x

def disk (N : ℕ) (x : ℝ) := seq N x ^ 2 * conj (seq (2*N) x)

theorem wave_scale (i : ℤ) (x : ℝ) (n : ℕ) :
    wave i x ^ n = wave i (n*x) := by
  rw [wave,← Complex.exp_nat_mul,wave];push_cast;ring_nf

theorem seq_geom (N : ℕ) (x : ℝ) :
    seq N x * (wave 1 x - 1) = wave 1 (N*x) - 1 := by
  rw [←wave_scale,←geom_sum_mul]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [wave_scale]
  simp [wave,mul_assoc,mul_left_comm]

theorem seq_le (N : ℕ) (x : ℝ) : ‖seq N x‖≤N := by
  refine (norm_sum_le _ _).trans ?_
  simp [wave_unit]

theorem half_angle {x : ℝ} (hx : 0≤x) (hy : x≤2*π-1) :
    x ≤ 32*|sin (x/2)| := by
  have hπ := Real.pi_lt_four
  have hp : (1:ℝ)/2 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith
  rcases le_total x π with h|h
  · have hm := mul_le_sin (x:=x/2) (by linarith) (by linarith)
    nlinarith [le_abs_self (sin (x/2))]
  · have hm := mul_le_sin (x:=π-x/2) (by linarith) (by linarith)
    rw [sin_pi_sub] at hm
    nlinarith [le_abs_self (sin (x/2)),mul_le_mul_of_nonneg_left
      (show 1/2≤π-x/2 by linarith) (show 0≤2/π by positivity)]

theorem first_gap {x : ℝ} (hx : |x|≤2*π-1) : |x|≤16*‖wave 1 x - 1‖ := by
  have h : |sin (|x|/2)|=|sin (x/2)| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,neg_div,sin_neg,abs_neg]
  have e := half_angle (abs_nonneg x) hx
  rw [h] at e
  rw [wave,Int.cast_one,one_mul,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num: (0:ℝ)<2)]
  linarith

theorem decay {x : ℝ} (hx : |x|≤2*π-1) (N : ℕ) : |x| *‖seq N x‖≤32 := by
  have e := congrArg norm (seq_geom N x)
  rw [norm_mul] at e
  have h := norm_sub_le (wave 1 (N*x)) 1
  rw [wave_unit,norm_one,←e] at h
  nlinarith [mul_le_mul_of_nonneg_right (first_gap hx) (norm_nonneg (seq N x))]

end Kernel

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.KernelGrid
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Kernel

def θ (N j : ℕ) := 2*π/(4*N)*j

def radius (N : ℕ) (m : ℤ) := |m|≤(2:ℤ)*N

theorem ω (N : ℕ) (m : ℤ) (j : ℕ) :
    wave m (θ N j) = wave 1 (m*(2*π/(4*N))) ^ j := by
  rw [wave_scale]
  unfold θ wave
  push_cast
  ring_nf

theorem orth {N : ℕ} (hN : 0<N) (x : ℝ) {m : ℤ} (hm : radius N m) :
    ∑ j ∈ range (4*N),wave m (x-θ N j) =
      if m=0 then (4:ℂ)*N else 0 := by
  by_cases hz : m=0
  · simp [hz,wave]
  rw [ite_eq_right hz]
  let δ := (m:ℝ)*(2*π/(4*N))
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hδ : δ≠0 := mul_ne_zero (Int.cast_ne_zero.mpr hz) (by positivity)
  have he : |δ|≤2*π-1 := by
    have h : |(m:ℝ)| ≤ 2*N := by unfold radius at hm;exact_mod_cast hm
    rw [show δ=(m:ℝ)*(2*π/(4*N)) by rfl,abs_mul,abs_of_pos (by positivity:0<2*π/(4*(N:ℝ)))]
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0≤2*π/(4*N))).trans ?_
    rw [show 2*(N:ℝ)*(2*π/(4*N))=π by field_simp;ring]
    linarith [Real.pi_gt_three]
  have hu : wave 1 δ - 1≠0 := by
    intro ht
    have h := first_gap he
    rw [ht,norm_zero,mul_zero] at h
    exact hδ (abs_nonpos_iff.mp h)
  have ht : ∑ j∈range (4*N),wave 1 δ ^ j = 0 := by
    apply mul_right_cancel₀ hu
    rw [geom_sum_mul,zero_mul,wave_scale]
    rw [show ((4*N:ℕ):ℝ)*δ= m*(2*π) by dsimp [δ];push_cast;field_simp]
    rw [wave,show ((1:ℤ):ℂ)*Complex.I*↑((m:ℝ)*(2*π)) =
      (m:ℂ)*(2*Real.pi*Complex.I) by push_cast;ring,Complex.exp_int_mul_two_pi_mul_I,sub_self]
  simp_rw [wave_sub,ω]
  rw [←mul_sum,←map_sum,ht,map_zero,mul_zero]

theorem seq_mass {N : ℕ} (hN : 0<N) (x : ℝ) :
    ∑ j∈range (4*N),‖seq N (x-θ N j)‖^2 = 4*(N:ℝ)*N := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,←eval_pair,seq,map_sum,sum_mul_sum,wave_diff]
  rw [sum_comm]
  calc
    _ = ∑ _i∈range N, (4:ℂ)*N := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_comm,sum_eq_single_of_mem i hi]
      · rw [orth hN x (by unfold radius;rw [abs_le];omega), ite_eq_left (by omega)]
      · intro b hb hh
        rw [orth hN x (by unfold radius;rw [abs_le];simp only [mem_range] at hi hb;omega),
          ite_eq_right (by omega)]
    _ = _ := by simp;ring

end Kernel

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ArcPos
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Arc
open Kernel

variable {N Q : ℕ} {x E : ℝ} {u : ℕ → ℝ}

def step (N : ℕ) := 2*π/(4*(N:ℝ))
def sq (N : ℕ) (x : ℝ) := ‖seq N x‖^2
def lift (N : ℕ) (u : ℕ → ℝ) (x : ℝ) :=
  ∑ j∈range (4*N), u j * sq N (x-θ N j)

theorem step_pos (hN : 0<N) : 0< step N := by unfold step;positivity

theorem close (hx : |x|≤ step N) (hn : 0<N) : (N:ℝ)^2≤256*sq N x := by
  by_cases h : x=0
  · simp [h,sq,Kernel.seq]
    nlinarith [sq_nonneg (N:ℝ)]
  have he : |(N:ℝ)*x|≤2*π-1 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    apply (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans
    rw [step,show (N:ℝ)*(2*π/(4*N)) = π/2 by field_simp;norm_num]
    linarith [pi_gt_three]
  have hl := first_gap he
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),←seq_geom,norm_mul] at hl
  have hu : ‖wave 1 x - 1‖≤|x| := by
    simpa only [wave,Int.cast_one,one_mul,Real.norm_eq_abs] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=x))
  have ht : (N:ℝ)≤16*‖seq N x‖ := by
    apply le_of_mul_le_mul_right _ (abs_pos.mpr h)
    rw [mul_assoc]
    exact hl.trans (by gcongr)
  refine (pow_le_pow_left₀ (by positivity) ht 2).trans ?_
  rw [mul_pow,sq]
  norm_num

theorem hit (hn : 0<N) (hu : ∀ j∈range (4*N),0≤u j)
    {j : ℕ} (hj : j∈range (4*N)) (hx : |x-θ N j|≤ step N) :
    u j*N^2≤256*lift N u x := by
  have hh : u j*(N:ℝ)^2≤u j*(256*sq N (x-θ N j)) :=
    mul_le_mul_of_nonneg_left (close hx hn) (hu _ hj)
  rw [mul_left_comm] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply single_le_sum _ hj
  exact fun i h => mul_nonneg (hu _ h) (sq_nonneg _)

end Arc

end ChenMoving.Mellin
end
end
