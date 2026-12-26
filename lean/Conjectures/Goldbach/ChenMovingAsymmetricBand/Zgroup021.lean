import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup020
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup018
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup017

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeMean
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

open ChenMoving.Box
variable {c : ℕ → ℂ} {F : Finset ℤ} {a : ℤ → ℂ} {X A P E h δ Z o L : ℝ} 
    {Q N K J T : ℕ} {i j k l : ℕ}
variable {α : Type*} {U : Finset α} {S : Finset ℕ}
    {x z w : α → ℝ} {v : α → ℕ → ℝ} {E' H M D : ℝ} {Q' : ℕ}

def plane (h δ : ℝ) (x z : α → ℝ) (p : α) :=
  (ix δ (z p),ix h (x p))

def cell (h δ : ℝ) (x z w : α → ℝ) :=
  Arc.bin (plane h δ x z) (fun p => ix h (w p))

def rounded (F : Finset ℤ) (a : ℤ → ℂ) (c : ℕ → ℂ) (J : ℕ) (h δ o x z w : ℝ) (k : ℕ) :=
  val F a c J h δ (ix δ z,ix h x) (moved h o x w k)

def fee (N K T Q Q' J : ℕ) (S : Finset ℕ) (h δ Z A P E E' D M H : ℝ) :=
  Arc.price K Q' E' S D M (highPrice T J δ h Z A P)
    (lowPrice T N Q J A P E*H)

structure Frame (U : Finset α) (S : Finset ℕ) (x z w : α → ℝ)
    (N K T : ℕ) (h δ o L : ℝ) : Prop where
  Kpos : 0<K
  Tpos : 0<T
  Lpos : 0<L
  mesh : L*Arc.step K=h
  inPlane : ∀ p∈U,Edge.plane h δ x z p ∈ square N
  count : ∀ p∈U,ix h (w p)∈range (4*K)
  xp : ∀ p∈U,0≤x p
  wp : ∀ p∈U,0≤w p
  bumps : ∀ p∈U,∀ k∈S,ix h (bump (w p) k)∈range (4*K)
  low : ∀ p∈U,∀ k∈S,o-log T+h≤bump (w p) k

theorem Frame.cover (ht : Frame U S x z w N K T h δ o L)
    (s : Setting F a J N h δ Z A P)
    (hv : ∀ p∈U,∀ k∈S,v p k≤0 ∨
      (x p+soft (bump (w p) k-o)<2*π ∧ v p k≤rounded F a c J h δ o (x p) (z p) (w p) k)) :
    Arc.covers K S (bandShift L) U (values F a c J N T h δ o)
      (plane h δ x z) (fun p => ix h (w p)) v := by
  intro p hp k hk
  rcases hv p hp k hk with he|⟨hy,he⟩
  · exact .inl he
  right
  have hw := ht.wp p hp
  have hb : 0≤bump (w p) k := add_nonneg hw (log_nonneg (by exact_mod_cast Nat.succ_pos k))
  have ho := open_bump s.pos s.grid (ht.xp p hp) hb ht.Tpos (ht.low p hp k hk) hy
  let j := ix h (bump (w p) k)
  refine ⟨j,ht.bumps p hp k hk,?_,bump_close ht.Lpos ht.mesh s.pos hw k⟩
  unfold values table plane
  rw [ite_eq_left ho]
  exact he

theorem mean (hc : ∀ j,‖c j‖=1) (ht : Frame U S x z w N K T h δ o L)
    (s : Setting F a J N h δ Z A P)
    (hv : ∀ p∈U,∀ k∈S,v p k≤0 ∨
      (x p+soft (bump (w p) k-o)<2*π ∧ v p k≤rounded F a c J h δ o (x p) (z p) (w p) k))
    (hg : Arc.good Q' K S (bandShift L) E') (he' : 0≤E') (he : 0≤E)
    (hs : ∀ p∈U,Gram.Sparse F Q J (move (δ*ix δ (z p))) E)
    (hd : ((pairs U (cell h δ x z w)).card:ℝ)≤D) (hm : (U.card:ℝ)≤M)
    (ha : (∑ p∈U,trace F a J h δ (plane h δ x z p))≤H) :
    (∑ p∈U,∑ k∈S,v p k)≤fee N K T Q Q' J S h δ Z A P E E' D M H := by
  refine Arc.mean ht.Kpos (ht.cover s hv) hg he' ht.inPlane ht.count
    (fun _ _ _ _ => values_nn ..) hd hm (s.volume hc K T o) ?_
  have hA := le_trans (show 0≤ mass F a by unfold mass;positivity) s.budget.l2
  have hl : 0≤lowPrice T N Q J A P E := by unfold lowPrice Gram.bill;positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left ha hl)
  rw [mul_sum]
  exact sum_le_sum fun p hp => s.energy hc K T o (hs p hp) he

end Edge

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleLow
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
variable {x z : ℝ} {m : ℤ} {i j l r J : ℕ}

theorem signed_sum (x : ℝ) (hz : 0<z) (hm : m≠0) (h : |(m:ℝ)| *z≤1)
    (hr : z*r≤1) (l : ℕ) :
    ‖∑ j∈Ico l r,wave m (x+move z j)‖≤1+1/(|(m:ℝ)| *z/(4*π)) := by
  rcases lt_or_gt_of_ne (Int.cast_ne_zero (α:=ℝ) |>.mpr hm) with hl|hl
  · rw [abs_of_neg hl,←Int.cast_neg] at h ⊢
    have ht := pos_sum x hz (by rw [Int.cast_neg];linarith : (0:ℝ)<(-m:ℤ)) h hr l
    simp_rw [wave_neg,←map_sum,RCLike.norm_conj] at ht
    exact ht
  rw [abs_of_pos hl] at h ⊢
  exact pos_sum x hz hl h hr l

def toll (m : ℤ) : ℝ := if m=0 then 1 else 20*|(m:ℝ)|⁻¹

theorem toll_nn (m : ℤ) : 0≤toll m := by unfold toll;split <;> positivity

theorem low_wave (x : ℝ) (hz : 0<z) (h : z*|(m:ℝ)|≤1)
    (hr : z*r≤1) (l : ℕ) :
    z*‖∑ j∈Ico l r,wave m (x+move z j)‖≤toll m := by
  by_cases hm : m=0
  · subst m
    simp only [wave,Int.cast_zero,zero_mul,Complex.exp_zero,sum_const,
      nsmul_eq_mul,mul_one,Complex.norm_natCast,Nat.card_Ico,toll,ite_true]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le ..)) hz.le).trans hr
  rw [toll,ite_eq_right hm]
  rw [mul_comm] at h
  apply le_trans (mul_le_mul_of_nonneg_left (signed_sum x hz hm h hr l) hz.le)
  have hp := abs_pos.mpr ((Int.cast_ne_zero (α:=ℝ)).mpr hm)
  rw [mul_add,mul_one,show z*(1/(|(m:ℝ)| *z/(4*π))) = 4*π*|(m:ℝ)|⁻¹ by field_simp]
  have h₁ : z ≤ |(m:ℝ)|⁻¹ := by rw [←one_div,le_div_iff₀ hp,mul_comm]; exact h
  have h₂ := mul_le_mul_of_nonneg_right pi_lt_four.le (inv_nonneg.mpr hp.le)
  linarith only [h₁,h₂,inv_nonneg.mpr hp.le]

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SingleToll
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
open ChenMoving.Box
namespace Single
variable {Z t : ℝ} {i j J : ℕ} {m : ℤ} {a : ℤ → ℂ} {F : Finset ℤ} {S : Finset ℕ} {h δ A P : ℝ} {N : ℕ}

def totalToll (N : ℕ) := 1+40*(harmonic N:ℝ)

theorem sum_toll (hh : 0<h) (he : h*N=2*π) (hb : band F h) :
    (∑ m∈F,toll m) ≤ totalToll N := by
  let U := (Icc 1 N).image (fun n : ℕ => (n:ℤ))
  let V := (Icc 1 N).image (fun n : ℕ => -(n:ℤ))
  have hi : ∀ m∈U,0< m := by
    intro m hm
    obtain ⟨n,h,rfl⟩ := mem_image.mp hm
    have := (mem_Icc.mp h).1
    omega
  have hj : ∀ m∈V,m<0 := by
    intro m hm
    obtain ⟨n,h,rfl⟩ := mem_image.mp hm
    have := (mem_Icc.mp h).1
    omega
  have hs : F ⊆ insert 0 (U∪V) := by
    intro m hm
    have hp : |(m:ℝ)|≤(N:ℝ) :=
      le_of_mul_le_mul_left ((hb m hm).trans (by linarith only [he,pi_gt_three])) hh
    have hl : |m|≤(N:ℤ) := by exact_mod_cast hp
    rw [←Int.natCast_natAbs] at hl
    apply mem_insert.mpr
    rcases lt_trichotomy m 0 with hm|hm|hm
    · exact Or.inr (mem_union.mpr (Or.inr (mem_image.mpr
        ⟨m.natAbs,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩)))
    · exact Or.inl hm
    · exact Or.inr (mem_union.mpr (Or.inl (mem_image.mpr
        ⟨m.natAbs,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩)))
  have hd : Disjoint U V := disjoint_left.mpr fun m a b => (hi m a).asymm (hj m b)
  have h₀ : (0:ℤ)∉U∪V := fun h => (mem_union.mp h).elim
    (fun h => lt_irrefl _ (hi 0 h)) (fun h => lt_irrefl _ (hj 0 h))
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs fun m _ _ => toll_nn m)
  rw [sum_insert h₀,sum_union hd]
  have hu : (∑ m∈U,toll m)=20*(harmonic N:ℝ) := by
    unfold U
    rw [sum_image (by intro m _ n _ h;exact Int.natCast_inj.mp h),
      harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
    apply sum_congr rfl
    intro n hn
    have h := (mem_Icc.mp hn).1
    simp [toll,show n≠0 by omega]
  have hv : (∑ m∈V,toll m)=20*(harmonic N:ℝ) := by
    unfold V
    rw [sum_image (by intro m _ n _ h;exact Int.natCast_inj.mp (neg_inj.mp h)),
      harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
    apply sum_congr rfl
    intro n hn
    have h := (mem_Icc.mp hn).1
    simp [toll,show n≠0 by omega]
  rw [hu,hv,totalToll,toll,ite_eq_left rfl]
  linarith

end Single

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ClipGrid
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Clip
open Kernel Single
variable {J i j l r : ℕ}

def center (J i : ℕ) := (i:ℤ)-2*J
def angle (J i : ℕ) := π-θ J i

theorem central (hi : i∈range (4*J)) : |(center J i:ℝ)|≤2*J := by
  have hc : |center J i|≤(2:ℤ)*J := by
    unfold center
    rw [mem_range] at hi
    rw [abs_le]
    omega
  exact_mod_cast hc

theorem angle_eq (hj : 0<J) (i : ℕ) :
    |angle J i| = 2*π/(4*J)*|(center J i:ℝ)| := by
  have h : angle J i=2*π/(4*J)*(-(center J i:ℝ)) := by
    simp only [angle,θ,center]
    push_cast;field_simp;ring
  rw [h,abs_mul,abs_of_pos (by positivity : 0<2*π/(4*J)),abs_neg]

theorem cost (hj : 0<J) : (∑ i∈range (4*J),toll (center J i)) ≤ totalToll (16*J) := by
  rw [←sum_image (f:=toll) (g:=center J) (by
    intro x _ y _ he;unfold center at he;omega)]
  apply sum_toll (h:=2*π/((16*J:ℕ):ℝ)) (by positivity) (div_mul_cancel₀ _ (by positivity))
  intro m hm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
  refine (mul_le_mul_of_nonneg_left (central hi) (by positivity : (0:ℝ)≤2*π/((16*J:ℕ):ℝ))).trans ?_
  push_cast;field_simp;linarith [pi_lt_four]

theorem short (hj : 0<J) (hi : i∈range (4*J)) (hr : r≤J) :
    ‖Kernel.seq r (angle J i)‖ ≤ 4*J*toll (center J i) := by
  by_cases h : center J i=0
  · rw [toll,ite_eq_left h,mul_one]
    exact (seq_le ..).trans ((Nat.cast_le.mpr hr).trans (by linarith [Nat.cast_nonneg (α:=ℝ) J]))
  have hx : |angle J i|≤2*π-1 := by
    rw [angle_eq hj]
    apply (mul_le_mul_of_nonneg_left (central hi) (by positivity : (0:ℝ)≤2*π/(4*J))).trans
    rw [show 2*π/(4*J)*(2*J) = π by field_simp;norm_num]
    linarith [pi_gt_three]
  have hy := decay hx r
  rw [angle_eq hj] at hy
  have hz : 0< |(center J i:ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr h)
  rw [toll,ite_eq_right h]
  apply le_of_mul_le_mul_left _ (show 0<2*π/(4*J)*|(center J i:ℝ)| by positivity)
  apply hy.trans
  field_simp
  linarith [pi_gt_three]

end Clip

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ClipWindow
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Clip
open Kernel Single
variable {J i j l r : ℕ}

def coeff (J i j : ℕ) := wave j (angle J i)

def row (J i l r : ℕ) := ∑ k∈Ico l r,conj (coeff J i k)

theorem coeff_norm (J i j : ℕ) : ‖coeff J i j‖=1 := wave_unit ..

theorem row_norm (hj : 0<J) (hi : i∈range (4*J)) (hl : l≤r) (hr : r≤J) :
    ‖row J i l r‖≤8*J*toll (center J i) := by
  have h : (∑ k∈Ico l r,coeff J i k) =
      Kernel.seq r (angle J i) - Kernel.seq l (angle J i) := by
    rw [eq_sub_iff_add_eq',Kernel.seq,Kernel.seq]
    exact sum_range_add_sum_Ico _ hl
  rw [row,←map_sum,RCLike.norm_conj,h]
  apply (norm_sub_le ..).trans
  exact (add_le_add (short hj hi hr) (short hj hi (hl.trans hr))).trans_eq (by ring)

theorem fourier (hj : 0<J) (hr : r≤J) (f : ℕ → ℂ) :
    (4*(J:ℂ))*(∑ k∈Ico l r,f k) =
      ∑ i∈range (4*J),row J i l r*(∑ j∈range J,coeff J i j*f j) := by
  have he (i k j : ℕ) : conj (coeff J i k)*(coeff J i j*f j) =
      wave ((j:ℤ)-k) (π-θ J i)*f j := by
    rw [←wave_diff,coeff,coeff,angle];ring
  simp only [row,sum_mul]
  simp only [mul_sum,he]
  rw [sum_comm (s:=range (4*J))]
  apply sum_congr rfl
  intro k hk
  rw [sum_comm]
  have ha : k<J := (mem_Ico.mp hk).2.trans_le hr
  rw [sum_eq_single_of_mem k (mem_range.mpr ha)]
  · rw [←sum_mul,orth hj π (by unfold radius;rw [abs_le];omega),ite_eq_left (by omega)]
  · intro j hj' he'
    rw [mem_range] at hj'
    rw [←sum_mul,orth hj π (by unfold radius;rw [abs_le];omega),ite_eq_right (by omega),zero_mul]

theorem interval (hj : 0<J) (hl : l≤r) (hr : r≤J) (f : ℕ → ℂ) :
    ‖∑ k∈Ico l r,f k‖ ≤
      ∑ i∈range (4*J),2*toll (center J i)*‖∑ j∈range J,coeff J i j*f j‖ := by
  apply le_of_mul_le_mul_left _ (show 0<(4:ℝ)*J by positivity)
  have h := norm_sum_le (range (4*J)) (fun i => row J i l r*(∑ j∈range J,coeff J i j*f j))
  rw [←fourier hj hr f,norm_mul,show ‖(4:ℂ)*(J:ℂ)‖=4*(J:ℝ) by simp] at h
  refine h.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (row_norm hj hi hl hr) (norm_nonneg _)).trans_eq (by ring)

end Clip

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ClipSum
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Clip
open Kernel Single
variable {J i j l r : ℕ}

variable {α β : Type*} {U : Finset α} {W : Finset (α×β)} {S : Finset β}
  {B : ℝ} {l₀ r₀ : α → ℕ} {f : α → ℕ → ℂ}

theorem intervals (hj : 0<J) (hl : ∀ p∈U,l₀ p≤r₀ p) (hr : ∀ p∈U,r₀ p≤J)
    (hb : 0≤B) (h : ∀ c : ℕ → ℂ,(∀ j,‖c j‖=1) →
      (∑ p∈U,‖∑ j∈range J,c j*f p j‖)≤B) :
    (∑ p∈U,‖∑ j∈Ico (l₀ p) (r₀ p),f p j‖)≤2*totalToll (16*J)*B := by
  refine (sum_le_sum fun p hp => interval hj (hl p hp) (hr p hp) (f p)).trans ?_
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cost hj) (by norm_num : (0:ℝ)≤2)) hb)
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (h _ (coeff_norm J i)) (mul_nonneg (by norm_num) (toll_nn _))

theorem spread {M : Type*} [AddCommMonoid M] (hw : W ⊆ U ×ˢ S) (v : α×β → M) :
    (∑ p∈W,v p) = ∑ p∈U,∑ k∈S,if (p,k)∈W then v (p,k) else 0 := by
  rw [←sum_product',←sum_filter]
  have he : (U ×ˢ S).filter (·∈W)=W := by
    ext x;rw [mem_filter,and_iff_right_of_imp];exact fun h => hw h
  rw [he]

end Clip

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeRounded
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

open ChenMoving.Box
variable {F : Finset ℤ} {a : ℤ → ℂ} {X A P E h δ Z o L : ℝ} 
    {Q N K J T : ℕ} {i j k l : ℕ}
variable {α : Type*} {U : Finset α} {S : Finset ℕ}
    {x z w : α → ℝ} {v : α → ℕ → ℝ} {E' H M D : ℝ} {Q' : ℕ}

def atom (F : Finset ℤ) (a : ℤ → ℂ) (h δ o x z w : ℝ) (k j : ℕ) :=
  term F a a (move (δ*ix δ z) j) (h*ix h x) (h*moved h o x w k)

theorem rounded_eq (c : ℕ → ℂ) (x z w : ℝ) (k : ℕ) :
    rounded F a c J h δ o x z w k =
      ‖∑ j∈range J,c j*atom F a h δ o x z w k j‖ := rfl

structure Model (F : Finset ℤ) (a : ℤ → ℂ) (U : Finset α) (S : Finset ℕ)
    (x z w : α → ℝ) (J N K T Q Q' : ℕ) (h δ o L Z A P E E' D M H : ℝ) : Prop where
  frame : Frame U S x z w N K T h δ o L
  config : Setting F a J N h δ Z A P
  pos : 0<J
  outer : Arc.good Q' K S (bandShift L) E'
  epos : 0≤E'
  ipos : 0≤E
  inner : ∀ p∈U,Gram.Sparse F Q J (move (δ*ix δ (z p))) E
  pairs : ((Box.pairs U (cell h δ x z w)).card:ℝ)≤D
  size : (U.card:ℝ)≤M
  l2 : (∑ p∈U,trace F a J h δ (plane h δ x z p))≤H

def budget (N K T Q Q' J : ℕ) (S : Finset ℕ) (h δ Z A P E E' D M H : ℝ) :=
  2*Single.totalToll (16*J)*fee N K T Q Q' J S h δ Z A P E E' D M H

theorem Model.rounded_sum
    (m : Model F a U S x z w J N K T Q Q' h δ o L Z A P E E' D M H)
    {W : Finset (α×ℕ)} (hw : W ⊆ U ×ˢ S)
    (hy : ∀ p∈W,x p.1+soft (bump (w p.1) p.2-o)<2*π)
    {l r : α×ℕ → ℕ} (hl : ∀ p∈W,l p≤r p) (hr : ∀ p∈W,r p≤J) :
    (∑ p∈W,‖∑ j∈Ico (l p) (r p),atom F a h δ o (x p.1) (z p.1) (w p.1) p.2 j‖) ≤
      budget N K T Q Q' J S h δ Z A P E E' D M H := by
  unfold budget
  apply Clip.intervals m.pos hl hr (by unfold fee Arc.price;positivity)
  intro c hc
  rw [Clip.spread hw]
  refine mean hc m.frame m.config ?_ m.outer m.epos m.ipos m.inner m.pairs m.size m.l2
  intro p hp k hk
  split_ifs with h
  · refine Or.inr ⟨hy (p,k) h,?_⟩
    rw [rounded_eq]
  · exact .inl le_rfl

end Edge

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeCloud
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

variable {α : Type*} {U : Finset α} {x v : α → ℝ} {n : α → ℕ}
  {F : Finset ℤ} {a : ℤ → ℂ} {X h H A : ℝ} {Y D N : ℕ}

structure Cloud (U : Finset α) (x : α → ℝ) (n : α → ℕ) (X : ℝ) (Y D : ℕ) : Prop where
  pos : 0<X
  nat : ∀ p∈U,0<n p ∧ n p≤Y
  arg : ∀ p∈U,x p=log (n p/X)
  band : ∀ p∈U,x p<2*π
  count : ∀ i : ℕ,(U.filter (fun p => n p=i)).card≤D

def Left (U : Finset α) (h : ℝ) (x v : α → ℝ) :=
  ∀ p∈U, 0≤v p ∧ v p≤x p ∧ x p≤v p+4*h

def crowd (Y D : ℕ) (h : ℝ) := (⌈(Y:ℝ)*(5*h)⌉₊+1)*D

theorem Cloud.fiber (hu : Cloud U x n X Y D) (hh : 0<h) (hv : Left U h x v)
    (j : ℕ) : (U.filter (fun p => ix h (v p)=j)).card ≤ crowd Y D h := by
  let V := U.filter (fun p => ix h (v p)=j)
  have aux (p) (hp : p∈V) : p∈U := (mem_filter.mp hp).1
  have loc (p) (hp : p∈V) : v p∈slot h j := by
    rw [←(mem_filter.mp hp).2]
    exact floor_mem (hv _ (aux p hp)).1 hh
  have near (p) (hp : p∈V) (q) (hq : q∈V) : (n p:ℝ)≤n q+Y*(5*h) := by
    obtain ⟨hp₀,hp₁⟩ := hu.nat _ (aux p hp)
    obtain ⟨hq₀,hq₁⟩ := hu.nat _ (aux q hq)
    have he : |x p-x q|≤5*h := by
      rw [abs_le]
      have ht := abs_le.mp (slot_dist (loc p hp) (loc q hq))
      constructor <;> linarith only [ht,(hv p (aux p hp)).2,(hv q (aux q hq)).2]
    rw [hu.arg p (aux p hp),hu.arg q (aux q hq)] at he
    have hm := log_scale (by positivity : (0:ℝ)<n p) (by positivity : (0:ℝ)<n q)
      (Nat.cast_le.mpr hp₁) (Nat.cast_le.mpr hq₁) hu.pos he
    linarith only [(abs_le.mp hm).2]
  rcases V.eq_empty_or_nonempty with h|hne
  · exact le_trans (card_eq_zero.mpr h).le (Nat.zero_le _)
  obtain ⟨q,hq,hmin⟩ := exists_min_image V n hne
  let t := ⌈(Y:ℝ)*(5*h)⌉₊
  have hs (p) (hp : p∈V) : n p∈Icc (n q) (n q+t) := by
    refine mem_Icc.mpr ⟨hmin p hp,?_⟩
    have hl : (n p:ℝ)≤n q+t := (near p hp q hq).trans (add_le_add le_rfl (Nat.le_ceil _))
    exact_mod_cast hl
  have hc (i) (_ : i∈Icc (n q) (n q+t)) :
      (V.filter (fun p => n p=i)).card ≤ D :=
    (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hu.count i)
  exact (card_le_mul_card_image_of_maps_to hs D hc).trans_eq (by
    rw [Nat.card_Icc,show n q+t+1-n q=t+1 by omega];exact Nat.mul_comm .. )

end Edge

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeSample
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

variable {α : Type*} {U : Finset α} {x v : α → ℝ} {n : α → ℕ}
  {F : Finset ℤ} {a : ℤ → ℂ} {X h H A : ℝ} {Y D N : ℕ}

def tax (Y D N : ℕ) (h A : ℝ) := (crowd Y D h:ℝ)*(3*N*A)

theorem Cloud.sample (hu : Cloud U x n X Y D) (hh : 0<h) (he : h*N=2*π)
    (hv : Left U h x v) (hb : Mellin.band F h) (ha : mass F a≤A) :
    (∑ p∈U,‖poly F a (v p)‖^2) ≤ tax Y D N h A := by
  let f := fun p => ix h (v p)
  have h₁ (p) (hp : p∈U) : f p∈range N := floor_range (hv _ hp).1 hh
    (((hv p hp).2.1.trans_lt (hu.band p hp)).trans_eq he.symm)
  have hl (j : ℕ) : ∃ t∈slot h j,∀ p∈U.filter (fun p => f p=j),
      ‖poly F a (v p)‖^2≤‖poly F a t‖^2 := by
    let V := U.filter (fun p => f p=j)
    rcases V.eq_empty_or_nonempty with e|hne
    · exact ⟨h*j,low hh _,fun p hp => False.elim (notMem_empty _ (e ▸ (show p∈V from hp)))⟩
    obtain ⟨q,hq,hm⟩ := exists_max_image V (fun p => ‖poly F a (v p)‖^2) hne
    refine ⟨v q,?_,hm⟩
    rw [←(mem_filter.mp hq).2]
    exact floor_mem (hv q (mem_filter.mp hq).1).1 hh
  choose y hy hm using hl
  have hs := Mellin.sample a hb hh he y (fun j _ => hy _)
  rw [parseval,←he] at hs
  have ht : (∑ j∈range N,‖poly F a (y j)‖^2)≤3*N*A := by
    apply le_of_mul_le_mul_left _ hh
    refine hs.trans ?_
    rw [show h*(3*N*A) = 3*(h*N*A) by ring]
    gcongr
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (crowd Y D h)))
  rw [←sum_fiberwise_of_maps_to h₁,mul_sum]
  refine sum_le_sum fun j _ => (sum_le_sum (hm j)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hu.fiber hh hv j)) (sq_nonneg _)

theorem Cloud.self (_hu : Cloud U x n X Y D) (hh : 0<h) (hx : ∀ p∈U,0≤x p) :
    Left U h x x := fun p hp => ⟨hx p hp,le_rfl,le_add_of_nonneg_right (by positivity)⟩

end Edge

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeLeft
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

variable {α : Type*} {U : Finset α} {x v : α → ℝ} {n : α → ℕ}
  {F : Finset ℤ} {a : ℤ → ℂ} {X h H A : ℝ} {Y D N : ℕ}

theorem Left.slope (hv : Left U h x v) (F : Finset ℤ) (a : ℤ → ℂ) (hH : 0<H) :
    ∃ y,Left U h x y ∧ ∀ p∈U,‖poly F a (x p)-poly F a (v p)‖ ≤
      (4*h/H)*‖poly F (damp H a) (y p)‖ := by
  let d := poly F (Mellin.slope a)
  have hm (p) : ∃ t, p∈U → t∈Set.Icc (v p) (x p) ∧
      ∀ s∈Set.Icc (v p) (x p),‖d s‖≤‖d t‖ := by
    by_cases hp : p∈U
    · obtain ⟨t,ht,hl⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.mpr (hv _ hp).2.1) (poly_cont F (Mellin.slope a)).norm.continuousOn
      exact ⟨t,fun _ => ⟨ht,fun s hs => hl hs⟩⟩
    · exact ⟨0,fun h => False.elim (hp h)⟩
  choose y hy using hm
  refine ⟨y,?_,?_⟩
  · intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := hv p hp
    obtain ⟨hs,ht⟩ := (hy p hp).1
    exact ⟨h₁.trans hs,ht,h₃.trans (by gcongr)⟩
  · intro p hp
    have ht := (hv p hp).2.1
    have hg := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (poly_deriv F a t).hasDerivWithinAt) ((hy p hp).2) (convex_Icc _ _)
      (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
    refine hg.trans ?_
    rw [Real.norm_of_nonneg (sub_nonneg.mpr ht),poly_damp,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg hH.le,←mul_assoc,div_mul_cancel₀ _ hH.ne',mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [(hv p hp).2.2]) (norm_nonneg _)

theorem coarsen (hb : band F H) (he : h≤H) : band F h :=
  fun i hi => (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans (hb i hi)

theorem average_pair {f g : α → ℝ} {B : ℝ}
    (hf : (∑ p∈U,(f p)^2)≤B) (hg : (∑ p∈U,(g p)^2)≤B) :
    (∑ p∈U,f p*g p)≤B := by
  have h : 2*(∑ p∈U,f p*g p) ≤ (∑ p∈U,(f p)^2)+(∑ p∈U,(g p)^2) := by
    rw [mul_sum,←sum_add_distrib]
    exact sum_le_sum fun p _ => by linarith only [sq_nonneg (f p-g p)]
  linarith

end Edge

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeLoss
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

variable {α : Type*} {U : Finset α} {x v : α → ℝ} {n : α → ℕ}
  {F : Finset ℤ} {a : ℤ → ℂ} {X h H A : ℝ} {Y D N : ℕ}
variable {y w : α → ℝ} {m : α → ℕ}

def loss (Y D N : ℕ) (h H A : ℝ) := 2*(4*h/H)*tax Y D N h A

theorem mul_gap (a b c d : ℂ) :
    ‖a*conj c-b*conj d‖ ≤ ‖a-b‖*‖c‖+‖b‖*‖c-d‖ := by
  rw [show a*conj c-b*conj d = (a-b)*conj c+b*conj (c-d) by rw [map_sub];ring]
  simpa only [norm_mul,RCLike.norm_conj] using norm_add_le ((a-b)*conj c) (b*conj (c-d))

theorem compare (hu : Cloud U x n X Y D) (hw : Cloud U y m X Y D)
    (hh : 0<h) (he : h*N=2*π) (hx : Left U h x v) (hy : Left U h y w)
    (ht : h≤H) (hb : band F H) (ha : mass F a≤A) :
    (∑ p∈U, ‖poly F a (x p)*conj (poly F a (y p))-
      poly F a (v p)*conj (poly F a (w p))‖) ≤ loss Y D N h H A := by
  have hH := hh.trans_le ht
  have hg := coarsen hb ht
  obtain ⟨t,ht',h₁⟩ := hx.slope F a hH
  obtain ⟨u,hu',h₂⟩ := hy.slope F a hH
  have hd := (band_mass hb hH a).trans ha
  have h₃ := average_pair (hu.sample hh he ht' hg hd)
    (hw.sample hh he (hw.self hh (fun p hp => (hy p hp).1.trans (hy p hp).2.1)) hg ha)
  have h₄ := average_pair (hu.sample hh he hx hg ha) (hw.sample hh he hu' hg hd)
  have hm := mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (show 0≤4*h/H by positivity)
  unfold loss
  rw [←sum_add_distrib,mul_sum] at hm
  refine le_trans (le_trans ?_ hm) (le_of_eq (by ring))
  refine sum_le_sum fun p hp => (mul_gap ..).trans ?_
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right (h₁ p hp) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (h₂ p hp) (norm_nonneg _)))
  exact le_of_eq (by ring)

theorem move_left {δ z : ℝ} {j : ℕ} (hz : 0≤z) (hd : 0<δ) (hj : δ*j≤h) :
    0≤ move (δ*ix δ z) j ∧ move (δ*ix δ z) j ≤ move z j ∧
      move z j ≤ move (δ*ix δ z) j+h := by
  have ht : z∈slot δ (ix δ z) := floor_mem hz hd
  have hl := ht.1
  have hu := ht.2
  push_cast at hu
  have hs : 0≤δ*ix δ z*j := by positivity
  have he : δ*ix δ z*j ≤ z*j := mul_le_mul_of_nonneg_right hl (by positivity)
  unfold move
  have hm := log_le_log (by positivity : (0:ℝ)<1+δ*ix δ z*j) (add_le_add le_rfl he)
  refine ⟨log_nonneg (by linarith),hm,?_⟩
  have hc := log_slope (by positivity : (0:ℝ)<1+δ*ix δ z*j) (by positivity : (0:ℝ)<1+z*j)
  linarith only [hc,mul_nonneg hs (sub_nonneg.mpr hm),hj,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg j)]

end Edge

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeTerms
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

variable {F : Finset ℤ} {a : ℤ → ℂ} {X A P E h δ Z o L : ℝ} 
    {Q N K J T : ℕ} {i j k l : ℕ}
variable {α : Type*} {U : Finset α} {S : Finset ℕ}
    {x z w : α → ℝ} {v : α → ℕ → ℝ} {E' H M D : ℝ} {Q' : ℕ}
variable {Y C : ℕ} {b : ℝ}

theorem Setting.movement (s : Setting F a J N h δ Z A P) (hj : j∈range J) : δ*j≤h := by
  have hZ : 0≤Z := by have := s.dpos;rw [←s.span];positivity
  have ht := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_range.mp hj).le) hZ).trans s.small
  calc
    _ ≤ Z*h*j := mul_le_mul_of_nonneg_right (mesh s.grid s.dpos s.span) (by positivity)
    _ = Z*j*h := by ring
    _ ≤ h := mul_le_of_le_one_left s.pos.le ht

theorem left_x {v : α → ℝ} (hx : ∀ p∈U,0≤v p) (hz : ∀ p∈U,0≤z p)
    (hh : 0<h) (hd : 0<δ) (hj : δ*j≤h) :
    Left U h (fun p => v p + move (z p) j)
      (fun p => h*ix h (v p) + move (δ*ix δ (z p)) j) := by
  intro p hp
  obtain ⟨hm,hl,hu⟩ := move_left (hz p hp) hd hj
  have ha : v p∈slot h (ix h (v p)) := floor_mem (hx p hp) hh
  simp only [slot,Set.mem_Icc,Nat.cast_add,Nat.cast_one] at ha
  exact ⟨by positivity,add_le_add ha.1 hl,by linarith⟩

def right (o x w : ℝ) (k : ℕ) := x+soft (bump w k-o)

theorem left_y {W : Finset (α×ℕ)} (hw : W⊆U ×ˢ S)
    (hx : ∀ p∈U,0≤x p) (hz : ∀ p∈U,0≤z p) (hw' : ∀ p∈U,0≤w p)
    (hh : 0<h) (hd : 0<δ) (hj : δ*j≤h) (o : ℝ) :
    Left W h (fun p => right o (x p.1) (w p.1) p.2 + move (z p.1) j)
      (fun p => h*moved h o (x p.1) (w p.1) p.2 + move (δ*ix δ (z p.1)) j) := by
  intro p hp
  have ht := (mem_product.mp (hw hp)).1
  obtain ⟨hm,hl,hu⟩ := move_left (hz p.1 ht) hd hj
  have hb : 0≤bump (w p.1) p.2 := add_nonneg (hw' _ ht)
    (log_nonneg (by exact_mod_cast Nat.succ_pos p.2))
  obtain ⟨_,h₁,h₂⟩ := loc_control hh (hx _ ht) hb o
  unfold right moved
  exact ⟨by positivity,add_le_add h₁ hl,by linarith⟩

theorem trace_bound (s : Setting F a J N h δ Z A P)
    (hx : ∀ p∈U,0≤x p) (hz : ∀ p∈U,0≤z p)
    (hc : ∀ j∈range J,∃ n,Cloud U (fun p => x p+move (z p) j) n X Y C) :
    (∑ p∈U,trace F a J h δ (plane h δ x z p))≤J*tax Y C N h A := by
  unfold trace Gram.energy plane
  rw [sum_comm,←nsmul_eq_mul,←card_range J,←sum_const,card_range]
  apply sum_le_sum
  intro j hj
  obtain ⟨n,hn⟩ := hc j hj
  exact hn.sample s.pos s.grid (left_x hx hz s.pos s.dpos (s.movement hj)) s.band s.budget.l2

end Edge

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeActual
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

variable {F : Finset ℤ} {a : ℤ → ℂ} {X A P E h δ Z o L : ℝ} 
    {Q N K J T : ℕ} {i j k l : ℕ}
variable {α : Type*} {U : Finset α} {S : Finset ℕ}
    {x z w : α → ℝ} {v : α → ℕ → ℝ} {E' H M D : ℝ} {Q' : ℕ}
variable {Y C : ℕ} {b : ℝ} {W : Finset (α×ℕ)}

def realTerm (F : Finset ℤ) (a : ℤ → ℂ) (o x z w : ℝ) (k j : ℕ) :=
  term F a a (move z j) x (right o x w k)

def actual (F : Finset ℤ) (a : ℤ → ℂ) (o : ℝ) (x z w : α → ℝ) (p : α×ℕ) :=
  realTerm F a o (x p.1) (z p.1) (w p.1) p.2

def roundedTerm (F : Finset ℤ) (a : ℤ → ℂ) (h δ o : ℝ)
    (x z w : α → ℝ) (p : α×ℕ) := atom F a h δ o (x p.1) (z p.1) (w p.1) p.2

structure Actual (W : Finset (α×ℕ)) (x z w : α → ℝ) (J Y C : ℕ) (o X : ℝ) : Prop where
  first : ∀ j∈range J, ∃ n,Cloud W (fun p => x p.1+move (z p.1) j) n X Y C
  second : ∀ j∈range J, ∃ n,Cloud W
    (fun p => right o (x p.1) (w p.1) p.2+move (z p.1) j) n X Y C

theorem Model.error
    (m : Model F a U S x z w J N K T Q Q' h δ o L Z A P E E' D M H)
    (hw : W⊆U ×ˢ S) (hz : ∀ p∈U,0≤z p) (hc : Actual W x z w J Y C o X)
    (hb : band F b) (ht : h≤b) (hj : j∈range J) :
    (∑ p∈W,‖actual F a o x z w p j - roundedTerm F a h δ o x z w p j‖) ≤
      loss Y C N h b A := by
  obtain ⟨n,hn⟩ := hc.first j hj
  obtain ⟨n',hn'⟩ := hc.second j hj
  have hy := left_y hw m.frame.xp hz m.frame.wp m.config.pos m.config.dpos
    (m.config.movement hj) o
  have hx := left_x (v:=fun p : α×ℕ => x p.1) (z:=fun p => z p.1) (U:=W)
    (fun p hp => m.frame.xp _ (mem_product.mp (hw hp)).1)
    (fun p hp => hz _ (mem_product.mp (hw hp)).1)
    m.config.pos m.config.dpos (m.config.movement hj)
  exact compare hn hn' m.config.pos m.config.grid hx hy ht hb m.config.budget.l2

theorem Model.reduce
    (m : Model F a U S x z w J N K T Q Q' h δ o L Z A P E E' D M H)
    (hw : W⊆U ×ˢ S) (hz : ∀ p∈U,0≤z p) (hc : Actual W x z w J Y C o X)
    (hb : band F b) (ht : h≤b)
    {l r : α×ℕ → ℕ} (hl : ∀ p∈W,l p≤r p) (hr : ∀ p∈W,r p≤J) :
    (∑ p∈W,‖∑ j∈Ico (l p) (r p),actual F a o x z w p j‖) ≤
      budget N K T Q Q' J S h δ Z A P E E' D M H + J*loss Y C N h b A := by
  obtain ⟨n,hn⟩ := hc.second 0 (mem_range.mpr m.pos)
  have hy (p) (hp : p∈W) : x p.1+soft (bump (w p.1) p.2-o)<2*π := by
    simpa [right,move] using hn.band _ hp
  let g := roundedTerm F a h δ o x z w
  have he (p) (hp : p∈W) : ‖∑ j∈Ico (l p) (r p),actual F a o x z w p j‖ ≤
      ‖∑ j∈Ico (l p) (r p),g p j‖+
        ∑ j∈range J,‖actual F a o x z w p j-g p j‖ := by
    rw [add_comm]
    apply le_trans (norm_le_norm_sub_add ..)
    refine add_le_add ?_ le_rfl
    rw [←sum_sub_distrib]
    apply (norm_sum_le ..).trans
    refine sum_le_sum_of_subset_of_nonneg (fun j hj =>
      mem_range.mpr ((mem_Ico.mp hj).2.trans_le (hr p hp))) (fun _ _ _ => norm_nonneg _)
  apply le_trans (sum_le_sum he)
  rw [sum_add_distrib]
  apply add_le_add (m.rounded_sum hw hy hl hr)
  rw [sum_comm,←nsmul_eq_mul,←card_range J,←sum_const,card_range]
  exact sum_le_sum fun j hj => m.error hw hz hc hb ht hj

end Edge

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeSite
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

open ChenMoving.Box
variable {r : Ranges} {p q : Dot} {k j J H : ℕ} {X o : ℝ}
  {F : Finset ℤ} {a : ℤ → ℂ} {U : Finset Dot} {S : Finset ℕ} {W : Finset (Dot×ℕ)}

def locX (X : ℝ) (p : Dot) := log ((p.m:ℝ)*p.n/X)
def locZ (p : Dot) := (p.step:ℝ)/p.m
def locW (o : ℝ) (p : Dot) := o+log ((p.r:ℝ)/p.n)
def lval (j : ℕ) (p : Dot) := (p.shift j).m*p.n
def rval (j k : ℕ) (p : Dot) := (p.shift j).m*(p.v (k+1))

theorem right_eq (hp : Dot.Valid (k+1) p) (hx : 0<X) (o : ℝ) :
    right o (locX X p) (locW o p) k = log ((p.m:ℝ)*p.v (k+1)/X) := by
  have hn := hp.n
  have hr := hp.r
  have hm := hp.m
  rw [right,locX,soft,bump,locW,show o+log ((p.r:ℝ)/p.n)+log (k+1:ℕ)-o =
    log ((p.r:ℝ)/p.n)+log (k+1:ℕ) by ring,exp_add,exp_log (by positivity),
    exp_log (by positivity),←log_mul (by positivity) (by positivity)]
  rw [Dot.v]
  congr 1
  push_cast;field_simp

theorem term_eq (hp : Dot.Valid (k+1) p) (hx : 0<X) (o : ℝ) (j : ℕ)
    (F : Finset ℤ) (a : ℤ → ℂ) :
    actual F a o (locX X) locZ (locW o) (p,k) j =
      Dot.value F a a (k+1) X (p.shift j) := by
  unfold actual realTerm
  rw [right_eq hp hx]
  exact hp.corr F a a hx j

structure Site (r : Ranges) (J H : ℕ) (X : ℝ) : Prop where
  pos : 0<X
  fit : r.Positioned H X
  flat : Bal.Unit r
  size : 0<r.m₀
  hi : 0<r.hi
  short : r.hi*J≤r.m₀
  cover : log ((2*r.y:ℕ)/X)<2*π

theorem Site.loc (s : Site r J H X) (hp : r.InRow k p) :
    0≤locX X p ∧ locX X p<2*π := by
  have hx := s.pos
  have hm := hp.m
  have hn := hp.n
  constructor
  · apply log_nonneg
    apply (one_le_div hx).mpr
    exact s.fit.low.trans (by exact_mod_cast hp.small)
  · apply lt_of_le_of_lt _ s.fit.log
    apply log_le_log (by positivity)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hp.base) hx.le

theorem Site.bound (s : Site r J H X) (hp : r.InRow k p) (hj : j≤J) :
    (p.shift j).m ≤ 2*r.m₁ := by
  have h := (Nat.mul_le_mul hp.rstep hj).trans s.short
  have hi := mem_Ioc.mp hp.mIn
  unfold Dot.shift
  simp only
  omega

theorem Site.cut (s : Site r J H X) {y : ℕ} (hy : 0<y) (hb : y≤2*r.y) :
    log (y/X)<2*π :=
  (log_le_log (div_pos (by positivity) s.pos)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) s.pos.le)).trans_lt s.cover

end Edge

end ChenMoving.Mellin
end
end
