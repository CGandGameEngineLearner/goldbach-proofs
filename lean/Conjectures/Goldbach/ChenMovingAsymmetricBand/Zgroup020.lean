import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup019

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ArcGrid
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Arc
open Kernel

variable {N Q : ℕ} {x E : ℝ} {u : ℕ → ℝ}
variable {F : Finset ℤ}

def valid (N : ℕ) (F : Finset ℤ) := ∀ m∈F,|m|≤(N:ℤ)

theorem apart (hn : 0<N) (hf : valid N F) :
    Gram.Sparse F 0 (4*N) (fun j => -θ N j) 0 := by
  intro m hm n hn' h
  have h₀ : m-n≠0 := (abs_pos.mp h)
  have hr : radius N (m-n) := by
    unfold radius
    rw [abs_le]
    have hm := abs_le.mp (hf _ hm)
    have hu := abs_le.mp (hf _ hn')
    omega
  have ht := orth hn 0 hr
  simp only [zero_sub,ite_eq_right h₀] at ht
  rw [Gram.link,ht,norm_zero]

theorem apart' (hn : 0<N) (hf : valid N F) :
    Gram.Sparse F 0 (4*N) (θ N) 0 := by
  intro m hm n hn' h
  have hw := apart hn hf _ hm _ hn' h
  unfold Gram.link at *
  rw [←RCLike.norm_conj]
  simpa only [map_sum,wave,←Complex.exp_conj,map_mul,map_intCast,Complex.conj_I,
    Complex.conj_ofReal,Complex.ofReal_neg,mul_neg,neg_mul] using hw

theorem one (F : Finset ℤ) : Budget F F.card 1 (fun _ => 1) := by
  constructor <;> simp [mass]

theorem direct (hn : 0<N) (hf : valid N F) (a : ℤ → ℂ) :
    (∑ j∈range (4*N),‖poly F a (θ N j)‖^2) ≤ mass F a * (4*N) := by
  simpa [Gram.bill] using Gram.direct (one F) (apart' hn hf) le_rfl a

def ft (N : ℕ) (u : ℕ → ℝ) (m : ℤ) :=
  ∑ j∈range (4*N), (u j:ℂ)*wave m (-θ N j)

theorem dual (hn : 0<N) (hf : valid N F) (u : ℕ → ℝ) :
    mass F (ft N u) ≤ (∑ j∈range (4*N),(u j)^2) * (4*N) := by
  simpa [Gram.bill,mass,Gram.tensor,ft,Complex.norm_real] using
    Gram.dual (one F) (apart hn hf) le_rfl (fun j => (u j:ℂ))

end Arc

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ArcTransform
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Arc
open Kernel

variable {N Q : ℕ} {x E : ℝ} {u : ℕ → ℝ}

def diff (p : ℕ × ℕ) := (p.1:ℤ)-p.2
def tones (N : ℕ) := (square N).image diff
def how (N : ℕ) (m : ℤ) := ((square N).filter (fun p => diff p=m)).card

theorem width (N : ℕ) : valid N (tones N) := by
  intro m hm
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
  simp only [square,mem_product,mem_range] at hp
  unfold diff
  rw [abs_le];omega

theorem count (N : ℕ) (m : ℤ) : how N m≤N := by
  conv_rhs => rw [←card_range N]
  apply card_le_card_of_injOn Prod.fst
  · exact fun p hp => (mem_product.mp (mem_filter.mp hp).1).1
  intro p hp q hq he
  change p.1=q.1 at he
  have hu := (mem_filter.mp hp).2
  have hv := (mem_filter.mp hq).2
  unfold diff at hu hv
  exact Prod.ext he (by omega)

theorem expand (N : ℕ) (x : ℝ) :
    (↑(sq N x):ℂ) = ∑ m∈tones N,(how N m:ℂ)*wave m x := by
  rw [sq,←eval_pair,Kernel.seq,map_sum,sum_mul_sum]
  simp only [wave_diff]
  have h : ∑ i∈range N,∑ j∈range N,wave ((i:ℤ)-j) x =
      ∑ p∈square N,wave (diff p) x := by rw [square,sum_product];rfl
  rw [h,←sum_fiberwise_of_maps_to (g:=diff) (t:=tones N)
    (fun p (hp : p∈square N) => mem_image_of_mem _ hp)]
  apply sum_congr rfl
  intro m _
  rw [sum_congr rfl (fun p h => congrArg (fun n => wave n x) (mem_filter.mp h).2),
    sum_const,nsmul_eq_mul,how]

theorem spatial (N : ℕ) (u : ℕ → ℝ) (x : ℝ) :
    (↑(lift N u x):ℂ) = poly (tones N) (fun m => (how N m:ℂ)*ft N u m) x := by
  simp only [lift,Complex.ofReal_sum,Complex.ofReal_mul,expand,sub_eq_add_neg,wave_add,
    mul_sum,poly,ft,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun j _ => by ring

theorem summed (N : ℕ) (u : ℕ → ℝ) (x : ℝ) (g : ℕ → ℝ) (S : Finset ℕ) :
    (↑(∑ k∈S,lift N u (x+g k)):ℂ) =
      poly (tones N) (fun m => (how N m:ℂ)*ft N u m*(∑ k∈S,wave m (g k))) x := by
  simp only [Complex.ofReal_sum,spatial,poly,wave_add,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun k _ => by ring

end Arc

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ArcCost
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Arc
open Kernel

variable {N Q : ℕ} {x E : ℝ} {u : ℕ → ℝ}
variable {S : Finset ℕ} {g : ℕ → ℝ}

def good (Q N : ℕ) (S : Finset ℕ) (g : ℕ → ℝ) (E : ℝ) :=
  ∀ m∈tones N,(Q:ℤ)< |m| → ‖∑ k∈S,wave m (g k)‖≤E

def few (Q N : ℕ) := tones N ∩ Gram.near Q 0
def many (Q N : ℕ) := tones N \ few Q N
def spectrum (N : ℕ) (u : ℕ → ℝ) (S : Finset ℕ) (g : ℕ → ℝ) (m : ℤ) :=
  (how N m:ℂ)*ft N u m*(∑ k∈S,wave m (g k))

def bottom (Q N : ℕ) (u : ℕ → ℝ) (S : Finset ℕ) :=
  (2*(Q:ℝ)+1)*(N*(∑ j∈range (4*N),u j)*S.card)

def top (N : ℕ) (E : ℝ) := (4*(N:ℝ))^2*(N*E)^2

theorem low (hu : ∀ j∈range (4*N),0≤u j) (Q : ℕ) (S : Finset ℕ)
    (g : ℕ → ℝ) (x : ℝ) :
    ‖poly (few Q N) (spectrum N u S g) x‖ ≤ bottom Q N u S := by
  have ht : 0≤∑ j∈range (4*N),u j := sum_nonneg hu
  have hc (m : ℤ) : ‖ft N u m‖≤∑ j∈range (4*N),u j := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    rw [norm_mul,wave_unit,mul_one,Complex.norm_real,Real.norm_of_nonneg (hu _ hj)]
  have hs (m : ℤ) : ‖∑ k∈S,wave m (g k)‖≤S.card := by
    refine (norm_sum_le _ _).trans ?_
    simp [wave_unit]
  have hm : ((few Q N).card:ℝ)≤2*Q+1 := by
    have h := (card_le_card (show few Q N⊆ Gram.near Q 0 from inter_subset_right)).trans_eq
      (Gram.near_count Q 0)
    exact_mod_cast h
  unfold poly bottom
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity)))
  rw [←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun m _ => ?_
  rw [spectrum,norm_mul,wave_unit,mul_one,norm_mul,norm_mul,Complex.norm_natCast]
  exact mul_le_mul (mul_le_mul (Nat.cast_le.mpr (count _ _)) (hc m)
    (norm_nonneg _) (by positivity)) (hs m) (norm_nonneg _) (by positivity)

theorem high (hn : 0<N) (hg : good Q N S g E) (he : 0≤E) (u : ℕ → ℝ) :
    (∑ j∈range (4*N),‖poly (many Q N) (spectrum N u S g) (θ N j)‖^2) ≤
      top N E * (∑ j∈range (4*N), u j ^ 2) := by
  have hv : valid N (many Q N) := fun _ h => width N _ (mem_sdiff.mp h).1
  have hm : mass (many Q N) (spectrum N u S g) ≤ (N*E)^2*mass (many Q N) (ft N u) := by
    rw [mass,mass,mul_sum]
    refine sum_le_sum fun m h => ?_
    obtain ⟨hh,hh'⟩ := mem_sdiff.mp h
    have ht := Gram.far (m:=0) (n:=m) (Q:=Q) (fun h => hh' (mem_inter.mpr ⟨hh,h⟩))
    simp only [zero_sub,abs_neg] at ht
    rw [←mul_pow,spectrum,norm_mul,norm_mul,Complex.norm_natCast,mul_right_comm]
    gcongr
    · exact count _ _
    · exact hg _ hh ht
  apply (direct hn hv _).trans
  have hl := hm.trans (mul_le_mul_of_nonneg_left (dual hn hv u) (by positivity))
  refine (mul_le_mul_of_nonneg_right hl (by positivity : (0:ℝ)≤4*N)).trans_eq ?_
  unfold top;ring

end Arc

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ArcMix
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Arc
open Kernel

variable {N Q : ℕ} {x E : ℝ} {u : ℕ → ℝ}
variable {S : Finset ℕ} {g : ℕ → ℝ}

def rest (Q N : ℕ) (u : ℕ → ℝ) (S : Finset ℕ) (g : ℕ → ℝ) (i : ℕ) :=
  ‖poly (many Q N) (spectrum N u S g) (θ N i)‖

theorem all (hu : ∀ j∈range (4*N),0≤u j) (Q : ℕ) (S : Finset ℕ)
    (g : ℕ → ℝ) (i : ℕ) :
    (∑ k∈S,lift N u (θ N i + g k)) ≤ rest Q N u S g i + bottom Q N u S := by
  have h : few Q N ⊆ tones N := inter_subset_left
  apply le_trans (Real.le_norm_self _)
  rw [←Complex.norm_real,summed,poly,←sum_sdiff h]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (low hu _ _ _ _))

theorem many_hits (hn : 0<N) (hu : ∀ j∈range (4*N),0≤u j)
    (Q : ℕ) (g : ℕ → ℝ) (i : ℕ) (j : ℕ → ℕ)
    (hj : ∀ k∈S,j k∈range (4*N))
    (hx : ∀ k∈S,|θ N i+g k-θ N (j k)|≤ step N) :
    (∑ k∈S,u (j k))*N^2 ≤ 256*(rest Q N u S g i + bottom Q N u S) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (all hu Q S g i) (by norm_num))
  rw [sum_mul,mul_sum]
  exact sum_le_sum fun k hk => hit hn hu (hj k hk) (hx k hk)

def input (N : ℕ) (u : ℕ → ℝ) := ∑ j∈range (4*N), u j ^ 2
def base (Q N : ℕ) (S : Finset ℕ) := ((2*(Q:ℝ)+1)*(N*(S.card:ℝ)))^2*(4*N)

theorem base_cost (Q N : ℕ) (S : Finset ℕ) (u : ℕ → ℝ) :
    bottom Q N u S ^ 2 ≤ base Q N S * input N u := by
  have h : (∑ j∈range (4*N),u j)^2≤((range (4*N)).card:ℝ)*(∑ j∈range (4*N),u j^2) := sq_sum_le_card_mul_sum_sq
  rw [card_range,Nat.cast_mul,Nat.cast_ofNat] at h
  apply le_trans _ (show ((2*(Q:ℝ)+1)*(N*(S.card:ℝ)))^2*(∑ j∈range (4*N),u j)^2 ≤
    base Q N S*input N u by rw [input,base,mul_assoc];gcongr)
  unfold bottom
  exact le_of_eq (by ring)

end Arc

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ArcBlock
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Arc
open Kernel

open ChenMoving.Box
variable {α β : Type*} {U : Finset α} {V : Finset β}
  {B : β → ℕ → ℝ} {f : α → β} {r : α → ℕ} {v : α → ℕ → ℝ}
  {S : Finset ℕ} {g : ℕ → ℝ}
variable {N Q : ℕ} {x E : ℝ} {u : ℕ → ℝ}

def grid (V : Finset β) (N : ℕ) := V ×ˢ range (4*N)
def bin (f : α → β) (r : α → ℕ) (p : α) := (f p,r p)

def covers (N : ℕ) (S : Finset ℕ) (g : ℕ → ℝ) (U : Finset α)
    (B : β → ℕ → ℝ) (f : α → β) (r : α → ℕ) (v : α → ℕ → ℝ) :=
  ∀ p∈U,∀ k∈S,v p k≤0 ∨
    ∃ j∈range (4*N),v p k≤ B (f p) j ∧ |θ N (r p)+g k-θ N j|≤ step N

theorem at_point (hn : 0<N) (hc : covers N S g U B f r v) (Q : ℕ)
    {p : α} (hp : p∈U) (hu : ∀ j∈range (4*N),0≤B (f p) j) :
    (∑ k∈S,v p k)*N^2 ≤
      256*(rest Q N (B (f p)) S g (r p) + bottom Q N (B (f p)) S) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (all hu Q S g (r p)) (by norm_num))
  rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro k hk
  rcases hc p hp k hk with h|⟨j,hj,hb,hx⟩
  · refine (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)).trans ?_
    unfold lift
    exact mul_nonneg (by norm_num) (sum_nonneg fun j hj => mul_nonneg (hu _ hj) (sq_nonneg _))
  · exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans (hit hn hu hj hx)

theorem main_high (hn : 0<N) (hg : good Q N S g E) (he : 0≤E) (B : β → ℕ → ℝ)
    (hf : ∀ p∈U, f p∈V) (hr : ∀ p∈U,r p∈range (4*N)) :
    (∑ p∈U,rest Q N (B (f p)) S g (r p))^2 ≤
      (pairs U (bin f r)).card * (top N E * (∑ i∈V, input N (B i))) := by
  let z := fun i : β × ℕ => rest Q N (B i.1) S g i.2
  have h (i) (hi : i∈V) := high hn hg he (B i)
  rw [←one_mul ((∑ p∈U,_)^2)]
  refine compress U (grid V N) (bin f r) (fun i j => j=i) (bin f r) z
    zero_le_one (fun _ => norm_nonneg _) (fun i => ⟨i,rfl⟩)
    (fun p hp => mem_product.mpr ⟨hf p hp,hr p hp⟩) (fun _ _ => rfl) ?_
  intro w hw
  rw [one_mul,sum_congr rfl (fun y hy => congrArg (fun j => z j ^ 2) (hw y hy)),
    grid,sum_product,mul_sum]
  exact sum_le_sum h

theorem main_low (U : Finset α) (Q N : ℕ) (S : Finset ℕ)
    (B : β → ℕ → ℝ) (f : α → β) :
    (∑ p∈U,bottom Q N (B (f p)) S)^2 ≤
      U.card*(base Q N S * (∑ p∈U,input N (B (f p)))) := by
  apply le_trans sq_sum_le_card_mul_sum_sq
  rw [mul_sum (s:=U) (a:=base Q N S)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => base_cost ..) (by positivity)

end Arc

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ArcMean
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Arc
open Kernel

open ChenMoving.Box
variable {α β : Type*} {U : Finset α} {V : Finset β}
  {B : β → ℕ → ℝ} {f : α → β} {r : α → ℕ} {v : α → ℕ → ℝ}
  {S : Finset ℕ} {g : ℕ → ℝ}
variable {N Q : ℕ} {x E : ℝ} {u : ℕ → ℝ}

def price (N Q : ℕ) (E : ℝ) (S : Finset ℕ) (D M H L : ℝ) :=
  256*(√(D*(top N E * H)) + √(M*(base Q N S*L)))/(N:ℝ)^2

theorem mean {D M H L : ℝ} (hn : 0<N) (hc : covers N S g U B f r v)
    (hg : good Q N S g E) (he : 0≤E)
    (hf : ∀ p∈U,f p∈V) (hr : ∀ p∈U,r p∈range (4*N))
    (hb : ∀ i∈V,∀ j∈range (4*N),0≤B i j)
    (hd : ((pairs U (bin f r)).card:ℝ)≤D) (hm : (U.card:ℝ)≤M)
    (hh : (∑ i∈V,input N (B i)) ≤ H) (hl : (∑ p∈U,input N (B (f p))) ≤ L) :
    (∑ p∈U,∑ k∈S,v p k)≤price N Q E S D M H L := by
  have hD := (Nat.cast_nonneg _).trans hd
  have hM := (Nat.cast_nonneg _).trans hm
  have hB (i) : 0≤ input N (B i) := by unfold input;positivity
  unfold price
  rw [le_div_iff₀ (by positivity : 0<(N:ℝ)^2),sum_mul]
  apply le_trans (sum_le_sum fun p hp => at_point hn hc Q hp (hb _ (hf p hp)))
  rw [←mul_sum,sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add
  · apply Real.le_sqrt_of_sq_le
    refine (main_high hn hg he B hf hr).trans (mul_le_mul hd ?_ ?_ hD)
    · exact mul_le_mul_of_nonneg_left hh (by unfold top;positivity)
    · exact mul_nonneg (by unfold top;positivity) (sum_nonneg fun i _ => hB i)
  · apply Real.le_sqrt_of_sq_le
    refine (main_low U Q N S B f).trans (mul_le_mul hm ?_ ?_ hM)
    · exact mul_le_mul_of_nonneg_left hl (by unfold base;positivity)
    · exact mul_nonneg (by unfold base;positivity) (sum_nonneg fun i _ => hB _)

theorem from_wave {l r : ℕ} {R T L : ℝ} (hL : 0<L) (hl : l≤r)
    (h₀ : R≤(l:ℝ)+1) (h₁ : (r:ℝ)+1≤T)
    (hv : ∀ m∈tones N,(Q:ℤ)< |m| → Van.Estimate R T (|(m:ℝ)|/(2*π*L)) E) :
    good Q N (Ioc l r) (fun k => log (k+1:ℕ)/L) E :=
  fun _ hm h => Van.index_bound hL (hv _ hm h) hl h₀ h₁

end Arc

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeArc
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

variable {F : Finset ℤ} {a : ℤ → ℂ} {X A P E h δ Z o L : ℝ} 
    {Q N K J T : ℕ} {x y z w : ℝ} {i j k l : ℕ}

def soft (v : ℝ) := log (1+exp v)

theorem soft_nn (x : ℝ) : 0≤ soft x := log_nonneg (by simp [(exp_pos x).le])

theorem soft_deriv (x : ℝ) : HasDerivAt soft (exp x/(1+exp x)) x :=
  ((hasDerivAt_exp x).const_add 1).log (by positivity)

theorem soft_inc (h : x≤y) :
    ∃ t, x≤t ∧ soft y-soft x=exp t/(1+exp t)*(y-x) := by
  rcases h.eq_or_lt with rfl|h'
  · exact ⟨x,le_rfl,by ring⟩
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope soft (fun t => exp t/(1+exp t)) h'
    (fun t _ => (soft_deriv t).continuousAt.continuousWithinAt) (fun t _ => soft_deriv t)
  rw [eq_div_iff (sub_ne_zero.mpr h'.ne')] at he
  exact ⟨t,ht.1.le,he.symm⟩

theorem soft_step (h : x≤y) : soft x≤ soft y ∧ soft y-soft x≤y-x := by
  obtain ⟨t,_,ht⟩ := soft_inc h
  have hp : 0≤y-x := sub_nonneg.mpr h
  exact ⟨sub_nonneg.mp (ht.symm ▸ (show 0≤exp t/(1+exp t)*(y-x) by positivity)),
    ht.le.trans (mul_le_of_le_one_left hp ((div_le_one (by positivity)).mpr (by linarith)))⟩

theorem soft_back (h : x≤y) (ht : 1≤(T:ℝ)*exp x) :
    y-x≤(T+1)*(soft y-soft x) := by
  obtain ⟨t,hx,he⟩ := soft_inc h
  rw [he,←mul_assoc]
  apply le_mul_of_one_le_left (sub_nonneg.mpr h)
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  have hu := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx) (Nat.cast_nonneg T)
  linarith

def loc (h o : ℝ) (i j : ℕ) := h*i+soft (h*j-o)
def endCell (h o : ℝ) (i j : ℕ) := ⌊loc h o i j / h⌋₊

def openCell (N T : ℕ) (h o : ℝ) (i j : ℕ) :=
  1≤(T:ℝ)*exp (h*j-o) ∧ endCell h o i j ∈ range N

theorem loc_nn (hh : 0<h) (o : ℝ) (i j : ℕ) : 0≤loc h o i j := add_nonneg (by positivity) (soft_nn _)

theorem loc_mem (hh : 0<h) (o : ℝ) (i j : ℕ) :
    loc h o i j∈slot h (endCell h o i j) :=
  floor_mem (loc_nn hh _ _ _) hh

theorem distance (hh : 0<h) (hi : openCell N T h o i j) (hjk : j≤k)
    (he : endCell h o i j=endCell h o i k) : k≤j+T+1 := by
  have hx : h*j-o≤h*k-o := by gcongr
  have hs := soft_back hx hi.1
  have hm := loc_mem hh o i j
  rw [he] at hm
  have ht := (abs_le.mp (slot_dist (loc_mem hh o i k) hm)).2
  unfold loc at ht
  have hu : (k:ℝ)≤↑(j+T+1:ℕ) := by
    apply le_of_mul_le_mul_left _ hh
    push_cast
    linarith only [hs,mul_le_mul_of_nonneg_left ht (by positivity : 0≤(T:ℝ)+1)]
  exact_mod_cast hu

end Edge

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeTable
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

variable {c : ℕ → ℂ} {F : Finset ℤ} {a : ℤ → ℂ} {X A P E h δ Z o L : ℝ} 
    {Q N K J T : ℕ} {x y z w : ℝ} {i j k l : ℕ}

def table (N T : ℕ) (h o : ℝ) (i : ℕ) (v : ℕ → ℝ) (j : ℕ) :=
  if openCell N T h o i j then v (endCell h o i j) else 0

theorem table_mass (hh : 0<h) (T N K : ℕ) (o : ℝ) (i : ℕ) (v : ℕ → ℝ) :
    Arc.input K (table N T h o i v) ≤ ((T:ℝ)+2)*∑ k∈range N,v k^2 := by
  let S := (range (4*K)).filter (openCell N T h o i)
  let f := endCell h o i
  have hs (j) (hj : j∈S) : openCell N T h o i j := (mem_filter.mp hj).2
  have he : Arc.input K (table N T h o i v) = ∑ j∈S,v (f j)^2 := by
    simp [Arc.input,table,S,f,sum_filter,ite_pow]
  rw [he,←sum_fiberwise_of_maps_to (g:=f) (t:=range N) (fun j hj => (hs _ hj).2),mul_sum]
  apply sum_le_sum
  intro k _
  let U := S.filter fun j => f j=k
  change ∑ j∈U,v (f j)^2≤_
  rw [sum_congr rfl (fun j hj => congrArg (fun n => v n^2) (mem_filter.mp hj).2),
    sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  change (U.card:ℝ)≤_
  rcases U.eq_empty_or_nonempty with e|hne
  · simp [e];positivity
  let x := U.min' hne
  have h₀ : x∈U := min'_mem _ hne
  have h₁ : U ⊆ Icc x (x+T+1) := by
    intro j hj
    have hl : x≤j := min'_le _ _ hj
    exact mem_Icc.mpr ⟨hl,distance hh (hs _ (mem_filter.mp h₀).1) hl
      ((mem_filter.mp h₀).2.trans (mem_filter.mp hj).2.symm)⟩
  have hc : U.card≤T+2 := (card_le_card h₁).trans (by rw [Nat.card_Icc];omega)
  exact_mod_cast hc

def val (F : Finset ℤ) (a : ℤ → ℂ) (c : ℕ → ℂ) (J : ℕ) (h δ : ℝ) (p : ℕ×ℕ) (k : ℕ) :=
  ‖foldSum F a a (range J) c (move (δ*p.1)) (h*p.2) (h*k)‖

def values (F : Finset ℤ) (a : ℤ → ℂ) (c : ℕ → ℂ) (J N T : ℕ) (h δ o : ℝ)
    (p : ℕ×ℕ) := table N T h o p.2 (val F a c J h δ p)

theorem values_nn (p : ℕ×ℕ) (j : ℕ) : 0≤values F a c J N T h δ o p j := by
  unfold values table val
  split <;> positivity

end Edge

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeVolume
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

variable {c : ℕ → ℂ} {F : Finset ℤ} {a : ℤ → ℂ} {X A P E h δ Z o L : ℝ} 
    {Q N K J T : ℕ} {x y z w : ℝ} {i j k l : ℕ}

def highPrice (T J : ℕ) (δ h Z A P : ℝ) :=
  ((T:ℝ)+2)*(54*cost (range J) J Z A P/(δ*h^2))

def lowPrice (T N Q J : ℕ) (A P E : ℝ) :=
  ((T:ℝ)+2)*((3*(N:ℝ))*Gram.bill Q J A P E)

structure Setting (F : Finset ℤ) (a : ℤ → ℂ) (J N : ℕ)
    (h δ Z A P : ℝ) : Prop where
  pos : 0<h
  grid : h*N=2*π
  dpos : 0<δ
  span : δ*N=Z
  small : Z*J≤1
  band : Mellin.band F h
  budget : Budget F A P a

theorem Setting.volume (s : Setting F a J N h δ Z A P) (hc : ∀ j,‖c j‖=1) (K T : ℕ) (o : ℝ) :
    (∑ i∈square N,Arc.input K (values F a c J N T h δ o i))≤highPrice T J δ h Z A P := by
  have hZ : 0≤Z := by have := s.dpos; rw [←s.span];positivity
  have h₀ (j) (hj : j∈range J) : j≤J := (mem_range.mp hj).le
  have h₁ (j) (hj : j∈range J) : Z*j≤1 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h₀ _ hj)) hZ).trans s.small
  have hh := s.pos
  have hd := s.dpos
  have h₂ (j) (hj : j∈range J) : δ*j≤h := by
    calc
      _ ≤ Z*h*j := mul_le_mul_of_nonneg_right (mesh s.grid hd s.span) (by positivity)
      _ = Z*j*h := by ring
      _ ≤ h := mul_le_of_le_one_left hh.le (h₁ _ hj)
  have hl := lattice (u:=fun _ (p : ℕ×ℕ) => h*p.1) (v:=fun _ p => h*p.2)
    (w:=fun i _ => δ*i) (c:=c)
    hZ h₀ h₁ s.band hh s.grid hd s.span h₂ s.budget s.budget (by simp [hc])
    (fun _ _ _ _ => ⟨low hh _,low hh _⟩) (fun _ _ _ _ => low hd _)
  refine le_trans (sum_le_sum fun p _ => table_mass hh T N K o p.2 (val F a c J h δ p)) ?_
  rw [←mul_sum,highPrice]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ (by positivity : 0<δ*h^2),mul_comm]
  simp only [square,sum_product] at hl ⊢
  exact hl

def trace (F : Finset ℤ) (a : ℤ → ℂ) (J : ℕ) (h δ : ℝ) (p : ℕ×ℕ) :=
  Gram.energy F a J (move (δ*p.1)) (h*p.2)

theorem Setting.energy (s : Setting F a J N h δ Z A P) (hc : ∀ j,‖c j‖=1) (K T : ℕ) (o : ℝ) {p : ℕ×ℕ}
    (hs : Gram.Sparse F Q J (move (δ*p.1)) E) (he : 0≤E) :
    Arc.input K (values F a c J N T h δ o p)≤
      lowPrice T N Q J A P E * trace F a J h δ p := by
  apply (table_mass s.pos T N K o p.2 (val F a c J h δ p)).trans
  have hy := Gram.samples s.budget hs he hc s.band s.pos s.grid a (h*p.2)
    (fun i => h*i) (fun _ _ => low s.pos _)
  refine (mul_le_mul_of_nonneg_left hy (by positivity : (0:ℝ)≤T+2)).trans_eq ?_
  unfold lowPrice trace
  ring

end Edge

end ChenMoving.Mellin
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.EdgeLoc
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Mellin

open Filter Topology Real
namespace Edge

variable {F : Finset ℤ} {a : ℤ → ℂ} {X A P E h δ Z o L : ℝ} 
    {Q N K J T : ℕ} {x y z w : ℝ} {i j k l : ℕ}

def ix (h x : ℝ) := ⌊x/h⌋₊
def bump (w : ℝ) (k : ℕ) := w+log (k+1:ℕ)
def moved (h o x w : ℝ) (k : ℕ) := endCell h o (ix h x) (ix h (bump w k))
def bandShift (L : ℝ) (k : ℕ) := log (k+1:ℕ)/L

theorem angle (hl : 0<L) (hk : L*Arc.step K=h) (i : ℕ) :
    Kernel.θ K i = h*i/L := by
  rw [←hk,Arc.step,Kernel.θ]
  field_simp

theorem bump_close (hl : 0<L) (hk : L*Arc.step K=h) (hh : 0<h)
    (hw : 0≤w) (k : ℕ) :
    |Kernel.θ K (ix h w)+bandShift L k-Kernel.θ K (ix h (bump w k))|≤Arc.step K := by
  have hb : 0≤bump w k := add_nonneg hw (log_nonneg (by exact_mod_cast Nat.succ_pos k))
  have h₁ := floor_mem hw hh
  have h₂ := floor_mem hb hh
  rw [angle hl hk,angle hl hk,bandShift,←add_div,←sub_div,abs_div,abs_of_pos hl,
    div_le_iff₀ hl,mul_comm (Arc.step K),hk]
  simp only [slot,Set.mem_Icc,Nat.cast_add,Nat.cast_one] at h₁ h₂
  rw [abs_le]
  unfold ix
  unfold bump at *
  constructor <;> linarith

theorem loc_control (hh : 0<h) (hx : 0≤x) (hw : 0≤w) (o : ℝ) :
    loc h o (ix h x) (ix h w) ≤ x+soft (w-o) ∧
    h*endCell h o (ix h x) (ix h w) ≤ x+soft (w-o) ∧
    x+soft (w-o) ≤ h*endCell h o (ix h x) (ix h w)+3*h := by
  have hx' : x∈slot h (ix h x) := floor_mem hx hh
  have hw' : w∈slot h (ix h w) := floor_mem hw hh
  have hs := soft_step (sub_le_sub_right hw'.1 o)
  have hn := loc_mem hh o (ix h x) (ix h w)
  simp only [slot,Set.mem_Icc,Nat.cast_add,Nat.cast_one] at hx' hw' hn
  unfold loc at hn ⊢
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem open_bump (hh : 0<h) (hm : h*N=2*π)
    (hx : 0≤x) (hw : 0≤w) (ht : 0<T) (hl : o-log T+h≤w)
    (hy : x+soft (w-o)<2*π) :
    openCell N T h o (ix h x) (ix h w) := by
  constructor
  · have hf : w∈slot h (ix h w) := floor_mem hw hh
    simp only [slot,Set.mem_Icc,Nat.cast_add,Nat.cast_one] at hf
    have he : 0<(T:ℝ) := by positivity
    rw [←log_le_log_iff (by norm_num) (by positivity),log_one,log_mul he.ne'
      (exp_pos _).ne',log_exp]
    linarith
  · exact floor_range (loc_nn hh _ _ _) hh
      (((loc_control hh hx hw o).1.trans_lt hy).trans_eq hm.symm)

end Edge

end ChenMoving.Mellin
end
end
