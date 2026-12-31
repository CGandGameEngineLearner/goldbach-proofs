import Mathlib
import Conjectures.ArxivProblems.HyperellipticHeight.Orders

/-!
# Cost of the linear conditions

Count the two restriction maps separately, including their common
evaluations. The alternating cost at nonsplit factors matters even
when the final bound has no explicit splitting term.
-/

/-! Linear cost of passing one level, iterated on successive kernels. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset Module

variable {K : Type*} [Field K] {q k a h r l j t : ℕ}

namespace Deck

variable {A : Deck K q k} {Z : Type*} [AddCommGroup Z] [Module K Z]

def readings (A : Deck K q k) (i : Bool) (start n : ℕ)
    (M : Z →ₗ[K] Rad A.U) : Z →ₗ[K] (Fin n → K) where
  toFun v s := (A.probe i (M v)).coeff (start+s.val)
  map_add' v w := by ext s; simp only [map_add,coeff_add,Pi.add_apply]
  map_smul' x v := by
    ext s
    simp only [map_smul,probe_smul,Pi.smul_apply,RingHom.id_apply]
    rfl

def charge (q l h r a t j : ℕ) := cost q l h r a j 0 + cost q l h r a j t

lemma Data.step (D : A.Data l h r t)
    (M : Z →ₗ[K] Rad A.U) (hf : ∀ v, A.Fits a (M v))
    (hl : ∀ v, A.Level j (M v)) :
    ∃ B : Z →ₗ[K] ((Fin (cost q l h r a j 0) → K) × (Fin (cost q l h r a j t) → K)),
      ∀ v, B v = 0 → A.Level (j+1) (M v) := by
  obtain ⟨B,hB⟩ := Level.linear hl (D.sample false).tv
  obtain ⟨C,hC⟩ := Level.linear hl (D.sample true).tv
  let s := j*r+((j+1)/2)*h
  refine ⟨(A.readings false s _ B).prod (A.readings true (s+D.common.card) _ C), ?_⟩
  intro v hv
  have h0 := D.first (hf v) (hl v) (hB v) (fun i =>
    congrFun (congrArg Prod.fst hv) i)
  exact rise (hl v) h0 (D.second (hf v) (hl v) h0 (hC v) (fun i =>
    congrFun (congrArg Prod.snd hv) i))

lemma Data.bound (D : A.Data l h r t)
    (n : ℕ) [Module.Finite K Z] (M : Z →ₗ[K] Rad A.U)
    (hf : ∀ v, A.Fits a (M v)) (hl : ∀ v, A.Level j (M v))
    (hz : ∀ v, A.Level (j+n) (M v) → v=0) :
    finrank K Z ≤ ∑ i ∈ range n, charge q l h r a t (j+i) := by
  induction n generalizing Z j with
  | zero =>
    have : Subsingleton Z := ⟨fun v w => (hz v (hl v)).trans (hz w (hl w)).symm⟩
    rw [finrank_zero_of_subsingleton]
    exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨B,hB⟩ := D.step M hf hl
    have hr : finrank K (LinearMap.range B) ≤ charge q l h r a t j := by
      apply B.range.finrank_le.trans
      simp [charge,finrank_prod]
    have hh := ih (j := j+1) (M.comp B.ker.subtype) (fun v => hf v)
      (fun v => hB v v.property)
      (fun v hv => Subtype.ext (hz v (by rw [show j+n.succ=j+1+n by omega];exact hv)))
    have hsum := B.finrank_range_add_finrank_ker
    rw [sum_range_succ']
    have he : (∑ i ∈ range n, charge q l h r a t (j+(i+1))) =
        ∑ i ∈ range n, charge q l h r a t (j+1+i) := by
      apply sum_congr rfl
      intro i _
      exact congrArg (charge q l h r a t) (by omega)
    rw [he, add_zero]
    omega

end Deck
end PaleyWeil

end

/-! Using even and odd orders together removes all rounding errors. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {q k l h r t d x a c n j : ℕ}

namespace Deck

def room (k a : ℕ) := (a+1)^2 + (a-k+1)^2

/-- The first identity expresses the field parity. The other two
come from counting the bad fibers, including infinity. -/
structure Balance (q k l h r t d x : ℕ) : Prop where
  half : q+1=2*d
  large : q+1 ≤ l
  width : 2*r+h+(q+1)*(q+1) = 2*(q+1)*l+x
  common : 2*t+h+2*q = q*q+1+2*k*(q+1)+x

namespace Balance

variable (z : Balance q k l h r t d x)

include z in
lemma raw (n : ℕ) :
    2*((q+1)*(a+n*(l-(q+1)))+1)+n*((q+1)*(q+1))+n*x =
      2*((q+1)*a+1)+n*(2*r+h) := by
  have hh := Nat.sub_add_cancel z.large
  linarith only [congrArg (fun u => 2*(q+1)*n*u) hh,congrArg (fun u => n*u) z.width]

include z in
lemma even (n y b : ℕ) (ha : a=2*n*d+b) (hy : y ≤ b) :
    cost q l h r a (2*n) y + y ≤ (q+1)*b+1 := by
  unfold cost
  rw [show (2*n+1)/2=n by omega]
  have hu : (q+1)*(a+2*n*(l-(q+1)))+1 ≤ (q+1)*b+1+(2*n*r+n*h) := by
    have hx := z.raw (a := a) (2*n)
    have hnn : 0 ≤ 2*n*x := Nat.zero_le _
    linarith only [hx,hnn,congrArg (fun u => (q+1)*u) ha,
      congrArg (fun u => n*(q+1)*u) z.half]
  have hz : y ≤ (q+1)*b := hy.trans (by rw [add_mul,one_mul]; omega)
  omega

include z in
lemma odd (n y b : ℕ) (ha : a=(2*n+1)*d+b) (hy : y+h ≤ b) :
    2*(cost q l h r a (2*n+1) y + y) + h ≤ 2*((q+1)*b+1) := by
  unfold cost
  rw [show (2*n+1+1)/2=n+1 by omega]
  have hu : 2*((q+1)*(a+(2*n+1)*(l-(q+1)))+1)+h ≤
      2*((q+1)*b+1)+2*((2*n+1)*r+(n+1)*h) := by
    have hx := z.raw (a := a) (2*n+1)
    have hnn : 0 ≤ (2*n+1)*x := Nat.zero_le _
    linarith only [hx,hnn,congrArg (fun u => (q+1)*u) ha,
      congrArg (fun u => (2*n+1)*(q+1)*u) z.half]
  have hz : y+h ≤ (q+1)*b := hy.trans (by rw [add_mul,one_mul]; omega)
  omega

include z in
lemma difference (b : ℕ) (hb : k ≤ b) :
    2*((q+1)*(2*d+b)+1)+2*((q+1)*(d+b)+1)+x+room k b =
      2*t+h+room k (2*d+b) := by
  have hh : 2*t+h+4*(q+1) = (q+1)^2+2*k*(q+1)+4+x := by
    linarith only [z.common]
  rw [z.half] at hh ⊢
  unfold room
  rw [show 2*d+b-k=2*d+(b-k) by omega]
  have he := congrArg (fun i => d*i) (Nat.sub_add_cancel hb)
  linarith only [he,hh]

include z in
lemma pair (n b : ℕ) (ha : a=2*n*d+2*d+b) (hb : t+h+k ≤ b) :
    charge q l h r a t (2*n)+charge q l h r a t (2*n+1)+x+room k b ≤
      room k (2*d+b) := by
  have he : a=2*n*d+(2*d+b) := by omega
  have ho : a=(2*n+1)*d+(d+b) := by rw [add_mul,one_mul];omega
  have b0 := z.even n 0 _ he (Nat.zero_le _)
  have b1 := z.even n t _ he (by omega)
  have b2 := z.odd n 0 _ ho (by omega)
  have b3 := z.odd n t _ ho (by omega)
  have hd := z.difference b (by omega)
  unfold charge
  omega

end Balance

end Deck
end PaleyWeil

end

/-! The paired count telescopes exactly. A strict point excess pays for an arbitrary fixed tail. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {q k l h r t d x a c n j : ℕ}

namespace Deck

lemma room_pos (k a : ℕ) : 0 < room k a := by unfold room; positivity

namespace Balance

variable (z : Balance q k l h r t d x)
include z

lemma initial (n : ℕ) (ha : a=2*n*d+c) (hc : t+h+k ≤ c) :
    ∑ i ∈ range (2*n), charge q l h r a t i + n*x + room k c ≤ room k a := by
  induction n generalizing c with
  | zero => simp [ha]
  | succ n ih =>
    rw [Nat.mul_succ,add_mul] at ha
    have hh := ih (c := 2*d+c) (by omega) (by omega)
    have hp := z.pair n c ha hc
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, Nat.succ_mul n x]
    omega

lemma tail (hj : a ≤ j*d+c) (w : ℕ) :
    cost q l h r a j w ≤ (q+1)*c+1 := by
  have h0 := z.raw (a := a) j
  have he := Nat.mul_le_mul_left (q+1) hj
  have h1 := congrArg (fun u => j*(q+1)*u) z.half
  have h2 := Nat.mul_le_mul_right h (show j ≤ 2*((j+1)/2) by omega)
  have h3 : 0 ≤ j*x := Nat.zero_le _
  have ht : (q+1)*(a+j*(l-(q+1)))+1 ≤ j*r+((j+1)/2)*h+((q+1)*c+1) := by
    linarith only [h0,he,h1,h2,h3]
  unfold cost
  omega

lemma beyond (hn : 0 < x) (hc : t+h+k ≤ c)
    (hN : (c+1)*(2*((q+1)*c+1)) ≤ n) (ha : a=2*n*d+c) :
    ∑ i ∈ range (2*n+(c+1)), charge q l h r a t i < room k a := by
  rw [sum_range_add]
  have hup : (∑ i ∈ range (c+1),charge q l h r a t (2*n+i)) ≤ (c+1)*(2*((q+1)*c+1)) := by
    suffices hh : (∑ i ∈ range (c+1),charge q l h r a t (2*n+i)) ≤
        ∑ _i ∈ range (c+1), 2*((q+1)*c+1) by simpa using hh
    apply sum_le_sum
    intro i _
    have hj : a ≤ (2*n+i)*d+c := by rw [add_mul,ha];omega
    unfold charge
    rw [two_mul ((q+1)*c+1)]
    exact Nat.add_le_add (z.tail hj 0) (z.tail hj t)
  have h₁ := z.initial n ha hc
  have h₂ := Nat.mul_le_mul_left n (show 1 ≤ x from hn)
  rw [mul_one] at h₂
  have h₃ := room_pos k c
  omega

end Balance
end Deck
end PaleyWeil

end

/-! The initial space, nonzero sections at the critical slope and exclusion of strict excess. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset Module

variable {K : Type*} [Field K] {q k l h r t d x a c n j : ℕ}

namespace Deck

variable {A : Deck K q k} {H V : Rad A.U}

lemma Data.preimage (D : A.Data l h r t)
    {Z : Type*} [AddCommGroup Z] [Module K Z] [Module.Finite K Z]
    (M : Z →ₗ[K] Rad A.U) (hf : ∀ v, A.Fits a (M v)) (hi : ∀ v, M v = 0 → v=0)
    (hS : ∑ i ∈ range n, charge q l h r a t i < finrank K Z) :
    ∃ H : Rad A.U, H ≠ 0 ∧ A.Fits a H ∧ A.Level n H := by
  by_contra! hn
  have hz (v) (hv : A.Level (0+n) (M v)) : v=0 := by
    apply hi
    by_contra he
    exact hn _ he (hf v) (by rwa [zero_add] at hv)
  have h := D.bound n M hf (fun _ => A.level_zero _) hz
  simp only [zero_add] at h
  exact hS.not_ge h

section

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
  [Module.Finite K V] [Module.Finite K W]

def combine (A : Deck K q k) (M : V →ₗ[K] K[X][Y]) (N : W →ₗ[K] K[X][Y]) :
    (V × W) →ₗ[K] Rad A.U where
  toFun b := ⟨M b.1,N b.2⟩
  map_add' := by
    intro s t
    apply QuadraticAlgebra.ext
    · exact M.map_add _ _
    exact N.map_add _ _
  map_smul' := by
    intro s t
    apply QuadraticAlgebra.ext
    · exact M.map_smul _ _
    exact N.map_smul _ _

lemma Data.preimage_pair (D : A.Data l h r t) (ha : k ≤ a)
    (M : V →ₗ[K] K[X][Y]) (N : W →ₗ[K] K[X][Y])
    (hf : ∀ v, M v ∈ box K a) (hg : ∀ w, N w ∈ box K (a-k))
    (hi : ∀ v, M v = 0 → v=0) (hj : ∀ w, N w = 0 → w=0)
    (hS : ∑ i ∈ range n, charge q l h r a t i < finrank K V + finrank K W) :
    ∃ H : Rad A.U, H ≠ 0 ∧ A.Fits a H ∧ A.Level n H := by
  refine D.preimage (A.combine M N) (fun v => ⟨ha,hf v.1,hg v.2⟩) ?_ ?_
  · intro b e
    exact Prod.ext (hi _ (congrArg QuadraticAlgebra.re e)) (hj _ (congrArg QuadraticAlgebra.im e))
  rw [finrank_prod]
  exact hS

end

lemma Data.from_spaces (D : A.Data l h r t) (ha : k ≤ a)
    (B C : Submodule K K[X][Y]) [Module.Finite K B] [Module.Finite K C]
    (hf : B ≤ box K a) (hg : C ≤ box K (a-k))
    (hS : ∑ i ∈ range n, charge q l h r a t i < finrank K B + finrank K C) :
    ∃ H : Rad A.U, H ≠ 0 ∧ A.Fits a H ∧ A.Level n H := by
  refine D.preimage_pair (V := ↥B) (W := ↥C) ha B.subtype C.subtype
    (fun v => hf v.property) (fun w => hg w.property)
    (fun _ h => Subtype.ext h) (fun _ h => Subtype.ext h) ?_
  exact hS

lemma Data.section_of_lt (D : A.Data l h r t) (ha : k ≤ a)
    (hS : ∑ i ∈ range n, charge q l h r a t i < room k a) :
    ∃ H : Rad A.U, H ≠ 0 ∧ A.Fits a H ∧ A.Level n H := by
  apply D.from_spaces ha _ _ le_rfl le_rfl
  rw [finrank_box,finrank_box]
  exact hS

lemma Data.plenty (D : A.Data l h r t) (z : Balance q k l h r t d x)
    (n : ℕ) (hc : t+h+k ≤ c) :
    ∃ H : Rad A.U, H ≠ 0 ∧ A.Fits (2*n*d+c) H ∧ A.Level (2*n) H := by
  apply D.section_of_lt (by omega)
  have h := z.initial n rfl hc
  have hp := room_pos k c
  omega

lemma Level.no_overflow (h : A.Level j H) (hf : A.Fits a H) (ht : A.Test V)
    (hn : H.norm ≠ 0) : j*(q+1) ≤ a+a := by
  have hb := natDegree_le_of_dvd (h.norm_dvd ht) hn
  rw [natDegree_pow,(cross_degree K (lt_trans Nat.zero_lt_one A.big)).1] at hb
  exact hb.trans (mem_box.mp hf.norm).2

lemma Data.no_excess (D : A.Data l h r t) (z : Balance q k l h r t d x)
    (hn : ∀ H : Rad A.U, H ≠ 0 → H.norm ≠ 0) : x = 0 := by
  by_contra hx
  let c := t+h+k
  let n := (c+1)*(2*((q+1)*c+1))
  have hb := z.beyond (Nat.pos_of_ne_zero hx) (le_refl c) (le_refl n) rfl
  obtain ⟨H,h0,hf,hl⟩ := D.section_of_lt (by unfold c; omega) hb
  have ho := hl.no_overflow hf (D.sample false).tv (hn H h0)
  rw [add_mul,z.half,← mul_assoc] at ho
  have hd : 1 ≤ d := by have := A.big; have := z.half;omega
  nlinarith only [ho,hd,Nat.zero_le c]

end Deck
end PaleyWeil

end
