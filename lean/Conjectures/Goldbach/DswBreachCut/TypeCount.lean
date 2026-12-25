import Conjectures.Goldbach.DswBreachCut.PeelRange

noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Types
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open Filter UniqueFactorizationMonoid
open Conjectures.Goldbach.DswProp26Bridge
open Zone
variable {T : F[X]} {η κ : ℝ} {ds : Multiset ℕ} {S : Finset (M F z)}

variable {u v l E w : ℕ} {Q D : F[X]} {a : F}

open OddTwin.AsymmetricRough
variable {α β : Multiset ℕ} {P U : F[X]}


def lists (n : ℕ) : ℕ → Finset (Multiset ℕ)
  | 0 => {0}
  | k+1 => insert 0 (((range (n+1)) ×ˢ (lists n k)).image fun i => i.1 ::ₘ i.2)

lemma lists_card (n k : ℕ) : (lists n k).card ≤ (n+2)^k := by
  induction k with
  | zero => simp [lists]
  | succ k ih =>
    rw [lists,pow_succ,mul_comm]
    apply (card_insert_le _ _).trans
    apply (Nat.add_le_add_right card_image_le 1).trans
    rw [card_product,card_range]
    have hu := Nat.mul_le_mul_left (n+1) ih
    have hv : 1 ≤ (n+2)^k := Nat.one_le_pow k _ (by omega)
    rw [Nat.succ_mul (n+1)]
    omega

lemma lists_mem (hc : ds.card ≤ k) (hn : ds.sum ≤ n) : ds ∈ lists n k := by
  induction k generalizing ds with
  | zero =>
    rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)]
    simp [lists]
  | succ k ih =>
    rw [lists]
    induction ds using Multiset.induction_on with
    | empty => exact mem_insert_self ..
    | @cons x s _ =>
      rw [Multiset.card_cons] at hc
      rw [Multiset.sum_cons] at hn
      exact mem_insert_of_mem (mem_image.mpr ⟨(x,s),
        mem_product.mpr ⟨mem_range.mpr (by omega),ih (show s.card ≤ k by omega) (show s.sum ≤ n by omega)⟩,rfl⟩)

def shapes (n u j : ℕ) := (lists n 10).filter fun s => s.sum+u=n ∧ ∀ y ∈ s, j ≤ y

def large (Q : F[X]) (n u j : ℕ) :=
  (dswM F (n-u)).filter fun B =>
    Squarefree B ∧ IsCoprime B Q ∧ ∀ y ∈ shape B, j ≤ y

lemma in_shapes {j : ℕ} (ha : u ≤ n) (hj : n < 10*j)
    (hp : P ∈ large Q n u j) : shape P ∈ shapes n u j := by
  obtain ⟨hm,_,_,hP⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := mem_dswM_iff.mp hm
  have he := (sum_shape h₁).trans h₂
  refine mem_filter.mpr ⟨lists_mem ?_ (by omega),by omega,hP⟩
  by_contra! hc
  have hu := (Nat.mul_le_mul_right j hc.le).trans (bound_card hP)
  omega

lemma fibre {j : ℕ} (Q : F[X]) (hs : ds ∈ shapes n u j) :
    (large Q n u j).filter (fun B => shape B = ds) = part Q ds := by
  obtain ⟨_,he,hj⟩ := mem_filter.mp hs
  ext B
  rw [large,mem_filter,mem_filter,mem_dswM_iff,mem_part]
  constructor
  · rintro ⟨⟨⟨hm,_⟩,hb,hc,_⟩,hB⟩
    exact ⟨hm,hb,hB,hc⟩
  rintro ⟨hm,hb,hB,hc⟩
  refine ⟨⟨⟨hm,by rw [← sum_shape hm,hB];omega⟩,hb,hc,?_⟩,hB⟩
  rw [hB]
  exact hj

lemma split_shapes {j : ℕ} (ha : u ≤ n) (hj : n < 10*j)
    (Q : F[X]) (w : Multiset ℕ → ℂ) (g : F[X] → ℂ) :
    (∑ B ∈ large Q n u j, w (shape B)*g B) =
      ∑ ds ∈ shapes n u j, w ds * ∑ B ∈ part Q ds, g B := by
  rw [← sum_fiberwise_of_maps_to (g := shape) (fun _ hp => in_shapes ha hj hp)]
  refine sum_congr rfl fun s hs => ?_
  rw [← fibre Q hs,mul_sum]
  exact sum_congr rfl fun B hB => congrArg (fun t => w t * g B) (mem_filter.mp hB).2

lemma weighted_sum {α : Type} (s : Multiset α) (f : α → ℝ) (C : ℝ)
    (h : ∀ x ∈ s, |f x| ≤ C) : |(s.map f).sum| ≤ s.card*C := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ C]
    exact (abs_add_le ..).trans (add_le_add (h _ (Multiset.mem_cons_self ..))
      (ih (fun _ he => h _ (Multiset.mem_cons_of_mem he))))

lemma residual_cost (b : ℝ) (hc : ds.card ≤ 10) :
    ‖(DswBreach.residual b ds:ℂ)‖ ≤ 1+(2:ℝ)^10*2^10 := by
  rw [Complex.norm_real,Real.norm_eq_abs,DswBreach.residual]
  apply (abs_sub ..).trans
  rw [abs_pow,abs_neg,abs_one,one_pow,short,abs_neg]
  apply add_le_add le_rfl
  apply le_trans (weighted_sum _ _ ((2:ℝ)^10) ?_)
  · rw [Multiset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hc) (by positivity)
  intro s hs
  split
  · rw [abs_pow,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact pow_le_pow_right₀ (by norm_num)
      ((Multiset.card_le_card (Multiset.mem_powerset.mp hs)).trans hc)
  simp

end DswBreach.Types
