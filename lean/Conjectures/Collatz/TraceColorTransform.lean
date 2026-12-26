import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Powerset
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Clock26
open Finset

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
def V (n : ℕ) := Finset.Icc 3 (6*n+2)
def E (n : ℕ) := (V n).filter (fun x => T x ≤ 6*n+2)
def I (n : ℕ) := (E n).powerset.filter (fun s => s.image T = s)


theorem edgeCard (n : ℕ) : (E n).card = 5*n := by
  let A := (Icc 2 (3*n+1)).image (fun k => 2*k)
  let B := (Icc 1 (2*n)).image (fun k => 2*k+1)
  have h : E n = A ∪ B := by
    ext x
    rw [E, mem_filter]
    simp only [V, T, A, B, mem_Icc, mem_union, mem_image]
    constructor
    · rintro ⟨hx,ht⟩
      split at ht
      · exact Or.inl ⟨x/2,by omega,by omega⟩
      · exact Or.inr ⟨x/2,by omega,by omega⟩
    · rintro (⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩) <;> split <;> omega
  have dis : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,hj⟩ := mem_image.mp hy
    omega
  rw [h, card_union_of_disjoint dis]
  unfold A B
  rw [card_image_of_injective _ (by intro a b e; dsimp only at e; omega),
    card_image_of_injective _ (by intro a b e; dsimp only at e; omega), Nat.card_Icc, Nat.card_Icc]
  omega

end Clock26


namespace Color26

open Finset
open scoped symmDiff

noncomputable def sign (s : Finset ℕ) (x : ℕ) : ℝ := if x ∈ s then -1 else 1

noncomputable def phi (T : ℕ → ℕ) (s A : Finset ℕ) : ℝ :=
  ∏ x ∈ A, sign s x * sign s (T x)

theorem orth (T : ℕ → ℕ) (V A : Finset ℕ) (h : A ⊆ V) :
    (∑ s ∈ V.powerset, phi T s A) = if A.image T = A then (2 : ℝ)^V.card else 0 := by
  split_ifs with heq
  · have hinj : Set.InjOn T A := card_image_iff.mp (congrArg Finset.card heq)
    have hp (s : Finset ℕ) : phi T s A = 1 := by
      unfold phi
      rw [prod_mul_distrib, ← prod_image hinj, heq, ← prod_mul_distrib]
      apply prod_eq_one
      intro x _
      by_cases hx : x ∈ s <;> simp [sign, hx]
    simp [hp, card_powerset]
  · have hmiss : ¬ A ⊆ A.image T := fun hs =>
      heq (eq_of_subset_of_card_le hs card_image_le).symm
    obtain ⟨x, hx, htx⟩ := Finset.not_subset.mp hmiss
    have flip (s : Finset ℕ) : x ∈ s ∆ {x} ↔ x ∉ s := by simp [mem_symmDiff]
    refine sum_involution (fun s _ => s ∆ {x}) ?_ ?_ ?_ ?_
    · intro s _
      have same (y : ℕ) (hy : y ≠ x) : sign (s ∆ {x}) y = sign s y := by
        simp [sign, mem_symmDiff, hy]
      have neg : sign (s ∆ {x}) x = - sign s x := by
        by_cases hm : x ∈ s <;> simp [sign, flip, hm]
      have fixed : (∏ y ∈ A, sign (s ∆ {x}) (T y)) = ∏ y ∈ A, sign s (T y) := by
        refine prod_congr rfl fun y hy => same (T y) ?_
        exact fun e => htx (mem_image.mpr ⟨y, hy, e⟩)
      have rest : (∏ y ∈ A.erase x, sign (s ∆ {x}) y) = ∏ y ∈ A.erase x, sign s y :=
        prod_congr rfl fun y hy => same y (mem_erase.mp hy).1
      unfold phi
      rw [prod_mul_distrib, prod_mul_distrib, fixed, ← mul_prod_erase A (sign s) hx,
        ← mul_prod_erase A (sign (s ∆ {x})) hx, rest, neg, neg_mul, neg_mul, add_neg_cancel]
    · intro s _ _ he
      have bad := flip s
      rw [he] at bad
      exact iff_not_self bad
    · intro s hs
      exact mem_powerset.mpr (symmDiff_subset_union.trans
        (union_subset (mem_powerset.mp hs) (singleton_subset_iff.mpr (h hx))))
    · intro s _
      exact symmDiff_symmDiff_cancel_right {x} s

end Color26



namespace Color26
open Finset

theorem dual (T : ℕ → ℕ) (E s R : Finset ℕ) (h : R ⊆ E) :
    (∑ A ∈ E.powerset, phi T s A * (-1:ℝ)^(A ∩ R).card) =
      if E.filter (fun x => ¬ (x ∈ s ↔ T x ∈ s)) = R then (2:ℝ)^E.card else 0 := by
  let f := fun x => sign s x * sign s (T x) * sign R x
  have p (A : Finset ℕ) : phi T s A * (-1:ℝ)^(A ∩ R).card = ∏ x ∈ A, f x := by
    have e : A ∩ R = A.filter (fun x => x ∈ R) := by ext; simp
    unfold f phi
    rw [e,← prod_const,prod_filter,← prod_mul_distrib]
    rfl
  simp_rw [p]
  rw [← prod_one_add]
  let D := E.filter (fun x => ¬ (x ∈ s ↔ T x ∈ s))
  have val (x) (hx : x ∈ E) : 1 + f x = if (x ∈ D ↔ x ∈ R) then (2:ℝ) else 0 := by
    by_cases hs : x ∈ s <;> by_cases ht : T x ∈ s <;> by_cases hr : x ∈ R <;>
      simp [D, f, sign, hx, hs, ht, hr, one_add_one_eq_two]
  change (∏ x ∈ E, (1 + f x)) = if D = R then (2:ℝ)^E.card else 0
  split
  · next eq =>
      rw [← prod_const]
      exact prod_congr rfl fun x hx => by rw [val x hx,eq,ite_eq_left Iff.rfl]
  · next ne =>
      have witness : ∃ x ∈ E, ¬(x ∈ D ↔ x ∈ R) := by
        by_contra! all
        apply ne
        ext x
        by_cases hx : x ∈ E
        · exact all x hx
        · exact iff_of_false (fun a => hx (mem_filter.mp a).1) (fun b => hx (h b))
      obtain ⟨x,hx,fail⟩ := witness
      exact prod_eq_zero hx (by rw [val x hx,ite_eq_right fail])

end Color26



namespace Color26
open Finset

private theorem count_inter {E A : Finset ℕ} (h : A ⊆ E) {r j : ℕ} (hj : j ≤ r) :
    ((powersetCard r E).filter fun R => (A ∩ R).card = j).card =
      A.card.choose j * (E.card - A.card).choose (r-j) := by
  have splitPair {U V : Finset ℕ} (hu : U ⊆ A) (hv : V ⊆ E \ A) :
      A ∩ (U ∪ V) = U ∧ (U ∪ V) \ A = V := by
    have hd : Disjoint A V := disjoint_of_subset_right hv disjoint_sdiff_self_right
    constructor
    · rw [inter_union_distrib_left, inter_eq_right.mpr hu, disjoint_iff_inter_eq_empty.mp hd,
        union_empty]
    · rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hu, empty_union,
        sdiff_eq_self_of_disjoint hd.symm]
  rw [← card_sdiff_of_subset h, ← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_bij' (fun R _ => (A ∩ R, R \ A)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro R hR
    obtain ⟨hm, hcard⟩ := mem_filter.mp hR
    obtain ⟨hs, hr⟩ := mem_powersetCard.mp hm
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left, hcard⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left A hs, by rw [card_sdiff, hr, hcard]⟩⟩
  · rintro ⟨U,V⟩ hp
    obtain ⟨hu, hv⟩ := mem_product.mp hp
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hu
    obtain ⟨ht, hd⟩ := mem_powersetCard.mp hv
    have dis : Disjoint U V :=
      disjoint_of_subset_left hs (disjoint_of_subset_right ht disjoint_sdiff_self_right)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hs.trans h)
      (ht.trans sdiff_subset), ?_⟩, ?_⟩
    · rw [card_union_of_disjoint dis, hc, hd, Nat.add_sub_of_le hj]
    · rw [(splitPair hs ht).1, hc]
  · intro R _
    rw [union_comm, inter_comm, sdiff_union_inter]
  · intro p hp
    obtain ⟨hu, hv⟩ := mem_product.mp hp
    have e := splitPair (mem_powersetCard.mp hu).1 (mem_powersetCard.mp hv).1
    exact Prod.ext e.1 e.2

theorem coeff (E A : Finset ℕ) (h : A ⊆ E) (r : ℕ) :
    (∑ R ∈ powersetCard r E, (-1 : ℝ) ^ (A ∩ R).card) =
    ∑ j ∈ range (r+1), (-1 : ℝ)^j * (Nat.choose A.card j : ℝ) *
      (Nat.choose (E.card - A.card) (r-j) : ℝ) := by
  have hm : ∀ R ∈ powersetCard r E, (A ∩ R).card ∈ range (r+1) := by
    intro R hR
    apply mem_range.mpr
    exact Nat.lt_succ_of_le ((card_le_card inter_subset_right).trans
      (mem_powersetCard.mp hR).2.le)
  rw [← sum_fiberwise_of_maps_to (g := fun R => (A ∩ R).card) hm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_eq_card_nsmul (b := (-1 : ℝ)^j) (fun R hR => by rw [(mem_filter.mp hR).2]),
      count_inter h (Nat.le_of_lt_succ (mem_range.mp hj)), nsmul_eq_mul,
      Nat.cast_mul, mul_comm, mul_assoc]

end Color26

namespace Color26
open Finset
def cut (T : ℕ → ℕ) (E s : Finset ℕ) := E.filter (fun x => ¬ (x ∈ s ↔ T x ∈ s))

theorem transform (T : ℕ → ℕ) (V E : Finset ℕ) (h : E ⊆ V) (r : ℕ) :
    (((V.powerset.filter fun s => (cut T E s).card = r).card : ℝ) * 2^E.card) =
    (2:ℝ)^V.card * (∑ A ∈ E.powerset.filter (fun A => A.image T = A),
      ∑ R ∈ powersetCard r E, (-1:ℝ)^(A ∩ R).card) := by
  calc
    _ = ∑ s ∈ V.powerset, ∑ R ∈ powersetCard r E,
        ∑ A ∈ E.powerset, phi T s A * (-1:ℝ)^(A ∩ R).card := by
      rw [← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_congr rfl fun s _ => ?_
      have eq (R : Finset ℕ) (hr : R ∈ powersetCard r E) := dual T E s R (mem_powersetCard.mp hr).1
      rw [sum_congr rfl eq]
      have hc : cut T E s ⊆ E := filter_subset _ E
      change _ = ∑ R ∈ powersetCard r E, if cut T E s = R then (2:ℝ)^E.card else 0
      simp only [sum_ite_eq, mem_powersetCard, hc, true_and]
    _ = ∑ A ∈ E.powerset, ∑ R ∈ powersetCard r E,
        (∑ s ∈ V.powerset, phi T s A) * (-1:ℝ)^(A ∩ R).card := by
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun R _ => ?_
      rw [sum_comm]
      exact sum_congr rfl (fun A _ => (sum_mul _ _ _).symm)
    _ = _ := by
      rw [mul_sum, sum_filter]
      refine sum_congr rfl fun A ha => ?_
      rw [orth T V A ((mem_powerset.mp ha).trans h)]
      split <;> simp [mul_sum]
end Color26
open Clock26 Finset
theorem Conjectures.Collatz.TraceColorTransform : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); let h : ℕ → Finset ℕ → ℕ := fun n s => ((E n).filter (fun x => ¬ (x ∈ s ↔ T x ∈ s))).card; let H : ℕ → ℕ → ℕ := fun n r => ((V n).powerset.filter (fun s => h n s = r)).card; let I : ℕ → Finset (Finset ℕ) := fun n => (E n).powerset.filter (fun s => s.image T = s); ∀ n r : ℕ, r ≤ 5 * n → (H n r : ℝ) = (2 : ℝ) ^ n * (∑ s ∈ I n, ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * (Nat.choose s.card j : ℝ) * (Nat.choose (5 * n - s.card) (r - j) : ℝ)))) := by
  classical
  dsimp only
  intro n r _
  have hz := Color26.transform T (V n) (E n) (filter_subset _ _) r
  have hv : (V n).card = (5*n)+n := by rw [V, Nat.card_Icc]; omega
  rw [hv, pow_add, edgeCard, mul_assoc, mul_comm] at hz
  have z := mul_left_cancel₀ (pow_ne_zero (5*n) (show (2:ℝ) ≠ 0 from by simp)) hz
  refine z.trans (congrArg (fun x : ℝ => 2^n * x) ?_)
  refine sum_congr rfl fun A ha => ?_
  have a := Color26.coeff (E n) A (mem_powerset.mp (mem_filter.mp ha).1) r
  rw [edgeCard] at a
  exact a
