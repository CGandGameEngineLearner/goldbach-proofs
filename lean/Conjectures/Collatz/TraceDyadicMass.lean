import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Powerset
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

namespace Clock26
open Finset

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
def V (n : ℕ) := Finset.Icc 3 (6*n+2)
def E (n : ℕ) := (V n).filter (fun x => T x ≤ 6*n+2)
def I (n : ℕ) := (E n).powerset.filter (fun s => s.image T = s)
def C (n : ℕ) := (I n).filter (fun s => s.Nonempty ∧ ∀ t ∈ I n, t.Nonempty → t ⊆ s → t = s)
def q (n d : ℕ) := ((V n).filter (fun x => T^[d] x = x ∧ ∀ i : ℕ, i < d → T^[i] x ∈ V n)).card

end Clock26



namespace Clock26
open Finset Function

noncomputable def cyc (x : ℕ) := (range (minimalPeriod T x)).image fun i => T^[i] x

theorem cycCard (x : ℕ) : (cyc x).card = minimalPeriod T x := by
  rw [cyc, card_image_of_injOn, card_range]
  intro i hi j hj e
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp hi) (mem_range.mp hj)).mp e

theorem memCyc {x : ℕ} (hx : 0 < minimalPeriod T x) (i : ℕ) : T^[i] x ∈ cyc x := by
  exact mem_image.mpr ⟨i % _, mem_range.mpr (Nat.mod_lt _ hx), iterate_mod_minimalPeriod_eq⟩

theorem closedIter {U : Finset ℕ} {x : ℕ} (h : U.image T = U) (a : x ∈ U)
    (i : ℕ) : T^[i] x ∈ U := by
  induction i with
  | zero => exact a
  | succ i ih =>
    rw [iterate_succ_apply']
    have y := mem_image_of_mem T ih
    rwa [h] at y

theorem cycInI {n x : ℕ} (hx : 0 < minimalPeriod T x) (hv : ∀ i, T^[i] x ∈ V n) :
    cyc x ∈ I n := by
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    refine mem_filter.mpr ⟨hv i, ?_⟩
    rw [← iterate_succ_apply' T]
    exact (mem_Icc.mp (hv (i+1))).2
  · ext y
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      rw [← iterate_succ_apply' T]
      exact memCyc hx _
    · intro hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨_, memCyc hx (i + minimalPeriod T x - 1), ?_⟩
      rw [← iterate_succ_apply' T, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ i + minimalPeriod T x by omega), iterate_add_minimalPeriod_eq]

theorem cycSub {x : ℕ} {U : Finset ℕ} (h : U.image T = U) (a : x ∈ U) :
    cyc x ⊆ U := by
  intro y hy
  obtain ⟨i, _, rfl⟩ := mem_image.mp hy
  exact closedIter h a i

theorem cycMinimal {n x : ℕ} (hx : 0 < minimalPeriod T x) (hv : ∀ i, T^[i] x ∈ V n) :
    cyc x ∈ C n := by
  refine mem_filter.mpr ⟨cycInI hx hv, ⟨x, memCyc hx 0⟩, ?_⟩
  intro A hA hne hsub
  obtain ⟨y, hy⟩ := hne
  have he : A.image T = A := (mem_filter.mp hA).2
  obtain ⟨i, hi, rfl⟩ := mem_image.mp (hsub hy)
  have hr := closedIter he hy (minimalPeriod T x - i)
  rw [← iterate_add_apply, Nat.sub_add_cancel (mem_range.mp hi).le, iterate_minimalPeriod] at hr
  exact Subset.antisymm hsub (cycSub he hr)

theorem cycleData {n x : ℕ} {U : Finset ℕ} (hu : U ∈ C n) (a : x ∈ U) :
    cyc x = U ∧ ∀ i, T^[i] x ∈ V n := by
  obtain ⟨hi, _, hmin⟩ := mem_filter.mp hu
  have he : U.image T = U := (mem_filter.mp hi).2
  have hv (i : ℕ) : T^[i] x ∈ V n :=
    (mem_filter.mp ((mem_powerset.mp (mem_filter.mp hi).1) (closedIter he a i))).1
  let f : U → U := fun y => ⟨T y, closedIter he y.property 1⟩
  have hs : Surjective f := by
    intro y
    have hy : y.val ∈ U.image T := by rw [he]; exact y.property
    obtain ⟨z, hz, hzy⟩ := mem_image.mp hy
    exact ⟨⟨z, hz⟩, Subtype.ext hzy⟩
  obtain ⟨p, hp, hper⟩ := (Finite.injective_iff_surjective.mpr hs).mem_periodicPts (⟨x, a⟩ : U)
  have hpT : IsPeriodicPt T p x := hper.map (g := fun y : U => y.val) (fb := T) (fun _ => rfl)
  have hx := hpT.minimalPeriod_pos hp
  exact ⟨hmin _ (cycInI hx hv) ⟨x, memCyc hx 0⟩ (cycSub he a), hv⟩

theorem unique (n : ℕ) {U W : Finset ℕ} (u : U ∈ C n) (w : W ∈ C n)
    {x : ℕ} (a : x ∈ U) (b : x ∈ W) : U = W :=
  (cycleData u a).1.symm.trans (cycleData w b).1

theorem orbit (n d : ℕ) (hd : 0 < d) (x : ℕ) :
    (x ∈ V n ∧ T^[d] x = x ∧ ∀ i < d, T^[i] x ∈ V n) ↔
      ∃ U ∈ C n, x ∈ U ∧ U.card ∣ d := by
  constructor
  · rintro ⟨_, he, hV⟩
    have hp : IsPeriodicPt T d x := he
    have hx := hp.minimalPeriod_pos hd
    have hv (i : ℕ) : T^[i] x ∈ V n := by
      rw [← hp.iterate_mod_apply i]
      exact hV _ (Nat.mod_lt i hd)
    refine ⟨cyc x, cycMinimal hx hv, memCyc hx 0, ?_⟩
    rw [cycCard]
    exact hp.minimalPeriod_dvd
  · rintro ⟨U, hu, a, hdiv⟩
    obtain ⟨h, hv⟩ := cycleData hu a
    rw [← h, cycCard] at hdiv
    exact ⟨hv 0, isPeriodicPt_iff_minimalPeriod_dvd.mpr hdiv, fun i _ => hv i⟩

end Clock26


namespace Clock26
open Finset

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

private theorem cycleSub (n : ℕ) {U : Finset ℕ} (h : U ∈ C n) : U ⊆ E n :=
  mem_powerset.mp (mem_filter.mp (mem_filter.mp h).1).1

private theorem disjointCycles (n : ℕ) {S : Finset (Finset ℕ)} (h : S ⊆ C n) :
    (S : Set (Finset ℕ)).PairwiseDisjoint id := by
  intro U hu W hw ne
  exact disjoint_left.mpr fun _ a b => ne (unique n (h hu) (h hw) a b)

theorem cycleSum (n : ℕ) : (∑ U ∈ C n, U.card) ≤ 5*n := by
  have sub : (C n).biUnion id ⊆ E n := by
    intro x hx
    obtain ⟨U,hU,hx⟩ := mem_biUnion.mp hx
    exact cycleSub n hU hx
  have h := card_le_card sub
  rw [card_biUnion (disjointCycles n (Subset.refl (C n))),edgeCard] at h
  exact h

end Clock26

namespace Clock26
open Finset Function

private theorem cycOfInvariant {n x : ℕ} {U : Finset ℕ} (hi : U ∈ I n) (a : x ∈ U) :
    cyc x ∈ C n ∧ x ∈ cyc x := by
  have he : U.image T = U := (mem_filter.mp hi).2
  have hv (i : ℕ) : T^[i] x ∈ V n :=
    (mem_filter.mp ((mem_powerset.mp (mem_filter.mp hi).1) (closedIter he a i))).1
  let f : U → U := fun y => ⟨T y, closedIter he y.property 1⟩
  have hs : Surjective f := by
    intro y
    have hy : y.val ∈ U.image T := by rw [he]; exact y.property
    obtain ⟨z, hz, hzy⟩ := mem_image.mp hy
    exact ⟨⟨z, hz⟩, Subtype.ext hzy⟩
  obtain ⟨p, hp, hper⟩ := (Finite.injective_iff_surjective.mpr hs).mem_periodicPts (⟨x,a⟩ : U)
  have hpT : IsPeriodicPt T p x := hper.map (g := fun y : U => y.val) (fb := T) (fun _ => rfl)
  have hx := hpT.minimalPeriod_pos hp
  exact ⟨cycMinimal hx hv, memCyc hx 0⟩

theorem Euler (n : ℕ) (f : ℕ → ℝ) :
    (∑ S ∈ I n, ∏ x ∈ S, f x) = ∏ U ∈ C n, (1 + ∏ x ∈ U, f x) := by
  rw [prod_one_add]
  symm
  refine sum_bij' (fun S _ => S.biUnion id) (fun U _ => U.image cyc) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    have hi (U) (hU : U ∈ S) : U ∈ I n := (mem_filter.mp (mem_powerset.mp hS hU)).1
    refine mem_filter.mpr ⟨mem_powerset.mpr (biUnion_subset.mpr ?_), ?_⟩
    · exact fun U hU => mem_powerset.mp (mem_filter.mp (hi U hU)).1
    · rw [biUnion_image]
      exact biUnion_congr rfl fun U hU => (mem_filter.mp (hi U hU)).2
  · intro U hU
    apply mem_powerset.mpr
    intro W hw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
    exact (cycOfInvariant hU hx).1
  · intro S hS
    ext U
    constructor
    · intro hu
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      obtain ⟨W, hw, h⟩ := mem_biUnion.mp hx
      rw [(cycleData (mem_powerset.mp hS hw) h).1]
      exact hw
    · intro hU
      have hu := mem_powerset.mp hS hU
      obtain ⟨x, hx⟩ := (mem_filter.mp hu).2.1
      exact mem_image.mpr ⟨x, mem_biUnion.mpr ⟨U, hU, hx⟩, (cycleData hu hx).1⟩
  · intro U hU
    rw [image_biUnion]
    refine Subset.antisymm (biUnion_subset.mpr ?_) ?_
    · exact fun x hx => cycSub (mem_filter.mp hU).2 hx
    · exact fun x hx => mem_biUnion.mpr ⟨x, hx, (cycOfInvariant hU hx).2⟩
  · intro S hS
    exact (prod_biUnion (disjointCycles n (mem_powerset.mp hS))).symm

end Clock26


-- The finite transform follows our proof in goldbach-proofs PR 14684.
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


namespace Color26
open Finset

noncomputable def kr (N r i : ℕ) : ℝ :=
  ∑ j ∈ range (r+1), (-1 : ℝ)^j * (Nat.choose i j : ℝ) * (Nat.choose (N-i) (r-j) : ℝ)

theorem krCoeff (E A : Finset ℕ) (h : A ⊆ E) (r : ℕ) :
    (∑ R ∈ powersetCard r E, (-1 : ℝ) ^ (A ∩ R).card) = kr E.card r A.card :=
  coeff E A h r

theorem kr0 (N r : ℕ) : kr N r 0 = Nat.choose N r := by
  simpa [card_powersetCard] using (krCoeff (range N) ∅ (empty_subset _) r).symm

private theorem krInsert {A : Finset ℕ} {x : ℕ} (hx : x ∉ A) (R : Finset ℕ) :
    (if x ∈ R then (-1 : ℝ) else 1) * (-1 : ℝ)^(A ∩ R).card =
      (-1 : ℝ)^(insert x A ∩ R).card := by
  by_cases hr : x ∈ R
  · rw [ite_eq_left hr, insert_inter_of_mem hr,
      card_insert_of_notMem (show x ∉ A ∩ R from fun h => hx (mem_inter.mp h).1), pow_succ']
  · rw [ite_eq_right hr, one_mul, insert_inter_of_notMem hr]

private theorem krErase {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) (R : Finset ℕ) :
    (if x ∈ R then (-1 : ℝ) else 1) * (-1 : ℝ)^(A ∩ R).card =
      (-1 : ℝ)^(A.erase x ∩ R).card := by
  have he := krInsert (notMem_erase x A) R
  rw [insert_erase hx] at he
  rw [← he, ← mul_assoc]
  split <;> simp

private theorem krSigns {E R : Finset ℕ} (hr : R ⊆ E) :
    (∑ x ∈ E, if x ∈ R then (-1 : ℝ) else 1) = (E.card : ℝ) - 2*R.card := by
  rw [← sum_sdiff hr,
    sum_eq_card_nsmul (b := (1 : ℝ)) (fun x hx => ite_eq_right (mem_sdiff.mp hx).2),
    sum_eq_card_nsmul (b := (-1 : ℝ)) (fun x hx => ite_eq_left hx), nsmul_eq_mul, nsmul_eq_mul,
    card_sdiff_of_subset hr, Nat.cast_sub (card_le_card hr), mul_one, mul_neg_one,
    ← sub_eq_add_neg, sub_sub, two_mul]

theorem krRec (N r i : ℕ) (hi : i < N) :
    ((N:ℝ)-i)*kr N r (i+1) = ((N:ℝ)-2*r)*kr N r i - i*kr N r (i-1) := by
  have ha : range i ⊆ range N := range_mono hi.le
  rw [eq_sub_iff_add_eq]
  symm
  calc
    _ = ∑ R ∈ powersetCard r (range N), ∑ x ∈ range N,
        (if x ∈ R then (-1 : ℝ) else 1) * (-1 : ℝ)^(range i ∩ R).card := by
      have hk := krCoeff _ _ ha r
      rw [card_range, card_range] at hk
      rw [← hk, mul_sum]
      refine sum_congr rfl fun R hR => ?_
      obtain ⟨hr, hc⟩ := mem_powersetCard.mp hR
      rw [← sum_mul, krSigns hr, hc, card_range]
    _ = _ := by
      rw [sum_comm, ← sum_sdiff ha]
      congr 1
      · have add (x : ℕ) (hx : x ∈ range N \ range i) :
            (∑ R ∈ powersetCard r (range N), (if x ∈ R then (-1 : ℝ) else 1) *
              (-1 : ℝ)^(range i ∩ R).card) = kr N r (i+1) := by
          obtain ⟨hN, hn⟩ := mem_sdiff.mp hx
          rw [sum_congr rfl (fun R _ => krInsert hn R),
            krCoeff _ _ (insert_subset hN ha) r, card_insert_of_notMem hn,
            card_range, card_range]
        rw [sum_eq_card_nsmul add, nsmul_eq_mul, card_sdiff_of_subset ha,
          Nat.cast_sub (card_le_card ha), card_range, card_range]
      · have rem (x : ℕ) (hx : x ∈ range i) :
            (∑ R ∈ powersetCard r (range N), (if x ∈ R then (-1 : ℝ) else 1) *
              (-1 : ℝ)^(range i ∩ R).card) = kr N r (i-1) := by
          rw [sum_congr rfl (fun R _ => krErase hx R),
            krCoeff _ _ ((erase_subset x (range i)).trans ha) r, card_erase_of_mem hx,
            card_range, card_range]
        rw [sum_eq_card_nsmul rem, nsmul_eq_mul, card_range]

end Color26


namespace Clock26
open Finset

noncomputable def spin (x : ℕ) : ℝ := if x % 2 = 0 then -1 else 1
noncomputable def score (m x : ℕ) : ℝ := ∑ i ∈ range m, spin (T^[i] x)

private theorem score_head (m x : ℕ) : score (m+1) x = spin x + score m (T x) := by
  unfold score
  rw [sum_range_succ', add_comm]
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]

private theorem score_shift (m x k : ℕ) (hk : k % 2 = 1) :
    score m (x + k*2^m) = score m x ∧ spin (T^[m] (x + k*2^m)) = -spin (T^[m] x) := by
  induction m generalizing x k with
  | zero =>
    by_cases hx : x % 2 = 0
    · have hy : (x+k) % 2 ≠ 0 := by omega
      simp [score, spin, hx, hy]
    · have hy : (x+k) % 2 = 0 := by omega
      simp [score, spin, hx, hy]
  | succ m ih =>
    have same : (x + k*2^(m+1)) % 2 = x % 2 := by rw [pow_succ, ← mul_assoc]; omega
    have step : ∃ r : ℕ, r % 2 = 1 ∧ T (x + k*2^(m+1)) = T x + r*2^m := by
      unfold T
      rw [same]
      by_cases hx : x % 2 = 0
      · refine ⟨k,hk,?_⟩
        rw [ite_eq_left hx, ite_eq_left hx, pow_succ, ← mul_assoc]
        omega
      · refine ⟨3*k,by omega,?_⟩
        rw [ite_eq_right hx, ite_eq_right hx, pow_succ, ← mul_assoc k, mul_assoc 3 k]
        omega
    obtain ⟨r,hr,ht⟩ := step
    obtain ⟨hscore,hspin⟩ := ih (T x) r hr
    rw [score_head,score_head,Function.iterate_succ_apply,Function.iterate_succ_apply,
      ht,hscore,hspin, show spin (x+k*2^(m+1)) = spin x from by simp [spin,same]]
    exact ⟨rfl,rfl⟩

theorem scorePeriod (m x : ℕ) : score m (x+2^m) = score m x := by
  simpa only [one_mul] using (score_shift m x 1 rfl).1

private theorem score_pair (m x : ℕ) :
    (score (m+1) x)^2 + (score (m+1) (2^m + x))^2 = 2 * (score m x)^2 + 2 := by
  have h : spin (T^[m] (x + 2^m)) = -spin (T^[m] x) := by
    simpa only [one_mul] using (score_shift m x 1 rfl).2
  have snoc (y : ℕ) : score (m+1) y = score m y + spin (T^[m] y) := by
    unfold score
    rw [sum_range_succ]
  rw [Nat.add_comm _ x,snoc,snoc,scorePeriod,h]
  unfold spin
  split <;> ring

theorem moment (m : ℕ) :
    (∑ x ∈ range (2^m), (score m x)^2) = (m : ℝ) * (2 : ℝ)^m := by
  induction m with
  | zero => simp [score]
  | succ m ih =>
    rw [show (2:ℕ)^(m+1) = 2^m + 2^m by rw [pow_succ, mul_two],
      sum_range_add, ← sum_add_distrib]
    simp_rw [score_pair]
    rw [sum_add_distrib, ← mul_sum, ih, sum_const, card_range, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_succ, pow_succ]
    ring

end Clock26



namespace Clock26
open Finset

theorem sqLow {S : Finset ℕ} (hs : S.image T = S)
    (av : (S.card : ℝ) ≤ 7 * ∑ x ∈ S, spin x) (m : ℕ) :
    (m : ℝ)^2 * S.card ≤ 49 * ∑ x ∈ S, (score m x)^2 := by
  have hi : Set.InjOn T S := card_image_iff.mp (congrArg Finset.card hs)
  have hsum (i : ℕ) : (∑ x ∈ S, spin (T^[i] x)) = ∑ x ∈ S, spin x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      calc
        _ = ∑ x ∈ S.image T, spin (T^[i] x) := by
          rw [sum_image hi]
          simp only [Function.iterate_succ_apply]
        _ = _ := by rw [hs,ih]
  have scores : (∑ x ∈ S, score m x) = (m : ℝ) * ∑ x ∈ S, spin x := by
    unfold score
    rw [sum_comm]
    simp_rw [hsum]
    rw [sum_const, card_range, nsmul_eq_mul]
  have comp : (∑ x ∈ S, (14 * (m : ℝ) * score m x - (m : ℝ)^2)) ≤
      ∑ x ∈ S, 49 * (score m x)^2 := by
    refine sum_le_sum (fun x _ => ?_)
    linarith only [sq_nonneg (7 * score m x - (m : ℝ))]
  rw [sum_sub_distrib, ← mul_sum, scores, sum_const, nsmul_eq_mul, ← mul_sum] at comp
  linarith only [comp, mul_le_mul_of_nonneg_left av (sq_nonneg (m : ℝ))]

end Clock26



namespace Clock26
open Finset

theorem periodBound (P : ℕ) (hp : 0 < P) (f : ℕ → ℝ) (hn : ∀ i, 0 ≤ f i)
    (he : ∀ i, f (i+P) = f i) (m : ℝ) (hm : 0 ≤ m)
    (eq : (∑ i ∈ range P, f i) = m*P) (N : ℕ) :
    (∑ i ∈ range N, f i) ≤ ((N:ℝ)+P)*m := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases lt_or_ge N P with h | h
    · calc
        _ ≤ ∑ i ∈ range P, f i :=
          sum_le_sum_of_subset_of_nonneg (range_mono h.le) (fun i _ _ => hn i)
        _ = (P:ℝ)*m := eq.trans (mul_comm _ _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg N)) hm
    · calc
        _ = ∑ i ∈ range (P + (N-P)), f i := by rw [Nat.add_sub_of_le h]
        _ = m*P + ∑ i ∈ range (N-P), f i := by
          rw [sum_range_add, eq]
          exact congrArg (m*P + ·) (sum_congr rfl fun i _ => by rw [Nat.add_comm, he])
        _ ≤ m*P + (((N-P : ℕ):ℝ)+P)*m :=
          by linarith only [ih _ (Nat.sub_lt (hp.trans_le h) hp)]
        _ = _ := by rw [Nat.cast_sub h, sub_add_cancel, add_mul, mul_comm m, add_comm]

end Clock26


namespace Color26

theorem squeeze (N r : ℕ) (hN : 0 < N) (hr : 4*r ≤ N) (f : ℕ → ℝ) (h0 : 0 ≤ f 0)
    (recF : ∀ i : ℕ, i < N → ((N:ℝ)-i)*f (i+1) = ((N:ℝ)-2*r)*f i - i*f (i-1))
    (i : ℕ) (hi : 40*i ≤ N) :
    (1-3*((r:ℝ)/N))^i * f 0 ≤ f i ∧ f i ≤ (1-2*((r:ℝ)/N))^i * f 0 := by
  let p := (r : ℝ) / N
  let a := 1 - 3 * p
  let b := 1 - 2 * p
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hp : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hn.le
  have hq : p ≤ 1/4 := by
    have h : (4 : ℝ)*r ≤ N := by exact_mod_cast hr
    exact (div_le_iff₀ hn).mpr (by linarith only [h])
  have ha : 1/4 ≤ a := by unfold a; linarith only [hq]
  have ha0 : 0 ≤ a := by linarith only [ha]
  have hab : a ≤ b := by unfold a b; linarith only [hp]
  have hb0 := ha0.trans hab
  have hb1 : b ≤ 1 := by unfold b; linarith only [hp]
  have hbN : (N : ℝ) - 2*r = N*b := by
    have e : (N : ℝ) * p = r := mul_div_cancel₀ _ hn.ne'
    unfold b
    rw [mul_sub, mul_one, mul_left_comm (N : ℝ) 2, e]
  have step (j : ℕ) (hj : 40*(j+1) ≤ N) :
      0 ≤ f j ∧ a*f j ≤ f (j+1) ∧ f (j+1) ≤ b*f j := by
    induction j with
    | zero =>
      have e := recF 0 hN
      rw [hbN] at e
      simp only [Nat.cast_zero, sub_zero, zero_mul, zero_add, mul_assoc] at e
      have e1 := mul_left_cancel₀ hn.ne' e
      exact ⟨h0, e1.symm ▸ mul_le_mul_of_nonneg_right hab h0, e1.le⟩
    | succ j ih =>
      obtain ⟨hprev, hlo, hhi⟩ := ih (by omega)
      have hcur := (mul_nonneg ha0 hprev).trans hlo
      refine ⟨hcur, ?_⟩
      have hk : (40 : ℝ) * ↑(j+1 : ℕ) ≤ N := by exact_mod_cast (show 40*(j+1) ≤ N by omega)
      have kj : j+1 < N := by omega
      have kj' : (↑(j+1 : ℕ) : ℝ) < N := by exact_mod_cast kj
      let t : ℝ := ↑(j+1 : ℕ)
      have ht : 0 ≤ t := Nat.cast_nonneg _
      have hden : 0 < (N : ℝ)-t := sub_pos.mpr kj'
      have eqstep := recF (j+1) kj
      rw [hbN, Nat.add_sub_cancel] at eqstep
      change ((N : ℝ)-t)*f (j+1+1) = N*b*f (j+1) - t*f j at eqstep
      constructor
      · have hscale : t ≤ (N*p + t*a)*a := by
          have hmargin : 0 ≤ N*a - 6*t + 9*t*p := by
            change 40*t ≤ N at hk
            linarith only [hk, ht, mul_le_mul_of_nonneg_left ha hn.le, mul_nonneg ht hp]
          calc
            t ≤ t + p*(N*a - 6*t + 9*t*p) := le_add_of_nonneg_right (mul_nonneg hp hmargin)
            _ = (N*p + t*a)*a := by unfold a; ring
        have htj : t * f j ≤ (N*p + t*a)*f (j+1) := calc
          _ ≤ (N*p + t*a)*a*f j := mul_le_mul_of_nonneg_right hscale hprev
          _ = (N*p + t*a)*(a*f j) := mul_assoc _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hlo
            (add_nonneg (mul_nonneg hn.le hp) (mul_nonneg ht ha0))
        apply (mul_le_mul_iff_right₀ hden).mp
        rw [eqstep]
        calc
          _ = N*b*f (j+1) - (N*p + t*a)*f (j+1) := by unfold a b; ring
          _ ≤ _ := sub_le_sub_left htj _
      · have hbt : b * f (j+1) ≤ f j :=
          (mul_le_of_le_one_left hcur hb1).trans (hhi.trans (mul_le_of_le_one_left hprev hb1))
        apply (mul_le_mul_iff_right₀ hden).mp
        rw [eqstep]
        calc
          _ ≤ N*b*f (j+1) - t*(b*f (j+1)) :=
            sub_le_sub_left (mul_le_mul_of_nonneg_left hbt ht) _
          _ = _ := by ring
  change a^i * f 0 ≤ f i ∧ f i ≤ b^i * f 0
  induction i with
  | zero => simp
  | succ j ih =>
    obtain ⟨l, u⟩ := ih (by omega)
    obtain ⟨_, sl, su⟩ := step j hi
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_left l ha0).trans sl, su.trans (mul_le_mul_of_nonneg_left u hb0)⟩

end Color26



namespace Clock26
open Finset
theorem bias {n : ℕ} {S : Finset ℕ} (hs : S ∈ I n) :
    (S.card : ℝ) ≤ 7 * ∑ x ∈ S, spin x := by
  let e := (S.filter fun x => x % 2 = 0).card
  let o := (S.filter fun x => ¬ x % 2 = 0).card
  have card : e + o = S.card := card_filter_add_card_filter_not _
  have he := (mem_filter.mp hs).2
  have inj : Set.InjOn T S := card_image_iff.mp (congrArg Finset.card he)
  have hx (x : ℕ) (h : x ∈ S) : 3 ≤ x :=
    (mem_Icc.mp (mem_filter.mp ((mem_powerset.mp (mem_filter.mp hs).1) h)).1).1
  have h (x : ℕ) (a : x ∈ S) : 6 * T x ≤ (if x % 2 = 0 then 3 else 10) * x := by
    have := hx x a
    rw [T]
    split <;> omega
  have hh := prod_le_prod h
  rw [prod_mul_distrib, prod_mul_distrib, ← prod_image (f := fun x : ℕ => x) inj, he, prod_const,
    prod_ite] at hh
  have hi : 6^(e+o) ≤ 3^e * 10^o := by
    rw [card]
    apply le_of_mul_le_mul_right _ (show 0 < ∏ x ∈ S, x from
      prod_pos fun x hx' => lt_of_lt_of_le (by decide : 0 < 3) (hx x hx'))
    simpa [e,o,prod_const] using hh
  have b : 2^e * 6^o ≤ 10^o := by
    rw [pow_add, show (6:ℕ)^e = 3^e * 2^e from mul_pow 3 2 e, mul_assoc] at hi
    exact Nat.le_of_mul_le_mul_left hi (by positivity)
  have t : 2^(4*e) ≤ 2^(3*o) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (6^o)^4 by positivity)
    rw [mul_comm 4 e, pow_mul, ← mul_pow]
    apply (Nat.pow_le_pow_left b 4).trans
    have shift (a : ℕ) : (a^o)^4 = (a^4)^o := by rw [← pow_mul, mul_comm, pow_mul]
    rw [shift 10, shift 6, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide) o
  have p := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp t
  have sum : (∑ x ∈ S, spin x) = (o : ℝ) - e := by
    unfold spin
    rw [sum_ite]
    simp [e,o,sub_eq_add_neg,add_comm]
  rw [sum, ← card, Nat.cast_add]
  have le : 4 * (e : ℝ) ≤ 3 * (o : ℝ) := by exact_mod_cast p
  linarith

end Clock26

namespace Clock26
open Finset

theorem cardScale {n m : ℕ} {S : Finset ℕ} (hm : 0 < m) (hn : 2^m ≤ n)
    (hs : S ∈ I n) (av : (S.card : ℝ) ≤ 7 * ∑ x ∈ S, spin x) :
    m * S.card ≤ 490 * n := by
  obtain ⟨hsub, heq⟩ := mem_filter.mp hs
  have hr : S ⊆ range (6*n+3) := by
    intro x hx
    have hv : x ∈ V n := (mem_filter.mp (mem_powerset.mp hsub hx)).1
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hv).2)
  have hp : 0 < (2 : ℕ)^m := Nat.pow_pos (Nat.succ_pos 1)
  have hb : (↑(6*n+3 : ℕ) : ℝ) + ↑((2 : ℕ)^m) ≤ 10 * n := by
    exact_mod_cast (show 6*n+3+2^m ≤ 10*n by omega)
  have hper := periodBound (2^m) hp (fun x => (score m x)^2)
    (fun x => sq_nonneg _) (fun x => by rw [scorePeriod]) m (Nat.cast_nonneg _)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using moment m) (6*n+3)
  have hsum : (∑ x ∈ S, (score m x)^2) ≤ 10 * (n : ℝ) * m := by
    exact (sum_le_sum_of_subset_of_nonneg hr (fun x _ _ => sq_nonneg _)).trans
      (hper.trans (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg m)))
  have result : (m : ℝ) * S.card ≤ 490 * n := by
    apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) by exact_mod_cast hm)
    linarith only [sqLow heq av m, hsum]
  exact_mod_cast result

theorem small {n : ℕ} {S : Finset ℕ} (hn : 2^4096 ≤ n) (hs : S ∈ I n)
    (av : (S.card : ℝ) ≤ 7 * ∑ x ∈ S, spin x) :
    40 * S.card ≤ 5*n := by
  have h := cardScale (m := 4096) (Nat.succ_pos 4095) hn hs av
  clear hn
  omega

end Clock26


open Clock26 Finset
open Color26
def Clock26.H (n r : ℕ) := ((V n).powerset.filter (fun s => (cut T (E n) s).card = r)).card
theorem Clock26.enumerate (n r : ℕ) :
    (H n r : ℝ) = 2^n * (∑ S ∈ I n, kr (5*n) r S.card) := by
  have hz := Color26.transform T (V n) (E n) (filter_subset _ _) r
  have hv : (V n).card = (5*n)+n := by rw [V, Nat.card_Icc]; omega
  rw [hv, pow_add, edgeCard, mul_assoc, mul_comm] at hz
  have z := mul_left_cancel₀ (pow_ne_zero (5*n) (show (2:ℝ) ≠ 0 from by simp)) hz
  refine z.trans (congrArg (fun x : ℝ => 2^n * x) ?_)
  refine sum_congr rfl fun A ha => ?_
  have a := Color26.coeff (E n) A (mem_powerset.mp (mem_filter.mp ha).1) r
  rw [edgeCard] at a
  exact a

namespace Clock26
open Finset Color26

noncomputable def freq (n r : ℕ) : ℝ := (H n r : ℝ) / ((2^n * Nat.choose (5*n) r : ℕ) : ℝ)
theorem shell (n r : ℕ) (hn : 2^4096 ≤ n) (hr : 4*r ≤ 5*n) :
    (∑ S ∈ I n, (1-3*((r:ℝ)/(5*n)))^S.card) ≤ freq n r ∧
    freq n r ≤ ∑ S ∈ I n, (1-2*((r:ℝ)/(5*n)))^S.card := by
  have np : 0 < n := (pow_pos (by decide : (0:ℕ) < 2) _).trans_le hn
  let p : ℝ := (r : ℝ)/(5 * (n:ℝ))
  let c : ℝ := Nat.choose (5*n) r
  have cp : 0 < c := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have each (S : Finset ℕ) (h : S ∈ I n) :
      (1-3*p)^S.card * c ≤ kr (5*n) r S.card ∧
      kr (5*n) r S.card ≤ (1-2*p)^S.card * c := by
    have hz : 0 ≤ kr (5*n) r 0 := by rw [kr0]; exact cp.le
    have y := Color26.squeeze (5*n) r (by omega) hr (kr (5*n) r) hz
      (krRec (5*n) r) S.card (Clock26.small hn h (bias h))
    rw [kr0, Nat.cast_mul, Nat.cast_ofNat] at y
    exact y
  have rep : (H n r : ℝ) / ((2^n * Nat.choose (5*n) r : ℕ) : ℝ) =
      (∑ S ∈ I n, kr (5*n) r S.card) / c := by
    rw [Clock26.enumerate, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_mul_left _ _ (pow_ne_zero n (by norm_num : (2:ℝ) ≠ 0))]
  change (∑ S ∈ I n, (1-3*p)^S.card) ≤ (H n r : ℝ) / ((2^n * Nat.choose (5*n) r : ℕ) : ℝ) ∧
    (H n r : ℝ) / ((2^n * Nat.choose (5*n) r : ℕ) : ℝ) ≤ ∑ S ∈ I n, (1-2*p)^S.card
  rw [rep, le_div_iff₀ cp, div_le_iff₀ cp, sum_mul, sum_mul]
  exact ⟨sum_le_sum fun S h => (each S h).1,sum_le_sum fun S h => (each S h).2⟩

def height (N : ℕ) := 2^(N+2)
def layer (N j : ℕ) := 5*2^(N-j)
noncomputable def ar (j : ℕ) : ℝ := 1 - 3 / (4 * (2:ℝ)^j)
noncomputable def br (j : ℕ) : ℝ := 1 - 1 / (2 * (2:ℝ)^j)
noncomputable def row (s : ℝ) (N : ℕ) :=
  ∑ j ∈ range (N+1), ((2:ℝ)^(-s))^j * Real.log (1 + freq (height N) (layer N j))

theorem heights (N : ℕ) : N ≤ height N := by
  exact (Nat.lt_two_pow_self (n := N)).le.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

theorem layerShell (N j : ℕ) (hn : 4096 ≤ N) (hj : j ≤ N) :
    let n := height N
    let r := layer N j
    (∑ S ∈ I n, (ar j)^S.card) ≤ freq n r ∧
      freq n r ≤ ∑ S ∈ I n, (br j)^S.card := by
  dsimp only
  have ht (m : ℕ) (h : m ≤ N) : 2^m ≤ height N := Nat.pow_le_pow_right (by decide : 0 < 2) (h.trans (Nat.le_add_right N 2))
  have hr : 4 * layer N j ≤ 5 * height N := by
    unfold layer height
    rw [pow_add]
    have h : 2^(N-j) ≤ 2^N := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have ratio : (layer N j : ℝ) / (5 * (height N : ℝ)) = 1 / (4*(2:ℝ)^j) := by
    have he : (2:ℝ)^N = 2^(N-j)*2^j := by rw [← pow_add,Nat.sub_add_cancel hj]
    unfold layer height
    push_cast
    rw [pow_add,he]
    field_simp
    ring
  have h := shell (height N) (layer N j) (ht _ hn) hr
  have lo : 1-3*((layer N j : ℝ) / (5 * (height N : ℝ))) = ar j := by
    rw [ratio,ar,mul_one_div]
  have hi : 1-2*((layer N j : ℝ) / (5 * (height N : ℝ))) = br j := by
    rw [ratio,br]
    field_simp
    ring
  rw [lo,hi] at h
  exact h
end Clock26


namespace Clock26
open Finset

noncomputable def Z (n : ℕ) (z : ℝ) := ∑ S ∈ I n, z^S.card

theorem Zprod (n : ℕ) (z : ℝ) : Z n z = ∏ U ∈ C n, (1 + z^U.card) := by
  simpa only [Z, prod_const] using Euler n (fun _ => z)

theorem one_le_Z (n : ℕ) {z : ℝ} (hz : 0 ≤ z) : 1 ≤ Z n z := by
  rw [Zprod]
  exact one_le_prod₀ fun U _ => le_add_of_nonneg_right (pow_nonneg hz U.card)

theorem logZ (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    Real.log (Z n z) = ∑ U ∈ C n, Real.log (1 + z^U.card) := by
  rw [Zprod]
  exact Real.log_prod fun U _ =>
    (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hz U.card)).ne'

theorem logBounds (n : ℕ) (a b v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (lo : Z n a ≤ v) (hi : v ≤ Z n b) :
    (∑ U ∈ C n, Real.log (1 + a^U.card)) ≤ Real.log (1+v) ∧
      Real.log (1+v) ≤ Real.log 2 + ∑ U ∈ C n, b^U.card := by
  have hza := zero_lt_one.trans_le (one_le_Z n ha)
  have hzb := zero_lt_one.trans_le (one_le_Z n hb)
  have hlow : Z n a ≤ 1+v := lo.trans (le_add_of_nonneg_left zero_le_one)
  constructor
  · rw [← logZ n ha]
    exact Real.log_le_log hza hlow
  · calc
      _ ≤ Real.log (2 * Z n b) := by
        apply Real.log_le_log (hza.trans_le hlow)
        rw [two_mul]
        exact add_le_add (one_le_Z n hb) hi
      _ = Real.log 2 + ∑ U ∈ C n, Real.log (1+b^U.card) := by
        rw [Real.log_mul (by simp) hzb.ne', logZ n hb]
      _ ≤ _ := by
        apply add_le_add_right
        refine sum_le_sum fun U _ => ?_
        have hp : 0 < 1+b^U.card := add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hb _)
        simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos hp

theorem monoC {m n : ℕ} (h : m ≤ n) : C m ⊆ C n := by
  have inc : E m ⊆ E n := by
    intro x hx
    obtain ⟨hv, ht⟩ := mem_filter.mp hx
    obtain ⟨hx₁, hx₂⟩ := mem_Icc.mp hv
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hx₁, by omega⟩, by omega⟩
  intro S hs
  obtain ⟨hi, hne, hmin⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp (mem_filter.mp hi).1
  have hi' : S ∈ I n :=
    mem_filter.mpr ⟨mem_powerset.mpr (sub.trans inc), (mem_filter.mp hi).2⟩
  refine mem_filter.mpr ⟨hi', hne, ?_⟩
  intro t ht htn hts
  exact hmin t (mem_filter.mpr ⟨mem_powerset.mpr (hts.trans sub),
    (mem_filter.mp ht).2⟩) htn hts

end Clock26

namespace Clock26
open Finset

noncomputable def ratio (s : ℝ) := (2:ℝ)^(-s)
theorem arPos (j : ℕ) : 0 ≤ ar j := by
  have h : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  apply sub_nonneg.mpr
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 4*2^j)).mpr
  linarith

theorem brPos (j : ℕ) : 0 ≤ br j := by
  have h : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  apply sub_nonneg.mpr
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*2^j)).mpr
  linarith

theorem rowBounds (s : ℝ) (N : ℕ) (hn : 4096 ≤ N) :
    (∑ U ∈ C (height N), ∑ j ∈ range (N+1),
      (ratio s)^j * Real.log (1 + (ar j)^U.card)) ≤ row s N ∧
    row s N ≤ (∑ j ∈ range (N+1), (ratio s)^j)* Real.log 2 +
      ∑ U ∈ C (height N), ∑ j ∈ range (N+1), (ratio s)^j * (br j)^U.card := by
  have logPair (j : ℕ) (hj : j ∈ range (N+1)) :=
    let e := layerShell N j hn (Nat.le_of_lt_succ (mem_range.mp hj))
    logBounds (height N) (ar j) (br j) (freq (height N) (layer N j))
      (arPos j) (brPos j) e.1 e.2
  have hq (j : ℕ) : 0 ≤ (ratio s)^j := by unfold ratio; positivity
  constructor
  · rw [sum_comm]
    refine sum_le_sum fun j hj => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (logPair j hj).1 (hq j)
  rw [sum_mul, sum_comm (s := C (height N)), ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_sum, ← mul_add]
  exact mul_le_mul_of_nonneg_left (logPair j hj).2 (hq j)

end Clock26


namespace Clock26

open Finset Filter

private theorem sumFast {q a : ℝ} (hq : 0 < q) (ha : 0 < a) (ha1 : a < 1) :
    Summable (fun h : ℕ => a ^ (2 ^ h : ℕ) / q ^ h) := by
  apply summable_of_ratio_norm_eventually_le (show (1 : ℝ) / 2 < 1 by norm_num)
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha1).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2 : ℕ) by decide))
  refine (lim.eventually_le_const (show 0 < q / 2 by positivity)).mono ?_
  intro h hh
  change a ^ (2 ^ h : ℕ) ≤ q / 2 at hh
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hm : a ^ (2 ^ h : ℕ) / q ≤ 1/2 := (div_le_iff₀ hq).mpr (by linarith only [hh])
  calc
    _ = a ^ (2 ^ h : ℕ) / q * (a ^ (2 ^ h : ℕ) / q ^ h) := by
      rw [pow_succ (2 : ℕ), pow_mul, sq, pow_succ q, div_mul_div_comm, mul_comm q]
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (by positivity)

private theorem fastBound (d j h : ℕ) (hd : (2 : ℝ) ^ (h+j) ≤ d) :
    (1 - 1 / (2 * (2:ℝ)^j))^d ≤ Real.exp (-1/2) ^ (2^h : ℕ) := by
  have hpow : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have hsmall : 1 / (2 * (2:ℝ)^j) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hpow]
  have hbase : 1 - 1 / (2 * (2:ℝ)^j) ≤ Real.exp (-1 / (2 * (2:ℝ)^j)) := by
    simpa only [neg_div, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-1 / (2 * (2:ℝ)^j))
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hsmall) hbase d).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  rw [pow_add] at hd
  field_simp
  linarith only [hd]

private theorem sumByIndex (S : Finset ℕ) (F G : ℕ → ℝ) (u : ℕ → ℕ) (K : ℝ)
    (hK : 0 ≤ K) (hG : ∀ j, 0 ≤ G j) (h : Summable G) (hu : Set.InjOn u S)
    (major : ∀ j ∈ S, F j ≤ K * G (u j)) : ∑ j ∈ S, F j ≤ K * ∑' h, G h := by
  calc
    _ ≤ ∑ j ∈ S, K * G (u j) := sum_le_sum major
    _ = K * ∑ i ∈ S.image u, G i := by rw [← mul_sum, sum_image hu]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.sum_le_tsum _ fun i _ => hG i) hK

theorem massUpper (s : ℝ) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ d N : ℕ, 0 < d →
      (∑ j ∈ range (N+1), ((2:ℝ)^(-s))^j * (1 - 1 / (2 * (2:ℝ)^j))^d) ≤ C*(d:ℝ)^(-s) := by
  let q := (2 : ℝ)^(-s)
  let a := Real.exp (-1/2)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs)
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let L (h : ℕ) := a ^ (2 ^ h : ℕ) / q ^ h
  let R (h : ℕ) := q ^ h
  have hl : Summable L := sumFast hq ha ha1
  have hr : Summable R := summable_geometric_of_lt_one hq.le hq1
  have hl0 (h : ℕ) : 0 ≤ L h := by unfold L; positivity
  have hr0 (h : ℕ) : 0 ≤ R h := by unfold R; positivity
  let M := (∑' h, L h) + ∑' h, R h
  have hm : 0 < M := by
    have hr1 : 1 ≤ ∑' h, R h := by
      simpa [R] using hr.sum_le_tsum {0} (fun i _ => hr0 i)
    exact add_pos_of_nonneg_of_pos (tsum_nonneg hl0) (zero_lt_one.trans_le hr1)
  refine ⟨M / q, div_pos hm hq, ?_⟩
  intro d N hd
  let k := Nat.log 2 d
  have hlow : (2 : ℝ)^k ≤ d := by exact_mod_cast Nat.pow_log_le_self 2 hd.ne'
  have hupp : (d : ℝ) ≤ 2^(k+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (show 1 < (2 : ℕ) by decide) d).le
  have hqk : q^(k+1) ≤ (d : ℝ)^(-s) := by
    have h := Real.rpow_le_rpow_of_nonpos (show 0 < (d:ℝ) by exact_mod_cast hd) hupp
      (neg_nonpos.mpr hs.le)
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)] at h
    exact h
  let F (j : ℕ) := q^j * (1 - 1 / (2 * (2:ℝ)^j))^d
  have left : (∑ j ∈ range (N+1) with j < k, F j) ≤ q^k * ∑' h, L h := by
    refine sumByIndex _ F L (fun j => k-j) _ (by positivity) hl0 hl ?_ ?_
    · intro i hi j hj eq
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      dsimp only at eq
      omega
    intro j hj
    have hj' := (mem_filter.mp hj).2
    have e : k-j+j = k := Nat.sub_add_cancel hj'.le
    have hb := fastBound d j (k-j) (by rw [e]; exact hlow)
    calc
      F j ≤ q^j * a ^ (2^(k-j) : ℕ) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = q^k * L (k-j) := by
        unfold L
        rw [show q^k = q^(k-j) * q^j by rw [← pow_add, e]]
        field_simp
  have right : (∑ j ∈ range (N+1) with ¬ j < k, F j) ≤ q^k * ∑' h, R h := by
    refine sumByIndex _ F R (fun j => j-k) _ (by positivity) hr0 hr ?_ ?_
    · intro i hi j hj eq
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      dsimp only at eq
      omega
    intro j hj
    have hj' := le_of_not_gt (mem_filter.mp hj).2
    have hpow : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    have hsmall : 1 / (2 * (2:ℝ)^j) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hpow]
    calc
      F j ≤ q^j := mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (sub_nonneg.mpr hsmall) (sub_le_self _ (by positivity)))
      _ = q^k * R (j-k) := by unfold R; rw [← pow_add, Nat.add_sub_of_le hj']
  change (∑ j ∈ range (N+1), F j) ≤ _
  calc
    _ ≤ q^k * M := by
      unfold M
      rw [← sum_filter_add_sum_filter_not _ (fun j => j < k), mul_add]
      exact add_le_add left right
    _ = M/q * q^(k+1) := by rw [pow_succ]; field_simp
    _ ≤ M/q * (d:ℝ)^(-s) := mul_le_mul_of_nonneg_left hqk (div_pos hm hq).le

end Clock26



namespace Clock26
open Finset

private theorem massBase_nonneg (j : ℕ) : 0 ≤ 1 - 3 / (4 * (2:ℝ)^j) := by
  have hj : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  rw [sub_nonneg, div_le_iff₀ (by positivity)]
  linarith only [hj]

private theorem massPower (d : ℕ) :
    (1 : ℝ) / 2 ≤ (1 - 3 / (4 * (2:ℝ)^(Nat.log 2 d + 3)))^d := by
  let k := Nat.log 2 d
  have hd : (d : ℝ) ≤ 2^(k+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) d).le
  have hfour : (d : ℝ) * 4 ≤ 2^(k+3) := by
    rw [show k+3 = k+1+2 by omega, pow_add, show (2:ℝ)^2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_right hd (by norm_num)
  have hhalf : (d : ℝ) * (3 / (4 * (2:ℝ)^(k+3))) ≤ 1/2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hfour, Nat.cast_nonneg (α := ℝ) d]
  have hbase := massBase_nonneg (k+3)
  have h := one_add_mul_le_pow (a := -(3 / (4 * (2:ℝ)^(k+3))))
    (by linarith only [hbase]) d
  rw [← sub_eq_add_neg, mul_neg] at h
  exact le_trans (by linarith only [hhalf]) h

theorem massLower (s : ℝ) (hs : 0 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ d N : ℕ, 0 < d → d+3 ≤ N →
      c*(d:ℝ)^(-s) ≤ (∑ j ∈ range (N+1),
        ((2:ℝ)^(-s))^j * Real.log (1 + (1 - 3 / (4 * (2:ℝ)^j))^d)) := by
  have hlog : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  refine ⟨((2:ℝ)^(-s))^3 * Real.log (3/2), mul_pos (by positivity) hlog, ?_⟩
  intro d N hd hn
  let k := Nat.log 2 d
  have hk : k+3 ∈ range (N+1) := by
    apply mem_range.mpr
    exact Nat.lt_succ_of_le ((Nat.add_le_add_right (Nat.log_le_self 2 d) 3).trans hn)
  have hweight : (d:ℝ)^(-s) ≤ ((2:ℝ)^(-s))^k := by
    have ht : (2:ℝ)^k ≤ d := by exact_mod_cast Nat.pow_log_le_self 2 hd.ne'
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_comm (-s),
      Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) ht (neg_nonpos.mpr hs.le)
  have hl : Real.log (3/2) ≤ Real.log (1 + (1 - 3 / (4 * (2:ℝ)^(k+3)))^d) := by
    apply Real.log_le_log (by norm_num)
    unfold k
    linarith only [massPower d]
  calc
    _ = ((d:ℝ)^(-s) * ((2:ℝ)^(-s))^3) * Real.log (3/2) := by ring
    _ ≤ ((2:ℝ)^(-s))^(k+3) * Real.log (1 + (1 - 3 / (4 * (2:ℝ)^(k+3)))^d) := by
      rw [pow_add]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hweight (by positivity)) hl hlog.le
        (by positivity)
    _ ≤ _ := by
      refine single_le_sum (f := fun j => ((2:ℝ)^(-s))^j *
        Real.log (1 + (1 - 3 / (4 * (2:ℝ)^j))^d)) (fun j _ => ?_) hk
      exact mul_nonneg (by positivity)
        (Real.log_nonneg (le_add_of_nonneg_right (pow_nonneg (massBase_nonneg j) d)))

end Clock26



theorem Conjectures.Collatz.TraceDyadicMass : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); let h : ℕ → Finset ℕ → ℕ := fun n s => ((E n).filter (fun x => ¬ (x ∈ s ↔ T x ∈ s))).card; let H : ℕ → ℕ → ℕ := fun n r => ((V n).powerset.filter (fun s => h n s = r)).card; let B : ℕ → ℕ → ℕ := fun n r => 2 ^ n * Nat.choose (5 * n) r; let I : ℕ → Finset (Finset ℕ) := fun n => (E n).powerset.filter (fun s => s.image T = s); let C : ℕ → Finset (Finset ℕ) := fun n => (I n).filter (fun s => s.Nonempty ∧ ∀ t ∈ I n, t.Nonempty → t ⊆ s → t = s); ∀ s : ℝ, 0 < s →
     ((∃ A : ℝ, ∀ n : ℕ, (∑ S ∈ C n, (S.card : ℝ) ^ (-s)) ≤ A) ↔
      (∃ D : ℝ, ∀ N : ℕ,
       let n := 2 ^ (N + 2)
       (∑ j ∈ Finset.range (N+1),
         let r := 5 * 2 ^ (N-j)
         ((2 : ℝ) ^ (-s)) ^ j * Real.log (1 + (H n r : ℝ) / (B n r : ℝ))) ≤ D)))) := by
  classical
  dsimp only
  intro s hs
  change (∃ A : ℝ, ∀ n : ℕ, (∑ S ∈ Clock26.C n, (S.card : ℝ) ^ (-s)) ≤ A) ↔
    (∃ D : ℝ, ∀ N : ℕ, row s N ≤ D)
  have qpos : 0 < ratio s := by unfold ratio; positivity
  have qlt : ratio s < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs)
  have pos (n : ℕ) (S : Finset ℕ) (h : S ∈ Clock26.C n) : 0 < S.card :=
    card_pos.mpr (mem_filter.mp h).2.1
  constructor
  · rintro ⟨A,ha⟩
    obtain ⟨K,kp,hk⟩ := massUpper s hs
    obtain ⟨D,hd⟩ := ((finite_toSet (range 4096)).image (row s)).bddAbove
    let Q := ∑' j : ℕ, (ratio s)^j
    have summ := summable_geometric_of_lt_one qpos.le qlt
    refine ⟨max D (Q*Real.log 2 + K*A),fun N => ?_⟩
    by_cases hn : 4096 ≤ N
    · refine le_max_of_le_right ((rowBounds s N hn).2.trans (add_le_add ?_ ?_))
      · apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
        exact summ.sum_le_tsum _ (fun j _ => pow_nonneg qpos.le j)
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha (height N)) kp.le)
        rw [mul_sum]
        exact sum_le_sum fun S h => hk S.card N (pos _ S h)
    · exact le_max_of_le_left (hd ⟨N,mem_range.mpr (lt_of_not_ge hn),rfl⟩)
  rintro ⟨D,hd⟩
  obtain ⟨c,cp,hc⟩ := massLower s hs
  refine ⟨D / c,fun m => ?_⟩
  rw [le_div_iff₀ cp,mul_comm, mul_sum]
  let N := 5*m+4096
  have high : 4096 ≤ N := by unfold N; omega
  have inc := monoC (show m ≤ height N from le_trans (by unfold N; omega) (heights N))
  refine le_trans ?_ ((rowBounds s N high).1.trans (hd N))
  let f (S : Finset ℕ) := ∑ j ∈ range (N+1), (ratio s)^j * Real.log (1+(ar j)^S.card)
  refine le_trans (b := ∑ S ∈ Clock26.C m, f S) (sum_le_sum ?_) ?_
  · intro S h
    have bound : S.card ≤ 5*m := (card_le_card (cycleSub m h)).trans_eq (edgeCard m)
    exact hc S.card N (pos m S h) (by unfold N; omega)
  · refine sum_le_sum_of_subset_of_nonneg inc fun S _ _ => ?_
    exact sum_nonneg fun j _ => mul_nonneg (pow_nonneg qpos.le _)
      (Real.log_nonneg (le_add_of_nonneg_right (pow_nonneg (arPos j) _)))
