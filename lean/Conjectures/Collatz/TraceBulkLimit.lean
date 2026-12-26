import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Powerset
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Real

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
open Finset Function

def oddWord (x d : ℕ) := (range d).filter (fun i => T^[i] x % 2 = 1)

private theorem wordLe {x y d : ℕ} (hd : 0 < d) (hx : T^[d] x = x) (hy : T^[d] y = y)
    (hw : oddWord x d = oddWord y d) : y ≤ x := by
  have step (i : ℕ) (hi : i < d) :
      ∃ r : ℕ, r % 2 = 1 ∧ 2 * (T (T^[i] y) - T (T^[i] x)) = r * (T^[i] y - T^[i] x) := by
    have he : i ∈ oddWord x d ↔ i ∈ oddWord y d := by rw [hw]
    simp only [oddWord, mem_filter, mem_range, hi, true_and] at he
    rw [T, T]
    by_cases h : T^[i] x % 2 = 1
    · have a : T^[i] x % 2 ≠ 0 := by omega
      have b : T^[i] y % 2 ≠ 0 := by omega
      refine ⟨3,rfl,?_⟩
      rw [ite_eq_right b, ite_eq_right a]
      omega
    · have a : T^[i] x % 2 = 0 := by omega
      have b : T^[i] y % 2 = 0 := by omega
      refine ⟨1,rfl,?_⟩
      rw [ite_eq_left b, ite_eq_left a]
      omega
  have scale (i : ℕ) (hi : i ≤ d) :
      ∃ k : ℕ, k % 2 = 1 ∧ 2^i * (T^[i] y - T^[i] x) = k * (y-x) := by
    induction i with
    | zero => exact ⟨1,rfl,by simp⟩
    | succ i ih =>
      obtain ⟨k,hk,he⟩ := ih (by omega)
      obtain ⟨r,hr,ht⟩ := step i hi
      refine ⟨r*k,?_,?_⟩
      · rw [Nat.mul_mod, hr, hk]
      · rw [iterate_succ_apply', iterate_succ_apply', pow_succ, mul_assoc,
          ht, mul_left_comm (2^i) r, he, mul_assoc]
  obtain ⟨k,hk,he⟩ := scale d le_rfl
  rw [hx,hy] at he
  by_contra! h
  have eq := Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt h) he
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [pow_succ] at eq
  omega

theorem wordInj {x y d : ℕ} (hd : 0 < d) (hx : T^[d] x = x) (hy : T^[d] y = y)
    (hw : oddWord x d = oddWord y d) : x = y :=
  Nat.le_antisymm (wordLe hd hy hx hw.symm) (wordLe hd hx hy hw)

theorem wordCard {n x : ℕ} {U : Finset ℕ} (h : U ∈ C n) (a : x ∈ U) :
    (oddWord x U.card).card = (U.filter (fun u => u % 2 = 1)).card := by
  rw [← (cycleData h a).1, cycCard, cyc, filter_image, card_image_of_injOn]
  · rfl
  · intro i hi j hj e
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)).mp e

end Clock26



namespace Clock26
open Finset

noncomputable def chance (d : ℕ) (S : Finset ℕ) : ℝ :=
  (11/20:ℝ)^S.card * (9/20:ℝ)^(d-S.card)

theorem totalChance (d : ℕ) : (∑ S ∈ (range d).powerset, chance d S) = 1 := by
  calc
    _ = ∑ S ∈ (range d).powerset, (∏ _x ∈ S, (11/20:ℝ)) *
          ∏ _x ∈ range d \ S, (9/20:ℝ) := by
      refine sum_congr rfl fun S hS => ?_
      rw [chance, prod_const, prod_const, card_sdiff_of_subset (mem_powerset.mp hS), card_range]
    _ = ∏ _x ∈ range d, ((11/20:ℝ) + 9/20) :=
      (prod_add (fun _ => (11/20:ℝ)) (fun _ => (9/20:ℝ)) (range d)).symm
    _ = 1 := by norm_num

theorem highChance (d : ℕ) (S : Finset ℕ) (he : S.card ≤ d) (hk : 4*d ≤ 7*S.card) :
    (502/1000:ℝ)^d ≤ chance d S := by
  let a : ℝ := 11/20
  let b : ℝ := 9/20
  let e := 7*S.card - 4*d
  have ha : 0 ≤ a := by norm_num [a]
  have hb : 0 ≤ b := by norm_num [b]
  have hab : b ≤ a := by norm_num [a, b]
  have hbase : (502/1000:ℝ)^7 ≤ a^4 * b^3 := by norm_num [a, b]
  have h₁ : 4*d + e = S.card * 7 := by unfold e; omega
  have h₂ : e + (d-S.card)*7 = 3*d := by unfold e; omega
  change (502/1000:ℝ)^d ≤ a^S.card * b^(d-S.card)
  apply le_of_pow_le_pow_left₀ (n := 7) (by norm_num) (by positivity)
  calc
    _ = ((502/1000:ℝ)^7)^d := pow_right_comm _ _ _
    _ ≤ (a^4 * b^3)^d := pow_le_pow_left₀ (by positivity) hbase d
    _ = a^(4*d) * b^e * b^((d-S.card)*7) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add, h₂]
    _ ≤ a^(4*d) * a^e * b^((d-S.card)*7) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hab e) (pow_nonneg ha _))
        (pow_nonneg hb _)
    _ = _ := by rw [← pow_add, h₁, pow_mul, pow_mul, mul_pow]

end Clock26



namespace Clock26
open Finset

private theorem imbalance {n : ℕ} {S : Finset ℕ} (h : S ∈ C n) :
    4 * S.card ≤ 7 * (S.filter (fun u => u % 2 = 1)).card := by
  have av := bias (mem_filter.mp h).1
  have c : S.card = (S.filter fun u => u % 2 = 0).card +
      (S.filter fun u => ¬ u % 2 = 0).card := (card_filter_add_card_filter_not _).symm
  have e : (S.filter fun u => u % 2 = 1) = (S.filter fun u => ¬ u % 2 = 0) := by
    ext u
    simp only [mem_filter,show u % 2 = 1 ↔ ¬ u % 2 = 0 by omega]
  rw [e]
  have eq : (∑ x ∈ S, spin x) = -((S.filter fun u => u % 2 = 0).card : ℝ)
      + (↑(S.filter fun u => ¬ u % 2 = 0).card : ℝ) := by
    simp [spin,sum_ite]
  rw [eq,c, Nat.cast_add] at av
  rw [c]
  exact_mod_cast (show 4 * (((S.filter fun u => u % 2 = 0).card : ℝ)
    + (↑(S.filter fun u => ¬ u % 2 = 0).card : ℝ)) ≤
    7 * (↑(S.filter fun u => ¬ u % 2 = 0).card : ℝ) by linarith only [av])

theorem probability (n d : ℕ) :
    (∑ _S ∈ (C n).filter (fun S => S.card = d), (502/1000:ℝ)^d) ≤ 1 := by
  classical
  let A := (C n).filter (fun S => S.card = d)
  let x (U : Finset ℕ) := if h : U.Nonempty then U.min' h else 0
  let f (U : Finset ℕ) := oddWord (x U) d
  have mem {U : Finset ℕ} (hu : U ∈ A) : x U ∈ U := by
    have ne := (mem_filter.mp (mem_filter.mp hu).1).2.1
    simpa [x,ne] using U.min'_mem ne
  have sub (U : Finset ℕ) : f U ⊆ range d := filter_subset _ _
  have ret (U : Finset ℕ) (hu : U ∈ A) : T^[d] (x U) = x U := by
    have e := (mem_filter.mp hu).2
    have per : Function.minimalPeriod T (x U) = d := by
      rw [← cycCard,(cycleData (mem_filter.mp hu).1 (mem hu)).1,e]
    rw [← per]
    exact Function.iterate_minimalPeriod
  have inj : Set.InjOn f A := by
    intro U hu V hv eq
    have hd : 0 < d := (mem_filter.mp hu).2 ▸ card_pos.mpr ⟨x U,mem hu⟩
    have he := wordInj hd (ret U hu) (ret V hv) eq
    exact unique n (mem_filter.mp hu).1 (mem_filter.mp hv).1 (mem hu) (he.symm ▸ mem hv)
  calc
    _ ≤ ∑ U ∈ A, chance d (f U) := by
      refine sum_le_sum fun U hu => highChance d (f U)
        ((card_le_card (sub U)).trans_eq (card_range d)) ?_
      have e := (mem_filter.mp hu).2
      unfold f
      rw [← e, wordCard (mem_filter.mp hu).1 (mem hu)]
      exact imbalance (mem_filter.mp hu).1
    _ ≤ ∑ S ∈ (range d).powerset, chance d S := by
      rw [← sum_image inj]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun S _ _ => by unfold chance; positivity)
      intro S hs
      obtain ⟨U,_,rfl⟩ := mem_image.mp hs
      exact mem_powerset.mpr (sub U)
    _ = 1 := totalChance d

theorem major : ∃ K : ℝ, ∀ n : ℕ, (∑ S ∈ I n, (501/1000:ℝ)^S.card) ≤ K := by
  let t : ℝ := 501/502
  have ht : 0 < t := by norm_num [t]
  have summ := summable_geometric_of_lt_one ht.le (show t < 1 by norm_num [t])
  refine ⟨Real.exp (∑' d, t^d),fun n => ?_⟩
  have sub (S : Finset ℕ) (h : S ∈ C n) : S.card ∈ range (5*n+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((card_le_card (cycleSub n h)).trans_eq (edgeCard n)))
  have h : (∑ S ∈ C n, (501/1000:ℝ)^S.card) ≤ ∑' d, t^d := by
    refine le_trans ?_ (summ.sum_le_tsum (range (5*n+1)) (fun d _ => pow_nonneg ht.le d))
    rw [← sum_fiberwise_of_maps_to' sub (fun d => (501/1000:ℝ)^d)]
    refine sum_le_sum fun d _ => ?_
    have eq : (501/1000:ℝ) = t * (502/1000) := by norm_num [t]
    rw [eq, mul_pow, ← mul_sum]
    exact mul_le_of_le_one_right (pow_nonneg ht.le _) (probability n d)
  have he := Euler n (fun _ => (501/1000:ℝ))
  simp only [prod_const] at he
  rw [he]
  refine le_trans ?_ (Real.exp_le_exp.mpr h)
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun S _ => by positivity)
    (fun S _ => by rw [add_comm]; exact Real.add_one_le_exp _)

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


namespace Color26
open Filter

private noncomputable def binK (N r i : ℕ) : ℝ := kr N r i / (Nat.choose N r : ℝ)

private theorem binKZero {N r : ℕ} (h : r ≤ N) : binK N r 0 = 1 := by
  have hp : (0 : ℝ) < N.choose r := by exact_mod_cast Nat.choose_pos h
  rw [binK, kr0, div_self hp.ne']

private theorem binKRec (N r i : ℕ) (hi : i < N) :
    ((N:ℝ)-i)*binK N r (i+1) = ((N:ℝ)-2*r)*binK N r i - i*binK N r (i-1) := by
  unfold binK
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, krRec N r i hi]

theorem smooth (r : ℕ → ℕ) (p : ℝ)
    (hr : ∀ n, 5*n ≤ 4*r n ∧ 4*r n ≤ 15*n)
    (lim : Tendsto (fun n => (r n : ℝ) / (5 * (n : ℝ))) atTop (nhds p)) (i : ℕ) :
    Tendsto (fun n => kr (5*n) (r n) i / (Nat.choose (5*n) (r n) : ℝ))
      atTop (nhds ((1-2*p)^i)) := by
  change Tendsto (fun n => binK (5*n) (r n) i) atTop _
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero =>
      rw [pow_zero]
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun n => (binKZero (by have := hr n; omega)).symm
    | succ j =>
      have hdiv : Tendsto (fun n : ℕ => (j : ℝ)/(5*n)) atTop (nhds 0) :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 5)).const_div_atTop _
      have hlim := ((((lim.const_mul 2).const_sub 1).mul (ih j (by omega))).sub
        (hdiv.mul (ih (j-1) (by omega)))).div (hdiv.const_sub 1) (by norm_num)
      rw [zero_mul, sub_zero, sub_zero, div_one, ← pow_succ'] at hlim
      apply hlim.congr'
      filter_upwards [eventually_gt_atTop j] with n hn
      simp only [Pi.div_apply]
      have en := binKRec (5*n) (r n) j (by omega)
      push_cast at en
      have nh : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have lt : (j : ℝ) < 5*n := by exact_mod_cast (show j < 5*n by omega)
      have den : (1:ℝ) - j/(5*n) ≠ 0 := by
        have ht : (j:ℝ)/(5*n) < 1 := (div_lt_iff₀ (by positivity)).mpr (by simpa using lt)
        exact (sub_pos.mpr ht).ne'
      apply (div_eq_iff den).mpr
      field_simp
      linarith only [en]

theorem bulkBound (N r i : ℕ) (hn : 0 < N) (hr : N ≤ 4*r ∧ 4*r ≤ 3*N)
    (hi : 4096*i ≤ N) :
    |kr N r i / (Nat.choose N r : ℝ)| ≤ (501/1000:ℝ)^i := by
  let a : ℝ := 501/1000
  have ha : 0 < a := by unfold a; norm_num
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  have hr1 : (N : ℝ) ≤ 4*r := by exact_mod_cast hr.1
  have hr2 : (4 : ℝ)*r ≤ 3*N := by exact_mod_cast hr.2
  have hc : |(N : ℝ) - 2*r| ≤ N/2 :=
    abs_le.mpr ⟨by linarith only [hr2], by linarith only [hr1]⟩
  change |binK N r i| ≤ a^i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => rw [binKZero (by omega), abs_one, pow_zero]
    | succ j =>
      have hj : j < N := by omega
      have hj' : (j : ℝ) < N := by exact_mod_cast hj
      have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
      have hj1 : (4096:ℝ)*j ≤ N := by exact_mod_cast (show 4096*j ≤ N by omega)
      have cur := ih j (by omega) (by omega)
      have prev : |binK N r (j-1)| ≤ 2 * a^j := by
        refine (ih (j-1) (by omega) (by omega)).trans ?_
        cases j with
        | zero => norm_num
        | succ m =>
          rw [Nat.add_sub_cancel, pow_succ', ← mul_assoc]
          exact le_mul_of_one_le_left (by positivity) (by unfold a; norm_num)
      have hscale : (N:ℝ)/2 + 2*j ≤ ((N:ℝ)-j)*a := by
        unfold a
        linarith only [hj0, hj1]
      apply (mul_le_mul_iff_right₀ (sub_pos.mpr hj')).mp
      calc
        _ = |((N:ℝ)-j)*binK N r (j+1)| := by
          rw [abs_mul, abs_of_pos (sub_pos.mpr hj')]
        _ ≤ |((N:ℝ)-2*r)*binK N r j| + |j*binK N r (j-1)| := by
          rw [binKRec _ _ _ hj]
          exact abs_sub _ _
        _ ≤ (N:ℝ)/2 * a^j + j*(2*a^j) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hj0]
          exact add_le_add (mul_le_mul hc cur (abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left prev hj0)
        _ = ((N:ℝ)/2 + 2*j) * a^j := by ring
        _ ≤ (((N:ℝ)-j)*a) * a^j := mul_le_mul_of_nonneg_right hscale (by positivity)
        _ = _ := by rw [pow_succ', mul_assoc]

end Color26



namespace Clock26
open Finset Filter

noncomputable def limSum (g : ℕ → ℝ) := by
  classical
  exact ∑' S : Finset ℕ, if ∃ n, S ∈ I n then g S.card else 0

private theorem inEventually (S : Finset ℕ) :
    ∀ᶠ n in atTop, S ∈ I n ↔ ∃ m, S ∈ I m := by
  by_cases h : ∃ m, S ∈ I m
  · obtain ⟨m, hm⟩ := h
    obtain ⟨hsub, he⟩ := mem_filter.mp hm
    filter_upwards [eventually_ge_atTop m] with n hn
    refine ⟨fun h => ⟨n, h⟩, fun _ => mem_filter.mpr ⟨mem_powerset.mpr ?_, he⟩⟩
    intro x hx
    obtain ⟨hv, ht⟩ := mem_filter.mp ((mem_powerset.mp hsub) hx)
    obtain ⟨lo, hi⟩ := mem_Icc.mp hv
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo, by omega⟩, by omega⟩
  · exact Eventually.of_forall fun n => ⟨fun hn => ⟨n, hn⟩, fun hm => (h hm).elim⟩

theorem series (K : ℝ) (bound : ∀ n, (∑ S ∈ I n, (501/1000:ℝ)^S.card) ≤ K)
    (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (lim : ∀ i, Tendsto (fun n => f n i) atTop (nhds (g i)))
    (est : ∀ᶠ n in atTop, ∀ S ∈ I n, |f n S.card| ≤ (501/1000:ℝ)^S.card) :
    Tendsto (fun n => ∑ S ∈ I n, f n S.card) atTop (nhds (limSum g)) := by
  classical
  let M (S : Finset ℕ) : ℝ := if ∃ n, S ∈ I n then (501/1000:ℝ)^S.card else 0
  let F (n : ℕ) (S : Finset ℕ) : ℝ := if S ∈ I n then f n S.card else 0
  let G (S : Finset ℕ) : ℝ := if ∃ n, S ∈ I n then g S.card else 0
  have hM (S : Finset ℕ) : 0 ≤ M S := by unfold M; split <;> positivity
  have hsum : Summable M := by
    refine summable_of_sum_le (c := K) hM ?_
    intro u
    have h : ∀ᶠ n in atTop, ∀ S ∈ u, S ∈ I n ↔ ∃ m, S ∈ I m :=
      (eventually_all_finset u).mpr fun S _ => inEventually S
    obtain ⟨n,hn⟩ := h.exists
    calc
      _ = ∑ S ∈ u.filter (fun S => ∃ m, S ∈ I m), (501/1000:ℝ)^S.card := by
        rw [sum_filter]
      _ ≤ ∑ S ∈ I n, (501/1000:ℝ)^S.card := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro S hS
        obtain ⟨hu, hm⟩ := mem_filter.mp hS
        exact (hn S hu).mpr hm
      _ ≤ K := bound n
  have hlim (S : Finset ℕ) : Tendsto (fun n => F n S) atTop (nhds (G S)) := by
    by_cases hs : ∃ m, S ∈ I m
    · unfold G
      rw [ite_eq_left hs]
      refine (lim S.card).congr' ?_
      filter_upwards [inEventually S] with n hn
      exact (ite_eq_left (hn.mpr hs)).symm
    · unfold G
      rw [ite_eq_right hs]
      refine tendsto_const_nhds.congr' ?_
      exact Eventually.of_forall fun n =>
        (ite_eq_right (show S ∉ I n from fun h => hs ⟨n,h⟩)).symm
  have hest : ∀ᶠ n in atTop, ∀ S, ‖F n S‖ ≤ M S := by
    filter_upwards [est] with n hn S
    by_cases hS : S ∈ I n
    · unfold F M
      rw [ite_eq_left hS, ite_eq_left (show ∃ m, S ∈ I m from ⟨n,hS⟩), Real.norm_eq_abs]
      exact hn S hS
    · unfold F
      rw [ite_eq_right hS, norm_zero]
      exact hM S
  refine (tendsto_tsum_of_dominated_convergence (f := F) (g := G) hsum hlim hest).congr' ?_
  refine Eventually.of_forall fun n => ?_
  change (∑' S, F n S) = ∑ S ∈ I n, f n S.card
  rw [tsum_eq_sum (s := I n) (fun S hS => show F n S = 0 from ite_eq_right hS)]
  exact sum_congr rfl fun S hS => ite_eq_left hS

end Clock26


open Filter
namespace Clock26
theorem supportBulk : ∀ᶠ n in atTop, ∀ S ∈ I n, 4096*S.card ≤ 5*n := by
  let m : ℕ := 4096*490
  have hm : 0 < m := by unfold m; positivity
  filter_upwards [eventually_ge_atTop (2^m)] with n hn S hs
  have h := cardScale hm hn hs (bias hs)
  change (4096*490)*S.card ≤ 490*n at h
  rw [mul_comm 4096, mul_assoc] at h
  exact (Nat.le_of_mul_le_mul_left h (by decide)).trans (by omega)
end Clock26
theorem Conjectures.Collatz.TraceBulkLimit : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); let h : ℕ → Finset ℕ → ℕ := fun n s => ((E n).filter (fun x => ¬ (x ∈ s ↔ T x ∈ s))).card; let H : ℕ → ℕ → ℕ := fun n r => ((V n).powerset.filter (fun s => h n s = r)).card; let B : ℕ → ℕ → ℕ := fun n r => 2 ^ n * Nat.choose (5 * n) r; let I : ℕ → Finset (Finset ℕ) := fun n => (E n).powerset.filter (fun s => s.image T = s); let Z : ℕ → ℝ → ℝ := fun n z => ∑ s ∈ I n, z ^ s.card; ∀ (r : ℕ → ℕ) (p : ℝ), (∀ n : ℕ, 5*n ≤ 4*r n ∧ 4*r n ≤ 15*n) →
      Filter.Tendsto (fun n => (r n : ℝ) / (5 * (n : ℝ))) Filter.atTop (nhds p) →
      ∃ a b : ℝ,
        Filter.Tendsto (fun n => Z n (abs (1 - 2*p))) Filter.atTop (nhds a) ∧
        Filter.Tendsto (fun n => Z n (1 - 2*p)) Filter.atTop (nhds b) ∧
        Filter.Tendsto (fun n => (H n (r n) : ℝ) / (B n (r n) : ℝ)) Filter.atTop (nhds b))) := by
  classical
  dsimp only
  intro r p hr lim
  obtain ⟨K,hK⟩ := Clock26.major
  have bounds (n : ℕ) : 5*n ≤ 4*r n ∧ 4*r n ≤ 3*(5*n) := by have := hr n; omega
  have hh : |1-2*p| ≤ (501/1000:ℝ) := by
    have h := (Color26.smooth r p hr lim 1).abs
    rw [pow_one] at h
    apply le_of_tendsto h
    filter_upwards [eventually_ge_atTop 4096] with n hn
    simpa only [pow_one] using Color26.bulkBound (5*n) (r n) 1 (by omega) (bounds n) (by omega)
  have gen (x : ℝ) (hx : |x| ≤ 501/1000) :
      Tendsto (fun n => ∑ S ∈ I n, x^S.card) atTop (nhds (limSum (fun i => x^i))) := by
    refine series K hK (fun _ i => x^i) _ (fun i => tendsto_const_nhds) ?_
    refine Eventually.of_forall fun n S _ => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  refine ⟨_,_,gen _ (by rw [abs_abs]; exact hh),gen _ hh,?_⟩
  let f (n i : ℕ) := kr (5*n) (r n) i / (Nat.choose (5*n) (r n) : ℝ)
  have b : ∀ᶠ n in atTop, ∀ S ∈ I n, |f n S.card| ≤ (501/1000:ℝ)^S.card := by
    filter_upwards [supportBulk,eventually_ge_atTop 1] with n he h S hs
    exact bulkBound _ _ _ (by omega) (bounds n) (he S hs)
  have e (n : ℕ) : (H n (r n) : ℝ) / ((2^n * Nat.choose (5*n) (r n) : ℕ) : ℝ) =
      ∑ S ∈ I n, f n S.card := by
    unfold f
    rw [Clock26.enumerate, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_mul_left _ _ (pow_ne_zero n (by norm_num : (2:ℝ) ≠ 0)), div_eq_mul_inv, sum_mul]
    simp only [div_eq_mul_inv]
  exact (series K hK f (fun i => (1-2*p)^i) (smooth r p hr lim) b).congr'
    (Eventually.of_forall fun n => (e n).symm)
