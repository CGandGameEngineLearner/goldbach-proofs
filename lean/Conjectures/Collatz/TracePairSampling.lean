import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Powerset
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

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

theorem qNat (n d : ℕ) (hd : 0 < d) :
    q n d = ∑ S ∈ C n, if S.card ∣ d then S.card else 0 := by
  let S := (C n).filter fun U => U.card ∣ d
  have hq : q n d = (S.biUnion id).card := by
    unfold q
    congr 1
    ext x
    rw [mem_filter, orbit n d hd x, mem_biUnion]
    simp only [S, mem_filter, id_eq]
    constructor
    · rintro ⟨U,hU,hx,hdiv⟩
      exact ⟨U,⟨hU,hdiv⟩,hx⟩
    · rintro ⟨U,⟨hU,hdiv⟩,hx⟩
      exact ⟨U,hU,hx,hdiv⟩
  rw [hq, card_biUnion (disjointCycles n (filter_subset _ (C n)))]
  exact sum_filter _ _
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

theorem iCard (n : ℕ) : (I n).card = 2^(C n).card := by
  rw [← card_powerset]
  refine card_bij' (fun U _ => U.image cyc) (fun S _ => S.biUnion id) ?_ ?_ ?_ ?_
  · intro U hU
    apply mem_powerset.mpr
    intro W hw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
    exact (cycOfInvariant hU hx).1
  · intro S hS
    have hi (U) (hU : U ∈ S) : U ∈ I n := (mem_filter.mp (mem_powerset.mp hS hU)).1
    refine mem_filter.mpr ⟨mem_powerset.mpr (biUnion_subset.mpr ?_), ?_⟩
    · exact fun U hU => mem_powerset.mp (mem_filter.mp (hi U hU)).1
    · rw [biUnion_image]
      exact biUnion_congr rfl fun U hU => (mem_filter.mp (hi U hU)).2
  · intro U hU
    rw [image_biUnion]
    refine Subset.antisymm (biUnion_subset.mpr ?_) ?_
    · exact fun x hx => cycSub (mem_filter.mp hU).2 hx
    · exact fun x hx => mem_biUnion.mpr ⟨x, hx, (cycOfInvariant hU hx).2⟩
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

end Clock26

namespace Clock26
open Finset Function
def Q (n t : ℕ) := ((Icc 3 n).filter (fun x => T^[t] x = x)).card

theorem subQ {a n : ℕ} (h : 6*a+2 ≤ n) (t : ℕ) : q a t ≤ Q n t := by
  apply card_le_card
  intro x hx
  obtain ⟨hx,hr,_⟩ := mem_filter.mp hx
  obtain ⟨lo,hi⟩ := mem_Icc.mp hx
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi.trans h⟩,hr⟩

theorem upQ (n : ℕ) : ∃ a : ℕ, ∀ t : ℕ, 0 < t → Q n t ≤ q a t := by
  let a := ((Icc 3 n).biUnion cyc).sup id
  refine ⟨a, fun t ht => card_le_card ?_⟩
  intro x hx
  obtain ⟨hx,hxt⟩ := mem_filter.mp hx
  have hp : IsPeriodicPt T t x := hxt
  have hmin := hp.minimalPeriod_pos ht
  have low (i : ℕ) (hi : i ≤ t) : 3 ≤ T^[i] x := by
    by_contra! hh
    have inv (j : ℕ) : T^[j] (T^[i] x) < 3 := by
      induction j with
      | zero => exact hh
      | succ j ih =>
        rw [iterate_succ_apply']
        unfold T at ih ⊢
        split <;> omega
    have e := inv (t-i)
    rw [← iterate_add_apply, Nat.sub_add_cancel hi, hxt] at e
    exact e.not_ge (mem_Icc.mp hx).1
  have v (i : ℕ) (hi : i ≤ t) : T^[i] x ∈ V a := by
    have b : T^[i] x ≤ a := le_sup (f := id) (mem_biUnion.mpr ⟨x,hx,memCyc hmin i⟩)
    exact mem_Icc.mpr ⟨low i hi,by omega⟩
  exact mem_filter.mpr ⟨v 0 (Nat.zero_le _),hxt,fun i hi => v i hi.le⟩

end Clock26


namespace Clock26
open Finset

def pairs (d n : ℕ) (s : ℕ → ℕ) :=
  ∑ j ∈ range n, ∑ i ∈ range j, if s i % d = s j % d then d else 0

theorem lower (d n : ℕ) (s : ℕ → ℕ) (hd : 0 < d) :
    n^2 ≤ 2 * pairs d n s + d * n := by
  let c (j r : ℕ) := ∑ i ∈ range j, if s i % d = r then 1 else 0
  have hr (i : ℕ) : s i % d ∈ range d := mem_range.mpr (Nat.mod_lt _ hd)
  have hc : ∑ r ∈ range d, c n r = n := by
    unfold c
    rw [sum_comm]
    simp [hr]
  have hsq (j : ℕ) : d * (∑ r ∈ range d, c j r ^ 2) = 2 * pairs d j s + d * j := by
    induction j with
    | zero => simp [c, pairs]
    | succ j ih =>
      have step (r : ℕ) : c (j+1) r ^ 2 = c j r ^ 2 +
          (if s j % d = r then 2 * c j r + 1 else 0) := by
        unfold c
        rw [sum_range_succ]
        split <;> ring
      have pairStep : pairs d (j+1) s = pairs d j s + d * c j (s j % d) := by
        unfold pairs c
        rw [sum_range_succ, mul_sum]
        simp [mul_ite]
      simp_rw [step]
      rw [sum_add_distrib, sum_ite_eq, ite_eq_left (hr j), mul_add, ih, pairStep]
      ring
  rw [← hsq n]
  have hcs := sum_mul_sq_le_sq_mul_sq (range d) (fun _ => 1) (c n)
  simpa [hc] using hcs

end Clock26



namespace Clock26
open Finset

theorem upper (d n : ℕ) (s : ℕ → ℕ) (hd : 0 < d)
    (hs : ∀ i, s i % d = i % d) : 2 * pairs d n s ≤ n^2 := by
  have _ := hd
  have step (j : ℕ) : (∑ i ∈ range j, if s i % d = s j % d then d else 0) ≤ j := by
    let S := (range j).filter fun i => i % d = j % d
    have eq (a b : ℕ) (m : a % d = b % d) (q : a / d = b / d) : a = b := by
      have z := Nat.mod_add_div a d
      rw [m,q,Nat.mod_add_div] at z
      exact z.symm
    have sub : S.image (fun i => i / d) ⊆ range (j / d) := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      have h := mem_range.mp (mem_filter.mp hi).1
      apply mem_range.mpr
      exact lt_of_le_of_ne (Nat.div_le_div_right h.le)
        (fun he => h.ne (eq i j (mem_filter.mp hi).2 he))
    have inj : Set.InjOn (fun i => i / d) S := by
      intro a ha b hb h
      exact eq a b ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h
    have lim := card_le_card sub
    rw [card_image_of_injOn inj,card_range] at lim
    simp_rw [hs]
    rw [← sum_filter,sum_const]
    exact (Nat.mul_le_mul_right d lim).trans (Nat.div_mul_le_self j d)
  induction n with
  | zero => simp [pairs]
  | succ j ih =>
    unfold pairs at ih ⊢
    rw [sum_range_succ, Nat.pow_two, Nat.add_mul, Nat.mul_add j j 1, Nat.mul_one, Nat.one_mul]
    rw [Nat.pow_two] at ih
    have := step j
    omega

end Clock26


namespace Clock26
open Finset

theorem table (a n : ℕ) (s : ℕ → ℕ) (hs : StrictMono s) :
    (∑ j ∈ range n, ∑ i ∈ range j, q a (s j - s i)) =
    ∑ S ∈ C a, pairs S.card n s := by
  unfold pairs
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have lt := hs (mem_range.mp hi)
  rw [qNat a _ (Nat.sub_pos_of_lt lt)]
  refine sum_congr rfl fun S _ => ?_
  have eq : S.card ∣ s j - s i ↔ s i % S.card = s j % S.card :=
    (Nat.modEq_iff_dvd' lt.le).symm
  simp only [eq]

theorem sched (a : ℕ) (g : ℕ → ℕ) :
    ∃ s : ℕ → ℕ, (∀ i, s i + g i < s (i+1)) ∧
      ∀ S ∈ C a, ∀ i, s i % S.card = i % S.card := by
  let D := ∏ S ∈ C a, S.card
  have pos : 0 < D := prod_pos fun S h => card_pos.mpr (mem_filter.mp h).2.1
  refine ⟨fun i => i + (∑ j ∈ range i, g j) * D, fun i => ?_, fun S h i => ?_⟩
  · dsimp only
    rw [sum_range_succ, add_mul]
    have := Nat.le_mul_of_pos_right (g i) pos
    omega
  · obtain ⟨u,hu⟩ := dvd_prod_of_mem Finset.card h
    change (i + (∑ j ∈ range i, g j) * (∏ S ∈ C a, S.card)) % S.card = _
    rw [hu, mul_comm S.card, ← mul_assoc, Nat.add_mul_mod_self_right]

end Clock26

open Finset Clock26
theorem Conjectures.Collatz.TracePairSampling : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → Finset ℕ := fun n => Finset.Icc 3 (6 * n + 2); let E : ℕ → Finset ℕ := fun n => (V n).filter (fun x => T x ≤ 6 * n + 2); let I : ℕ → Finset (Finset ℕ) := fun n => (E n).powerset.filter (fun s => s.image T = s); let Q : ℕ → ℕ → ℕ := fun n t => ((Finset.Icc 3 n).filter (fun x => T^[t] x = x)).card; let R : ℕ → (ℕ → ℕ) → ℕ := fun n s => ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, Q n (s j - s i); ∀ (g : ℕ → ℕ) (k : ℕ), 0 < k → ((∃ a : ℕ, 2 ^ k ≤ (I a).card) ↔ (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ s : ℕ → ℕ, (∀ i : ℕ, s i + g i < s (i + 1)) → (2 * k - 1) * n ^ 2 ≤ 4 * R n s)))) := by
  classical
  dsimp only
  intro g k hk
  have inc (s : ℕ → ℕ) (h : ∀ i, s i + g i < s (i+1)) : StrictMono s :=
    strictMono_nat_of_lt_succ fun i => (Nat.le_add_right _ _).trans_lt (h i)
  constructor
  · rintro ⟨a,ha⟩
    change 2 ^ k ≤ (I a).card at ha
    rw [iCard, Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))] at ha
    refine ⟨10*a+2, fun n hn s hs => ?_⟩
    have e : (C a).card * n^2 ≤
        2 * (∑ S ∈ C a, pairs S.card n s) + (∑ S ∈ C a, S.card) * n := by
      have u := sum_le_sum (s := C a) (fun S h => lower S.card n s
        (card_pos.mpr (mem_filter.mp h).2.1))
      rwa [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, smul_eq_mul] at u
    rw [← table a n s (inc s hs)] at e
    have h₁ := Nat.mul_le_mul_right (n^2) ha
    have h₂ : 2 * ((∑ S ∈ C a, S.card) * n) ≤ n^2 := by
      rw [← mul_assoc, sq]
      exact Nat.mul_le_mul_right n (by have := cycleSum a; omega)
    have h₃ : (2*k-1)*n^2 ≤ 4 * (∑ j ∈ range n, ∑ i ∈ range j, q a (s j - s i)) := by
      rw [Nat.sub_mul, mul_assoc, one_mul]
      omega
    exact h₃.trans (Nat.mul_le_mul_left _ (sum_le_sum (fun j _ =>
      sum_le_sum fun i _ => subQ (show 6*a+2 ≤ n by omega) _)))
  rintro ⟨N,hN⟩
  let n := N+1
  obtain ⟨a,hu⟩ := upQ n
  refine ⟨a,?_⟩
  change 2^k ≤ (I a).card
  rw [iCard, Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))]
  obtain ⟨s,hs,hmod⟩ := sched a g
  have h := hN n (Nat.le_succ _) s hs
  have hm := inc s hs
  have le : (2*k-1)*n^2 ≤ 4 * (∑ j ∈ range n, ∑ i ∈ range j, q a (s j - s i)) :=
    h.trans (Nat.mul_le_mul_left _ (sum_le_sum (fun j _ =>
      sum_le_sum fun i hi => hu _ (Nat.sub_pos_of_lt (hm (mem_range.mp hi))))))
  rw [table a n s hm] at le
  have ub := sum_le_sum (s := C a) (fun S h => upper S.card n s
    (card_pos.mpr (mem_filter.mp h).2.1) (hmod S h))
  rw [← mul_sum, sum_const, smul_eq_mul] at ub
  by_contra! lt
  have contra := Nat.mul_lt_mul_of_pos_right
    (show 2 * (C a).card < 2*k - 1 by omega) (show 0 < n^2 from pow_pos (Nat.succ_pos _) _)
  rw [mul_assoc] at contra
  omega
