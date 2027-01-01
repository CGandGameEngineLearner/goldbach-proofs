
import Mathlib.RingTheory.DedekindDomain.Different

/-! # Lower groups and the different
The local extension is taken over the maximal unramified subextension.
The cutoff includes all nontrivial levels. The valuation is used on nonzero elements only.
-/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

open Finset Polynomial Algebra
variable {G : Type*} [Group G] [Fintype G]

def members (H : Subgroup G) : Finset G := (H : Set G).toFinset

@[simp] theorem mem_members {H : Subgroup G} {g : G} : g ∈ members H ↔ g ∈ H := by
  simp [members]

@[simp] theorem card_members (H : Subgroup G) : (members H).card = Nat.card H := by
  rw [members, Set.toFinset_card, Fintype.card_eq_nat_card]
  rfl

structure Tower (G : Type*) [Group G] where
  level : ℕ → Subgroup G
  last : ℕ
  decreasing : Antitone level
  ends : ∀ i, last < i → level i = ⊥

namespace Tower
variable (T : Tower G)

def e := Nat.card (T.level 0)
def layers := range (T.last + 1)
def wild := (range T.last).image Nat.succ
def nonid (i : ℕ) := (members (T.level i)).erase 1
def different := ∑ i ∈ T.layers, (Nat.card (T.level i) - 1)

theorem e_pos : 0 < T.e := Nat.card_pos

omit [Fintype G] in
theorem split {R : Type*} [AddCommMonoid R] (a : ℕ → R) :
    ∑ i ∈ T.layers, a i = a 0 + ∑ i ∈ T.wild, a i := by
  rw [layers, wild, sum_range_succ', sum_image (fun _ _ _ _ h => Nat.succ.inj h), add_comm]

omit [Fintype G] in
theorem tame_wild : T.different = T.e - 1 + ∑ i ∈ T.wild, (Nat.card (T.level i) - 1) :=
  T.split _

@[simp] theorem nonid_card (i : ℕ) : (T.nonid i).card = Nat.card (T.level i) - 1 := by
  rw [nonid, card_erase_of_mem (mem_members.mpr (Subgroup.one_mem _)), card_members]

theorem depth_sum {R : Type*} [AddCommMonoid R] (d : G → ℕ)
    (criterion : ∀ g ∈ T.nonid 0, ∀ i, g ∈ T.level i ↔ i < d g)
    (a : G → R) :
    ∑ g ∈ T.nonid 0, d g • a g = ∑ i ∈ T.layers, ∑ g ∈ T.nonid i, a g := by
  have slice (i : ℕ) : T.nonid i = (T.nonid 0).filter fun g => i < d g := by
    ext g
    rw [mem_filter]
    constructor
    · intro hg
      obtain ⟨hne, hm⟩ := mem_erase.mp hg
      have h0 : g ∈ T.nonid 0 :=
        mem_erase.mpr ⟨hne, mem_members.mpr (T.decreasing (Nat.zero_le i) (mem_members.mp hm))⟩
      exact ⟨h0, (criterion g h0 i).mp (mem_members.mp hm)⟩
    · rintro ⟨h, hd⟩
      exact mem_erase.mpr ⟨(mem_erase.mp h).1, mem_members.mpr ((criterion g h i).mpr hd)⟩
  conv_rhs => arg 2; ext i; rw [slice, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun g hg => ?_
  have hb : d g ≤ T.last + 1 := by
    by_contra! h
    have hmem := (criterion g hg _).mpr h
    rw [T.ends _ (Nat.lt_succ_self _), Subgroup.mem_bot] at hmem
    exact (mem_erase.mp hg).1 hmem
  have filt : T.layers.filter (fun i => i < d g) = range (d g) := by
    ext i
    simp [layers]
    omega
  rw [← sum_filter, filt, sum_const, card_range]

theorem hilbert_count (d : G → ℕ)
    (criterion : ∀ g ∈ T.nonid 0, ∀ i, g ∈ T.level i ↔ i < d g) :
    ∑ g ∈ T.nonid 0, d g = T.different := by
  simpa [different] using T.depth_sum d criterion (fun _ => (1 : ℕ))

end Tower

section Local
variable {A B : Type*} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B]

/-- Orbit factorization with the identity root distinguished. -/
def Orbit (T : Tower G) (x : B) (σ : G → B) (P : A[X]) : Prop :=
  P.map (algebraMap A B) = (X - C x) * ∏ g ∈ T.nonid 0, (X - C (σ g))

omit [IsDomain B] in
theorem Orbit.derivative_value {T : Tower G} {x : B} {σ : G → B} {P : A[X]}
    (h : Orbit T x σ P) :
    aeval x (derivative P) = ∏ g ∈ T.nonid 0, (x - σ g) := by
  rw [aeval_def, ← eval_map, ← derivative_map, h, derivative_mul]
  simp [eval_prod]

/-- Any order function on a domain, with arbitrary value at zero. -/
structure OrderOn (B : Type*) [CommRing B] where
  ord : B → ℕ
  mul : ∀ a b, a ≠ 0 → b ≠ 0 → ord (a * b) = ord a + ord b

omit [Group G] [Fintype G] in
theorem OrderOn.product (v : OrderOn B) (s : Finset G) (a : G → B)
    (h : ∀ g ∈ s, a g ≠ 0) : v.ord (∏ g ∈ s, a g) = ∑ g ∈ s, v.ord (a g) := by
  induction s using Finset.induction_on with
  | empty =>
    have e := v.mul 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at e
    rw [prod_empty, sum_empty]
    omega
  | @insert g s hg ih =>
    have hn : ∀ y ∈ s, a y ≠ 0 := fun y hy => h y (mem_insert_of_mem hy)
    rw [prod_insert hg, sum_insert hg, v.mul _ _ (h g (mem_insert_self ..))
      (Finset.prod_ne_zero_iff.mpr hn), ih hn]

theorem hilbert_derivative (v : OrderOn B) (T : Tower G) (x : B) (σ : G → B) (P : A[X])
    (split : Orbit T x σ P) (sep : ∀ g ∈ T.nonid 0, x ≠ σ g)
    (lower : ∀ g ∈ T.nonid 0, ∀ i, g ∈ T.level i ↔ i < v.ord (x - σ g)) :
    v.ord (aeval x (derivative P)) = T.different := by
  rw [split.derivative_value, v.product _ _ (fun g hg => sub_ne_zero.mpr (sep g hg))]
  exact T.hilbert_count _ lower

omit [IsDomain B] in
/-- The ideal here is Mathlib's trace-dual different, not a numerical definition. -/
theorem hilbert_different (A K L : Type*) [CommRing A] [Field K] [Field L]
    [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [IsScalarTower A B L] [IsDomain A] [IsFractionRing A K]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B A L]
    [IsIntegrallyClosed A] [IsDedekindDomain B] [Module.IsTorsionFree A B]
    (v : OrderOn B) (T : Tower G) (x : B) (σ : G → B)
    (gen : Algebra.adjoin A ({x} : Set B) = ⊤)
    (prim : Algebra.adjoin K ({algebraMap B L x} : Set L) = ⊤)
    (split : Orbit T x σ (minpoly A x)) (sep : ∀ g ∈ T.nonid 0, x ≠ σ g)
    (lower : ∀ g ∈ T.nonid 0, ∀ i, g ∈ T.level i ↔ i < v.ord (x - σ g)) :
    ∃ b : B, differentIdeal A B = Ideal.span {b} ∧ v.ord b = T.different ∧
      v.ord b = T.e - 1 + ∑ i ∈ T.wild, (Nat.card (T.level i) - 1) := by
  have hd := conductor_mul_differentIdeal A K L x prim
  rw [conductor_eq_top_of_adjoin_eq_top gen, ← Ideal.one_eq_top, one_mul] at hd
  have hv := hilbert_derivative v T x σ _ split sep lower
  exact ⟨_, hd, hv, hv.trans T.tame_wild⟩
end Local

end LanglandsGaloisGeo.GOSDrinfeld
