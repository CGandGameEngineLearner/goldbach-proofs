import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Pi
import Mathlib.Analysis.Normed.Group.Hom
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Range
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book000

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.

private abbrev _OaiProj {T : Sort _} (_ : T) := T



-- >>> OAI.AlgebraicGeometry.Resolution.Graded.Cox.Ampleness
section
/-!
# Ampleness through a combinatorial modification

The active monoids of an ample frame simultaneously contain a translated
dilation of any finite set of characters. This implies that their lattices
have full rank (`Frame.Ample.fullRank`). Negative multiples of the coordinate
axes provide ampleness initially (`Frame.Anchored.ample`).

Ray subdivision preserves ampleness (`Frame.Ample.subdivide`). When the
active characters generate the whole lattice, ampleness yields monomials
of a common negative degree at every test (`Frame.Ample.hasAmpleDegree`).
-/

namespace OAI.AlgebraicGeometry.Resolution.Graded.Cox

private lemma pos_bound {I : Type*} [Finite I] (f : I → ℤ) :
    ∃ M : ℤ, 0 < M ∧ ∀ i, f i ≤ M := by
  obtain ⟨m, hm⟩ := Finite.bddAbove_range f
  exact ⟨max 1 m, by omega, fun i => (hm (Set.mem_range_self i)).trans (le_max_right ..)⟩

private lemma zsmul_mem_of_nonneg {A : Type*} [AddCommGroup A] {S : AddSubmonoid A}
    {a : A} {n : ℤ} (ha : a ∈ S) (hn : 0 ≤ n) : n • a ∈ S := by
  rw [← Int.toNat_of_nonneg hn, natCast_zsmul]
  exact S.nsmul_mem ha _

variable {X J Γ T : Type*} [Fintype T] [AddCommGroup Γ]

namespace Frame

variable (F : Frame X J Γ T) (v : X → J → Γ)

/-- Monoid of active characters. -/
private noncomputable def effective (x : X) : AddSubmonoid (T → ℤ) :=
  AddSubmonoid.closure (F.character '' F.active v x)

private lemma character_effective {x : X} {i : J ⊕ T} (hi : i ∈ F.active v x) :
    F.character i ∈ F.effective v x :=
  AddSubmonoid.subset_closure (Set.mem_image_of_mem _ hi)

private lemma effective_le_lattice (x : X) :
    F.effective v x ≤ (F.activeLattice v x).toAddSubmonoid :=
  AddSubgroup.le_closure_toAddSubmonoid _

/-- Absorb a configuration of characters into the active monoids around a common
strictly negative degree, allowing a common denominator. -/
private def Absorbs (A : Set (T → ℤ)) : Prop :=
  ∃ (θ : T → ℤ) (n : ℤ), (∀ t, θ t < 0) ∧ 0 < n ∧
    ∀ x : X, ∀ a ∈ A, θ - n • a ∈ F.effective v x

/-- Any finite list of characters can be simultaneously absorbed: there exist a
strictly negative degree θ and a positive integer n such that θ − n • a is a
nonnegative integer combination of active characters at every x, for each a on the list. -/
def Ample : Prop :=
  ∀ A, A.Finite → F.Absorbs v A

variable {F v}

lemma Ample.fullRank (h : F.Ample v) : F.FullRank v := by
  intro x a
  obtain ⟨θ, n, -, hn, he⟩ := h {0, a} ((Set.finite_singleton a).insert 0)
  refine ⟨n, hn, ?_⟩
  have h₀ := F.effective_le_lattice v x (he x 0 (by simp))
  have h₁ := F.effective_le_lattice v x (he x a (by simp))
  simpa using (F.activeLattice v x).sub_mem h₀ h₁

lemma Anchored.ample (h : F.Anchored v) : F.Ample v := by
  obtain ⟨m, hm, he⟩ := h
  intro A hA
  have : Finite A := hA
  obtain ⟨M, hM, hb⟩ := pos_bound fun p : A × T => -p.1.val p.2
  let c : T → ℤ := fun _ => M
  refine ⟨(-m) • c, m, fun _ => mul_neg_of_neg_of_pos (neg_lt_zero.mpr hm) hM, hm, ?_⟩
  intro x a ha
  have eq : (-m) • c - m • a = dot (c + a) ((-m) • unit) := by
    rw [dot_smul, dot_units, smul_add, neg_smul m a, sub_eq_add_neg]
  rw [eq]
  refine (F.effective v x).sum_mem fun t _ => zsmul_mem_of_nonneg ?_ ?_
  · obtain ⟨j, hj, hj'⟩ := he x t
    rw [Pi.smul_apply, ← hj]
    exact F.character_effective v (F.inl_mem_active.mpr hj')
  · exact neg_le_iff_add_nonneg.mp (hb (⟨a, ha⟩, t))

end Frame

/-!
## Preservation by a step

We lift old characters along the graph of height zero. The active monoids lift into
the new active monoids.

First treat a configuration in the halfspace of nonpositive height. For each possible
choice of a new active character of positive height, retract the configuration
to the graph by shifting each character in that direction. Apply old
ampleness to all the retracted configurations at once (clearing denominators
uniformly). Then the retracted
characters are absorbed, so the original characters are absorbed too.

Finally a general finite configuration can be moved into that halfspace by
adding a large multiple of the new auxiliary unit vector. After absorption we translate
the common degree back; it remains strictly negative.
-/

namespace Ray

variable (R : Ray T)

/-- Lift a character along the graph, scaled by q. -/
private def graphLift : (T → ℤ) →+ (Option T → ℤ) :=
  AddMonoidHom.mk' (fun a t => Option.elim t (dot a R.direction) (R.denominator • a)) (fun a b => by
    funext t
    rw [add_dot, smul_add]
    cases t <;> rfl)

private lemma proj_graphLift (a : T → ℤ) : proj (R.graphLift a) = R.denominator • a := rfl

private lemma height_graphLift (a : T → ℤ) : R.height (R.graphLift a) = 0 := by
  rw [height_apply, proj_graphLift, smul_dot]
  exact sub_self _

private lemma graphLift_neg (a : T → ℤ) (ha : ∀ t, a t < 0) :
    ∀ t, R.graphLift a t < 0 := by
  rintro (_ | t)
  · change dot a R.direction < 0
    obtain ⟨t, ht⟩ := Function.ne_iff.mp R.direction_ne_zero
    exact Finset.sum_neg' (fun i _ => mul_nonpos_of_nonpos_of_nonneg (ha i).le
      (R.direction_nonneg i))
      ⟨t, Finset.mem_univ _, mul_neg_of_neg_of_pos (ha t) ((R.direction_nonneg t).lt_of_ne' ht)⟩
  · exact mul_neg_of_pos_of_neg R.denominator_pos (ha t)

/-- Every character on the graph, multiplied by q, is a lift. -/
private lemma graphLift_proj (a : Option T → ℤ) (ha : R.height a = 0) :
    R.graphLift (proj a) = R.denominator • a := by
  apply R.eq_of_proj_height
  · rw [proj_graphLift, map_zsmul]
  · rw [height_graphLift, map_zsmul, ha, smul_zero]

end Ray

variable {R : Ray T} {F : Frame X J Γ T} {G : Frame X J Γ (Option T)}
  {v : X → J → Γ}

namespace Subdivision

private lemma graphLift_character (hs : Subdivision F v R G) (i : J ⊕ T) :
    R.graphLift (F.character i) = R.denominator • G.character (embedIndex i) +
      R.remainder F i • unit none := by
  apply R.eq_of_proj_height
  · rw [R.proj_graphLift, map_add, map_zsmul, map_zsmul, proj_unit_none,
      smul_zero, add_zero, hs.proj_character]
  · rw [R.height_graphLift, map_add, map_zsmul, map_zsmul, hs.height_character, R.height_unit_none]
    simp [mul_comm]

private lemma graphLift_effective (hs : Subdivision F v R G) (x : X) {a : T → ℤ}
    (ha : a ∈ F.effective v x) : R.graphLift a ∈ G.effective v x := by
  suffices F.effective v x ≤ (G.effective v x).comap R.graphLift from this ha
  apply AddSubmonoid.closure_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  change R.graphLift _ ∈ G.effective v x
  rw [hs.graphLift_character]
  refine (G.effective v x).add_mem ?_ ?_
  · exact zsmul_mem_of_nonneg (G.character_effective v (hs.embed_mem_active x i hi)) R.denominator_pos.le
  · rcases (R.remainder_nonneg F i).eq_or_lt with hi' | hi'
    · rw [← hi', zero_smul]
      exact (G.effective v x).zero_mem
    · exact zsmul_mem_of_nonneg (G.character_effective v (hs.star_mem_active x i hi hi')) hi'.le

/-- Retract `a` to the graph along an active character `i` with positive remainder.
The positive integer `d` is divisible by the height of `i`. -/
private lemma retract (v : X → J → Γ) (a : Option T → ℤ) (ha : R.height a ≤ 0)
    (i : J ⊕ Option T) (hi : 0 < R.height (G.character i))
    (d : ℤ) (hd : 0 < d) (hdvd : R.height (G.character i) ∣ d) :
    ∃ b : T → ℤ, ∀ x, i ∈ G.active v x →
      R.graphLift b - (R.denominator * d) • a ∈ G.effective v x := by
  obtain ⟨e, he⟩ := hdvd
  let w := e * -R.height a
  have hw : 0 ≤ w := by
    rw [he] at hd
    exact mul_nonneg ((mul_pos_iff_of_pos_left hi).mp hd).le (neg_nonneg.mpr ha)
  have hgraph : R.height (d • a + w • G.character i) = 0 := by
    rw [map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, mul_comm w]
    dsimp only [w]
    rw [← mul_assoc _ e, ← he, mul_neg, add_neg_cancel]
  refine ⟨proj (d • a + w • G.character i), fun x hx => ?_⟩
  rw [R.graphLift_proj _ hgraph, smul_add, mul_smul R.denominator d, add_sub_cancel_left]
  exact zsmul_mem_of_nonneg (zsmul_mem_of_nonneg
    (G.character_effective v hx) hw) R.denominator_pos.le

private lemma absorbs_of_nonpos [Fintype J] (hs : Subdivision F v R G) (h : F.Ample v)
    (A : Set (Option T → ℤ)) (hA : A.Finite) (ha : ∀ a ∈ A, R.height a ≤ 0) :
    G.Absorbs v A := by
  classical
  have : Finite A := hA
  let I := {i // 0 < R.height (G.character i)}
  let d := ∏ i : I, R.height (G.character i.val)
  have hd : 0 < d := Finset.prod_pos (fun i _ => i.property)
  -- Choose old characters for each pair of new character and hit.
  choose b hb using fun p : A × I =>
    retract v _ (ha _ p.1.property) _ p.2.property d hd
      (Finset.dvd_prod_of_mem (fun i : I => R.height (G.character i.val)) (Finset.mem_univ p.2))
  obtain ⟨θ, n, hθ, hn, he⟩ := h _ (Set.finite_range b)
  refine ⟨R.graphLift θ, n * (R.denominator * d), R.graphLift_neg _ hθ,
    mul_pos hn (mul_pos R.denominator_pos hd), ?_⟩
  intro x a hax
  obtain ⟨j, hj, hjx⟩ := hs.exists_active_pos_remainder x
  let p : A × I := (⟨a, hax⟩, ⟨embedIndex j, (hs.height_character j).symm ▸ hj⟩)
  have h₁ := hs.graphLift_effective x (he x _ (Set.mem_range_self p))
  have h₂ := zsmul_mem_of_nonneg (hb p x hjx) hn.le
  rw [map_sub, map_zsmul] at h₁
  rw [smul_sub] at h₂
  rw [mul_smul]
  simpa only [sub_add_sub_cancel] using (G.effective v x).add_mem h₁ h₂

end Subdivision

namespace Frame

lemma Ample.subdivide [Fintype J] (h : F.Ample v) (hs : Subdivision F v R G) :
    G.Ample v := by
  intro A hA
  have : Finite A := hA
  obtain ⟨M, hM, hb⟩ := pos_bound fun a : A => R.height a
  let e := M • unit (none : Option T)
  have hnonpos : ∀ b ∈ ((e + ·) '' A), R.height b ≤ 0 := by
    rintro _ ⟨a, ha, rfl⟩
    rw [map_add, map_zsmul, R.height_unit_none, smul_eq_mul, mul_neg]
    exact neg_add_nonpos_iff.mpr ((hb ⟨a, ha⟩).trans
      (le_mul_of_one_le_right hM.le (Int.add_one_le_iff.mpr R.denominator_pos)))
  obtain ⟨θ, n, hθ, hn, he⟩ := hs.absorbs_of_nonpos h _ (hA.image _) hnonpos
  refine ⟨θ - n • e, n, fun t => sub_neg.mpr ?_, hn, ?_⟩
  · exact (hθ t).trans_le (mul_nonneg hn.le (mul_nonneg hM.le (unit_nonneg none t)))
  · intro x a ha
    rw [sub_sub, ← smul_add]
    exact he x _ ⟨a, ha, rfl⟩

/-!
## Monomials of a common ample degree

For each active set, use integral generation to lift the basis characters. Choose a
nonnegative monomial large enough on the active set to cover negatives in
all compensating shifts. Apply ampleness to the list of all their degrees.
-/

variable [Fintype J]

private lemma lift_of_effective {x : X} {a : T → ℤ} (ha : a ∈ F.effective v x) :
    ∃ b : J ⊕ T → ℤ, 0 ≤ b ∧ (∀ i, i ∉ F.active v x → b i = 0) ∧ dot b F.character = a := by
  induction ha using AddSubmonoid.closure_induction with
  | mem a ha =>
    obtain ⟨j, hj, rfl⟩ := ha
    exact ⟨unit j, unit_nonneg j, fun _ hi => unit_of_ne (ne_of_mem_of_not_mem hj hi).symm,
      unit_dot ..⟩
  | zero => exact ⟨0, le_rfl, fun _ _ => rfl, zero_dot _⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨b, hb, hb', rfl⟩ := ih₁
    obtain ⟨c, hc, hc', rfl⟩ := ih₂
    refine ⟨b + c, add_nonneg hb hc, fun i hi => ?_, add_dot ..⟩
    simp [hb' i hi, hc' i hi]

private lemma lift_of_lattice {x : X} {a : T → ℤ} (ha : a ∈ F.activeLattice v x) :
    ∃ b : J ⊕ T → ℤ, (∀ i, i ∉ F.active v x → b i = 0) ∧ dot b F.character = a := by
  induction ha using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨j, hj, rfl⟩ := ha
    exact ⟨unit j, fun _ hi => unit_of_ne (ne_of_mem_of_not_mem hj hi).symm, unit_dot ..⟩
  | zero => exact ⟨0, fun _ _ => rfl, zero_dot _⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨b, hb, rfl⟩ := ih₁
    obtain ⟨c, hc, rfl⟩ := ih₂
    refine ⟨b + c, fun i hi => ?_, add_dot ..⟩
    simp [hb i hi, hc i hi]
  | neg _ _ ih =>
    obtain ⟨b, hb, rfl⟩ := ih
    exact ⟨-b, fun i hi => by simp [hb i hi], map_neg (dotHom _) _⟩

/-- One character per active set. Any degree absorbing it admits an ample monomial there. -/
private lemma GeneratesLattice.exists_reserve (hf : F.GeneratesLattice v) (x : X) :
    ∃ a : T → ℤ, ∀ y, F.active v y = F.active v x →
      ∀ (θ : T → ℤ) (n : ℤ), 0 < n → θ - n • a ∈ F.effective v y →
        Nonempty (F.AmpleMonomial v y θ) := by
  classical
  -- Choose lifts of basis characters at x. Choose a reserve exponent c for all shifts.
  choose l hl hdeg using fun t =>
    lift_of_lattice (show unit t ∈ F.activeLattice v x from hf x ▸ AddSubgroup.mem_top _)
  obtain ⟨M, hM, hb⟩ := pos_bound fun p : (J ⊕ T) × (J ⊕ T) => dot (F.character p.1) l p.2
  let c := fun i => if i ∈ F.active v x then M else 0
  have hc : 0 ≤ c := by
    intro i
    dsimp only [c]
    split
    · exact hM.le
    · exact le_rfl
  have hc' (i) : dot (F.character i) l ≤ c := by
    intro j
    dsimp only [c]
    split
    · exact hb (i, j)
    · rename_i hj
      rw [dot_apply, show (fun t => l t j) = 0 from funext fun t => hl t j hj, dot_zero]
  refine ⟨dot c F.character, ?_⟩
  -- Assumed absorption of this character lets us add n copies of the reserve to the pivot.
  intro y hy θ n hn he
  obtain ⟨b, hb₀, hb', hbdeg⟩ := lift_of_effective he
  have hle : c ≤ b + n • c := fun i =>
    (le_mul_of_one_le_left (hc i) (Int.add_one_le_iff.mpr hn)).trans
      (le_add_of_nonneg_left (hb₀ i))
  refine ⟨{
    pivot := b + n • c
    lift := l
    pivot_nonneg := hc.trans hle
    pivot_supported := fun i hi => by simp [hb' i hi, c, ← hy, hi]
    pivot_degree := by rw [add_dot, hbdeg, smul_dot, sub_add_cancel]
    lift_supported := by rw [hy]; exact hl
    lift_degree := hdeg
    shifted_nonneg := fun i => ?_
  }⟩
  rw [← add_sub_assoc, sub_nonneg]
  exact (hc' i).trans (hle.trans (le_add_of_nonneg_right (unit_nonneg _)))

/-- If every character lattice is generated integrally, ampleness gives a common
strictly negative degree with active monomials at all tests. -/
lemma Ample.hasAmpleDegree (h : F.Ample v) (hf : F.GeneratesLattice v) : F.HasAmpleDegree v := by
  -- Only need one character per active set.
  choose rep hrep using fun S : Set.range (F.active v) => S.property
  choose a ha using fun S => hf.exists_reserve (rep S)
  obtain ⟨θ, n, hθ, hn, he⟩ := h _ (Set.finite_range a)
  refine ⟨θ, hθ, fun x => ?_⟩
  let S : Set.range (F.active v) := ⟨_, x, rfl⟩
  exact ha S x (hrep S).symm θ n hn (he x _ (Set.mem_range_self S))

end Frame

end OAI.AlgebraicGeometry.Resolution.Graded.Cox
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.Cox.Ampleness


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.Cox.LatticeIndex
section
/-!
# Decreasing the active lattice index

Assume the active characters span at each test up to finite index, and the
worst such index is greater than one. We choose a ray such that stepping
strictly decreases

```
  (worst index, number of distinct active sets with worst index)
```

lexicographically. At one test realizing the worst index, take a nonzero
character of the finite quotient into `ZMod q`; writing it as pairing
against `r ∈ [0,q)^T` gives the ray `r/q`. The active variables there have
zero remainder, forcing the step to be non-idle (new auxiliary inactive).

The key lemma `Subdivision.index_comparison` applies pointwise for any small ray:
the index does not increase, and equality implies the step is idle there.
Geometrically, on a non-idle step the old active lattice lifts into the
hyperplane `height = 0`, and we gain a generator at positive height `height < q`.
One sees the strict index drop directly by injecting quotient sets.

On an idle step the active set simply gains the new auxiliary. Thus across
all tests where the worst index persists, the new active set is determined
by the old one; and this old one cannot be the worst set we chose to start.
This gives strict descent even if the worst index has not changed.
-/

namespace OAI.AlgebraicGeometry.Resolution.Graded.Cox

variable {X J Γ T : Type*} [AddCommGroup Γ] [Fintype T]

namespace Frame

section

variable (F : Frame X J Γ T) (v : X → J → Γ)

private noncomputable def index (x : X) : ℕ := (F.activeLattice v x).index

private noncomputable def maxIndex : ℕ := ⨆ x, F.index v x

private def worst : Set (Set (J ⊕ T)) :=
  F.active v '' {x | F.index v x = F.maxIndex v}

/-- Lexicographic measure: worst index and number of active sets attaining it. -/
noncomputable def indexPair : ℕ ×ₗ ℕ :=
  toLex (F.maxIndex v, (F.worst v).ncard)

private lemma bounded_index [Fintype J] : BddAbove (Set.range (F.index v)) := by
  let f (s : Set (J ⊕ T)) := (AddSubgroup.closure (F.character '' s)).index
  exact (Set.finite_range f).bddAbove.mono (Set.range_comp_subset_range (F.active v) f)

private lemma le_maxIndex [Fintype J] (x : X) : F.index v x ≤ F.maxIndex v :=
  le_ciSup (F.bounded_index v) x

end

variable {F : Frame X J Γ T} {v : X → J → Γ}

private lemma FullRank.finite (hs : F.FullRank v) (x : X) :
    Finite ((T → ℤ) ⧸ F.activeLattice v x) := by
  apply AddCommGroup.finite_of_fg_isAddTorsion
  intro z
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  obtain ⟨n, hn, h⟩ := hs x a
  refine isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨n, hn.ne', ?_⟩
  rw [← map_zsmul]
  exact (QuotientAddGroup.eq_zero_iff _).mpr h

private lemma FullRank.exists_worst [Fintype J] (hs : F.FullRank v) (hne : ¬ F.GeneratesLattice v) :
    ∃ x, F.index v x = F.maxIndex v ∧ 1 < F.index v x := by
  obtain ⟨y, hy⟩ := not_forall.mp hne
  have := hs.finite y
  have hpos : 0 < F.index v y := Nat.card_pos
  have hne' : F.index v y ≠ 1 := mt AddSubgroup.index_eq_one.mp hy
  have hm : 1 < F.maxIndex v := lt_of_lt_of_le (by omega) (F.le_maxIndex v y)
  obtain ⟨x, hx⟩ : F.maxIndex v ∈ Set.range (F.index v) :=
    Nat.sSup_mem ⟨_, y, rfl⟩ (F.bounded_index v)
  exact ⟨x, hx, hx.symm ▸ hm⟩

/-- Project to a cyclic factor. Compare the multiplicative argument in
`Mathlib/GroupTheory/FiniteAbelian/Duality.lean`
(copyright 2024 Michael Stoll; author: Michael Stoll; Apache-2.0). -/
private lemma cyclic_character {A : Type*} [AddCommGroup A] [Finite A]
    {a : A} (ha : a ≠ 0) :
    ∃ q : ℕ, 0 < q ∧ ∃ f : A →+ ZMod q, f a ≠ 0 := by
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  let iso := e.trans (DirectSum.addEquivProd _)
  have : ∃ i, iso a i ≠ 0 := by
    by_contra! h
    apply ha
    apply iso.injective
    rw [map_zero]
    exact funext h
  obtain ⟨i, hi⟩ := this
  let proj := Pi.evalAddMonoidHom (fun j => ZMod (n j)) i
  exact ⟨n i, zero_lt_one.trans (hn i), proj.comp iso.toAddMonoidHom, hi⟩

private lemma FullRank.exists_ray (hs : F.FullRank v) {x : X} (hx : 1 < F.index v x) :
    ∃ R : Ray T, R.InUnitBox ∧ ∀ i ∈ F.active v x, R.remainder F i = 0 := by
  have := hs.finite x
  have : Nontrivial ((T → ℤ) ⧸ F.activeLattice v x) :=
    Finite.one_lt_card_iff_nontrivial.mp hx
  obtain ⟨z, hz⟩ := exists_ne (0 : (T → ℤ) ⧸ F.activeLattice v x)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  obtain ⟨q, hq, f, hf⟩ := cyclic_character hz
  have : NeZero q := ⟨hq.ne'⟩
  let g := f.comp (QuotientAddGroup.mk' _)
  let r : T → ℤ := fun t => (g (unit t)).val
  have hr (b : T → ℤ) : ((dot b r : ℤ) : ZMod q) = g b := by
    calc
      _ = dot b (fun t => (r t : ZMod q)) := map_dot (Int.castAddHom _) b r
      _ = dot b (fun t => g (unit t)) := by simp [r]
      _ = g b := by rw [← map_dot, dot_units]
  have hrne : r ≠ 0 := by
    intro h
    apply hf
    change g a = 0
    rw [← hr, h, dot_zero, Int.cast_zero]
  let R : Ray T :=
    { denominator := q
      direction := r
      denominator_pos := Int.natCast_pos.mpr hq
      direction_nonneg := fun _ => Int.natCast_nonneg _
      direction_ne_zero := hrne }
  have hsmall : R.InUnitBox := fun _ => Int.ofNat_lt.mpr (ZMod.val_lt _)
  refine ⟨R, hsmall, fun i hi => ?_⟩
  rw [R.remainder_eq hsmall]
  apply Int.emod_eq_zero_of_dvd
  change (q : ℤ) ∣ dot (F.character i) r
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hr]
  have hzero : QuotientAddGroup.mk' (F.activeLattice v x) (F.character i) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (F.character_mem_activeLattice v hi)
  simp only [g, AddMonoidHom.comp_apply, hzero, map_zero]

end Frame

variable {F : Frame X J Γ T} {v : X → J → Γ} {R : Ray T}
    {G : Frame X J Γ (Option T)}

namespace Subdivision

variable {x : X}

/-- An old lattice vector lifts to a new lattice vector. On a non-idle step
we may take the lift at height zero. -/
private lemma lift_lattice (h : Subdivision F v R G) {c : T → ℤ} (hc : c ∈ F.activeLattice v x) :
    ∃ b ∈ G.activeLattice v x, proj b = c ∧
      (Sum.inr none ∉ G.active v x → R.height b = 0) := by
  induction hc using AddSubgroup.closure_induction with
  | mem c hc =>
    obtain ⟨i, hi, rfl⟩ := hc
    refine ⟨_, G.character_mem_activeLattice v (h.embed_mem_active _ _ hi),
      h.proj_character i, fun hni => ?_⟩
    rw [h.height_character]
    exact le_antisymm (le_of_not_gt (mt (h.star_mem_active _ _ hi) hni)) (R.remainder_nonneg F i)
  | zero => exact ⟨0, zero_mem _, map_zero _, fun _ => map_zero _⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨b, hb, rfl, ib⟩ := ih
    obtain ⟨d, hd, rfl, jd⟩ := jh
    exact ⟨b + d, add_mem hb hd, map_add _ _ _, fun hn => by
      rw [map_add, ib hn, jd hn, add_zero]⟩
  | neg _ _ ih =>
    obtain ⟨b, hb, rfl, ib⟩ := ih
    exact ⟨-b, neg_mem hb, map_neg _ _, fun hn => by rw [map_neg, ib hn, neg_zero]⟩

/-- A short lift is itself in the lattice. If it has nonzero height, the
step must be idle here. -/
private lemma short (h : Subdivision F v R G) {a : Option T → ℤ}
    (ha : proj a ∈ F.activeLattice v x) (hshort : |R.height a| < R.denominator) :
    a ∈ G.activeLattice v x ∧ (R.height a ≠ 0 → Sum.inr none ∈ G.active v x) := by
  obtain ⟨b, hb, heq, hδ⟩ := h.lift_lattice ha
  by_cases hs : Sum.inr none ∈ G.active v x
  · -- adjust the lift by the active auxiliary
    refine ⟨?_, fun _ => hs⟩
    have he : a = b + (a none - b none) • unit none := by
      funext i
      cases i with
      | none => simp [unit_self]
      | some t =>
        rw [Pi.add_apply, Pi.smul_apply, unit_of_ne (by simp), smul_zero, add_zero]
        exact congrFun heq.symm t
    rw [he]
    exact add_mem hb ((G.activeLattice v x).zsmul_mem (G.character_mem_activeLattice v hs) _)
  · -- difference in heights is divisible by q but small
    have hdvd : R.denominator ∣ R.height a := by
      refine ⟨b none - a none, ?_⟩
      have hb' := hδ hs
      rw [R.height_apply, heq, sub_eq_zero] at hb'
      rw [R.height_apply, hb', mul_sub]
    have hz := Int.eq_zero_of_abs_lt_dvd hdvd hshort
    have he := R.eq_of_proj_height heq ((hδ hs).trans hz.symm)
    exact ⟨he ▸ hb, fun hn => (hn hz).elim⟩

/-- Normalize a representative modulo a lattice vector of positive height. -/
private lemma normalized {b : Option T → ℤ} (hb : b ∈ G.activeLattice v x)
    (hpos : 0 < R.height b) (z : (Option T → ℤ) ⧸ G.activeLattice v x) :
    ∃ a, QuotientAddGroup.mk' _ a = z ∧ 0 ≤ R.height a ∧ R.height a < R.height b := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  refine ⟨a - (R.height a / R.height b) • b, ?_, ?_⟩
  · have : QuotientAddGroup.mk' (G.activeLattice v x) b = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr hb
    rw [map_sub, map_zsmul, this, smul_zero, sub_zero]
  · rw [map_sub, map_zsmul, smul_eq_mul, mul_comm, ← Int.emod_def]
    exact ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩

private lemma index_comparison (h : Subdivision F v R G) (hs : F.FullRank v)
    (hsmall : R.InUnitBox) (x : X) :
    G.index v x ≤ F.index v x ∧
    (G.index v x = F.index v x → Sum.inr none ∈ G.active v x) := by
  obtain ⟨i, hi, ha⟩ := h.exists_active_pos_remainder x
  let b := G.character (embedIndex i)
  have hb := G.character_mem_activeLattice v ha
  have hp : 0 < R.height b := (h.height_character i).symm ▸ hi
  have hq : R.height b < R.denominator := (h.height_character i).symm ▸ R.remainder_lt hsmall F i
  choose rep class_rep nonneg lt using normalized hb hp
  let f := fun z => QuotientAddGroup.mk' (F.activeLattice v x) (proj (rep z))
  -- Project chosen short representatives. If their projections agree
  -- modulo the old lattice, their difference is in the new lattice.
  have hinj : Function.Injective f := by
    intro z w heq
    have hmem : proj (rep z - rep w) ∈ F.activeLattice v x := by
      rw [map_sub]
      exact QuotientAddGroup.eq_iff_sub_mem.mp heq
    have hlt : |R.height (rep z - rep w)| < R.denominator := by
      rw [map_sub]
      refine lt_trans (abs_sub_lt_iff.mpr ⟨?_, ?_⟩) hq
      · exact (sub_le_self _ (nonneg w)).trans_lt (lt z)
      · exact (sub_le_self _ (nonneg z)).trans_lt (lt w)
    rw [← class_rep z, ← class_rep w]
    exact QuotientAddGroup.eq_iff_sub_mem.mpr (h.short hmem hlt).1
  have := hs.finite x
  refine ⟨Nat.card_le_card_of_injective f hinj, fun he => ?_⟩
  -- Equality forces a normalized representative to hit the projection
  -- of b; their difference has short, strictly positive height.
  obtain ⟨z, hz⟩ := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hinj, he⟩).surjective
    (QuotientAddGroup.mk' _ (proj b))
  have hm : proj (b - rep z) ∈ F.activeLattice v x := by
    rw [map_sub]
    exact QuotientAddGroup.eq_iff_sub_mem.mp hz.symm
  have hp : 0 < R.height (b - rep z) := by rw [map_sub]; exact sub_pos.mpr (lt z)
  apply (h.short hm ?_).2 hp.ne'
  rw [abs_of_pos hp, map_sub]
  exact (sub_le_self _ (nonneg z)).trans_lt hq

private lemma active_eq (h : Subdivision F v R G)
    (hstar : Sum.inr none ∈ G.active v x) :
    G.active v x = insert (Sum.inr none) (embedIndex '' F.active v x) := by
  apply Set.Subset.antisymm
  · have hmem (i : J ⊕ T) (hi : embedIndex i ∈ G.active v x) :
        embedIndex i ∈ insert (Sum.inr none) (embedIndex '' F.active v x) :=
      Or.inr ⟨i, h.active_of_star_mem_active x hstar i hi, rfl⟩
    rintro (j | (_ | t))
    · exact hmem (.inl j)
    · exact fun _ => Or.inl rfl
    · exact hmem (.inr t)
  · rintro _ (rfl | ⟨i, hi, rfl⟩)
    · exact hstar
    · exact h.embed_mem_active _ _ hi

private lemma indexPair_lt [Fintype J] (h : Subdivision F v R G) (hs : F.FullRank v)
    (hsmall : R.InUnitBox) (hx : F.index v x = F.maxIndex v)
    (hzero : ∀ i ∈ F.active v x, R.remainder F i = 0) :
    G.indexPair v < F.indexPair v := by
  have cmp := h.index_comparison hs hsmall
  have hle : G.maxIndex v ≤ F.maxIndex v :=
    ciSup_le' fun y => (cmp y).1.trans (F.le_maxIndex v y)
  rw [Prod.Lex.lt_iff]
  obtain hlt | heq := hle.lt_or_eq
  · exact .inl hlt
  refine Or.inr ⟨heq, ?_⟩
  change (G.worst v).ncard < (F.worst v).ncard
  let s := F.worst v \ {F.active v x}
  let adjoinStar (a : Set (J ⊕ T)) := insert (Sum.inr none) (embedIndex '' a)
  have hsub : G.worst v ⊆ adjoinStar '' s := by
    rintro _ ⟨y, hy, rfl⟩
    change G.index v y = G.maxIndex v at hy
    have hg := hy.trans heq
    have hi : G.index v y = F.index v y :=
      le_antisymm (cmp y).1 ((F.le_maxIndex v y).trans hg.ge)
    have hstar := (cmp y).2 hi
    have hw : F.active v y ∈ F.worst v := ⟨y, hi.symm.trans hg, rfl⟩
    refine ⟨_, ⟨hw, ?_⟩, (h.active_eq hstar).symm⟩
    change F.active v y ≠ F.active v x
    intro ha
    obtain ⟨i, hp, hmem⟩ := h.exists_active_pos_remainder y
    exact hp.ne' (hzero i (ha ▸ h.active_of_star_mem_active y hstar i hmem))
  have hw : F.active v x ∈ F.worst v := ⟨x, hx, rfl⟩
  calc
    _ ≤ (adjoinStar '' s).ncard := Set.ncard_le_ncard hsub
    _ ≤ s.ncard := Set.ncard_image_le
    _ < _ := Nat.lt_of_succ_le (Set.ncard_sdiff_singleton_add_one hw).le

end Subdivision

/-- Until active characters generate the whole lattice, one can decrease the
measure using some ray. -/
theorem Frame.FullRank.exists_ray_decreasing_indexPair [Fintype J]
    (hs : F.FullRank v) (hne : ¬ F.GeneratesLattice v) :
    ∃ R : Ray T, ∀ G, Subdivision F v R G → G.indexPair v < F.indexPair v := by
  obtain ⟨x, hx, hx'⟩ := hs.exists_worst hne
  obtain ⟨R, hsmall, hzero⟩ := hs.exists_ray hx'
  exact ⟨R, fun _ h => h.indexPair_lt hs hsmall hx hzero⟩

end OAI.AlgebraicGeometry.Resolution.Graded.Cox
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.Cox.LatticeIndex


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.Cox.Subdivision
section
/-!
# Constructing a subdivision along a ray

For a ray `r/q`, extend each degree `cⱼ` by the coordinate `⌊cⱼ · r / q⌋`.
Replacing the radii `τ` by `(τ - r s, q s)` decreases each weight by `s` times
the remainder of the corresponding pairing. At each test take the largest `s` for
which the weights still bound the given values.

Existing active variables remain active, and some variable with positive remainder
is active. If such a variable was already active then `s = 0` and the active set
gains precisely the new auxiliary index.

`Subdivision.refinesComparisons` preserves componentwise bounds and `Frame.exists_ray_of_degree_neg`
reduces the number of conflicting pairs when a bound is still missing.
-/

namespace OAI.AlgebraicGeometry.Resolution.Graded.Cox

variable {X J Γ T : Type*}

namespace Ray

section

variable (R : Ray T) [Fintype T]

/-- Additional degree coordinate: round down after pairing with the ray. -/
private def lift (a : T → ℤ) (o : Option T) : ℤ :=
  o.elim (dot a R.direction / R.denominator) a

private lemma height_lift (a : T → ℤ) :
    R.height (R.lift a) = dot a R.direction % R.denominator := by
  rw [height_apply]
  change dot a R.direction - R.denominator * (dot a R.direction / R.denominator) = _
  exact (Int.emod_def ..).symm

private lemma lift_zero : R.lift 0 = 0 := by
  ext (_ | t)
  · simp [lift, zero_dot]
  · rfl

private lemma lift_nonpos {a : T → ℤ} (ha : a ≤ 0) : R.lift a ≤ 0 := by
  rintro (_ | t)
  · change dot a R.direction / R.denominator ≤ 0
    apply Int.ediv_le_of_le_mul R.denominator_pos
    rw [zero_mul, dot_comm, ← dot_zero R.direction]
    exact dot_mono R.direction_nonneg ha
  · exact ha t

variable [AddCommGroup Γ]

/-- Change in radii at distance parameter `s`. -/
private def radii (radius : T → Γ) (s : Γ) (o : Option T) : Γ :=
  o.elim (R.denominator • s) fun t => radius t - R.direction t • s

private lemma dot_radii (a : Option T → ℤ) (radius : T → Γ) (s : Γ) :
    dot a (R.radii radius s) = dot (proj a) radius - R.height a • s := by
  rw [height_apply, sub_smul, sub_sub_eq_add_sub, add_comm, add_sub_assoc,
    mul_comm R.denominator, mul_smul]
  simp only [dot, Fintype.sum_option, radii, Option.elim_none, Option.elim_some, proj_apply,
    smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, smul_assoc]

end

variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Increase a parameter until a positive-rate constraint is tight. -/
private lemma exists_tight [Module ℚ Γ] {I : Type*} [Finite I]
    (b v : I → Γ) (r : I → ℤ) (hb : v ≤ b) (hr : 0 ≤ r) (hp : ∃ i, 0 < r i) :
    ∃ s : Γ, 0 ≤ s ∧ (∀ i, v i ≤ b i - r i • s) ∧ ∃ i, 0 < r i ∧ v i = b i - r i • s := by
  let cost (i : I) := (r i : ℚ)⁻¹ • (b i - v i)
  obtain ⟨i, hi : 0 < r i, h⟩ :=
    Set.exists_min_image {i | 0 < r i} cost (Set.toFinite _) hp
  have eq (j : I) (hj : 0 < r j) : r j • cost j = b j - v j := by
    rw [← Int.cast_smul_eq_zsmul ℚ]
    exact smul_inv_smul₀ (Int.cast_ne_zero.mpr hj.ne') _
  refine ⟨cost i, ?_, ?_, i, hi, ?_⟩
  · apply (zsmul_le_zsmul_iff_right hi).mp
    rw [smul_zero, eq i hi]
    exact sub_nonneg.mpr (hb i)
  · intro j
    rcases (show (0 : ℤ) ≤ r j from hr j).eq_or_lt with h0 | hj
    · simpa [← h0] using hb j
    rw [le_sub_comm, ← eq j hj]
    exact zsmul_le_zsmul_right hj.le (h j hj)
  · rw [eq i hi, sub_sub_cancel]

/-- A rational ray gives a subdivision bounding the same log values. An integral
ray even preserves every coordinate weight. -/
lemma exists_subdivision [Fintype J] [Fintype T] [Module ℚ Γ] (R : Ray T)
    {F : Frame X J Γ T} {v : X → J → Γ} (hb : F.Bounds v) :
    ∃ G : Frame X J Γ (Option T),
      Subdivision F v R G ∧ G.Bounds v ∧ G.Refines F ∧ (R.denominator = 1 →
        G.weight = F.weight) := by
  have : ∃ t, 0 < R.direction t := by
    by_contra! h
    exact R.direction_ne_zero (funext fun t => le_antisymm (h t) (R.direction_nonneg t))
  obtain ⟨t, ht⟩ := this

  let b (x : X) (i : J ⊕ T) := dot (F.character i) (F.radius x)
  let v₀ (x : X) : J ⊕ T → Γ := Sum.elim (v x) 0
  choose s hs bound hpos using fun x => exists_tight (b x) (v₀ x) (R.remainder F)
    (hb.le_dot x) (R.remainder_nonneg F) ⟨.inr t, ht⟩

  -- Candidate frame
  let G : Frame X J Γ (Option T) :=
    ⟨fun j => R.lift (F.degree j), fun x => R.radii (F.radius x) (s x)⟩
  let b' (x : X) (i : J ⊕ T) := b x i - R.remainder F i • s x

  -- Degree calculation
  have hp (i) : proj (G.character (embedIndex i)) = F.character i := by
    cases i with
    | inl j => rfl
    | inr u => exact proj_unit_some u
  have hd (i) : R.height (G.character (embedIndex i)) = R.remainder F i := by
    cases i with
    | inl j => exact R.height_lift (F.degree j)
    | inr u => exact R.height_unit_some u

  -- Comparison of weights
  have weight (x i) : dot (G.character (embedIndex i)) (G.radius x) = b' x i := by
    change dot _ (R.radii _ _) = _
    rw [dot_radii, hp, hd]
  have w (x j) : G.weight x j = b' x (.inl j) := weight x (.inl j)
  have radius (x u) : G.radius x (some u) = b' x (.inr u) :=
    (unit_dot _ _).symm.trans (weight x (.inr u))
  have radius_none (x) : G.radius x none = R.denominator • s x := rfl
  have down (x i) : b' x i ≤ b x i :=
    sub_le_self _ (zsmul_nonneg (hs x) (R.remainder_nonneg F i))

  -- Active sets
  have mem (x i) : embedIndex i ∈ G.active v x ↔ v₀ x i = b' x i := by
    rw [G.mem_active, weight]
    cases i <;> rfl
  have idle (x i) (hi : i ∈ F.active v x) (pos : 0 < R.remainder F i) : s x = 0 := by
    refine le_antisymm ?_ (hs x)
    apply (zsmul_le_zsmul_iff_right pos).mp
    have eq : v₀ x i = b x i := F.mem_active.mp hi
    rw [smul_zero, ← sub_self (b x i), le_sub_comm]
    exact (le_of_eq eq.symm).trans (bound x i)

  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · refine ⟨hp, hd, ?_, ?_, ?_, ?_⟩
    · intro x i hi
      refine (mem x i).mpr (le_antisymm (bound x i) ?_)
      exact (down x i).trans (F.mem_active.mp hi).symm.le
    · intro x
      obtain ⟨i, pos, eq⟩ := hpos x
      exact ⟨i, pos, (mem x i).mpr eq⟩
    · intro x i hi pos
      rw [G.inr_mem_active, radius_none, idle x i hi pos, smul_zero]
    · intro x hx i hi
      rw [G.inr_mem_active, radius_none] at hx
      have hs0 := (smul_eq_zero.mp hx).resolve_left R.denominator_pos.ne'
      refine F.mem_active.mpr ?_
      change v₀ x i = b x i
      rw [(mem x i).mp hi]
      simp [b', hs0]
  · constructor
    · rintro x (_ | u)
      · exact zsmul_nonneg (hs x) R.denominator_pos.le
      · rw [radius]
        exact bound x (.inr u)
    · intro x j
      rw [w]
      exact bound x (.inl j)
  · constructor
    · intro x j
      rw [w]
      exact down x (.inl j)
    · intro x hx
      have h := idle x (.inr t) (F.inr_mem_active.mpr (congrFun hx t)) ht
      change R.radii _ _ = _
      rw [hx, h]
      ext (_ | u) <;> simp [radii]
    · exact fun _ _ h => congrArg R.lift h
    · exact fun _ h => (congrArg R.lift h).trans R.lift_zero
    · exact fun _ h => R.lift_nonpos h
  · intro hq
    ext x j
    have : R.remainder F (.inl j) = 0 := by simp [remainder, hq]
    rw [w]
    dsimp only [b']
    rw [this, zero_smul, sub_zero]
    rfl

end Ray

namespace Subdivision

variable [Fintype T] [AddCommGroup Γ]
  {F : Frame X J Γ T} {v : X → J → Γ}
  {R : Ray T} {G : Frame X J Γ (Option T)}

lemma radius_ne_zero_of_some (h : Subdivision F v R G) {x : X} {t : T}
    (ht : G.radius x (some t) ≠ 0) : F.radius x t ≠ 0 :=
  fun he => ht (h.embed_mem_active x (.inr t) he)

private lemma remainder_zero (h : Subdivision F v R G) {x : X} (hs : G.radius x none ≠ 0)
    {i} (hi : i ∈ F.active v x) : R.remainder F i = 0 :=
  le_antisymm (not_lt.mp fun hp => hs (h.star_mem_active x i hi hp)) (R.remainder_nonneg F i)

variable [Fintype J]

lemma proj_dot (h : Subdivision F v R G) (d : J → ℤ) :
    proj (dot d G.degree) = dot d F.degree := by
  rw [map_dot]
  congr 1
  exact funext fun j => h.proj_character (.inl j)

/-- Clearing the ray denominator expresses the new degree in terms of
the old degrees and their rounding remainders. -/
lemma denominator_mul_degree_none (h : Subdivision F v R G) (d : J → ℤ) :
    R.denominator * dot d G.degree none =
      dot (dot d F.degree) R.direction - dot d (fun j => R.remainder F (.inl j)) := by
  have hremainder : R.height (dot d G.degree) = dot d (fun j => R.remainder F (.inl j)) := by
    rw [map_dot]
    congr 1
    exact funext fun j => h.height_character (.inl j)
  rw [← hremainder, R.height_apply, h.proj_dot, sub_sub_cancel]

/--
Every admissible componentwise comparison persists under subdivision.

* The contribution of old degrees is nonnegative (when this direction occurs).
* Subtracting rounding errors cannot hurt by a full unit, since active
  coordinates round exactly and positive coefficients on inactive coordinates
  total at most one.
-/
private lemma persists (h : Subdivision F v R G) {d : J → ℤ} {x : X}
    (he : F.AdmissibleComparison v x d)
    (hd : ∀ t, F.radius x t ≠ 0 → 0 ≤ dot d F.degree t) :
    ∀ t, G.radius x t ≠ 0 → 0 ≤ dot d G.degree t := by
  intro t ht
  cases t with
  | some t =>
    rw [← proj_apply (dot d G.degree), h.proj_dot]
    exact hd t (h.radius_ne_zero_of_some ht)
  | none =>
    have main : 0 ≤ dot (dot d F.degree) R.direction := by
      refine Finset.sum_nonneg fun t _ => ?_
      by_cases h0 : F.radius x t = 0
      · have : R.direction t = 0 := h.remainder_zero ht (i := .inr t) h0
        rw [this, smul_zero]
      · exact zsmul_nonneg (R.direction_nonneg t) (hd t h0)

    have err : dot d (fun j => R.remainder F (.inl j)) < R.denominator := by
      obtain ⟨j, hj⟩ := he
      refine lt_of_le_of_lt (b := dot (unit j) (fun i => R.remainder F (.inl i))) ?_ ?_
      · refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : v x i = F.weight x i
        · dsimp only
          rw [h.remainder_zero ht (i := .inl i) hi, smul_zero, smul_zero]
        · exact mul_le_mul_of_nonneg_right (hj i hi) (R.remainder_nonneg F _)
      · rw [unit_dot]
        exact Int.emod_lt_of_pos _ R.denominator_pos

    have : -1 < dot d G.degree none := by
      apply (mul_lt_mul_iff_right₀ R.denominator_pos).mp
      rw [mul_neg_one, h.denominator_mul_degree_none]
      omega
    omega

/-- Keep comparison bounds from a previous stage. -/
lemma refinesComparisons [LinearOrder Γ] (h : Subdivision F v R G)
    {T₀ : Type*} [Fintype T₀] {F₀ : Frame X J Γ T₀} {D : Set (J → ℤ)}
    (hb : F.Bounds v) (hr : F.Refines F₀)
    (hu : F.RefinesComparisons F₀ v D) : G.RefinesComparisons F₀ v D := by
  intro x d hd he hwt
  refine h.persists ?_ (hu x d hd he hwt)
  obtain ⟨j, hj⟩ := he
  refine ⟨j, fun i hi => hj i fun hi₀ => hi ?_⟩
  exact le_antisymm (hb.le_weight x i) ((hr.weight_le x i).trans hi₀.symm.le)

end Subdivision

namespace Frame

variable [Fintype J] [AddCommGroup Γ]

/-- Count simultaneous sign conflicts on supports of radii. -/
private def edges (F : Frame X J Γ T) (d : J → ℤ) : Set (T × T) :=
  {p | dot d F.degree p.1 < 0 ∧ 0 < dot d F.degree p.2 ∧
    ∃ x, F.radius x p.1 ≠ 0 ∧ F.radius x p.2 ≠ 0}

/-- Number of pairs of indices occurring in the same radius support on which
the compared degrees have strictly opposite signs. -/
noncomputable def conflictCount (F : Frame X J Γ T) (d : J → ℤ) : ℕ :=
  (edges F d).ncard

variable [Fintype T] {F : Frame X J Γ T} {v : X → J → Γ}

/-- Choose a ray, supported on the conflict, that introduces no new conflict. -/
private lemma split_pair (a : T → ℤ) (i j : T) (hi : a i < 0) (hj : 0 < a j) :
    ∃ R : Ray T, R.denominator = 1 ∧ dot a R.direction = 0 ∧ ∀ t, 0 < R.direction t →
      t = i ∨ t = j := by
  let r := a j • unit i + (-a i) • unit j
  have h : 0 ≤ r := fun t => add_nonneg (mul_nonneg hj.le (unit_nonneg _ t))
      (mul_nonneg (neg_nonneg.mpr hi.le) (unit_nonneg _ t))
  have hi' : 0 < r i := add_pos_of_pos_of_nonneg (mul_pos hj (by simp [unit_self]))
      (mul_nonneg (neg_nonneg.mpr hi.le) (unit_nonneg _ i))
  have hn : r ≠ 0 := fun e => hi'.ne' (congrFun e i)
  refine ⟨⟨1, r, one_pos, h, hn⟩, rfl, ?_, ?_⟩
  · change dot a r = 0
    rw [dot_add, dot_smul, dot_smul, dot_unit, dot_unit]
    simp [mul_comm]
  · intro t ht
    by_contra! hne
    apply ht.ne'
    change r t = 0
    simp only [r, Pi.add_apply, Pi.smul_apply, unit_of_ne hne.1, unit_of_ne hne.2,
      smul_zero, add_zero]

private lemma split {d : J → ℤ} {i j : T} (he : (i, j) ∈ edges F d) (v : X → J → Γ) :
    ∃ R : Ray T, R.denominator = 1 ∧
      ∀ G, Subdivision F v R G → G.conflictCount d < F.conflictCount d := by
  obtain ⟨R, hq, hw, hs⟩ := split_pair (dot d F.degree) i j he.1 he.2.1
  refine ⟨R, hq, ?_⟩
  intro G step
  have noRemainder (j : J) : R.remainder F (.inl j) = 0 := by simp [Ray.remainder, hq]
  have endpt : dot d G.degree none = 0 := by
    have := step.denominator_mul_degree_none d
    rw [hw, show (fun j => R.remainder F (.inl j)) = 0 from funext noRemainder,
      dot_zero, sub_zero, hq, one_mul] at this
    exact this
  have keep (t) : dot d G.degree (some t) = dot d F.degree t :=
    congrFun (step.proj_dot d) t
  -- Remaining edges inject into the previous edges.
  let both (p : T × T) := (some p.1, some p.2)
  have sub : edges G d ⊆ both '' edges F d := by
    rintro ⟨a, b⟩ ⟨ha, hb, x, hx₁, hx₂⟩
    obtain _ | a := a
    · exact (ha.ne endpt).elim
    obtain _ | b := b
    · exact (hb.ne' endpt).elim
    refine ⟨(a, b), ?_, rfl⟩
    exact ⟨(keep a).symm.trans_lt ha, hb.trans_eq (keep b), x,
      step.radius_ne_zero_of_some hx₁, step.radius_ne_zero_of_some hx₂⟩
  -- And the chosen edge disappears: every test now has a zero on one of its endpoints.
  have gone : both (i, j) ∉ edges G d := by
    rintro ⟨_, _, x, hi, hj⟩
    obtain ⟨t, ht, hact⟩ := step.exists_active_pos_remainder x
    cases t with
    | inl j => exact ht.ne' (noRemainder j)
    | inr t =>
      rcases hs t ht with rfl | rfl
      · exact hi hact
      · exact hj hact
  unfold conflictCount
  refine lt_of_lt_of_le (b := (both '' edges F d).ncard) ?_ (Set.ncard_image_le (Set.toFinite _))
  exact Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset sub).mpr
    ⟨_, Set.mem_image_of_mem both he, gone⟩)

/-- A negative degree on the radius support, despite a nonnegative weight,
yields an integral ray whose subdivision strictly decreases the conflict count. -/
lemma exists_ray_of_degree_neg [LinearOrder Γ] [IsOrderedAddMonoid Γ] {d : J → ℤ}
    (hb : F.Bounds v) {x : X} {i : T} (hi : F.radius x i ≠ 0) (hw : 0 ≤ dot d (F.weight x))
    (hneg : dot d F.degree i < 0) :
    ∃ R : Ray T, R.denominator = 1 ∧
      ∀ G, Subdivision F v R G → G.conflictCount d < F.conflictCount d := by
  suffices ∃ j, F.radius x j ≠ 0 ∧ 0 < dot d F.degree j by
    obtain ⟨j, hj, hpos⟩ := this
    exact split (i := i) (j := j) ⟨hneg, hpos, x, hi, hj⟩ v
  by_contra! hn
  rw [dot_weight] at hw
  apply hw.not_gt
  refine Finset.sum_neg' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · by_cases hj : F.radius x j = 0
    · rw [hj, smul_zero]
    rw [← neg_nonneg, ← neg_smul]
    exact zsmul_nonneg (hb.radius_nonneg x j) (neg_nonneg.mpr (hn j hj))
  · rw [← neg_pos, ← neg_smul]
    exact zsmul_pos ((hb.radius_nonneg x i).lt_of_ne' hi) (neg_pos.mpr hneg)

end Frame

end OAI.AlgebraicGeometry.Resolution.Graded.Cox
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.Cox.Subdivision


-- >>> OAI.AlgebraicGeometry.Resolution.Graded.Cox.Refinement
section
/-!
# Refining a Cox frame

Theorem `Frame.exists_ample_refinement` combines two kinds of ray subdivision.

* Integral rays remove sign conflicts for each comparison, preserving all weights.
* Rational rays decrease the maximal index of an active lattice or the number
  of active sets attaining that index, until all active lattices have index one.

Both procedures preserve ampleness and all componentwise inequalities already
established. At index one the basis characters lift to Laurent monomials in
active variables, and ampleness gives the required common degree.
-/

namespace OAI.AlgebraicGeometry.Resolution.Graded.Cox

universe uX uJ uΓ uT

namespace Frame

variable {X J Γ : Type*} [AddCommGroup Γ] [Fintype J]
  {T₀ T : Type uT} [Fintype T₀] [Fintype T]
  [LinearOrder Γ]

omit [Fintype J] in
private lemma Refines.trans {T' : Type uT} [Fintype T']
    {F₀ : Frame X J Γ T₀} {F : Frame X J Γ T} {G : Frame X J Γ T'}
    (hg : G.Refines F) (hf : F.Refines F₀) : G.Refines F₀ where
  weight_le := hg.weight_le.trans hf.weight_le
  radius_zero x h := hg.radius_zero x (hf.radius_zero x h)
  degree_eq i j h := hg.degree_eq i j (hf.degree_eq i j h)
  degree_zero j h := hg.degree_zero j (hf.degree_zero j h)
  degree_nonpos j h := hg.degree_nonpos j (hf.degree_nonpos j h)

/-- A refinement maintaining ampleness and the comparisons already made componentwise. -/
private structure AmpleRefinement (F : Frame X J Γ T) (F₀ : Frame X J Γ T₀)
    (v : X → J → Γ) (D : Set (J → ℤ)) : Prop where
  bounds : F.Bounds v
  refines : F.Refines F₀
  ample : F.Ample v
  refinesComparisons : F.RefinesComparisons F₀ v D

variable [IsOrderedAddMonoid Γ] [Module ℚ Γ]
  {F₀ : Frame X J Γ T₀} {v : X → J → Γ} {D : Set (J → ℤ)}

private lemma AmpleRefinement.subdivide {F : Frame X J Γ T} (h : F.AmpleRefinement F₀ v D) (R : Ray T) :
    ∃ G, Subdivision F v R G ∧ G.AmpleRefinement F₀ v D ∧ (R.denominator = 1 →
      G.weight = F.weight) := by
  obtain ⟨G, s, b, r, e⟩ := R.exists_subdivision h.bounds
  exact ⟨G, s, ⟨b, r.trans h.refines, h.ample.subdivide s,
    s.refinesComparisons h.bounds h.refines h.refinesComparisons⟩, e⟩

/-- First phase: achieve the comparison bounds, without changing weights. -/
private lemma prepare (hb : F₀.Bounds v) (ha : F₀.Anchored v) (hd : D.Finite) :
    ∃ (T : Type uT) (_ : Fintype T) (F : Frame X J Γ T), F.AmpleRefinement F₀ v D ∧
      F.weight = F₀.weight := by
  induction D, hd using Set.Finite.induction_on with
  | empty =>
    have h : F₀.Refines F₀ :=
      ⟨le_rfl, fun _ => id, fun _ _ => id, fun _ => id, fun _ => id⟩
    exact ⟨T₀, inferInstance, F₀, ⟨hb, h, ha.ample, fun _ _ h => h.elim⟩, rfl⟩
  | @insert d D _ _ ih =>
    -- Minimize conflicts for the next comparison among the frames given by induction.
    let scores := {n | ∃ (T : Type uT) (_ : Fintype T) (F : Frame X J Γ T),
      F.AmpleRefinement F₀ v D ∧ F.weight = F₀.weight ∧ F.conflictCount d = n}
    have hne : scores.Nonempty := by
      obtain ⟨T, f, F, h, e⟩ := ih
      exact ⟨_, T, f, F, h, e, rfl⟩
    obtain ⟨_, ⟨T, f, F, h, e, rfl⟩, hmin⟩ := wellFounded_lt.has_min scores hne
    refine ⟨T, f, F, ⟨h.bounds, h.refines, h.ample, ?_⟩, e⟩
    intro x a ha
    rcases ha with hda | ha
    · subst a
      intro he hw t ht
      by_contra! hneg
      rw [← e] at hw
      obtain ⟨R, hq, progress⟩ := exists_ray_of_degree_neg h.bounds ht hw hneg
      obtain ⟨G, s, hG, eq⟩ := h.subdivide R
      exact hmin _ ⟨Option T, inferInstance, G, hG, (eq hq).trans e, rfl⟩ (progress G s)
    · exact h.refinesComparisons x a ha

end Frame

/--
An anchored Cox frame bounding the log values admits a refinement with a common ample
degree. For every admissible comparison in the finite set `D`, a nonnegative weight
difference becomes a nonnegative degree difference on the support of each new radius.
-/
theorem Frame.exists_ample_refinement
    {X : Type uX} {J : Type uJ} {Γ : Type uΓ} {T₀ : Type uT}
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]
    [Fintype J] [Fintype T₀] (v : X → J → Γ) (F₀ : Frame X J Γ T₀)
    (hb : F₀.Bounds v) (ha : F₀.Anchored v) (D : Set (J → ℤ)) (hd : D.Finite) :
    ∃ (T : Type uT) (_ : Fintype T) (F : Frame X J Γ T),
      F.Bounds v ∧ F.Refines F₀ ∧ F.RefinesComparisons F₀ v D ∧ F.HasAmpleDegree v := by
  -- Second phase: minimize the lattice descent rank among good frames.
  let scores := {n | ∃ (T : Type uT) (_ : Fintype T) (F : Frame X J Γ T),
    F.AmpleRefinement F₀ v D ∧ F.indexPair v = n}
  have hne : scores.Nonempty := by
    obtain ⟨T, f, F, h, _⟩ := Frame.prepare hb ha hd
    exact ⟨_, T, f, F, h, rfl⟩
  obtain ⟨_, ⟨T, f, F, h, rfl⟩, hmin⟩ := wellFounded_lt.has_min scores hne
  have hgen : F.GeneratesLattice v := by
    by_contra hn
    obtain ⟨R, progress⟩ := h.ample.fullRank.exists_ray_decreasing_indexPair hn
    obtain ⟨G, s, hG, _⟩ := h.subdivide R
    exact hmin _ ⟨Option T, inferInstance, G, hG, rfl⟩ (progress G s)
  exact ⟨T, f, F, h.bounds, h.refines, h.refinesComparisons, h.ample.hasAmpleDegree hgen⟩

end OAI.AlgebraicGeometry.Resolution.Graded.Cox
end
-- <<< OAI.AlgebraicGeometry.Resolution.Graded.Cox.Refinement


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.DegreeFiltration
section
/-!
# Degree filtrations on affine domains

A finite-dimensional generating space containing one gives an increasing
degree filtration independent of any choice of basis. For each positive
`q`, finitely many digit monomials multiplied by `q`-th powers span the
filtration. This gives a uniform degree bound for finite families of
additive maps satisfying `f (x^q * y) = x * f y`.
-/

section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A finite-dimensional space containing 1 and generating `A`. -/
structure Generators (A : Subalgebra k K) where
  space : Submodule k K
  finite : Module.Finite k space
  one_mem : (1 : K) ∈ space
  le : space ≤ A.toSubmodule
  spans : Algebra.adjoin k (space : Set K) = A

namespace Generators

instance _oaiInst1 : _OaiProj (@finite) := @finite

variable {A : Subalgebra k K} (G : Generators A)
variable {d e : ℕ} {x y : K}

/-- Elements of degree at most `d`. -/
def level (d : ℕ) : Submodule k K := G.space ^ d

lemma level_zero : G.level 0 = 1 := pow_zero _

lemma level_one : G.level 1 = G.space := pow_one _

lemma level_add (d e : ℕ) : G.level (d + e) = G.level d * G.level e := pow_add _ _ _

lemma level_mul (d e : ℕ) : G.level (d * e) = G.level d ^ e := pow_mul _ _ _

lemma level_mono : Monotone G.level := pow_right_mono₀ (Submodule.one_le.mpr G.one_mem)

instance level_finite (d : ℕ) : Module.Finite k (G.level d) :=
  Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp G.finite).pow d)

lemma mem_level_mono (h : d ≤ e) (hx : x ∈ G.level d) : x ∈ G.level e :=
  G.level_mono h hx

lemma mem_level_zero : x ∈ G.level 0 ↔ ∃ c : k, algebraMap k K c = x := by
  rw [level_zero]
  exact Submodule.mem_one

lemma mem_level_one : x ∈ G.level 1 ↔ x ∈ G.space := by rw [level_one]

lemma algebraMap_mem_level (c : k) (d : ℕ) : algebraMap k K c ∈ G.level d :=
  G.level_mono (Nat.zero_le d) (G.mem_level_zero.mpr ⟨_, rfl⟩)

lemma one_mem_level (d : ℕ) : (1 : K) ∈ G.level d := by
  simpa only [map_one] using G.algebraMap_mem_level 1 d

lemma mul_mem_level (hx : x ∈ G.level d) (hy : y ∈ G.level e) :
    x * y ∈ G.level (d + e) := by
  rw [level_add]
  exact Submodule.mul_mem_mul hx hy

lemma pow_mem_level (hx : x ∈ G.level d) (n : ℕ) : x ^ n ∈ G.level (d * n) := by
  rw [level_mul]
  exact Submodule.pow_mem_pow _ hx n

lemma prod_mem_level {ι : Type*} {s : Finset ι} {f : ι → K} {n : ι → ℕ}
    (hf : ∀ i ∈ s, f i ∈ G.level (n i)) :
    ∏ i ∈ s, f i ∈ G.level (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact G.one_mem_level 0
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact G.mul_mem_level (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))

/-- Induction in a bounded degree level, tracking degree in the motive. -/

lemma level_induction_on (hx : x ∈ G.level d)
    {motive : (d : ℕ) → (x : K) → x ∈ G.level d → Prop}
    (algebraMap : ∀ c : k, motive 0 (algebraMap k K c) (G.algebraMap_mem_level c 0))
    (add : ∀ d x y hx hy, motive d x hx → motive d y hy → motive d (x + y) (add_mem hx hy))
    (mul : ∀ d x y hx (hy : y ∈ G.space), motive d x hx →
      motive (d + 1) (x * y) (G.mul_mem_level hx (G.mem_level_one.mpr hy))) :
    motive d x hx :=
  G.space.pow_induction_on_right' (C := motive) algebraMap
    (fun x y n => add n x y)
    (fun d x hx ih y hy => mul d x y hx hy ih)
    hx

lemma level_le (d : ℕ) : G.level d ≤ A.toSubmodule := by
  intro x hx
  change x ∈ A
  induction d, x, hx using G.level_induction_on with
  | algebraMap => exact A.algebraMap_mem _
  | add _ _ _ _ _ hx hy => exact add_mem hx hy
  | mul _ _ _ _ hy hx => exact mul_mem hx (G.le hy)

lemma exists_level (hx : x ∈ A) : ∃ d, x ∈ G.level d := by
  have hx' : x ∈ Algebra.adjoin k (G.space : Set K) := by rw [G.spans]; exact hx
  clear hx
  induction hx' using Algebra.adjoin_induction with
  | mem _ hx => exact ⟨1, G.mem_level_one.mpr hx⟩
  | algebraMap c => exact ⟨0, G.algebraMap_mem_level c 0⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨d, hd⟩ := hx
    obtain ⟨e, he⟩ := hy
    exact ⟨max d e, add_mem (G.level_mono (le_max_left d e) hd)
      (G.level_mono (le_max_right d e) he)⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨d, hd⟩ := hx
    obtain ⟨e, he⟩ := hy
    exact ⟨d + e, G.mul_mem_level hd he⟩

lemma exists_level_subset {s : Set K} (hs : s.Finite) (h : s ⊆ A) :
    ∃ d, s ⊆ G.level d := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨ha, h⟩ := Set.insert_subset_iff.mp h
    obtain ⟨d, hd⟩ := ih h
    obtain ⟨e, he⟩ := G.exists_level ha
    refine ⟨max d e, Set.insert_subset_iff.mpr ⟨?_, ?_⟩⟩
    · exact G.level_mono (le_max_right d e) he
    · exact fun _ hx => G.level_mono (le_max_left d e) (hd hx)

lemma exists_level_le {M : Submodule k K} [hM : Module.Finite k M]
    (h : M ≤ A.toSubmodule) : ∃ d, M ≤ G.level d := by
  obtain ⟨s, hs, hspan⟩ := Submodule.fg_def.mp (Module.Finite.iff_fg.mp hM)
  rw [← hspan] at h ⊢
  obtain ⟨d, hd⟩ := G.exists_level_subset hs (Submodule.span_le.mp h)
  exact ⟨d, Submodule.span_le.mpr hd⟩

lemma level_le_of_space_le {B : Subalgebra k K} (H : Generators B)
    (h : G.space ≤ H.level d) (n : ℕ) :
    G.level n ≤ H.level (d * n) := by
  rw [H.level_mul]
  exact pow_le_pow_left' h n

/-- Any two choices of degree are linearly comparable. -/
lemma level_le_mul {B : Subalgebra k K} (H : Generators B) (h : A ≤ B) :
    ∃ c : ℕ, ∀ n : ℕ, G.level n ≤ H.level (c * n) := by
  obtain ⟨c, hc⟩ := H.exists_level_le (M := G.space) (fun _ hx => h (G.le hx))
  exact ⟨_, G.level_le_of_space_le H hc⟩

variable (A) [Algebra.FiniteType k A]

lemma exists_with_space {s : Set K} (hs : s.Finite) (h : s ⊆ A) :
    ∃ G : Generators A, s ⊆ G.space := by
  obtain ⟨t, ht, ht'⟩ := Subalgebra.fg_def.mp (A.fg_iff_finiteType.mpr inferInstance)
  let M := Submodule.span k (insert 1 (s ∪ t))
  have one : (1 : K) ∈ M := Submodule.subset_span (Set.mem_insert _ _)
  have fin : Module.Finite k M :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span ((hs.union ht).insert _))
  have le : M ≤ A.toSubmodule :=
    Submodule.span_le.mpr (Set.insert_subset_iff.mpr
      ⟨A.one_mem, Set.union_subset h (Algebra.adjoin_le_iff.mp ht'.le)⟩)
  have tsub : t ⊆ M := fun _ hx =>
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_union_right _ hx))
  have spans := le_antisymm (Algebra.adjoin_le (show (M : Set K) ⊆ A from le))
    (ht'.ge.trans (Algebra.adjoin_mono tsub))
  exact ⟨⟨M, fin, one, le, spans⟩, fun _ hx => Submodule.subset_span
    (Set.mem_insert_of_mem _ (Set.mem_union_left _ hx))⟩

instance : Nonempty (Generators A) :=
  (exists_with_space A Set.finite_empty (Set.empty_subset _)).nonempty

end Generators

/-! ## Degree bounds from digit expansions -/

variable {A : Subalgebra k K}

namespace Generators

open scoped Pointwise

private lemma exists_exponent {s : Set K} [Fintype s] {n : ℕ} {x : K}
    (hx : x ∈ s ^ n) :
    ∃ e : s → ℕ, ∑ i, e i = n ∧ ∏ i : s, (i : K) ^ e i = x := by
  classical
  induction n generalizing x with
  | zero =>
    have h : x = 1 := by simpa using hx
    exact ⟨fun _ => 0, by simp, by simp [h]⟩
  | succ n ih =>
    rw [pow_succ, Set.mem_mul] at hx
    obtain ⟨x, hx', y, hy, rfl⟩ := hx
    obtain ⟨e, he, rfl⟩ := ih hx'
    refine ⟨fun i => e i + if i = ⟨y, hy⟩ then 1 else 0, ?_, ?_⟩
    · simp [Finset.sum_add_distrib, he]
    · simp only [pow_add, Finset.prod_mul_distrib]
      simp

variable (G : Generators A)

/-- Monomials of individual degrees `< q` suffice to write a degree-`n`
element using `q`th powers of elements of degree at most `n / q`. -/
lemma exists_finite_digit_monomials {q : ℕ} (hq : 0 < q) :
    ∃ t : Set K, t.Finite ∧ t ⊆ A ∧ ∀ n,
      G.level n ≤ Submodule.span k {a ^ q * b | (a) (_ : a ∈ G.level (n / q)) (b) (_ : b ∈ t)} := by
  obtain ⟨s, hs, hs'⟩ := Submodule.fg_def.mp (Module.Finite.iff_fg.mp G.finite)
  have hsle : s ⊆ G.space := Submodule.span_le.mp hs'.le
  let := hs.fintype
  let f (e : s → Fin q) := ∏ i : s, (i : K) ^ (e i : ℕ)
  refine ⟨Set.range f, Set.finite_range _, ?_, fun n => ?_⟩
  · rintro _ ⟨e, rfl⟩
    exact prod_mem fun i _ => pow_mem (show (i : K) ∈ A from G.le (hsle i.2)) _
  · rw [level, ← hs', Submodule.span_pow]
    apply Submodule.span_mono
    intro x hx
    obtain ⟨e, he, rfl⟩ := exists_exponent hx
    let e' (i : s) : Fin q := ⟨e i % q, Nat.mod_lt _ hq⟩
    refine ⟨∏ i : s, (i : K) ^ (e i / q), ?_, f e', ⟨e', rfl⟩, ?_⟩
    · have h : ∑ i, (e i / q) ≤ n / q := by
        rw [Nat.le_div_iff_mul_le hq, Finset.sum_mul, ← he]
        exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _
      apply G.level_mono h
      apply G.prod_mem_level
      intro i _
      simpa only [one_mul] using
        G.pow_mem_level (G.mem_level_one.mpr (hsle i.2)) (e i / q)
    · unfold f
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← pow_mul, ← pow_add]
      congr 1
      exact Nat.div_add_mod' (e i) q

lemma exists_degree_bound_of_frobenius {ι : Type*} [Finite ι] {q : ℕ} (hq : 0 < q)
    (hk : Function.Surjective fun x : k => x ^ q)
    (f : ι → K → K) (hadd : ∀ i x y, f i (x + y) = f i x + f i y)
    (hmul : ∀ i x y, f i (x ^ q * y) = x * f i y)
    (hmem : ∀ i x, x ∈ A → f i x ∈ A) :
    ∃ C : ℕ, ∀ ⦃n : ℕ⦄ ⦃x⦄, x ∈ G.level n → ∀ i, f i x ∈ G.level (n / q + C) := by
  obtain ⟨t, ht, sub, le⟩ := G.exists_finite_digit_monomials hq
  have h : (⋃ i, f i '' t) ⊆ A := by
    intro x hx
    obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
    exact hmem _ _ (sub hy)
  obtain ⟨C, hC⟩ := G.exists_level_subset (Set.finite_iUnion (fun i => ht.image (f i))) h
  refine ⟨C, fun {n} {x} hx i => ?_⟩
  replace hx := le n hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rw [hmul]
    exact G.mul_mem_level ha (hC (Set.mem_iUnion.mpr ⟨i, b, hb, rfl⟩))
  | zero =>
    have : f i 0 = 0 := by simpa using hadd i 0 0
    rw [this]
    exact zero_mem _
  | add _ _ _ _ hx hy => rw [hadd]; exact add_mem hx hy
  | smul a x _ hx =>
    obtain ⟨b, rfl⟩ := hk a
    rw [Algebra.smul_def, map_pow, hmul, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hx

end Generators

end OAI.AlgebraicGeometry.Resolution.Simultaneous
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.DegreeFiltration


-- >>> OAI.Analysis.Nonarchimedean.Basic
section
/-!
# Nonarchimedean rings and radii

In a quotient the norm of the unit may drop. We impose the inequality
`‖1‖ ≤ 1` on bundled Banach rings and recover equality for nontrivial rings.
The value group condition `AllRadii` records the existence of elements of
every strictly positive norm.
-/

section

namespace OAI.Analysis.Nonarchimedean

/-- The inequality version of `NormOneClass`: useful in arbitrary quotients. -/
class NormOneLeOne (R : Type*) [Norm R] [One R] : Prop where
  norm_one_le : ‖(1 : R)‖ ≤ 1

export NormOneLeOne (norm_one_le)

instance (priority := low) NormOneLeOne.ofNormOneClass (R : Type*) [Norm R] [One R] [NormOneClass R] :
    NormOneLeOne R := ⟨norm_one.le⟩

theorem NormOneLeOne.toNormOneClass (R : Type*) [NormedRing R] [NormOneLeOne R] [Nontrivial R] :
    NormOneClass R := ⟨norm_one_le.antisymm (one_le_norm_one R)⟩

/-- All positive real numbers occur as radii. -/
class AllRadii (R : Type*) [Norm R] : Prop where
  exists_norm_eq (r : ℝ) (hr : 0 < r) : ∃ x : R, ‖x‖ = r

/-- A positive real radius. -/
abbrev Radius := {x : ℝ // 0 < x}

universe u

/-- A bundled complete ultrametric normed commutative ring with `‖1‖ ≤ 1`. -/
structure BanachRing where
  carrier : Type u
  [normedCommRing : NormedCommRing carrier]
  [complete : CompleteSpace carrier]
  [ultrametric : IsUltrametricDist carrier]
  [normOneLeOne : NormOneLeOne carrier]

instance _oaiInst2 : _OaiProj (@BanachRing.normedCommRing) := @BanachRing.normedCommRing
instance _oaiInst3 : _OaiProj (@BanachRing.complete) := @BanachRing.complete
instance _oaiInst2a : _OaiProj (@BanachRing.ultrametric) := @BanachRing.ultrametric
instance _oaiInst2b : _OaiProj (@BanachRing.normOneLeOne) := @BanachRing.normOneLeOne

instance : CoeSort BanachRing (Type u) := ⟨BanachRing.carrier⟩



/-- Bundle a ring as an object of `BanachRing`. -/
abbrev BanachRing.of (R : Type*) [NormedCommRing R] [CompleteSpace R] [IsUltrametricDist R]
    [NormOneLeOne R] : BanachRing := ⟨R⟩

theorem BanachRing.coe_of (R : Type u) [NormedCommRing R] [CompleteSpace R] [IsUltrametricDist R]
    [NormOneLeOne R] : (BanachRing.of R : Type u) = R := rfl

theorem BanachRing.of_coe (P : BanachRing) : BanachRing.of P = P := rfl

end OAI.Analysis.Nonarchimedean
end
-- <<< OAI.Analysis.Nonarchimedean.Basic


-- >>> OAI.Analysis.Nonarchimedean.ContractiveHom
section
/-!
# Contractive ring homomorphisms

`ContractiveHom R S`,ContractiveHom (written `R) S`, consists of ring homomorphisms of (semi)normed
rings of operator norm ≤ 1 (i.e., satisfying the pointwise bound `f.norm_le`).

Contractive homomorphisms compose, and a contraction from a normed field
to a ring with `‖1‖ = 1` is automatically an isometry. When the target
is commutative, `ContractiveHom.toNormedAlgebra` realizes the map as scalar
multiplication.
-/

section
noncomputable section

namespace OAI.Analysis.Nonarchimedean

/-- Contractive ring homomorphism. -/
structure ContractiveHom (R S : Type*) [SeminormedRing R] [SeminormedRing S]
    extends R →+* S where
  norm_le' : ∀ x : R, ‖toRingHom x‖ ≤ ‖x‖


variable {R S T U : Type*} [SeminormedRing R] [SeminormedRing S] [SeminormedRing T] [SeminormedRing U]

namespace ContractiveHom

instance : FunLike (ContractiveHom R S) R S where
  coe f := f.toRingHom
  coe_injective := by
    rintro ⟨f, _⟩ ⟨g, _⟩ h
    obtain rfl : f = g := DFunLike.coe_injective h
    rfl

instance : RingHomClass (ContractiveHom R S) R S where
  map_mul f := map_mul f.toRingHom
  map_one f := map_one f.toRingHom
  map_add f := map_add f.toRingHom
  map_zero f := map_zero f.toRingHom


theorem ext {f g :ContractiveHom R S} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

/-- Pointwise norm inequality. -/
theorem norm_le (f :ContractiveHom R S) (x : R) : ‖f x‖ ≤ ‖x‖ := f.norm_le' x

theorem dist_le (f :ContractiveHom R S) (x y : R) : dist (f x) (f y) ≤ dist x y := by
  simpa only [dist_eq_norm_sub, ← map_sub] using f.norm_le (x - y)

theorem lipschitz (f :ContractiveHom R S) : LipschitzWith 1 f :=
  LipschitzWith.mk_one f.dist_le


protected theorem continuous (f :ContractiveHom R S) : Continuous f := f.lipschitz.continuous

instance : ContinuousMapClass (ContractiveHom R S) R S where
  map_continuous f := f.continuous

/-- The function, for `simps`. -/
def Simps.apply (f :ContractiveHom R S) : R → S := f


@[simp] theorem coe_toRingHom (f :ContractiveHom R S) : ⇑f.toRingHom = f := rfl

@[simp] theorem toRingHom_inj (f g :ContractiveHom R S) : f.toRingHom = g.toRingHom ↔ f = g :=
  ⟨fun h => ext (DFunLike.congr_fun (F := R →+* S) h), fun h => h ▸ rfl⟩

@[simp] theorem coe_ringHom (f :ContractiveHom R S) : (f : R →+* S) = f.toRingHom := rfl

@[simp] theorem coe_mk (f : R →+* S) (h) : ⇑(⟨f, h⟩ :ContractiveHom R S) = f := rfl

protected theorem map_one (f :ContractiveHom R S) : f 1 = 1 := map_one f
protected theorem map_mul (f :ContractiveHom R S) (x y : R) : f (x * y) = f x * f y := map_mul ..
protected theorem map_zero (f :ContractiveHom R S) : f 0 = 0 := map_zero f
protected theorem map_add (f :ContractiveHom R S) (x y : R) : f (x + y) = f x + f y := map_add ..
protected theorem map_neg (f :ContractiveHom R S) (x : R) : f (-x) = - f x := map_neg ..
protected theorem map_sub (f :ContractiveHom R S) (x y : R) : f (x - y) = f x - f y := map_sub ..
protected theorem map_pow (f :ContractiveHom R S) (x : R) (n : ℕ) : f (x ^ n) = f x ^ n := map_pow ..

/-- Identity homomorphism. -/
protected def id (R : Type*) [SeminormedRing R] :ContractiveHom R R :=
  ⟨.id _, fun _ => le_rfl⟩

/-- Composition of contractive ring homomorphisms. -/
def comp (g :ContractiveHom S T) (f :ContractiveHom R S) :ContractiveHom R T :=
  ⟨g.toRingHom.comp f.toRingHom, fun x => (g.norm_le _).trans (f.norm_le x)⟩

@[simp] theorem id_apply (x : R) : ContractiveHom.id R x = x := rfl

@[simp] theorem comp_apply (g :ContractiveHom S T) (f :ContractiveHom R S) (x : R) :
    g.comp f x = g (f x) := rfl

@[simp] theorem comp_id (f :ContractiveHom R S) : f.comp (.id R) = f := rfl

@[simp] theorem id_comp (f :ContractiveHom R S) : (ContractiveHom.id S).comp f = f := rfl

theorem comp_assoc (h :ContractiveHom T U) (g :ContractiveHom S T) (f :ContractiveHom R S) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- An isometric ring homomorphism is contractive. -/
def ofIsometry (f : R →+* S) (h : Isometry f) :ContractiveHom R S :=
  ⟨f, fun x => le_of_eq (by simpa using h.dist_eq x 0)⟩

@[simp] theorem coe_ofIsometry (f : R →+* S) (h : Isometry f) :
    ⇑(ofIsometry f h) = f := rfl

/-- Inclusion of a subring. -/
def subtype {s : Type*} [SetLike s R] [SubringClass s R] (S : s) :ContractiveHom S R :=
  ⟨SubringClass.subtype S, fun _ => le_rfl⟩

@[simp] theorem subtype_apply {s : Type*} [SetLike s R] [SubringClass s R]
    (S : s) (x : S) : subtype S x = x := rfl

/-- Restriction of codomain. -/
def codRestrict {s : Type*} [SetLike s S] [SubringClass s S]
    (f :ContractiveHom R S) (T : s) (h : ∀ x, f x ∈ T) :ContractiveHom R T :=
  ⟨f.toRingHom.codRestrict T h, fun x => f.norm_le x⟩

@[simp] theorem codRestrict_apply {s : Type*} [SetLike s S] [SubringClass s S]
    (f :ContractiveHom R S) (T : s) (h : ∀ x, f x ∈ T) (x : R) :
    (f.codRestrict T h x : S) = f x := rfl

variable {K A : Type*} [NormedField K] [SeminormedCommRing A]

/--
Algebra structure defined by a contractive homomorphism (commutative target).
Definitionally, scalar multiplication is multiplication by the image.
-/
abbrev toNormedAlgebra (f :ContractiveHom K A) : NormedAlgebra K A where
  toAlgebra := f.toRingHom.toAlgebra
  norm_smul_le k x := (norm_mul_le (f k) x).trans
    (mul_le_mul_of_nonneg_right (f.norm_le k) (norm_nonneg x))

theorem isometry [NormOneClass S] (f :ContractiveHom K S) : Isometry f := by
  refine (AddMonoidHomClass.isometry_iff_norm f).mpr fun x => ?_
  refine le_antisymm (f.norm_le x) ?_
  by_cases hx : x = 0
  · simp [hx]
  · have h := (norm_mul_le (f x) (f x⁻¹)).trans
      (mul_le_mul_of_nonneg_left (f.norm_le x⁻¹) (norm_nonneg _))
    rw [← map_mul, mul_inv_cancel₀ hx, map_one, norm_one, norm_inv, ← div_eq_mul_inv] at h
    exact (one_le_div (norm_pos_iff.mpr hx)).mp h

theorem norm_map [NormOneClass S] (f :ContractiveHom K S) (x : K) : ‖f x‖ = ‖x‖ := by
  simpa using f.isometry.dist_eq x 0

theorem injective [NormOneClass S] (f :ContractiveHom K S) : Function.Injective f :=
  f.isometry.injective

/-- Canonical algebra map as a contractive homomorphism. -/
protected def algebraMap (K S : Type*) [NormedField K] [SeminormedRing S]
    [NormedAlgebra K S] [NormOneLeOne S] :ContractiveHom K S :=
  ⟨algebraMap K S, fun x => by
    rw [norm_algebraMap]
    exact mul_le_of_le_one_right (norm_nonneg x) norm_one_le⟩

@[simp] theorem algebraMap_apply [NormedAlgebra K S] [NormOneLeOne S] (x : K) :
    ContractiveHom.algebraMap K S x = algebraMap K S x := rfl

end ContractiveHom

end OAI.Analysis.Nonarchimedean
end
-- <<< OAI.Analysis.Nonarchimedean.ContractiveHom


-- >>> OAI.Analysis.Nonarchimedean.IsometricRingEquiv
section
/-!
# Isometric ring equivalences

IsometricRingEquiv (An isometric ring equivalence `R) (S` determines a pair of mutually inverse)
contractive homomorphisms. Conversely, `IsometricRingEquiv.ofHomInv` constructs
the equivalence from such a pair, since contraction in both directions gives
equality of norms.
-/

section
noncomputable section

namespace OAI.Analysis.Nonarchimedean

/-- Isometric ring equivalence. -/
structure IsometricRingEquiv (R S : Type*) [SeminormedRing R] [SeminormedRing S]
    extends R ≃+* S where
  norm_map' : ∀ x : R, ‖toRingEquiv x‖ = ‖x‖


variable {R S T U : Type*} [SeminormedRing R] [SeminormedRing S] [SeminormedRing T] [SeminormedRing U]

namespace IsometricRingEquiv

instance : EquivLike (IsometricRingEquiv R S) R S where
  coe e := e.toRingEquiv
  inv e := e.toRingEquiv.symm
  left_inv e := e.toRingEquiv.left_inv
  right_inv e := e.toRingEquiv.right_inv
  coe_injective' := by
    rintro ⟨e, _⟩ ⟨e', _⟩ h _
    obtain rfl : e = e' := DFunLike.coe_injective h
    rfl

instance : RingEquivClass (IsometricRingEquiv R S) R S where
  map_mul f := map_mul f.toRingEquiv
  map_add f := map_add f.toRingEquiv


theorem ext {f g :IsometricRingEquiv R S} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

@[simp] theorem coe_toRingEquiv (e :IsometricRingEquiv R S) : ⇑e.toRingEquiv = e := rfl

@[simp] theorem coe_mk (f : R ≃+* S) (h) : ⇑(⟨f, h⟩ :IsometricRingEquiv R S) = f := rfl

@[simp] theorem norm_map (e :IsometricRingEquiv R S) (x : R) : ‖e x‖ = ‖x‖ := e.norm_map' x

theorem isometry (e :IsometricRingEquiv R S) : Isometry e :=
  (AddMonoidHomClass.isometry_iff_norm e).mpr e.norm_map


protected theorem continuous (e :IsometricRingEquiv R S) : Continuous e := e.isometry.continuous

instance : ContinuousMapClass (IsometricRingEquiv R S) R S where
  map_continuous f := f.continuous

protected theorem bijective (e :IsometricRingEquiv R S) : Function.Bijective e := e.toRingEquiv.bijective

protected theorem injective (e :IsometricRingEquiv R S) : Function.Injective e := e.bijective.1

protected theorem surjective (e :IsometricRingEquiv R S) : Function.Surjective e := e.bijective.2

protected theorem map_one (f :IsometricRingEquiv R S) : f 1 = 1 := map_one f
protected theorem map_mul (f :IsometricRingEquiv R S) (x y : R) : f (x * y) = f x * f y := map_mul ..
protected theorem map_zero (f :IsometricRingEquiv R S) : f 0 = 0 := map_zero f
protected theorem map_add (f :IsometricRingEquiv R S) (x y : R) : f (x + y) = f x + f y := map_add ..
protected theorem map_neg (f :IsometricRingEquiv R S) (x : R) : f (-x) = - f x := map_neg ..
protected theorem map_sub (f :IsometricRingEquiv R S) (x y : R) : f (x - y) = f x - f y := map_sub ..
protected theorem map_pow (f :IsometricRingEquiv R S) (x : R) (n : ℕ) : f (x ^ n) = f x ^ n := map_pow ..

/-- Forward homomorphism. -/
def hom (e :IsometricRingEquiv R S) :ContractiveHom R S :=
  ⟨e.toRingEquiv.toRingHom, fun x => (e.norm_map x).le⟩

@[simp] theorem coe_hom (e :IsometricRingEquiv R S) : ⇑e.hom = e := rfl

/-- Identity equivalence. -/
protected def refl (R : Type*) [SeminormedRing R] :IsometricRingEquiv R R :=
  ⟨.refl _, fun _ => rfl⟩

/-- Inverse equivalence. -/
def symm (e :IsometricRingEquiv R S) :IsometricRingEquiv S R :=
  ⟨e.toRingEquiv.symm, fun y => by
    rw [← e.norm_map]
    exact congrArg norm (e.toRingEquiv.apply_symm_apply y)⟩

/-- Composition of equivalences. -/
def trans (e :IsometricRingEquiv R S) (g :IsometricRingEquiv S T) :IsometricRingEquiv R T :=
  ⟨e.toRingEquiv.trans g.toRingEquiv, fun x => (g.norm_map _).trans (e.norm_map x)⟩

@[simp] theorem refl_apply (x : R) : (IsometricRingEquiv.refl R) x = x := rfl

@[simp] theorem trans_apply (e :IsometricRingEquiv R S) (g :IsometricRingEquiv S T) (x : R) :
    (e.trans g) x = g (e x) := rfl

@[simp] theorem apply_symm_apply (e :IsometricRingEquiv R S) (y : S) : e (e.symm y) = y :=
  e.right_inv y

@[simp] theorem symm_apply_apply (e :IsometricRingEquiv R S) (x : R) : e.symm (e x) = x :=
  e.left_inv x

@[simp] theorem symm_symm (e :IsometricRingEquiv R S) : e.symm.symm = e := rfl

@[simp] theorem refl_symm : (IsometricRingEquiv.refl R).symm = .refl R := rfl

@[simp] theorem symm_trans (e :IsometricRingEquiv R S) (g :IsometricRingEquiv S T) :
    (e.trans g).symm = g.symm.trans e.symm := rfl

@[simp] theorem hom_refl : (IsometricRingEquiv.refl R).hom = .id R := rfl

@[simp] theorem hom_trans (e :IsometricRingEquiv R S) (g :IsometricRingEquiv S T) :
    (e.trans g).hom = g.hom.comp e.hom := rfl

@[simp] theorem symm_comp_self (e :IsometricRingEquiv R S) : e.symm.hom.comp e.hom = .id R :=
  ContractiveHom.ext e.symm_apply_apply

@[simp] theorem self_comp_symm (e :IsometricRingEquiv R S) : e.hom.comp e.symm.hom = .id S :=
  ContractiveHom.ext e.apply_symm_apply

/-- The function, for `simps`. -/
def Simps.apply (e :IsometricRingEquiv R S) : R → S := e

/-- The inverse function, for `simps`. -/
def Simps.symm_apply (e :IsometricRingEquiv R S) : S → R := e.symm


/-- Constructor from inverse contractive homomorphisms. -/
def ofHomInv (f :ContractiveHom R S) (g :ContractiveHom S R)
    (h : g.comp f = .id R) (h' : f.comp g = .id S) :IsometricRingEquiv R S where
  toFun := f
  invFun := g
  left_inv x := DFunLike.congr_fun h x
  right_inv y := DFunLike.congr_fun h' y
  map_mul' := f.map_mul
  map_add' := f.map_add
  norm_map' x := (f.norm_le x).antisymm
    (calc
      ‖x‖ = ‖(g.comp f) x‖ := by rw [h, ContractiveHom.id_apply]
      _ ≤ ‖f x‖ := g.norm_le (f x))

@[simp] theorem coe_ofHomInv (f :ContractiveHom R S) (g :ContractiveHom S R) (h h') :
    ⇑(ofHomInv f g h h') = f := rfl

@[simp] theorem ofHomInv_symm (f :ContractiveHom R S) (g :ContractiveHom S R) (h h') :
    (ofHomInv f g h h').symm = ofHomInv g f h' h := rfl

@[simp] theorem ofHomInv_hom (f :ContractiveHom R S) (g :ContractiveHom S R) (h h') :
    (ofHomInv f g h h').hom = f := rfl

/-- Constructor from a bijective isometric homomorphism. -/
def ofBijective (f :ContractiveHom R S) (hf : Function.Bijective f) (hi : Isometry f) :IsometricRingEquiv R S :=
  ⟨.ofBijective f hf, (AddMonoidHomClass.isometry_iff_norm f).mp hi⟩

@[simp] theorem coe_ofBijective (f :ContractiveHom R S) (hf hi) : ⇑(ofBijective f hf hi) = f := rfl

@[simp] theorem ofBijective_hom (f :ContractiveHom R S) (hf hi) : (ofBijective f hf hi).hom = f := rfl

end IsometricRingEquiv

end OAI.Analysis.Nonarchimedean
end
-- <<< OAI.Analysis.Nonarchimedean.IsometricRingEquiv


-- >>> OAI.Analysis.Nonarchimedean.ContractiveHom.Completion
section
/-!
# Extension of contractive ring homomorphisms

Extensions across completions and dense subrings. Also instances of
`IsUltrametricDist` and `NormOneClass` for completions.
-/

section
noncomputable section

namespace OAI.Analysis.Nonarchimedean.ContractiveHom
open UniformSpace

instance {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X] :
    IsUltrametricDist (Completion X) where
  dist_triangle_max x y z := by
    induction x, y, z using Completion.induction_on₃ with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih x y z => simpa only [Completion.dist_eq] using IsUltrametricDist.dist_triangle_max x y z

instance {R : Type*} [SeminormedRing R] [NormOneClass R] :
    NormOneClass (Completion R) where
  norm_one := by rw [← Completion.coe_one, Completion.norm_coe, norm_one]

instance {R : Type*} [SeminormedRing R] [NormOneLeOne R] :
    NormOneLeOne (Completion R) where
  norm_one_le := by rw [← Completion.coe_one, Completion.norm_coe]; exact norm_one_le

variable {R S T : Type*} [SeminormedRing R] [SeminormedRing S] [NormedRing T]

theorem ext_of_denseRange (i :ContractiveHom R S) (hi : DenseRange i)
    {f g :ContractiveHom S T} (h : ∀ x, f (i x) = g (i x)) : f = g :=
  DFunLike.coe_injective (hi.equalizer f.continuous g.continuous (funext h))

/-- Canonical homomorphism to the completion. -/
def toCompletion (R : Type*) [SeminormedRing R] :ContractiveHom R (Completion R) :=
  ⟨Completion.coeRingHom, fun x => (Completion.norm_coe x).le⟩

@[simp] theorem toCompletion_apply (x : R) : toCompletion R x = x := rfl

theorem isometry_toCompletion : Isometry (toCompletion R) :=
  Isometry.of_dist_eq Completion.dist_eq

theorem denseRange_toCompletion : DenseRange (toCompletion R) :=
  Completion.denseRange_coe

theorem completion_ext {f g :ContractiveHom (Completion R) T} (h : ∀ x : R, f x = g x) : f = g :=
  ext_of_denseRange (toCompletion R) denseRange_toCompletion h

variable [CompleteSpace T]

/-- Extension to the completion. -/
def extension (f :ContractiveHom R T) :ContractiveHom (Completion R) T := by
  let g := Completion.extensionHom f.toRingHom f.continuous
  have hg : LipschitzWith 1 g := f.lipschitz.completion_extension
  exact ⟨g, fun x => by simpa using hg.dist_le_mul x 0⟩

@[simp] theorem extension_coe (f :ContractiveHom R T) (x : R) : f.extension x = f x :=
  Completion.extension_coe f.lipschitz.uniformContinuous x

theorem isometry_extension {f :ContractiveHom R T} (hf : Isometry f) : Isometry f.extension :=
  hf.completion_extension

/-- Homomorphism on completions. -/
def completion (f :ContractiveHom R S) :ContractiveHom (Completion R) (Completion S) :=
  ((toCompletion S).comp f).extension

@[simp] theorem completion_coe (f :ContractiveHom R S) (x : R) : f.completion x = f x :=
  extension_coe ((toCompletion S).comp f) x

theorem isometry_completion {f :ContractiveHom R S} (hf : Isometry f) : Isometry f.completion :=
  isometry_extension (f := (toCompletion S).comp f) (isometry_toCompletion.comp hf)

theorem denseRange_completion {f :ContractiveHom R S} (hf : DenseRange f) : DenseRange f.completion := by
  apply DenseRange.of_comp (g := toCompletion R)
  have h : f.completion ∘ toCompletion R = toCompletion S ∘ f :=
    funext f.completion_coe
  rw [h]
  exact denseRange_toCompletion.comp hf (toCompletion S).continuous

/-- Equivalence on completions induced by an isometric homomorphism with dense range. -/
def completionEquiv (i :ContractiveHom R S) (hi : Isometry i) (hd : DenseRange i) :
IsometricRingEquiv (Completion R) (Completion S) := by
  have hm := isometry_completion hi
  have hs : Function.Surjective i.completion := by
    intro y
    have h := denseRange_completion hd y
    rw [hm.isClosedEmbedding.isClosed_range.closure_eq] at h
    exact h
  exact .ofBijective i.completion ⟨hm.injective, hs⟩ hm

@[simp] theorem coe_completionEquiv (i :ContractiveHom R S) (hi hd) :
    ⇑(i.completionEquiv hi hd) = i.completion := rfl

/-- Extension along an isometric homomorphism with dense range. -/
def extendOfDense (f :ContractiveHom R T) (i :ContractiveHom R S) (hi : Isometry i) (hd : DenseRange i) :ContractiveHom S T :=
  f.extension.comp (((i.completionEquiv hi hd).symm.hom).comp (toCompletion S))

@[simp] theorem extendOfDense_apply (f :ContractiveHom R T) (i :ContractiveHom R S) (hi hd) (x : R) :
    f.extendOfDense i hi hd (i x) = f x := by
  have h : (i.completionEquiv hi hd).symm (i x) = x :=
    congrArg (i.completionEquiv hi hd).symm (i.completion_coe x).symm |>.trans
      ((i.completionEquiv hi hd).symm_apply_apply (x : Completion R))
  exact (congrArg f.extension h).trans (f.extension_coe x)

end OAI.Analysis.Nonarchimedean.ContractiveHom
end
-- <<< OAI.Analysis.Nonarchimedean.ContractiveHom.Completion


-- >>> OAI.Analysis.Nonarchimedean.ContractiveHom.Metric
section
/-!
# Operator metric on contractive ring homomorphisms

The distance between two homomorphisms is the operator norm of their
difference as bounded additive homomorphisms. This metric is complete when
the target is complete, and ultrametric when the target is ultrametric.
Extending a homomorphism to the completion preserves operator distance.
-/

section
noncomputable section

namespace OAI.Analysis.Nonarchimedean.ContractiveHom

variable {R S T A : Type*} [SeminormedRing R] [SeminormedRing S] [SeminormedRing T] [NormedRing A]

/-- The underlying bounded additive homomorphism. -/
def toNormedAddGroupHom (f :ContractiveHom R S) : NormedAddGroupHom R S :=
  .ofLipschitz f.toAddMonoidHom f.lipschitz

@[simp] theorem coe_toNormedAddGroupHom (f :ContractiveHom R S) : ⇑f.toNormedAddGroupHom = f :=
  rfl

instance : PseudoMetricSpace (ContractiveHom R S) :=
  .induced toNormedAddGroupHom inferInstance

theorem dist_def (f g :ContractiveHom R S) :
    dist f g = ‖f.toNormedAddGroupHom - g.toNormedAddGroupHom‖ :=
  dist_eq_norm_sub f.toNormedAddGroupHom g.toNormedAddGroupHom

theorem dist_le_iff {f g :ContractiveHom R S} {d : ℝ} (hd : 0 ≤ d) :
    dist f g ≤ d ↔ ∀ x : R, ‖f x - g x‖ ≤ d * ‖x‖ := by
  rw [dist_def]
  exact ⟨NormedAddGroupHom.le_of_opNorm_le _,
    (f.toNormedAddGroupHom - g.toNormedAddGroupHom).opNorm_le_bound hd⟩

protected theorem norm_sub_le (f g :ContractiveHom R S) (x : R) :
    ‖f x - g x‖ ≤ dist f g * ‖x‖ :=
  (dist_le_iff dist_nonneg).mp le_rfl x

theorem dist_apply_le (f g :ContractiveHom R S) (x : R) :
    dist (f x) (g x) ≤ dist f g * ‖x‖ := by
  rw [dist_eq_norm_sub]; exact f.norm_sub_le g x

theorem dist_le_iff_dist_apply_le {f g :ContractiveHom R S} {d : ℝ} (hd : 0 ≤ d) :
    dist f g ≤ d ↔ ∀ x : R, dist (f x) (g x) ≤ d * ‖x‖ := by
  simp only [dist_le_iff hd, dist_eq_norm_sub]

instance : MetricSpace (ContractiveHom R A) :=
  ⟨fun {f g} h => ext fun x => by simpa [h] using f.dist_apply_le g x⟩

theorem lipschitz_eval (x : R) : LipschitzWith ‖x‖₊ (fun f :ContractiveHom R S => f x) :=
  LipschitzWith.of_dist_le_mul fun f g => by
    rw [mul_comm]; exact f.dist_apply_le g x

open Filter Topology

instance : ContinuousEval (ContractiveHom R S) R S where
  continuous_eval := by
    refine continuous_iff_continuousAt.mpr fun fx => ?_
    have h : Tendsto (fun p => p.1 fx.2) (𝓝 fx) (𝓝 (fx.1 fx.2)) :=
      ((lipschitz_eval fx.2).continuous.comp continuous_fst).tendsto fx
    have h' : Tendsto (fun p => dist fx.2 p.2) (𝓝 fx) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := fx.2)).dist (continuous_snd.tendsto fx)
    exact h.congr_dist (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
      (fun _ => dist_nonneg) (fun p => p.1.dist_le ..))

/-- Pointwise limit of contractive ring homomorphisms as such a homomorphism. -/
def ofTendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι →ContractiveHom R A}
    (g : R → A) (h : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x))) :ContractiveHom R A where
  toFun := g
  map_one' := tendsto_nhds_unique (h 1) (by simp)
  map_mul' x y := tendsto_nhds_unique (h _) (by simpa using (h x).mul (h y))
  map_zero' := tendsto_nhds_unique (h 0) (by simp)
  map_add' x y := tendsto_nhds_unique (h _) (by simpa using (h x).add (h y))
  norm_le' x := le_of_tendsto' (h x).norm fun i => (f i).norm_le x

@[simp] theorem coe_ofTendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι →ContractiveHom R A}
    (g : R → A) (h : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x))) : ⇑(ofTendsto g h) = g :=
  rfl

instance [CompleteSpace A] : CompleteSpace (ContractiveHom R A) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf => ?_
  have (x : R) : ∃ y, Tendsto (fun n => f n x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete ((lipschitz_eval x).uniformContinuous.comp_cauchySeq hf)
  choose g hg using this
  refine ⟨ofTendsto g hg, Metric.tendsto_atTop.mpr fun ε he => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf _ (half_pos he)
  refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (half_lt_self he)⟩
  refine (dist_le_iff_dist_apply_le (half_pos he).le).mpr fun x => ?_
  refine le_of_tendsto (tendsto_const_nhds.dist (hg x)) ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  exact (dist_le_iff_dist_apply_le (half_pos he).le).mp (hN n hn m hm).le x

instance [IsUltrametricDist S] : IsUltrametricDist (ContractiveHom R S) where
  dist_triangle_max f g h := (dist_le_iff_dist_apply_le (by positivity)).mpr fun x =>
    (IsUltrametricDist.dist_triangle_max _ (g x) _).trans (max_le
      ((dist_le_iff_dist_apply_le (by positivity)).mp (le_max_left ..) x)
      ((dist_le_iff_dist_apply_le (by positivity)).mp (le_max_right ..) x))

theorem dist_le_one [IsUltrametricDist S] (f g :ContractiveHom R S) : dist f g ≤ 1 := by
  refine (dist_le_iff_dist_apply_le zero_le_one).mpr fun x => ?_
  rw [one_mul]
  refine (IsUltrametricDist.dist_triangle_max _ 0 _).trans ?_
  simpa using max_le (f.norm_le x) (g.norm_le x)

theorem dist_postcomp_le (h :ContractiveHom S T) (f g :ContractiveHom R S) :
    dist (h.comp f) (h.comp g) ≤ dist f g :=
  (dist_le_iff_dist_apply_le dist_nonneg).mpr fun x => (h.dist_le ..).trans (f.dist_apply_le g x)

theorem dist_precomp_le (h :ContractiveHom R S) (f g :ContractiveHom S T) :
    dist (f.comp h) (g.comp h) ≤ dist f g :=
  (dist_le_iff_dist_apply_le dist_nonneg).mpr fun x =>
    (f.dist_apply_le g (h x)).trans (mul_le_mul_of_nonneg_left (h.norm_le _) dist_nonneg)

theorem lipschitz_postcomp (h :ContractiveHom S T) :
    LipschitzWith 1 (fun f :ContractiveHom R S => h.comp f) :=
  LipschitzWith.mk_one h.dist_postcomp_le

theorem lipschitz_precomp (h :ContractiveHom R S) :
    LipschitzWith 1 (fun f :ContractiveHom S T => f.comp h) :=
  LipschitzWith.mk_one h.dist_precomp_le

theorem dist_comp_le [IsUltrametricDist T] (f g :ContractiveHom S T) (h k :ContractiveHom R S) :
    dist (f.comp h) (g.comp k) ≤ max (dist f g) (dist h k) :=
  (IsUltrametricDist.dist_triangle_max _ (g.comp h) _).trans
    (max_le_max (dist_precomp_le ..) (dist_postcomp_le ..))

theorem lipschitz_comp [IsUltrametricDist T] :
    LipschitzWith 1 (fun fg : (ContractiveHom S T) × (ContractiveHom R S) => fg.1.comp fg.2) :=
  LipschitzWith.mk_one fun _ _ => dist_comp_le ..

theorem dist_postcomp {h :ContractiveHom S T} (hi : Isometry h) (f g :ContractiveHom R S) :
    dist (h.comp f) (h.comp g) = dist f g := by
  refine (dist_postcomp_le ..).antisymm ((dist_le_iff_dist_apply_le dist_nonneg).mpr fun x => ?_)
  rw [← hi.dist_eq]
  exact (h.comp f).dist_apply_le (h.comp g) x

theorem dist_precomp {h :ContractiveHom R S} (hi : Isometry h) (hd : DenseRange h) (f g :ContractiveHom S T) :
    dist (f.comp h) (g.comp h) = dist f g := by
  refine (dist_precomp_le ..).antisymm ((dist_le_iff_dist_apply_le dist_nonneg).mpr ?_)
  intro y
  induction y using hd.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x =>
    rw [(AddMonoidHomClass.isometry_iff_norm h).mp hi x]
    exact (f.comp h).dist_apply_le (g.comp h) x

theorem isometry_extension_operator [CompleteSpace A] :
    Isometry (fun f :ContractiveHom R A => f.extension) := by
  have e (f :ContractiveHom R A) : f.extension.comp (toCompletion R) = f := ext (by simp)
  refine Isometry.of_dist_eq fun f g => ?_
  rw [← dist_precomp isometry_toCompletion denseRange_toCompletion, e, e]

theorem isometry_completion_operator :
    Isometry (fun f :ContractiveHom R S => f.completion) :=
  isometry_extension_operator.comp (Isometry.of_dist_eq (dist_postcomp isometry_toCompletion))

end OAI.Analysis.Nonarchimedean.ContractiveHom
end
-- <<< OAI.Analysis.Nonarchimedean.ContractiveHom.Metric


-- >>> OAI.Analysis.Nonarchimedean.MvBoundedSeries.Basic
section
/-!
# Multivariate power series with bounded coefficients

The supremum of the coefficient norms makes these series a normed algebra
over the coefficient ring. Completeness follows by taking coefficientwise
limits of Cauchy sequences.
-/

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean

/-- A formal power series with uniformly bounded coefficient norms. -/
structure MvBoundedSeries (σ R : Type*) [NormedCommRing R] [IsUltrametricDist R] where
  toSeries : MvPowerSeries σ R
  bound : ∃ c, ∀ d, ‖MvPowerSeries.coeff d toSeries‖ ≤ c

namespace MvBoundedSeries

open Filter
open scoped Topology

variable {σ R : Type*} [NormedCommRing R] [IsUltrametricDist R]

theorem toSeries_injective : Function.Injective
    (toSeries : MvBoundedSeries σ R → MvPowerSeries σ R) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

instance : Norm (MvBoundedSeries σ R) :=
  ⟨fun f => ⨆ d, ‖MvPowerSeries.coeff d f.toSeries‖⟩

theorem bddAbove_norm_coeff (f : MvBoundedSeries σ R) :
    BddAbove (Set.range fun d => ‖MvPowerSeries.coeff d f.toSeries‖) := by
  obtain ⟨c, hc⟩ := f.bound
  exact ⟨c, by rintro _ ⟨i, rfl⟩; exact hc i⟩

theorem norm_coeff_toSeries_le (f : MvBoundedSeries σ R) (d) :
    ‖MvPowerSeries.coeff d f.toSeries‖ ≤ ‖f‖ :=
  le_ciSup f.bddAbove_norm_coeff d

theorem supNorm_nonneg (f : MvBoundedSeries σ R) : 0 ≤ ‖f‖ :=
  (norm_nonneg _).trans (f.norm_coeff_toSeries_le 0)

theorem norm_le_iff_coeff_toSeries {f : MvBoundedSeries σ R} {c : ℝ} :
    ‖f‖ ≤ c ↔ ∀ d, ‖MvPowerSeries.coeff d f.toSeries‖ ≤ c :=
  ciSup_le_iff f.bddAbove_norm_coeff

/-- The coefficient norms of a formal series have a common upper bound. -/
def HasBoundedCoefficients (f : MvPowerSeries σ R) : Prop :=
  ∃ c, ∀ d, ‖MvPowerSeries.coeff d f‖ ≤ c

omit [IsUltrametricDist R] in
theorem HasBoundedCoefficients.monomial (d : σ →₀ ℕ) (a : R) :
    HasBoundedCoefficients (MvPowerSeries.monomial d a) := by
  classical
  refine ⟨‖a‖, fun i => ?_⟩
  rw [MvPowerSeries.coeff_monomial]
  split
  · exact le_rfl
  · simp

omit [IsUltrametricDist R] in
theorem HasBoundedCoefficients.C (a : R) :
    HasBoundedCoefficients (MvPowerSeries.C (σ := σ) a) :=
  HasBoundedCoefficients.monomial ..

theorem add_bound (f g : MvBoundedSeries σ R) (d) :
    ‖MvPowerSeries.coeff d (f.toSeries + g.toSeries)‖ ≤ max ‖f‖ ‖g‖ :=
  (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le_max (f.norm_coeff_toSeries_le d) (g.norm_coeff_toSeries_le d))

theorem neg_bound (f : MvBoundedSeries σ R) (d) :
    ‖MvPowerSeries.coeff d (-f.toSeries)‖ ≤ ‖f‖ :=
  (norm_neg _).trans_le (f.norm_coeff_toSeries_le d)

theorem mul_bound (f g : MvBoundedSeries σ R) (d) :
    ‖MvPowerSeries.coeff d (f.toSeries * g.toSeries)‖ ≤ ‖f‖ * ‖g‖ := by
  classical
  rw [MvPowerSeries.coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg f.supNorm_nonneg g.supNorm_nonneg)
  exact fun _ _ => (norm_mul_le ..).trans
    (mul_le_mul (f.norm_coeff_toSeries_le _) (g.norm_coeff_toSeries_le _) (norm_nonneg _) f.supNorm_nonneg)

/-- The subring of multivariate formal series with bounded coefficients. -/
def subring : Subring (MvPowerSeries σ R) := {
  carrier := { f | HasBoundedCoefficients f }
  zero_mem' := ⟨0, by simp⟩
, add_mem' hf hg := ⟨_, add_bound ⟨_, hf⟩ ⟨_, hg⟩⟩
  neg_mem' hf := ⟨_, neg_bound ⟨_, hf⟩⟩
  one_mem' := HasBoundedCoefficients.C ..
  mul_mem' hf hg := ⟨_, mul_bound ⟨_, hf⟩ ⟨_, hg⟩⟩
}

theorem mem_subring (f : MvBoundedSeries σ R) : f.toSeries ∈ subring := f.bound

instance : Zero (MvBoundedSeries σ R) :=
  ⟨⟨_, subring.zero_mem⟩⟩

instance : One (MvBoundedSeries σ R) :=
  ⟨⟨_, subring.one_mem⟩⟩

instance : Add (MvBoundedSeries σ R) :=
  ⟨fun x y => ⟨_, subring.add_mem x.mem_subring y.mem_subring⟩⟩

instance : Mul (MvBoundedSeries σ R) :=
  ⟨fun x y => ⟨_, subring.mul_mem x.mem_subring y.mem_subring⟩⟩

instance : Neg (MvBoundedSeries σ R) :=
  ⟨fun x => ⟨_, subring.neg_mem x.mem_subring⟩⟩

instance : Sub (MvBoundedSeries σ R) :=
  ⟨fun x y => ⟨_, subring.sub_mem x.mem_subring y.mem_subring⟩⟩

instance : Pow (MvBoundedSeries σ R) ℕ := ⟨fun x n =>
  ⟨_, subring.pow_mem x.mem_subring n⟩⟩

instance : NatCast (MvBoundedSeries σ R) :=
  ⟨fun n => ⟨_, HasBoundedCoefficients.C (n : R)⟩⟩

instance : IntCast (MvBoundedSeries σ R) :=
  ⟨fun n => ⟨_, HasBoundedCoefficients.C (n : R)⟩⟩

variable {A : Type*} [CommSemiring A] [Algebra A R]

instance (priority := low) : SMul A (MvBoundedSeries σ R) := ⟨fun a x => ⟨a • x.toSeries, by
  rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply]
  exact subring.mul_mem (HasBoundedCoefficients.C ..) x.mem_subring⟩⟩

instance : CommRing (MvBoundedSeries σ R) :=
  let cr := Function.Injective.commRing toSeries toSeries_injective
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => map_natCast (MvPowerSeries.C : R →+* MvPowerSeries σ R) _)
    (fun _ => map_intCast (MvPowerSeries.C : R →+* MvPowerSeries σ R) _)
  { toZero := inferInstance, toOne := inferInstance, toAdd := inferInstance, toMul := inferInstance,
    toNeg := inferInstance, toSub := inferInstance, npow := fun n x => x ^ n,
    nsmul := cr.nsmul, zsmul := cr.zsmul, natCast := NatCast.natCast, intCast := IntCast.intCast,
    left_distrib := fun a b c => toSeries_injective (mul_add _ _ _),
    right_distrib := fun a b c => toSeries_injective (add_mul _ _ _),
    zero_mul := fun a => toSeries_injective (zero_mul _),
    mul_zero := fun a => toSeries_injective (mul_zero _),
    mul_assoc := fun a b c => toSeries_injective (mul_assoc _ _ _),
    one_mul := fun a => toSeries_injective (one_mul _),
    mul_one := fun a => toSeries_injective (mul_one _),
    mul_comm := fun a b => toSeries_injective (mul_comm _ _),
    neg_add_cancel := fun a => toSeries_injective (neg_add_cancel _),
    sub_eq_add_neg := fun a b => toSeries_injective (sub_eq_add_neg _ _),
    nsmul_zero := cr.nsmul_zero, nsmul_succ := cr.nsmul_succ,
    zsmul_zero' := cr.zsmul_zero', zsmul_succ' := cr.zsmul_succ', zsmul_neg' := cr.zsmul_neg',
    npow_zero := fun a => toSeries_injective (pow_zero _),
    npow_succ := fun n a => toSeries_injective (pow_succ _ n),
    natCast_zero := cr.natCast_zero, natCast_succ := cr.natCast_succ,
    intCast_ofNat := cr.intCast_ofNat, intCast_negSucc := cr.intCast_negSucc,
    zero_add := fun a => toSeries_injective (zero_add _), add_assoc := cr.add_assoc, add_zero := cr.add_zero, add_comm := cr.add_comm }

/-- Forget the norm condition on a series. -/
def toSeriesHom : MvBoundedSeries σ R →+* MvPowerSeries σ R where
  toFun := toSeries
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem toSeriesHom_apply (f : MvBoundedSeries σ R) : toSeriesHom f = f.toSeries := rfl

/-- The ring homomorphism taking a coefficient to the corresponding constant series. -/
def constantHom : R →+* MvBoundedSeries σ R where
  toFun a := ⟨_, HasBoundedCoefficients.C a⟩
  map_one' := toSeries_injective (map_one (MvPowerSeries.C : R →+* MvPowerSeries σ R))
  map_mul' _ _ := toSeries_injective (map_mul (MvPowerSeries.C : R →+* MvPowerSeries σ R) _ _)
  map_zero' := toSeries_injective (map_zero (MvPowerSeries.C : R →+* MvPowerSeries σ R))
  map_add' _ _ := toSeries_injective (map_add (MvPowerSeries.C : R →+* MvPowerSeries σ R) _ _)

instance : Algebra A (MvBoundedSeries σ R) where
  algebraMap := constantHom.comp (algebraMap A R)
  commutes' _ _ := mul_comm _ _
  smul_def' a x := toSeries_injective (show
       a • x.toSeries = MvPowerSeries.C (algebraMap A R a) * x.toSeries by
    rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply])

theorem algebraMap_apply (a : A) :
    algebraMap A (MvBoundedSeries σ R) a = constantHom (algebraMap A R a) := rfl

theorem constantHom_eq_algebraMap :
    (constantHom : R →+* MvBoundedSeries σ R) = algebraMap R (MvBoundedSeries σ R) := rfl

instance {D : Type*} [CommSemiring D] [Algebra D R] [SMul A D] [IsScalarTower A D R] :
    IsScalarTower A D (MvBoundedSeries σ R) :=
  ⟨fun a d x => toSeries_injective (smul_assoc a d x.toSeries)⟩

instance : Inhabited (MvBoundedSeries σ R) := ⟨0⟩

@[simp] theorem toSeries_zero : (0 : MvBoundedSeries σ R).toSeries = 0 := rfl
@[simp] theorem toSeries_one : (1 : MvBoundedSeries σ R).toSeries = 1 := rfl
@[simp] theorem toSeries_add (x y : MvBoundedSeries σ R) :
    (x + y).toSeries = x.toSeries + y.toSeries := rfl
@[simp] theorem toSeries_neg (x : MvBoundedSeries σ R) : (-x).toSeries = -x.toSeries := rfl
@[simp] theorem toSeries_sub (x y : MvBoundedSeries σ R) :
    (x - y).toSeries = x.toSeries - y.toSeries := rfl
@[simp] theorem toSeries_mul (x y : MvBoundedSeries σ R) :
    (x * y).toSeries = x.toSeries * y.toSeries := rfl
@[simp] theorem toSeries_pow (x : MvBoundedSeries σ R) (n : ℕ) :
    (x ^ n).toSeries = x.toSeries ^ n := rfl

@[simp] theorem toSeries_smul (a : A) (x : MvBoundedSeries σ R) :
    (a • x).toSeries = a • x.toSeries := rfl

@[simp] theorem toSeries_constantHom (a : R) :
    (constantHom a : MvBoundedSeries σ R).toSeries = MvPowerSeries.C a := rfl

@[simp] theorem toSeries_algebraMap (a : A) :
    (algebraMap A (MvBoundedSeries σ R) a).toSeries = MvPowerSeries.C (algebraMap A R a) := rfl

theorem neg_le (f : MvBoundedSeries σ R) : ‖-f‖ ≤ ‖f‖ :=
  norm_le_iff_coeff_toSeries.mpr (neg_bound f)

theorem isNonarchimedean_norm (f g : MvBoundedSeries σ R) : ‖f + g‖ ≤ max ‖f‖ ‖g‖ :=
  norm_le_iff_coeff_toSeries.mpr (add_bound f g)

/-- The norm on series, bundled as a ring norm. -/
def ringNorm : RingNorm (MvBoundedSeries σ R) := {
  toFun := norm
  map_zero' := le_antisymm (norm_le_iff_coeff_toSeries.mpr (by simp)) (supNorm_nonneg _)
, add_le' f g := (isNonarchimedean_norm f g).trans (max_le (le_add_of_nonneg_right (supNorm_nonneg g))
    (le_add_of_nonneg_left (supNorm_nonneg f)))
  neg' f := le_antisymm (neg_le f) (by simpa only [neg_neg] using neg_le (-f))
  mul_le' f g := norm_le_iff_coeff_toSeries.mpr (mul_bound f g)
  eq_zero_of_map_eq_zero' f h := toSeries_injective (MvPowerSeries.ext fun d =>
    norm_le_zero_iff.mp ((f.norm_coeff_toSeries_le d).trans h.le))
}

instance : NormedCommRing (MvBoundedSeries σ R) :=
  { (inferInstance : CommRing (MvBoundedSeries σ R)) with
    norm := norm
    dist := fun x y => norm (x - y)
    dist_self := fun x => by change norm (x - x) = 0; rw [sub_self]; exact ringNorm.map_zero'
    dist_comm := fun x y => by change norm (x - y) = norm (y - x); rw [← neg_sub]; exact ringNorm.neg' _
    dist_triangle := fun x y z => by
      change norm (x - z) ≤ norm (x - y) + norm (y - z)
      rw [show x - z = (x - y) + (y - z) by abel]; exact ringNorm.add_le' _ _
    dist_eq := fun x y => by
      change norm (x - y) = norm (-x + y)
      rw [show -x + y = -(x - y) by abel]; exact (ringNorm.neg' _).symm
    eq_of_dist_eq_zero := fun {x y} h => sub_eq_zero.mp (ringNorm.eq_zero_of_map_eq_zero' (x - y) h)
    norm_mul_le := ringNorm.mul_le' }

instance : IsUltrametricDist (MvBoundedSeries σ R) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm isNonarchimedean_norm

/-- Evaluate a coefficient as a continuous linear function of the series. -/
def coeff (d : σ →₀ ℕ) : MvBoundedSeries σ R →L[R] R :=
  LinearMap.mkContinuous
    { toFun := fun f => MvPowerSeries.coeff d f.toSeries
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun f =>
      (f.norm_coeff_toSeries_le d).trans (one_mul _).ge

theorem coeff_def (f : MvBoundedSeries σ R) (d : σ →₀ ℕ) :
    coeff d f = MvPowerSeries.coeff d f.toSeries := rfl

theorem ext {f g : MvBoundedSeries σ R} (h : ∀ d, coeff d f = coeff d g) : f = g :=
  toSeries_injective (MvPowerSeries.ext h)

theorem norm_coeff_le (f : MvBoundedSeries σ R) (d : σ →₀ ℕ) :
    ‖coeff d f‖ ≤ ‖f‖ :=
  f.norm_coeff_toSeries_le d

theorem norm_eq (f : MvBoundedSeries σ R) :
    ‖f‖ = ⨆ d, ‖coeff d f‖ := rfl

theorem norm_le_iff {f : MvBoundedSeries σ R} {c : ℝ} :
    ‖f‖ ≤ c ↔ ∀ d, ‖coeff d f‖ ≤ c :=
  norm_le_iff_coeff_toSeries

@[simp] theorem coeff_smul (a : A) (f : MvBoundedSeries σ R) (d : σ →₀ ℕ) :
    coeff d (a • f) = a • coeff d f := rfl

instance {D : Type*} [SeminormedCommRing D] [Algebra D R] [IsBoundedSMul D R] :
    IsBoundedSMul D (MvBoundedSeries σ R) :=
  IsBoundedSMul.of_norm_smul_le fun a f => norm_le_iff.mpr fun d =>
    (norm_smul_le a (coeff d f)).trans
      (mul_le_mul_of_nonneg_left (norm_coeff_le ..) (norm_nonneg _))

instance {K : Type*} [NormedField K] [NormedAlgebra K R] :
    NormedAlgebra K (MvBoundedSeries σ R) :=
  .mk (fun _ _ => norm_smul_le ..)

instance [Nontrivial R] : Nontrivial (MvBoundedSeries σ R) :=
  toSeriesHom.domain_nontrivial

theorem constantHom_injective : Function.Injective (constantHom : R →+* MvBoundedSeries σ R) :=
  fun _ _ h => MvPowerSeries.C_injective (σ := σ) (congrArg toSeries h)

instance (p : ℕ) [CharP R p] : CharP (MvBoundedSeries σ R) p := by
  constructor
  intro n
  rw [← map_natCast (constantHom : R →+* MvBoundedSeries σ R) n,
    map_eq_zero_iff _ constantHom_injective, CharP.cast_eq_zero_iff R p]

/-- Series with given coefficients. -/
def ofCoeff (a : (σ →₀ ℕ) → R)
    (ha : ∃ c, ∀ d, ‖a d‖ ≤ c) :
    MvBoundedSeries σ R :=
  ⟨a, ha⟩

@[simp] theorem coeff_ofCoeff (a : (σ →₀ ℕ) → R) (ha) (d : σ →₀ ℕ) :
    coeff d (ofCoeff (σ := σ) a ha) = a d := rfl

theorem coeff_mul [DecidableEq σ] (d : σ →₀ ℕ) (f g : MvBoundedSeries σ R) :
    coeff d (f * g) = ∑ p ∈ Finset.antidiagonal d, coeff p.1 f * coeff p.2 g :=
  MvPowerSeries.coeff_mul ..

theorem coeff_constantHom [DecidableEq σ] (d : σ →₀ ℕ) (a : R) :
    coeff d (constantHom a : MvBoundedSeries σ R) = if d = 0 then a else 0 :=
  MvPowerSeries.coeff_C ..

/-- Monomial as a linear map. -/
def monomial (d : σ →₀ ℕ) : R →ₗ[R] MvBoundedSeries σ R where
  toFun a := ⟨_, HasBoundedCoefficients.monomial d a⟩
  map_add' a b := toSeries_injective (map_add (MvPowerSeries.monomial d) a b)
  map_smul' a b := toSeries_injective (map_smul (MvPowerSeries.monomial d) a b)

@[simp] theorem toSeries_monomial (d : σ →₀ ℕ) (a : R) :
    (monomial d a : MvBoundedSeries σ R).toSeries = MvPowerSeries.monomial d a := rfl

theorem coeff_monomial [DecidableEq σ] (d e : σ →₀ ℕ) (a : R) :
    coeff d (monomial e a : MvBoundedSeries σ R) = if d = e then a else 0 :=
  MvPowerSeries.coeff_monomial ..

@[simp] theorem norm_monomial (d : σ →₀ ℕ) (a : R) :
    ‖(monomial d a : MvBoundedSeries σ R)‖ = ‖a‖ := by
  classical
  let f : MvBoundedSeries σ R := monomial d a
  apply le_antisymm
  · rw [norm_le_iff]
    intro e
    rw [coeff_monomial]
    split
    · subst e; exact le_rfl
    · simp
  · simpa [f, coeff_monomial] using norm_coeff_le f d

theorem monomial_zero (a : R) : (monomial 0 a : MvBoundedSeries σ R) = constantHom a := rfl

theorem norm_constantHom (a : R) : ‖(constantHom a : MvBoundedSeries σ R)‖ = ‖a‖ := by
  rw [← monomial_zero, norm_monomial]

theorem norm_one_eq : ‖(1 : MvBoundedSeries σ R)‖ = ‖(1 : R)‖ :=
  norm_constantHom (σ := σ) 1

instance [NormOneClass R] : NormOneClass (MvBoundedSeries σ R) :=
  ⟨norm_one_eq.trans norm_one⟩

def X (i : σ) : MvBoundedSeries σ R :=
  monomial (Finsupp.single i 1) 1

@[simp] theorem toSeries_X (i : σ) :
    (X i : MvBoundedSeries σ R).toSeries = MvPowerSeries.X i := rfl

theorem coeff_X [DecidableEq σ] (d : σ →₀ ℕ) (i : σ) :
    coeff d (X i : MvBoundedSeries σ R) = if d = Finsupp.single i 1 then 1 else 0 :=
  coeff_monomial d _ _

theorem norm_X_eq (i : σ) :
    ‖(X i : MvBoundedSeries σ R)‖ = ‖(1 : R)‖ := by simp [X]

@[simp] theorem norm_X [NormOneClass R] (i : σ) :
    ‖(X i : MvBoundedSeries σ R)‖ = 1 := by simp [norm_X_eq]

instance [CompleteSpace R] : CompleteSpace (MvBoundedSeries σ R) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have h (d) : ∃ a, Tendsto (fun n => coeff d (u n)) atTop (𝓝 a) :=
    cauchySeq_tendsto_of_complete
      ((coeff d : MvBoundedSeries σ R →L[R] R).uniformContinuous.comp_cauchySeq hu)
  choose a ha using h
  have near (ε : ℝ) (hε : 0 < ε) :
      ∃ N, ∀ n ≥ N, ∀ d, ‖coeff d (u n) - a d‖ ≤ ε := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun n hn d => le_of_tendsto
      (tendsto_const_nhds.sub (ha d)).norm ?_⟩
    exact (eventually_ge_atTop N).mono fun m hm =>
      (norm_coeff_le (u n - u m) d).trans (by rw [← dist_eq_norm]; exact (hN n hn m hm).le)
  have ah : ∃ c, ∀ d, ‖a d‖ ≤ c := by
    obtain ⟨N, hN⟩ := near 1 one_pos
    refine ⟨‖u N‖ + 1, fun d => ?_⟩
    rw [← sub_sub_cancel (coeff d (u N)) (a d)]
    exact (norm_sub_le ..).trans (add_le_add (norm_coeff_le ..) (hN N le_rfl d))
  refine ⟨ofCoeff a ah, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := near _ (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm_sub]
  exact lt_of_le_of_lt (norm_le_iff.mpr (hN n hn)) (half_lt_self hε)

end MvBoundedSeries

end OAI.Analysis.Nonarchimedean
end
-- <<< OAI.Analysis.Nonarchimedean.MvBoundedSeries.Basic


-- >>> OAI.Analysis.Nonarchimedean.MvBoundedSeries.Map
section
/-!
# Coefficient maps on bounded power series

The constant embedding, the constant coefficient and the action of a contractive
map on coefficients are all contractive ring homomorphisms.
-/

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.MvBoundedSeries

open Filter
open scoped Topology

variable {σ R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

instance [NormOneLeOne R] : NormOneLeOne (MvBoundedSeries σ R) := ⟨norm_one_eq.trans_le norm_one_le⟩

theorem norm_X_le [NormOneLeOne R] (i : σ) :
    ‖(X i : MvBoundedSeries σ R)‖ ≤ 1 :=
  (norm_X_eq _).trans_le norm_one_le

/-- Constant embedding. -/
def C :ContractiveHom R (MvBoundedSeries σ R) :=
  ⟨constantHom, fun a => (norm_constantHom a).le⟩

theorem constantHom_eq_C : (constantHom : R →+* MvBoundedSeries σ R) = C.toRingHom := rfl

theorem algebraMap_eq_C {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    algebraMap A (MvBoundedSeries σ R) a = C (algebraMap A R a) := rfl

theorem C_mul (a : R) (f : MvBoundedSeries σ R) : C a * f = a • f :=
  (Algebra.smul_def a f).symm

@[simp] theorem norm_C (a : R) : ‖(C a : MvBoundedSeries σ R)‖ = ‖a‖ := norm_constantHom a

theorem isometry_C : Isometry (C :ContractiveHom R (MvBoundedSeries σ R)) :=
  (AddMonoidHomClass.isometry_iff_norm _).mpr norm_C

theorem C_injective : Function.Injective (C :ContractiveHom R (MvBoundedSeries σ R)) := constantHom_injective

@[simp] theorem toSeries_C (a : R) :
    (C a : MvBoundedSeries σ R).toSeries = MvPowerSeries.C a := rfl

theorem coeff_C [DecidableEq σ] (d : σ →₀ ℕ) (a : R) :
    coeff d (C a : MvBoundedSeries σ R) = if d = 0 then a else 0 := coeff_constantHom d a

@[simp] theorem coeff_C_mul (d : σ →₀ ℕ) (a : R) (f : MvBoundedSeries σ R) :
    coeff d (C a * f) = a * coeff d f := by rw [C_mul, coeff_smul, smul_eq_mul]

@[simp] theorem coeff_mul_C (d : σ →₀ ℕ) (a : R) (f : MvBoundedSeries σ R) :
    coeff d (f * C a) = coeff d f * a := by rw [mul_comm, coeff_C_mul, mul_comm]

/-- Projection to the constant term. -/
def constantCoeff :ContractiveHom (MvBoundedSeries σ R) R :=
  ⟨MvPowerSeries.constantCoeff.comp toSeriesHom, fun f =>
    norm_coeff_le f 0⟩

theorem coeff_zero_eq (f : MvBoundedSeries σ R) :
    coeff 0 f = constantCoeff f := rfl

@[simp] theorem constantCoeff_toSeries (f : MvBoundedSeries σ R) :
    MvPowerSeries.constantCoeff f.toSeries = constantCoeff f := rfl

@[simp] theorem constantCoeff_C (a : R) :
    constantCoeff (C a : MvBoundedSeries σ R) = a := by
  classical
  rw [← coeff_zero_eq, coeff_C, ite_eq_left rfl]

@[simp] theorem constantCoeff_comp_C :
    constantCoeff.comp (C :ContractiveHom R (MvBoundedSeries σ R)) =
      .id R := ContractiveHom.ext (constantCoeff_C (σ := σ))

@[simp] theorem constantCoeff_X (i : σ) :
    constantCoeff (X i : MvBoundedSeries σ R) = 0 := by
  classical
  rw [← coeff_zero_eq, coeff_X, ite_eq_right (Ne.symm (by simp))]

@[simp] theorem constantCoeff_smul {A : Type*} [CommSemiring A] [Algebra A R]
    (a : A) (f : MvBoundedSeries σ R) :
    constantCoeff (a • f) = a • constantCoeff f := rfl

@[simp] theorem constantCoeff_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    constantCoeff (algebraMap A (MvBoundedSeries σ R) a) = algebraMap A R a :=
  constantCoeff_C _

/-- Build a contracting homomorphism into the BoundedSeries algebra, from series data. -/
def mkHom {D : Type*} [SeminormedRing D] (f : D →+* MvPowerSeries σ R)
    (hb : ∀ a d, ‖MvPowerSeries.coeff d (f a)‖ ≤ ‖a‖)
    :ContractiveHom D (MvBoundedSeries σ R) where
  toFun a := ⟨f a, ⟨_, hb a⟩⟩
  map_zero' := toSeries_injective (map_zero f)
  map_one' := toSeries_injective (map_one f)
  map_add' a b := toSeries_injective (map_add f a b)
  map_mul' a b := toSeries_injective (map_mul f a b)
  norm_le' a := norm_le_iff.mpr (hb a)

@[simp] theorem toSeries_mkHom {D : Type*} [SeminormedRing D]
    (f : D →+* MvPowerSeries σ R) (hb) (a) :
    (mkHom (σ := σ) f hb a).toSeries = f a := rfl

variable (φ :ContractiveHom R S)

/-- Map coefficients. -/
def map :ContractiveHom (MvBoundedSeries σ R) (MvBoundedSeries σ S) :=
  mkHom ((MvPowerSeries.map φ.toRingHom).comp toSeriesHom)
    fun f d => (φ.norm_le (coeff d f)).trans (norm_coeff_le f d)

@[simp] theorem toSeries_map (f : MvBoundedSeries σ R) :
    (map φ f).toSeries = MvPowerSeries.map φ.toRingHom f.toSeries := rfl

@[simp] theorem coeff_map (f : MvBoundedSeries σ R) (d) :
    coeff d (map φ f) = φ (coeff d f) := rfl

@[simp] theorem constantCoeff_map (f : MvBoundedSeries σ R) :
    constantCoeff (map φ f) = φ (constantCoeff f) := rfl

@[simp] theorem map_C (a : R) :
    map (σ := σ) φ (C a) = C (φ a) :=
  toSeries_injective (MvPowerSeries.map_C ..)

@[simp] theorem map_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    map (σ := σ) φ (algebraMap _ _ a) = C (φ (algebraMap _ _ a)) := map_C φ _

@[simp] theorem map_monomial (d) (a : R) :
    map (σ := σ) φ (monomial d a) = monomial d (φ a) :=
  toSeries_injective (MvPowerSeries.map_monomial ..)

@[simp] theorem map_X (i : σ) :
    map (σ := σ) φ (X i) = X i :=
  toSeries_injective (MvPowerSeries.map_X ..)

@[simp] theorem map_smulₛₗ (a : R) (f : MvBoundedSeries σ R) :
    map φ (a • f) = φ a • map φ f := by rw [← C_mul, map_mul, map_C, C_mul]

@[simp] theorem map_id : map (σ := σ) (ContractiveHom.id R) = .id _ := rfl

theorem map_comp (ψ :ContractiveHom S T) :
    map (σ := σ) (ψ.comp φ) = (map ψ).comp (map φ) := rfl

variable {φ}

theorem map_injective (h : Function.Injective φ) :
    Function.Injective (map (σ := σ) φ) := by
  intro f g he
  apply MvBoundedSeries.ext; intro d
  apply h
  rw [← coeff_map, ← coeff_map, he]

theorem isometry_map (h : Isometry φ) :
    Isometry (map (σ := σ) φ) := by
  rw [AddMonoidHomClass.isometry_iff_norm] at h ⊢
  intro f
  rw [norm_eq, norm_eq]; congr 1; funext d; rw [coeff_map, h]

/-- Map an isometric isomorphism. -/
def mapEquiv (φ :IsometricRingEquiv R S) :IsometricRingEquiv (MvBoundedSeries σ R) (MvBoundedSeries σ S) :=
  .ofHomInv (map φ.hom) (map φ.symm.hom)
    (by rw [← map_comp]; simp) (by rw [← map_comp]; simp)

@[simp] theorem mapEquiv_apply (φ :IsometricRingEquiv R S) (f : MvBoundedSeries σ R) :
    mapEquiv φ f = map φ.hom f := rfl

@[simp] theorem mapEquiv_symm (φ :IsometricRingEquiv R S) :
    (mapEquiv (σ := σ) φ).symm = mapEquiv φ.symm := rfl

end OAI.Analysis.Nonarchimedean.MvBoundedSeries
end
-- <<< OAI.Analysis.Nonarchimedean.MvBoundedSeries.Map

