import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Group.Subgroup.Basic
import New.Congruences.FirstOrder.ArrangementCones

/-!
# The points of a coset of a lattice in an open simplicial cone

For the cited input `ERH.DeligneRibetInput` (`New/Congruences/FirstOrder/OddClasses.lean`), on the
elementary route of Shintani and Cassou-Noguès
(`erh/designs/formalisation-split-odd-class-inputs-erh-27.md`, prerequisite DR-4, first half: the
step from a cone of `ShintaniCones.lean` to the series over `ℕ ^ s` treated in DR-2).

Let `s` be a linearly independent finite set of vectors over a linearly ordered field with a floor
function (for instance `ℚ`), `openCone 𝕜 s` the set of their combinations with positive
coefficients and `box 𝕜 s` the set of their combinations with coefficients in `(0, 1]`.

* `New.OddPart.Arrangement.existsUnique_box_add`: every point of the open cone is `y + ∑ m v • v`
  for exactly one `y` of the box and one family of natural numbers `m`.
* `New.OddPart.Arrangement.conePointsEquiv`: for an additive subgroup `Λ` containing `s` and a
  point `x₀`, the map `(y, m) ↦ y + ∑ m v • v` is a bijection from
  `((x₀ + Λ) ∩ box) × (s → ℕ)` to `(x₀ + Λ) ∩ openCone`.

So a sum over the points of a coset of a lattice in a cone is a finite sum, over the points of the
coset in the box, of sums over `ℕ ^ s`.
-/

open Finset

namespace New.OddPart.Arrangement

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The half-open box on a finite set of vectors: the combinations with coefficients in
`(0, 1]`. -/
def box (𝕜 : Type*) {V : Type*} [Field 𝕜] [LinearOrder 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (s : Finset V) : Set V :=
  {x | ∃ c : s → 𝕜, (∀ v, 0 < c v ∧ c v ≤ 1) ∧ x = ∑ v : s, c v • (v : V)}

/-- The open cone, with the coefficients indexed by the generators. -/
lemma mem_openCone_iff {s : Finset V} {x : V} :
    x ∈ openCone 𝕜 s ↔ ∃ c : s → 𝕜, (∀ v, 0 < c v) ∧ x = ∑ v : s, c v • (v : V) := by
  classical
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun v ↦ c v, fun v ↦ hc v v.2, (sum_coe_sort s fun v ↦ c v • v).symm⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun v ↦ if h : v ∈ s then c ⟨v, h⟩ else 0, fun v hv ↦ by simpa [hv] using hc ⟨v, hv⟩,
      ?_⟩
    rw [← sum_coe_sort s]
    exact sum_congr rfl fun v _ ↦ by simp

lemma box_subset_openCone (s : Finset V) : box 𝕜 s ⊆ openCone 𝕜 s := by
  rintro x ⟨c, hc, rfl⟩
  exact mem_openCone_iff.2 ⟨c, fun v ↦ (hc v).1, rfl⟩

variable [IsStrictOrderedRing 𝕜]

/-- Adding nonnegative integer multiples of the generators to a point of the box gives a point of
the open cone. -/
lemma add_sum_nsmul_mem_openCone {s : Finset V} {y : V} (hy : y ∈ box 𝕜 s) (m : s → ℕ) :
    y + ∑ v : s, m v • (v : V) ∈ openCone 𝕜 s := by
  obtain ⟨c, hc, rfl⟩ := hy
  refine mem_openCone_iff.2 ⟨fun v ↦ c v + m v, fun v ↦ ?_, ?_⟩
  · have := (hc v).1
    have : (0 : 𝕜) ≤ m v := Nat.cast_nonneg _
    positivity
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ ↦ by rw [add_smul, Nat.cast_smul_eq_nsmul]

variable [FloorRing 𝕜]

/-- **Every point of an open simplicial cone is a point of the box plus a unique nonnegative
integer combination of the generators.** -/
theorem existsUnique_box_add {s : Finset V} (hs : LinearIndepOn 𝕜 id (s : Set V)) {x : V}
    (hx : x ∈ openCone 𝕜 s) :
    ∃! p : V × (s → ℕ), p.1 ∈ box 𝕜 s ∧ x = p.1 + ∑ v : s, p.2 v • (v : V) := by
  obtain ⟨c, hc, rfl⟩ := mem_openCone_iff.1 hx
  have hli : LinearIndependent 𝕜 (fun v : s ↦ (v : V)) := hs
  have hceil : ∀ v : s, 1 ≤ ⌈c v⌉₊ := fun v ↦ Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (hc v)).ne'
  have hcast : ∀ v : s, ((⌈c v⌉₊ - 1 : ℕ) : 𝕜) = (⌈c v⌉₊ : 𝕜) - 1 := fun v ↦ by
    rw [Nat.cast_sub (hceil v), Nat.cast_one]
  refine ⟨(∑ v : s, (c v - ((⌈c v⌉₊ - 1 : ℕ) : 𝕜)) • (v : V), fun v ↦ ⌈c v⌉₊ - 1),
    ⟨⟨fun v ↦ c v - ((⌈c v⌉₊ - 1 : ℕ) : 𝕜), fun v ↦ ?_, rfl⟩, ?_⟩, ?_⟩
  · have h1 := Nat.le_ceil (c v)
    have h2 := Nat.ceil_lt_add_one (hc v).le
    simp only [hcast]
    constructor <;> linarith
  · simp only
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ ↦ by rw [← Nat.cast_smul_eq_nsmul 𝕜, ← add_smul, sub_add_cancel]
  · rintro ⟨y, m⟩ ⟨⟨d, hd, rfl⟩, hx'⟩
    simp only at hx'
    -- compare coefficients
    have hcoef : ∀ v : s, c v = d v + m v := by
      have h0 : ∑ v : s, (c v - (d v + m v)) • (v : V) = 0 := by
        simp only [sub_smul, add_smul, sum_sub_distrib, sum_add_distrib, Nat.cast_smul_eq_nsmul]
        rw [hx']
        abel
      intro v
      exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h0 v)
    have hm : ∀ v : s, m v = ⌈c v⌉₊ - 1 := by
      intro v
      have h1 := (hd v).1
      have h2 := (hd v).2
      have h3 : ⌈c v⌉₊ = m v + 1 := by
        rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _), hcoef v]
        constructor
        · rw [Nat.succ_sub_one]
          linarith
        · push_cast
          linarith
      omega
    refine Prod.ext ?_ (funext hm)
    simp only
    refine sum_congr rfl fun v _ ↦ ?_
    rw [← hm v, hcoef v, add_sub_cancel_right]

/-- Membership of a coset of a subgroup containing the generators is not changed by adding integer
multiples of the generators. -/
lemma add_sum_nsmul_sub_mem_iff {s : Finset V} (Λ : AddSubgroup V) (hsΛ : ∀ v ∈ s, v ∈ Λ)
    (x₀ y : V) (m : s → ℕ) : y + ∑ v : s, m v • (v : V) - x₀ ∈ Λ ↔ y - x₀ ∈ Λ := by
  have h : ∑ v : s, m v • (v : V) ∈ Λ :=
    Λ.sum_mem fun v _ ↦ Λ.nsmul_mem (hsΛ v v.2) _
  have e : y + ∑ v : s, m v • (v : V) - x₀ = (y - x₀) + ∑ v : s, m v • (v : V) := by abel
  rw [e]
  exact ⟨fun h' ↦ by simpa using Λ.sub_mem h' h, fun h' ↦ Λ.add_mem h' h⟩

/-- **The points of a coset of a lattice in an open simplicial cone.** For a subgroup `Λ`
containing the linearly independent generators `s`, the map `(y, m) ↦ y + ∑ m v • v` is a
bijection from the points of `x₀ + Λ` in the box, times `s → ℕ`, to the points of `x₀ + Λ` in the
open cone. -/
noncomputable def conePointsEquiv {s : Finset V} (hs : LinearIndepOn 𝕜 id (s : Set V))
    (Λ : AddSubgroup V) (hsΛ : ∀ v ∈ s, v ∈ Λ) (x₀ : V) :
    {y : V // y ∈ box 𝕜 s ∧ y - x₀ ∈ Λ} × (s → ℕ) ≃ {x : V // x ∈ openCone 𝕜 s ∧ x - x₀ ∈ Λ} :=
  Equiv.ofBijective
    (fun p ↦ ⟨p.1.1 + ∑ v : s, p.2 v • (v : V), add_sum_nsmul_mem_openCone p.1.2.1 p.2,
      (add_sum_nsmul_sub_mem_iff Λ hsΛ x₀ p.1.1 p.2).2 p.1.2.2⟩)
    (by
      constructor
      · rintro ⟨⟨y, hy⟩, m⟩ ⟨⟨y', hy'⟩, m'⟩ h
        have hx := add_sum_nsmul_mem_openCone (𝕜 := 𝕜) hy.1 m
        have h1 := (existsUnique_box_add hs hx).unique (y₁ := (y, m)) (y₂ := (y', m'))
          ⟨hy.1, rfl⟩ ⟨hy'.1, congrArg Subtype.val h⟩
        simp only [Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        rfl
      · rintro ⟨x, hx, hxΛ⟩
        obtain ⟨⟨y, m⟩, ⟨hy, rfl⟩, -⟩ := existsUnique_box_add hs hx
        exact ⟨(⟨y, hy, (add_sum_nsmul_sub_mem_iff Λ hsΛ x₀ y m).1 hxΛ⟩, m), rfl⟩)

@[simp]
lemma conePointsEquiv_apply {s : Finset V} (hs : LinearIndepOn 𝕜 id (s : Set V))
    (Λ : AddSubgroup V) (hsΛ : ∀ v ∈ s, v ∈ Λ) (x₀ : V)
    (p : {y : V // y ∈ box 𝕜 s ∧ y - x₀ ∈ Λ} × (s → ℕ)) :
    (conePointsEquiv hs Λ hsΛ x₀ p : V) = p.1.1 + ∑ v : s, p.2 v • (v : V) := rfl

end New.OddPart.Arrangement
