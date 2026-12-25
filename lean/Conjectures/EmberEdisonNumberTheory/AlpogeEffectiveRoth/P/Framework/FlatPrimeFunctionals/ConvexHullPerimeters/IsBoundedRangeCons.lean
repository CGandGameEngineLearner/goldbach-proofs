module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.PostNode

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
variable {B V : Type} {D : NodePosSigmaData B}

def xIdentity_24 (D : NodePosSigmaData B) : Q D → EuclideanPlane := Sum.elim D.pos (Sum.elim (fun j => D.pos (D.submatrixEqMul j)) D.normEqCastGt)

open Classical in
def inrInProof_4 (V : Type) [Fintype V] (r : Q D → Prop) : Finset (V ⊕ Q D) := {p | ∃ q, p = .inr q ∧ r q}

variable [Fintype V] {r r' : Q D → Prop}

@[simp] theorem inlNotMemInr (v : V) : (Sum.inl v : V ⊕ Q D) ∉ inrInProof_4 V r := by simp [inrInProof_4]
@[simp] theorem inrIff {q : Q D} : (Sum.inr q : V ⊕ Q D) ∈ inrInProof_4 V r ↔ r q := by simp [inrInProof_4]

theorem inrInclusion (h : ∀ q, r q → r' q) : inrInProof_4 V r ⊆ inrInProof_4 V r' := by
  rintro (v | q) hp
  · exact absurd hp (inlNotMemInr v)
  · exact inrIff.2 (h q (inrIff.1 hp))

theorem inrEqXIdentity (y : V → EuclideanPlane) : D.elimPos_2 y '' (inrInProof_4 V r : Finset _) = xIdentity_24 D '' {q | r q} := by
  ext x
  constructor
  · rintro ⟨v | q, hp, rfl⟩
    · exact absurd hp (inlNotMemInr v)
    · exact ⟨q, inrIff.1 hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨.inr q, inrIff.2 hq, rfl⟩

theorem bornologyIsBounded (r : Q D → Prop) : Bornology.IsBounded (xIdentity_24 D '' {q | r q}) := (Set.toFinite _).isBounded

theorem bornologyIsBounded_2 (b : B) : Bornology.IsBounded (D.valuationIdentity_11 b) :=
  (Set.toFinite (D.pos '' {a | D.node a = b})).isBounded

theorem xIdentityIdentity (b : B) : xIdentity_24 D '' {q | q.isLeft ∧ mulEqZero D q = b} = D.valuationIdentity_11 b := by
  ext x
  constructor
  · rintro ⟨a | j, hq, rfl⟩
    · exact ⟨a, hq.2, rfl⟩
    · simp at hq
  · rintro ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨rfl, ha⟩, rfl⟩

theorem xIdentityIdentity_2 (j : D.J) : sinInProof (xIdentity_24 D '' {q | q = .inr (.inl j) ∨ q = .inr (.inr j)}) = D.lengthInProof j := by
  rw [NodePosSigmaData.lengthInProof, ← vleftEqDist, vleftEqRange]
  congr 1
  rw [show {q : Q D | q = .inr (.inl j) ∨ q = .inr (.inr j)} = {.inr (.inl j), .inr (.inr j)} from rfl,
    Set.image_pair, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
  rfl

theorem xIdentityEqZero (q₀ : Q D) : sinInProof (xIdentity_24 D '' {q | q = q₀}) = 0 := by
  rw [show {q : Q D | q = q₀} = {q₀} from rfl, Set.image_singleton, valueEqZero_55]

theorem xIdentityLePos [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.ValuationCondition ε γ₀) (i : D.C) :
    sinInProof (xIdentity_24 D '' {q | elimInProof_24 D q = some i}) ≤ sinInProof (D.pos '' {a | D.optionInProof a = some i}) := by
  refine eqEmptyOrNonemptyValueNonnegLe ?_ (Set.toFinite _).isBounded
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact ⟨a, hq, rfl⟩
  · exact ⟨D.submatrixEqMul j, (hD.hOptionIdentity j).trans hq, rfl⟩
  · exact nomatch hq

theorem xIdentityBound [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.ValuationCondition ε γ₀) {b : B} (h : ∀ q, r q → mulEqZero D q = b) :
    sinInProof (xIdentity_24 D '' {q | r q}) ≤ sinInProof (D.valuationIdentity_11 b) := by
  rw [← convexHullIdentity (bornologyIsBounded_2 b)]
  refine eqEmptyOrNonemptyValueNonnegLe ?_ (isBounded_convexHull.2 (bornologyIsBounded_2 b))
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact subset_convexHull ℝ _ ⟨a, h _ hq, rfl⟩
  · exact subset_convexHull ℝ _ ⟨D.submatrixEqMul j, h _ hq, rfl⟩
  · exact h _ hq ▸ hD.rMembership j

end ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
