import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.TorsionDistance

namespace LanglandsBCKit.LocalInterfaces

/-! Count the stabilizer of each point two ways. Its orbit lies in
the primitive division polynomial of the remaining depth. Its fiber
lies in a polynomial of degree the complementary power of q.
The two bounds multiply to the inertia order. -/

noncomputable section
namespace LanglandsBCLocal.Local.TorsionOrbit

open ValuativeRel Polynomial Tower MulAction

variable {K E : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field E] [Algebra K E]
  {π : K} {x : ℕ → E} {d : ℕ} (o : TorsionOrbit π x d)
include o

theorem tail {j k : ℕ} (h : j+k = d) :
    TorsionOrbit π (fun n => x (j+n)) k := by
  refine ⟨o.base,?_,?_,?_⟩
  · intro i hi
    rw [← Nat.add_assoc]
    exact o.step (j+i) (by omega)
  · rw [h]
    exact o.last
  · rw [← Nat.add_assoc,h]
    exact o.zero

theorem stabilizerBound (I : Subgroup (E ≃ₐ[K] E))
    (sep : ∀ s ∈ I, s (x 0) = x 0 → s = 1) {j : ℕ} (hj : j ≤ d) :
    Nat.card (stabilizer I (x j)) ≤ residueSize K ^ j := by
  classical
  obtain ⟨p,hp,hs⟩ := o.iterate hj
  let f := p - C (x j)
  have hd : f.natDegree = residueSize K ^ j := natDegree_sub_C.trans hp
  have hf := ne_zero_of_natDegree_gt
    ((Nat.pow_pos (Nat.zero_lt_of_lt (residueSizeGt K))).trans_eq hd.symm)
  have hit (s : stabilizer I (x j)) : s.val.val (x 0) ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots hf]
    change eval _ (_ - C _) = 0
    rw [eval_sub,eval_C,hs,sub_eq_zero]
    exact (mem_stabilizer_iff.mp s.property)
  let a := fun s : stabilizer I (x j) => (⟨_,hit s⟩ : ↥f.roots.toFinset)
  have ha : Function.Injective a := fun _ _ he =>
    Subtype.ext (injective I sep (congrArg Subtype.val he))
  have h := Nat.card_le_card_of_injective a ha
  rw [Nat.card_eq_fintype_card (α := ↥f.roots.toFinset),Fintype.card_coe] at h
  exact ((h.trans (Multiset.toFinset_card_le f.roots)).trans (card_roots' f)).trans_eq hd

omit [Field E] [Algebra K E] o in
theorem orderFactor {j k : ℕ} (h : j+k=d) :
    (residueSize K ^ (k+1) - residueSize K ^ k) * residueSize K ^ j =
      residueSize K ^ (d+1) - residueSize K ^ d := by
  rw [Nat.sub_mul, ← pow_add, ← pow_add, show k+1+j=d+1 by omega, show k+j=d by omega]

theorem stabilizerCard (I : Subgroup (E ≃ₐ[K] E))
    (sep : ∀ s ∈ I, s (x 0) = x 0 → s = 1)
    (card : Nat.card I = residueSize K ^ (d+1) - residueSize K ^ d)
    {j k : ℕ} (h : j+k=d) :
    Nat.card (stabilizer I (x j)) = residueSize K ^ j := by
  apply le_antisymm (o.stabilizerBound I sep (by omega))
  have horb := (o.tail h).orbitBound I
  change Nat.card (orbit I (x j)) ≤ _ at horb
  apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt
    (pow_lt_pow_right₀ (residueSizeGt K) k.lt_succ_self))
  rw [orderFactor (K := K) h,← card, ← Nat.card_congr (orbitProdStabilizerEquivGroup I (x j)),
    Nat.card_prod]
  exact Nat.mul_le_mul_right _ horb

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [(valuation K).HasExtension (valuation E)] [FiniteDimensional K E] [IsGalois K E]
  (sep : ∀ s ∈ lower K E 0, s (x 0) = x 0 → s = 1)

include sep

theorem inertia :
    Nat.card (lower K E 0) = residueSize K ^ (d+1) - residueSize K ^ d := by
  have e := o.baseValue
  rw [o.parameter sep, indexValuation o.base] at e
  rw [inertiaOrder]

  exact (pow_right_strictAnti₀ (uniformizer_pos (R := E)) uniformizer_lt_one).injective e

theorem fixed {k i : ℕ} (hk : k ≤ d) (lo : residueSize K ^ k ≤ i)
    (hi : i < residueSize K ^ (k+1)) :
    (lower K E i).subgroupOf (lower K E 0) = stabilizer (lower K E 0) (x (d-k)) := by
  ext s
  change (∀ y, valuation E y ≤ 1 →
    valuation E (s.val y - y) ≤ uniformizer E ^ (i+1)) ↔ s.val (x (d-k)) = x (d-k)
  have ht (y : E) (hy : valuation E y ≤ 1) :
      valuation E (s.val y - y) ≤ uniformizer E := by
    simpa only [zero_add,pow_one] using (s.property y hy)
  exact (uniformizerTest (o.parameter sep) ht i).trans
    (o.threshold s.val hk lo hi (o.parameter sep))

theorem lowerCard {k i : ℕ} (hk : k ≤ d) (lo : residueSize K ^ k ≤ i)
    (hi : i < residueSize K ^ (k+1)) :
    Nat.card (lower K E i) = residueSize K ^ (d-k) := by
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe
    (lowerAnti K E (Nat.zero_le i))).toEquiv, o.fixed sep hk lo hi]
  exact o.stabilizerCard _ sep (o.inertia sep) (Nat.sub_add_cancel hk)

theorem ends : lower K E (residueSize K ^ d) = ⊥ := by
  apply Subgroup.card_eq_one.mp
  rw [o.lowerCard sep le_rfl le_rfl (pow_lt_pow_right₀ (residueSizeGt K) d.lt_succ_self),
    Nat.sub_self,pow_zero]

theorem orders {k i : ℕ} (hk : k ≤ d) (lo : residueSize K ^ k ≤ i)
    (hi : i < residueSize K ^ (k+1)) :
    (residueSize K ^ (k+1) - residueSize K ^ k) * Nat.card (lower K E i) =
      Nat.card (lower K E 0) := by
  rw [o.lowerCard sep hk lo hi,o.inertia sep,orderFactor (Nat.sub_add_cancel hk)]

end LanglandsBCLocal.Local.TorsionOrbit
end

end LanglandsBCKit.LocalInterfaces
