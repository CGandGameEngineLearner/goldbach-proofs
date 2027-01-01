import Mathlib.Algebra.BigOperators.Ring.Finset
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.CosetSums

namespace LanglandsBCKit.LocalInterfaces

/-! Displacement lengths count the indices i ≥ 0 at which an
automorphism still belongs to the lower group. The identity has no
finite displacement and is excluded from the averaging formula. -/

noncomputable section
namespace LanglandsBCLocal.Local.Lower

open Finset

variable {G J : Type*} [Group G] [Group J] (P : ℕ → Subgroup G) (r : G →* J)

def displacement (k : ℕ) (a : G) := length P (MonoidHom.id G) k a

theorem single (i : ℕ) (a : G) (ha : a ∈ P i) :
    count P (MonoidHom.id G) i a = 1 := by
  rw [count, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun x y => Subtype.ext (Subtype.ext (x.property.trans y.property.symm))⟩,
    ⟨⟨⟨a,ha⟩, rfl⟩⟩⟩

theorem ofDepth {k m : ℕ} (a : G) (hm : m ≤ k) (h : ∀ i, a ∈ P i ↔ i < m) :
    displacement P k a = m := by
  have he : ∑ i ∈ range m, count P (MonoidHom.id G) i a = ∑ _i ∈ range m, 1 :=
    sum_congr rfl fun i hi => single P i a ((h i).mpr (mem_range.mp hi))
  unfold displacement length
  rw [← sum_subset (range_mono hm) (fun i _ hi => empty P (MonoidHom.id G) i a
    (by rw [Subgroup.map_id, h]; exact mt mem_range.mpr hi)), he]
  simp

variable [Finite G]

theorem fiberSum (t : J) [Fintype {a : G // r a = t}] (k : ℕ) :
    length P r k t = ∑ a : {g : G // r g = t}, displacement P k a.val := by
  unfold displacement length
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  unfold count
  rw [← Nat.card_sigma (β := fun a : {g : G // r g = t} =>
    {x : P i // MonoidHom.id G x.val = a.val})]
  apply Nat.card_congr
  exact
    { toFun := fun x => ⟨⟨x.val.val, x.property⟩, ⟨x.val, rfl⟩⟩
      invFun := fun a => ⟨a.2.val, (congrArg r a.2.property).trans a.1.property⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨g,hg⟩,⟨x,hx⟩⟩
        change x.val = g at hx
        subst g
        rfl }

omit [Finite G] in
theorem scaleScore [Fintype J] {Q : ℕ → Subgroup J} {k m e f : ℕ}
    (h : ∀ y ≠ 1, f * length P r k y = e * displacement Q m y) (t : J) (ht : t ≠ 1) :
    f * score P r k t = e * score Q (MonoidHom.id J) m t := by
  unfold score
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases hy : y = 1
  · rw [hy, min_eq_left (length_le P r k t), min_eq_left (length_le Q _ m t)]
    exact h t ht
  · rw [mul_min_of_nonneg _ _ (Nat.zero_le f), h t ht, h y hy, mul_min_of_nonneg _ _ (Nat.zero_le e)]
    rfl

end LanglandsBCLocal.Local.Lower
end

end LanglandsBCKit.LocalInterfaces
