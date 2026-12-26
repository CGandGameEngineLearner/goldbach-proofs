import Mathlib
import Conjectures.Erdos.DissociatedRankDescent.Weighted
import Conjectures.Erdos.DissociatedRankDescent.Directions
import Conjectures.Erdos.DissociatedRankDescent.Signs
import Conjectures.Erdos.DissociatedRankDescent.Slices

/-! Realizing the weighted projection bound by actual vectors up to sign. -/

namespace RankDescent
open Finset Submodule Module

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem injective_on_direction {f : E →ₗ[ℝ] F} {j : E} (h : f j ≠ 0)
    {a b : E} (ha : a ∈ ℝ ∙ j) (hb : b ∈ ℝ ∙ j) (he : f a = f b) : a = b := by
  obtain ⟨x,hx⟩ := Submodule.mem_span_singleton.mp (sub_mem ha hb)
  have h0 : x • f j = 0 := by rw [← map_smul, hx, map_sub, he, sub_self]
  have hx0 := (smul_eq_zero.mp h0).resolve_right h
  exact sub_eq_zero.mp (by rw [← hx, hx0, zero_smul])

theorem direction_count {A : Finset E} {B : Finset F} {f : E →ₗ[ℝ] F}
    {j : E} (h : f j ≠ 0) {L : Finset E} (hj : j ∈ L)
    (hv : ∀ i ∈ A, i ≠ 0) (hp : ∀ i ∈ A, ∀ k ∈ A, i ≠ -k)
    (hc : ∀ i ∈ A, f i ≠ 0 → f i ∈ B ∨ -f i ∈ B) :
    (fiber A j).card ≤ (slice B f L).card := by
  refine sign_fiber _ _ f ?_ ?_ ?_
  · intro a ha
    obtain ⟨haA, ha'⟩ := mem_fiber.mp ha
    apply slice_cover hj ha'
    refine hc a haA fun hz => hv a haA ?_
    exact injective_on_direction h ha' (zero_mem _) (by rw [hz,map_zero])
  · intro a ha b hb
    exact injective_on_direction h (mem_fiber.mp ha).2 (mem_fiber.mp hb).2
  · intro a ha b hb he
    obtain ⟨haA, ha'⟩ := mem_fiber.mp ha
    obtain ⟨hbA, hb'⟩ := mem_fiber.mp hb
    exact hp a haA b hbA (injective_on_direction h ha' (neg_mem hb') (by rw [he,map_neg]))

variable [DecidableEq E] [FiniteDimensional ℝ E]

theorem retained_identity (S : Finset E) (w : E → ℕ) (i : E) (hi : i ∈ S)
    (hv : ∀ a ∈ S, a ≠ 0) (hp : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → b ∉ ℝ ∙ a) :
    mass S w - loss (lines S id) w i =
      ∑ L ∈ lines S id with i ∈ L, (↑((L.erase i).sup w) : ℝ) := by
  have hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃! L, L ∈ lines S id ∧ a ∈ L ∧ b ∈ L :=
    fun _ h _ h' ne => line_unique hv hp h h' ne
  have hs := pencil_sum (fun _ h => line_subset h) hpair hi (Subset.refl S) (fun j => (w j : ℝ))
  have he (L : Finset E) (h : L ∈ (lines S id).filter (fun L => i ∈ L)) :
      L ∩ S = L := inter_eq_left.mpr (line_subset (mem_filter.mp h).1)
  have ht : mass S w = (w i : ℝ) + ∑ L ∈ lines S id with i ∈ L, mass (L.erase i) w := by
    unfold mass
    rw [← add_sum_erase _ _ hi, ← hs]
    congr 1
    exact sum_congr rfl fun L h => by rw [he L h]
  rw [ht, loss, sum_sub_distrib]
  ring

theorem retain (A S : Finset E) (B : Finset F) (f : E →ₗ[ℝ] F)
    (i : E) (hi : i ∈ S) (hS : S ⊆ A)
    (hv : ∀ a ∈ A, a ≠ 0) (hp : ∀ a ∈ A, ∀ b ∈ A, a ≠ -b)
    (hdir : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → b ∉ ℝ ∙ a)
    (hb : ∀ a ∈ B, a ≠ 0) (hf : LinearMap.ker f = ℝ ∙ i)
    (hc : ∀ a ∈ A, f a ≠ 0 → f a ∈ B ∨ -f a ∈ B) :
    let w (j : E) := (fiber A j).card
    mass S w - loss (lines S id) w i ≤ B.card := by
  classical
  intro w
  have hn (a : E) (ha : a ∈ S) : a ≠ 0 := hv a (hS ha)
  have hd := disjoint_slices S B f i hi hn hdir hb hf
  let D := (lines S id).filter fun L => i ∈ L
  have hs : D.biUnion (slice B f) ⊆ B := by
    intro a ha
    obtain ⟨L, _, h⟩ := mem_biUnion.mp ha
    exact (mem_slice.mp h).1
  have he := card_le_card hs
  rw [card_biUnion hd] at he
  rw [retained_identity _ _ _ hi hn hdir]
  norm_cast
  refine le_trans (sum_le_sum fun L hL => ?_) he
  apply Finset.sup_le
  intro j hj
  obtain ⟨hji,hjL⟩ := mem_erase.mp hj
  have hjS := line_subset (mem_filter.mp hL).1 hjL
  have hfn : f j ≠ 0 := by
    intro hz
    have hmem : j ∈ LinearMap.ker f := hz
    rw [hf] at hmem
    exact hdir i hi j hjS hji.symm hmem
  exact direction_count hfn hjL hv hp hc

end RankDescent
