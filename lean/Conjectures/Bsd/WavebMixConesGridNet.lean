import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixConesGridNet :
    (∀ {L Λ : Type} [CompleteLattice L] (g : Conjectures.Bsd.MegaC14C15.Cones.Grid L) (n : Conjectures.Bsd.MegaC14C15.Cones.Net Λ L) (Bx : Conjectures.Bsd.SeedC04.Box) (r : L → ℝ) (m : ℝ) (x : Conjectures.Bsd.SeedC04.Box → L) (cell : Conjectures.Bsd.MegaC14C15.Cones.Cell) (sh : Conjectures.Bsd.MegaC14C15.Cones.Shape) (p : Conjectures.Bsd.MegaC14C15.Cones.Pairing Λ) (s : Finset ℕ) (gr : Conjectures.Bsd.MegaC14C15.Cones.Grant Λ) (t : Conjectures.Bsd.MegaC14C15.Cones.Test), (Conjectures.Bsd.MegaC14C15.Cones.Grid.Basic g Bx → (∀ A : Conjectures.Bsd.SeedC04.Box, A ≤ Bx → g.box A ∈ Set.Icc g.lo g.hi) ∧ g.box Bx = g.lo ∧ (∀ A : Conjectures.Bsd.SeedC04.Box, A ≤ Bx → A.h = 0 → g.box A = g.hi) ∧ (∀ A A' : Conjectures.Bsd.SeedC04.Box, A ≤ A' → A' ≤ Bx → g.box A' ≤ g.box A) ∧ (∀ A l rr : Conjectures.Bsd.SeedC04.Box, A ≤ Bx → Conjectures.Bsd.MegaC14C15.Cones.BoxBin A l rr → g.box l ⊓ g.box rr = g.box A) ∧ ∀ A l rr : Conjectures.Bsd.SeedC04.Box, A ≤ Bx → Conjectures.Bsd.MegaC14C15.Cones.BoxBin A l rr → g.box l ⊔ g.box rr = g.hi) ∧ (Conjectures.Bsd.MegaC14C15.Cones.Grid.Basic g Bx → Conjectures.Bsd.MegaC14C15.Cones.Grid.Uniform g Bx r m → 0 ≤ m ∧ (∀ A : Conjectures.Bsd.SeedC04.Box, A ≤ Bx → r g.hi - r (g.box A) = m * A.mass) ∧ r g.hi - r g.lo = m * Bx.mass) ∧ Conjectures.Bsd.MegaC14C15.Cones.Grid.onCell g x cell = g.box cell.floor ⊓ x cell.box ∧ Conjectures.Bsd.MegaC14C15.Cones.Grid.onCell g x cell ≤ g.box cell.floor ∧ Conjectures.Bsd.MegaC14C15.Cones.Grid.amount g r x cell = r (g.box cell.floor) - r (Conjectures.Bsd.MegaC14C15.Cones.Grid.onCell g x cell) ∧ ((∀ u v : L, u ≤ v → r u ≤ r v) → 0 ≤ Conjectures.Bsd.MegaC14C15.Cones.Grid.amount g r x cell) ∧ (∀ i : ℕ, ∀ gg : Λ, ∀ d : ℝ, Conjectures.Bsd.MegaC14C15.Cones.Net.packet n (Sum.inl i) gg d = n.y i gg d) ∧ (∀ i : ℕ, ∀ gg : Λ, ∀ d : ℝ, Conjectures.Bsd.MegaC14C15.Cones.Net.packet n (Sum.inr i) gg d = n.z i gg d) ∧ n.box gr.b ≤ Conjectures.Bsd.MegaC14C15.Cones.Net.rect n p s gr ∧ (∀ i ∈ s, n.y i (gr.g i) (gr.y i) ⊔ n.z (p.j i) (p.tag i (gr.g i)) (gr.z i) ≤ Conjectures.Bsd.MegaC14C15.Cones.Net.rect n p s gr) ∧ Conjectures.Bsd.MegaC14C15.Cones.Net.span n p s (fun _ => True) ≤ n.hi ∧ (Conjectures.Bsd.MegaC14C15.Cones.Net.Basic n Bx sh → Conjectures.Bsd.MegaC14C15.Cones.Grid.Basic n.toGrid Bx ∧ Conjectures.Bsd.MegaC14C15.Fan.IsFanFam n.lo n.hi sh.axes sh.width (Conjectures.Bsd.MegaC14C15.Cones.Net.packet n) ∧ ∀ b : Conjectures.Bsd.SeedC04.Box, b ≤ Bx → Conjectures.Bsd.MegaC14C15.Fan.FamStable n.lo n.hi sh.axes sh.width (Conjectures.Bsd.MegaC14C15.Cones.Net.packet n) (n.box b)) ∧ ∀ (rank : L → ℝ) (mm : ℝ), Conjectures.Bsd.MegaC14C15.Cones.Net.Law n Bx sh rank mm p → Conjectures.Bsd.MegaC14C15.Cones.Pairing.Valid p sh.Y sh.Z ∧ ∀ i ∈ p.s, Function.Bijective (p.tag i)) := by
  intro L Λ _ g n Bx r m x cell sh p s gr t
  refine ⟨fun h => ⟨fun A hA => h.bound hA, h.root,
      fun A hA hh => h.zero hA hh, fun A A' h1 h2 => h.anti h1 h2,
      fun A l rr hA hb => h.split_inf hA hb,
      fun A l rr hA hb => h.split_sup hA hb⟩,
    fun hb h => ⟨h.nonneg, fun A hA => h.mass hA, ?_⟩,
    rfl, inf_le_left, rfl, ?_, fun i gg d => rfl, fun i gg d => rfl,
    ?_, ?_, ?_, fun h => ⟨h.grid, h.fans, fun b hb => h.stable hb⟩,
    fun rank mm h => ⟨h.pairing, fun i hi => h.bij i hi⟩⟩
  · have h1 := h.mass (le_refl Bx)
    rwa [hb.root] at h1
  · intro hmono
    show 0 ≤ r (g.box cell.floor) - r (Cones.Grid.onCell g x cell)
    have hle : Cones.Grid.onCell g x cell ≤ g.box cell.floor :=
      inf_le_left
    linarith [hmono _ _ hle]
  · show n.box gr.b ≤ Fan.fjoinOf (n.box gr.b) s _
    exact le_sSup (Set.mem_insert _ _)
  · intro i hi
    show _ ≤ Fan.fjoinOf (n.box gr.b) s _
    exact le_sSup (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩)
  · show sInf _ ≤ n.hi
    exact sInf_le (Set.mem_insert _ _)
