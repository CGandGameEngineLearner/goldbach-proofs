-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.RichFields.CountableSaturation
import GaussianModel.MaassForms.RichFields.ExactIsomorphism
import GaussianModel.MaassForms.RichFields.SubfieldConstants

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub

theorem isPacking_iff_rk {Ω : Lin} [Ranked Ω] {Θ : Ω.Sub (Unit ⊕ Unit)} : IsPacking Θ ↔ rk Θ = 1 ∧ rk (Θ.map .fst) = 1 ∧ rk (Θ.map .snd) = 1 := by
  have a := rk_exact .fst Θ; have b := rk_exact .snd Θ
  refine ⟨fun p => by simpa [p.auto.map_fst, p.target, p.functional] using a.symm, fun ⟨r, s, t⟩ =>
    ⟨⟨_, (pow_unit _).symm⟩, rk_eq_card.1 (by simpa), rk_eq_zero.1 (by linarith), rk_eq_zero.1 (by linarith)⟩⟩

end Maass

namespace GaussianFoundations.Galois.SubField.Rich
open Maass Lin.Sub
variable {I ι κ α : Type} [Finite ι] [Finite κ] [Countable α] {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {K : I → Lin} [∀ i, Tensor (K i)]
  [∀ i, Complete (K i)] {F : ∀ i, SubField (K i)} {Y : α → (FieldUltraproduct 𝒰 K).Sub ι} (h : (SubField.uprod 𝒰 F).Rich)
include h

theorem exists_swap_countable {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, (FieldUltraproduct 𝒰 K).Sub (ι a)} (x : ∀ a, old (.uprod 𝒰 F) (X a))
    (g : Equiv.Perm Site) {R : Set Site} (c : R.Countable) (f : ∀ s ∈ R, g s = s) :
    ∃ Θ, SubField.uprod 𝒰 F Θ ∧ On Rᶜ Θ ∧ IsPacking Θ ∧ ∀ a, turn Θ (X a) = perm g (X a) := by
  obtain ⟨B, m, r⟩ := FieldUltraproduct.saturated_in (𝒰 := 𝒰) (ι := fun _ : Unit => Unit ⊕ Unit) (C := α ⊕ Unit)
    (f := Sum.elim (fun a B => dist (turn (B ()) (X a)) (perm g (X a)))
      fun _ B => max |rk (B ()) - 1| (max |rk ((B ()).map .fst) - 1| |rk ((B ()).map .snd) - 1|))
    (fun _ i => (F i).toClass ⊓ On Rᶜ) (by rintro (a | _) <;> simp only [Sum.elim_inl, Sum.elim_inr, turn, GaussianFoundations.pack, GaussianFoundations.packAlong] <;> internal)
    fun s ε e => by
      obtain ⟨Θ, m, o, p, d⟩ := h.exists_swap_family (fun a : s.toLeft => x a) g c f e
      refine ⟨fun _ => Θ, fun _ => Class.uprod_inf_on.2 ⟨m, o⟩, ?_⟩
      rintro (a | _) m; exacts [d ⟨a, by simpa⟩, by simpa [isPacking_iff_rk.1 p]]
  have m := Class.uprod_inf_on.1 (m ())
  exact ⟨B (), m.1, m.2, isPacking_iff_rk.2 (by simpa [sub_eq_zero] using r (.inr ())), fun a => dist_le_zero.1 (r (.inl a))⟩

end GaussianFoundations.Galois.SubField.Rich
