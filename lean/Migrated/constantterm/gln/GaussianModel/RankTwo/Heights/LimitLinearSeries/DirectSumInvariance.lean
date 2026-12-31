-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.Heights.LimitLinearSeries.ModuleEquivalence
import GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Packing

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField ValuedField.Hall
variable {K : Lin} [Tensor K] [ValuedField K] {α ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {S T : Set Site} {ε t : ℝ}

theorem isPacking_of_graphIso {E : Lin} [Tensor E] [Nonempty μ] {Φ : E.Sub (μ ⊕ Unit)} {U : E.Sub Unit} (i : GraphIso Φ ⊥ (U.pow μ) ⊥ ⊤) :
    IsPacking Φ ∧ packBase Φ = U := by
  refine ⟨⟨⟨U, i.source⟩, i.target, ?_, ?_⟩, by rw [packBase, i.source]; ext; simp⟩ <;> rw [← rk_eq_zero]
  · have := rk_map_fst_add Φ; rw [i.slack, rk_bot] at this; linarith [rk_exact .fst Φ]
  · have := rk_map_snd_add Φ; rw [i.kernel, rk_bot] at this; linarith [rk_exact .snd Φ]

theorem exists_packing_base {E : Lin} [Tensor E] [Complete E] {k : SubField E} (h : k.Rich) (c : T.Countable) {U : E.Sub Unit} (n : k U) (o : On Tᶜ U)
    (r : Nat.card μ * rk U = 1) : ∃ Φ : E.Sub (μ ⊕ Unit), IsPacking Φ ∧ k Φ ∧ On Tᶜ Φ ∧ packBase Φ = U := by
  obtain ⟨Φ, m, i⟩ := h.exists_graphIso (E' := ⊥) (E := U.pow μ) (F' := ⊥) (F := (⊤ : E.Sub Unit)) (Class.bot _) (Class.pow _ n) (Class.bot _) (Class.top _)
    bot_le bot_le (by simpa [rk_bot] using r)
  have : Nonempty μ := (Nat.card_ne_zero.1 fun z => by simp [z] at r).1
  obtain ⟨p, e⟩ := isPacking_of_graphIso i
  obtain ⟨g, f, q⟩ := exists_perm_off c o Φ
  refine ⟨_, p.perm g, k.perm_mem g m, q, ?_⟩
  rw [← Hom.map_packBase, e, f]

namespace FinModule
variable (y : FinModule K α ι)

@[simps] def left (μ : Type) [Finite μ] : FinModule K α (ι × μ) := ⟨y.lattice.left μ, fun i => (y.rel i).left μ, Nat.card μ * y.unit⟩

theorem matches_of_iff {y' : FinModule K α κ} (R : K.Mod (ι ⊕ κ)) (a : y.lattice ≤ R.map .fst) (b : y'.lattice ≤ R.map .snd)
    (h : ∀ x x', R.Rel x x' → (x ∈ y.lattice ↔ x' ∈ y'.lattice) ∧ ∀ i, x ∈ y.rel i ↔ x' ∈ y'.rel i) : Matches 0 y y' (R ⊓ y.lattice.prod y'.lattice) where
  le := inf_le_right
  fst := .of_le fun _ m => let ⟨x, r⟩ := mem_map_fst.1 (a m); mem_map_fst.2 ⟨x, r, rel_prod.2 ⟨m, (h _ _ r).1.1 m⟩⟩
  snd := .of_le fun _ m => let ⟨x, r⟩ := mem_map_snd.1 (b m); mem_map_snd.2 ⟨x, r, rel_prod.2 ⟨(h _ _ r).1.2 m, m⟩⟩
  image i := .of_le fun _ m => let ⟨_, m, r⟩ := mem_relImage.1 m; ((h _ _ r.1).2 i).1 m
  preimage i := .of_le fun _ m => let ⟨_, m, r⟩ := mem_relPreimage.1 m; ((h _ _ r.1).2 i).2 m

variable {y} [Countable α] (cT : T.Countable) (o : ValuedField.Lies Tᶜ y.lattice) (p : 0 < y.unit)
include cT o p

theorem alike_left (μ : Type) [Finite μ] [Nonempty μ] : Alike T 0 (y.left μ) y := by
  obtain ⟨S, cS, a⟩ := y.exists_lies
  obtain ⟨Φ, h, c, f⟩ : ∃ Φ : K.Sub (μ ⊕ Unit), IsPacking Φ ∧ Data.const Φ ∧ On (T ∪ S)ᶜ Φ := by
    obtain ⟨Φ, h, c⟩ := (const_isRich (K := K)).1 μ
    obtain ⟨g, -, f⟩ := exists_perm_off (X := (⊤ : K.Sub Unit)) (cT.union cS) (Class.top _) Φ
    exact ⟨_, h.perm g, Data.const.perm_mem g c, f⟩
  have b := (On _).packBase f
  have b' := (ValuedField.Lies _).packAlong (κ := ι) (lies_sub.2 f)
  have q := (h.hom sub).along ι
  have e : rk (packBase Φ) * (y.left μ).unit = y.unit := by rw [h.rk_base, left_unit, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]
  refine ⟨T ∪ S, _, ⊤, _, by simp, ⟨by rw [left_lattice]; sites [a.1], fun i => by rw [left_rel]; sites [a.2 i]⟩, a.mono (by simp), b, Class.top _, ?_, e ▸ p, by simpa using e,
    (matches_of_iff _ (packAlong ι (sub Φ)) (by rw [q.map_fst, ← Hom.map_packBase]; exact inf_le_right) (by simp [q.map_snd]) fun x x' r => ?_).mono (by simp)⟩
  · simp only [times_lattice, left_lattice]; sites
  have k {Y : K.Mod ι} (l : ValuedField.Lies S Y) : x ∈ Y.left μ ↔ x' ∈ Y :=
    mem_left.trans (mem_iff_of_packing h (unimodular_const c) (mem_packAlong.1 r)).symm
  have := (q.source x).1 ⟨_, r⟩
  exact ⟨by rw [times_top, times_lattice, left_lattice, mem_inf, k a.1, Hom.map_packBase]; tauto, fun i => k (a.2 i)⟩

end FinModule
end RankTwoForms.Heights
