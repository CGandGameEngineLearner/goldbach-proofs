import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Witness

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical

open Geo Adic Filter NumberField
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness

variable {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic]
variable {H M : IntermediateField K (L K)} [NumberField M] {q : ℕ}

lemma tors_card (d : SplitData E q M H) :
    Finite (Tors E H q) ∧ Nat.card (Tors E H q) = q^2 := by
  obtain ⟨hf,hc⟩ := FieldDivisionGeometry K E q d.hm 0
  let f : Tors E H q → {x : B E // q • x = 0} := fun x =>
    ⟨embed E H.val x.val,by rw [← map_nsmul,show q • x.val = 0 from x.property,map_zero]⟩
  have hb : Function.Bijective f := by
    refine ⟨fun x y he => Subtype.ext (Affine.Point.map_injective (W':=E.toAffine) H.val
      (congrArg Subtype.val he)),?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨y,hy⟩ := d.lift_division x ⟨0,by rw [hx,map_zero]⟩
    have hh : q • y = 0 := by
      apply Affine.Point.map_injective (W':=E.toAffine) H.val
      rw [map_nsmul,hy,hx,map_zero]
    exact ⟨⟨y,hh⟩,Subtype.ext hy⟩
  exact ⟨Finite.of_injective f hb.1,(Nat.card_congr (Equiv.ofBijective f hb)).trans hc⟩

lemma avoid {V : Type} [Field V] [Algebra K V] [DecidableEq V] (ι : H →ₐ[K] V)
    (hq : 4 ≤ q) (d : SplitData E q M H) (P c : Pts E V) :
    ∃ t : Tors E H q, P ≠ embed E ι t.val ∧ P + embed E ι t.val ≠ c - embed E ι t.val := by
  by_contra! bad
  have hm : ∃ b : B E, ∀ t : Tors E H q, P ≠ embed E ι t.val →
      2 • embed E H.val t.val = b := by
    by_cases h : ∃ t : Tors E H q, P ≠ embed E ι t.val
    · obtain ⟨t,ht⟩ := h
      refine ⟨2 • embed E H.val t.val,fun s hs => ?_⟩
      have aux (v : Tors E H q) (hv : P ≠ embed E ι v.val) :
          2 • embed E ι v.val = c - P := by
        rw [eq_sub_iff_add_eq,show 2 • embed E ι v.val + P =
          P + embed E ι v.val + embed E ι v.val by abel,bad v hv,sub_add_cancel]
      have he : 2 • s.val = 2 • t.val := by
        apply Affine.Point.map_injective (W':=E.toAffine) ι
        rw [map_nsmul,map_nsmul]
        exact (aux s hs).trans (aux t ht).symm
      rw [← map_nsmul,← map_nsmul,he]
    · exact ⟨0,fun t ht => (h ⟨t,ht⟩).elim⟩
  obtain ⟨b,hb⟩ := hm
  let D := {x : B E // 2 • x = b}
  obtain ⟨hf,hc⟩ := FieldDivisionGeometry K E 2 le_rfl b
  letI : Fintype D := Fintype.ofFinite _
  let f : Tors E H q → Option D := fun t =>
    if h : P = embed E ι t.val then none else some ⟨_,hb t h⟩
  have inj : Function.Injective f := by
    intro s t he
    unfold f at he
    split_ifs at he with hs ht ht
    · exact Subtype.ext (Affine.Point.map_injective (W':=E.toAffine) ι (hs.symm.trans ht))
    · exact Subtype.ext (Affine.Point.map_injective (W':=E.toAffine) H.val
        (congrArg Subtype.val (Option.some.inj he)))
  have hu := Nat.card_le_card_of_injective f inj
  rw [(tors_card E d).2,Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card] at hu
  change Nat.card D = 2^2 at hc
  rw [hc] at hu
  nlinarith
end Witness
end
end PRank
