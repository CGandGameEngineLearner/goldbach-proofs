import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.RealSpec

noncomputable section
open WeierstrassCurve NumberField PRank PRank.Witness
open scoped Classical
namespace RealSel

variable {K : Type} [Field K] [NumberField K] {H M : IntermediateField K (L K)}
  [NumberField H] [NumberField M] [Normal K H] {m : ℕ}
  {E : WeierstrassCurve K} [E.IsElliptic]

open OAI.NumberTheory.RankCircuits.XL.Reef

private theorem full_card {V : Type} [Field V] [Algebra K V] [IsAlgClosed V]
    [CharZero V] (E : WeierstrassCurve K) [E.IsElliptic] {q : ℕ} (hq : 2 ≤ q) :
    Finite (Tors E V q) ∧ Nat.card (Tors E V q) = q^2 := by
  have hq0 : q ≠ 0 := by omega
  haveI : (E.baseChange V).IsElliptic :=
    ⟨by simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] using
      E.isUnit_Δ.map (algebraMap K V)⟩
  have hfib : Fibrous (Pt (E.baseChange V)) := geometry.fibrous (E.baseChange V)
  exact ⟨hfib.finite hq0 0, hfib q hq0 0⟩

theorem tors_desc {V : Type} [Field V] [Algebra K V] [IsAlgClosed V]
    [CharZero V] (d : SplitData E (4*m) M H) (j : H →ₐ[K] V)
    {P : Pts E V} (hp : (4*m) • P = 0) :
    ∃ t : Tors E H (4*m), embed E j t.val = P := by
  let f : Tors E H (4*m) → Tors E V (4*m) := fun x =>
    ⟨embed E j x.val, by
      change (4*m) • embed E j x.val = 0
      rw [← map_nsmul, show (4*m) • x.val = 0 from x.property, map_zero]⟩
  obtain ⟨h1,h1'⟩ := tors_card E d
  obtain ⟨h2,h2'⟩ := full_card (V:=V) E d.hm
  have hf : Function.Bijective f :=
    (Nat.bijective_iff_injective_and_card f).mpr ⟨fun x y h =>
      Subtype.ext (Affine.Point.map_injective (W':=E.toAffine) j
        (congrArg Subtype.val h)), h1'.trans h2'.symm⟩
  obtain ⟨t,ht⟩ := hf.surjective ⟨P,hp⟩
  exact ⟨t,congrArg Subtype.val ht⟩

end RealSel
end
