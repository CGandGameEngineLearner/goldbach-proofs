import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final

namespace SelOrder
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open Filter Adic
open IntegralOrbit (Place)
namespace Places
variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
  {M H J : IntermediateField K (L K)} [NumberField M] [NumberField H] [NumberField J]
  [Normal K H] [Normal K J] {m q D : ℕ} {β : H}
variable [E.IsElliptic]
lemma recover (d : SplitData E q M H) (hq : 4 ≤ q) {c : Cand E H q}
    (h : ∀ᶠ n in u, trial E c n (IsIntegral ℤ)) (v : IntegralOrbit.Place K) :
    localSolution E (rise E c) (v.adicCompletion K) := by
  intro ι
  let V := v.adicCompletion K
  obtain ⟨w,⟨φ⟩⟩ := IntegralOrbit.over_place (K:=ℚ) v
  let p := Rat.HeightOneSpectrum.primesEquiv w
  have : Fact p.val.Prime := ⟨p.property⟩
  let j : ℚ_[p.val] →+* V :=
    φ.toRingHom.comp (Rat.HeightOneSpectrum.adicCompletion.padicEquiv w).symm.toAlgEquiv.toRingEquiv.toRingHom
  have : CharZero (L V) := charZero_of_injective_algebraMap (algebraMap K (L V)).injective
  obtain ⟨P,hP⟩ := pass_local E (ι.comp H.val) ((algebraMap V (L V)).comp j) hq d h
  refine ⟨P,fun τ σ hτσ => ?_⟩
  have ht := hP (τ.restrictScalars K) (res H σ) (fun b => (hτσ b).trans
    (congrArg ι (AlgEquiv.restrictNormalHom_apply H σ b).symm)) (fun a => τ.commutes (j a))
  change Affine.Point.map (W':=E.toAffine) ι (embed E H.val _) = _
  rw [embed,Affine.Point.map_map]
  exact ht


lemma reject (d : SplitData E q M H) (hq : 4 ≤ q) {c : Cand E H q}
    {l : FieldSysCommon.A} {test : FieldSysCommon.A × ℕ × List FieldSysCommon.A → Prop}
    (ht : ∀ n, (∃ s, test (l,n,s)) ∧
        ∀ s, test (l,n,s) → ∀ x, box β s x → IsIntegral ℤ x)
    (hf : ¬ ∀ v : Place K, localSolution E (rise E c) (v.adicCompletion K)) :
    ∃ n s, test (l,n,s) ∧ ¬ trial E c n (box β s) := by
  by_contra! h
  apply hf
  apply recover d hq
  apply Eventually.of_forall
  intro n
  obtain ⟨s,hs⟩ := (ht n).1
  obtain ⟨A,hA,g,t⟩ := h n s hs
  have hh := (ht n).2 _ hs
  refine ⟨A,fun i j => hh _ (hA i j),g,fun σ T => ?_⟩
  obtain ⟨B,hB,h⟩ := t σ T
  exact ⟨B,fun i j => hh _ (hB i j),h⟩
end Places

end
end SelOrder
