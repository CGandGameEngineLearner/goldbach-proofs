import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Pass
import Conjectures.CenterManuscripts.FieldPrimaryRank.Infinity

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts
open WeierstrassCurve hiding IsIntegral
open scoped Classical

open Geo Adic Filter NumberField Topology
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness

variable {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K)
variable {H M : IntermediateField K (L K)} [NumberField M] [NumberField H] [Normal K H]
variable {m q : ℕ}
abbrev res (H : IntermediateField K (L K)) [Normal K H] : G K →* GalH K H :=
  AlgEquiv.restrictNormalHom H
def rise (c : Cand E H q) (σ : G K) : B E := embed E H.val (c (res H σ)).val

lemma act_embed (σ : G K) (P : Pts E H) :
    act E σ (embed E H.val P) = embed E H.val (Action E (res H σ) P) := by
  have hc : σ.toAlgHom.comp H.val = H.val.comp (res H σ).toAlgHom :=
    AlgHom.ext fun x => (AlgEquiv.restrictNormalHom_apply H σ x).symm
  unfold act Action embed
  rw [Affine.Point.map_map,Affine.Point.map_map,hc]

lemma rise_coc {c : Cand E H q} (h : coc E c) (σ τ : G K) :
    rise E c (σ*τ) = rise E c σ + act E σ (rise E c τ) := by
  unfold rise
  rw [map_mul,h,map_add,act_embed]

lemma over_finite : Module.Finite K H :=
  Module.Finite.of_restrictScalars_finite ℚ K H

lemma continuous_res {X : Type} (f : GalH K H → X) : IsLocallyConstant (fun σ => f (res H σ)) := by
  have := over_finite (K:=K) (H:=H)
  let b := Module.finBasis K H
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have ha : ∀ᶠ τ in 𝓝 σ, ∀ i, τ (b i : L K) = σ (b i : L K) :=
    eventually_all.mpr fun i => ArithmeticFibre.constant_coord _ _
  filter_upwards [ha] with τ hτ
  apply congrArg f
  have eq : (res H τ).toLinearMap = (res H σ).toLinearMap := by
    apply b.ext
    intro i
    exact Subtype.ext (((AlgEquiv.restrictNormalHom_apply H τ (b i)).trans (hτ i)).trans
      (AlgEquiv.restrictNormalHom_apply H σ (b i)).symm)
  exact AlgEquiv.ext fun x => DFunLike.congr_fun eq x

variable [E.IsElliptic]
lemma finite_solution (d : SplitData E q M H) (hq : 4 ≤ q) {c : Cand E H q}
    (h : ∀ᶠ n in u, trial E c n (IsIntegral ℤ)) (v : IntegralOrbit.Place K) :
    localSolution E (fun σ => 2 • rise E c σ) (v.adicCompletion K) := by
  intro ι
  let V := v.adicCompletion K
  obtain ⟨w,⟨φ⟩⟩ := IntegralOrbit.over_place (K:=ℚ) v
  let p := Rat.HeightOneSpectrum.primesEquiv w
  have : Fact p.val.Prime := ⟨p.property⟩
  let j : ℚ_[p.val] →+* V :=
    φ.toRingHom.comp (Rat.HeightOneSpectrum.adicCompletion.padicEquiv w).symm.toAlgEquiv.toRingEquiv.toRingHom
  have : CharZero (L V) := charZero_of_injective_algebraMap (algebraMap K (L V)).injective
  obtain ⟨P,hP⟩ := pass_local E (ι.comp H.val) ((algebraMap V (L V)).comp j) hq d h
  refine ⟨2 • P,fun τ σ hτσ => ?_⟩
  have ht := hP (τ.restrictScalars K) (res H σ) (fun b => (hτσ b).trans
    (congrArg ι (AlgEquiv.restrictNormalHom_apply H σ b).symm)) (fun a => τ.commutes (j a))
  change Affine.Point.map (W':=E.toAffine) ι (2 • embed E H.val _) = _
  rw [map_nsmul,map_nsmul,← smul_sub,embed,Affine.Point.map_map]
  exact congrArg (fun t => 2 • t) ht

lemma doubled (d : SplitData E (2*m) M H) (hm : 2 ≤ m) {c : Cand E H (2*m)}
    (hc : coc E c) (h : ∀ᶠ n in u, trial E c n (IsIntegral ℤ)) :
    Z E (fun σ => 2 • rise E c σ) ∧ ∀ σ, m • (2 • rise E c σ) = 0 := by
  refine ⟨⟨continuous_res (H:=H) (fun σ => 2 • embed E H.val (c σ).val),?_,
    inf_solution E (rise_coc E hc),finite_solution E d (by omega) h⟩,?_⟩
  · intro σ τ;simp only [rise_coc E hc,map_nsmul];abel
  intro σ
  have hy : (2*m) • (c (res H σ)).val = 0 := (c _).property
  rw [← mul_smul,mul_comm,rise,← map_nsmul,hy,map_zero]
end Witness
end
end PRank
