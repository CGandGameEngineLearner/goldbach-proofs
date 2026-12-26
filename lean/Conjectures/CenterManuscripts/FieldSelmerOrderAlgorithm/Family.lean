import Mathlib
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.FamilyBase
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.Decomp
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.Approx

namespace SelOrder.Places
noncomputable section
open scoped Classical Pointwise
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open IntegralOrbit (Place)

variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
  {H J : IntermediateField K (L K)} [NumberField H] [NumberField J]
  [Normal K H] [Normal K J] {q D : ℕ} {c : Cand E H q}

private def below (w : S J D) : S K D := by
  refine ⟨w.val.under (𝓞 K),?_⟩
  change algebraMap (𝓞 K) (𝓞 J) (D : 𝓞 K) ∈ w.val.asIdeal
  rw [map_natCast]
  exact w.property

private lemma below_push (γ : GalH K J) (w : S J D) : below (push γ w) = below w := by
  have := over_finite (K:=K) (H:=J)
  have : IsGalois K J := IsGalois.mk
  have := IsGaloisGroup.of_isFractionRing (GalH K J) (𝓞 K) (𝓞 J) K J
  exact Subtype.ext (HeightOneSpectrum.ext (Ideal.under_smul (𝓞 K) _ γ))

private lemma reach (w : S J D) (i : L K →ₐ[K] L (V (below w).val)) :
    ∃ σ : G K, res J σ • (address (i.comp J.val)).asIdeal = w.val.asIdeal := by
  have := over_finite (K:=K) (H:=J)
  have : IsGalois K J := IsGalois.mk
  have := IsGaloisGroup.of_isFractionRing (GalH K J) (𝓞 K) (𝓞 J) K J
  let p := (address (i.comp J.val)).asIdeal
  have hp : p.LiesOver (below w).val.asIdeal := pr_over _
  have hw : w.val.asIdeal.LiesOver (below w).val.asIdeal := ⟨rfl⟩
  obtain ⟨γ,hγ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (below w).val.asIdeal p w.val.asIdeal (GalH K J)
  obtain ⟨σ,hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F:=K) (K₁:=J) (L K) γ
  exact ⟨σ, (show res J σ = γ from hσ) ▸ hγ⟩

omit [NumberField J] in
private lemma transport (hc : coc E c) (Q : B E) (p : Ideal (𝓞 J))
    (hQ : ∀ σ, res J σ • p = p → twistPt c σ Q = Q)
    (σ τ : G K) (he : res J σ • p = res J τ • p) :
    twistPt c σ Q = twistPt c τ Q := by
  have h := hQ (τ⁻¹ * σ) (by rw [map_mul,map_inv,mul_smul,he,inv_smul_smul])
  calc
    twistPt c σ Q = twistPt c (τ * (τ⁻¹ * σ)) Q := by rw [mul_inv_cancel_left]
    _ = twistPt c τ Q := by rw [twistPt_mul hc,h]

private theorem package (hc : coc E c) (h : H ≤ J)
    (i : ∀ v : S K D, L K →ₐ[K] L (V v.val))
    (Q : S K D → B E) (hQ : ∀ v, ∃ P : Pts E J, embed E J.val P = Q v)
    (hs : ∀ v σ, res J σ • (address ((i v).comp J.val)).asIdeal =
         (address ((i v).comp J.val)).asIdeal → twistPt c σ (Q v) = Q v) :
    ∃ P : S J D → Pts E J, ∀ (σ : G K) w,
      act E σ (embed E J.val (P w)) =
        embed E J.val (P (push (res J σ) w)) + rise E c σ := by
  choose δ hδ using fun w : S J D => reach w (i (below w))
  have lift (w : S J D) :
      ∃ P : Pts E J, embed E J.val P = twistPt c (δ w) (Q (below w)) := by
    obtain ⟨P,hP⟩ := hQ (below w)
    rw [← hP]
    exact twistPt_in h c _ _
  choose P hP using lift
  refine ⟨P, fun σ w => ?_⟩
  rw [← sub_eq_iff_eq_add,hP,hP,below_push]
  change twistPt c σ _ = _
  rw [← twistPt_mul hc]
  apply transport hc _ _ (hs (below w))
  have ht := hδ (push (res J σ) w)
  rw [below_push,push_ideal] at ht
  rw [map_mul,mul_smul,hδ,ht]

theorem family : FamilySpec := by
  intro K _ _ E _ H _ _ q D c hc hD hf
  have := finiteS K hD
  let i : ∀ v : S K D, L K →ₐ[K] L (V v.val) := fun _ => IsAlgClosed.lift
  choose Q hQ using fun v : S K D => approx K E (rise E c) v.val (i v) (hf _ _)
  obtain ⟨J,hJ,hn,hN,h,hl⟩ := extend_pts H Q
  refine ⟨J,hJ,hn,hN,h,package hc h i Q hl ?_⟩
  intro v σ hs
  obtain ⟨τ,ρ,hτρ,e⟩ := (dec_eq (J:=J) (i v) (res J σ)).mpr hs
  have he : twistPt c ρ (Q v) = twistPt c σ (Q v) := by
    obtain ⟨P,hP⟩ := hl v
    rw [← hP]
    exact twistPt_same h c ρ σ e P
  rw [← he,twistPt]
  have t := hQ v τ ρ hτρ
  change embed E (i v) (rise E c ρ) =
    Affine.Point.map (W':=E.toAffine) τ.toAlgHom (embed E (i v) (Q v)) -
      embed E (i v) (Q v) at t
  rw [move_act E _ _ _ hτρ,← map_sub] at t
  have hp := Affine.Point.map_injective (W':=E.toAffine) (i v) t
  rw [hp,sub_sub_cancel]

end
end SelOrder.Places
