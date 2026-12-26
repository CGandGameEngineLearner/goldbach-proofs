import Mathlib
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.CountSpec

namespace SelOrder.Count
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open IntegralOrbit (Place)
open FieldSysCommon Computable PRank.Build

variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
    {M H : IntermediateField K (L K)} [NumberField M] [NumberField H] [Normal K H]
    {β : H} {m : ℕ}

def ofEligible {c : Cand E H (4*m)} (hc : Eligible E m c) : C E m := by
  refine ⟨rise E c,⟨continuous_res (H:=H) (fun σ => embed E H.val (c σ).val),
    rise_coc E hc.1,hc.2.2⟩,fun σ => ?_⟩
  rw [rise,← map_nsmul,hc.2.1,map_zero]

def asSel {c : Cand E H (4*m)} (hc : Eligible E m c) : Sel E m := Quot.mk _ (ofEligible hc)

private lemma realized {z : C E m} (c : Cand E H (4*m))
    (hz : z.val = rise E c) : Eligible E m c := by
  have h := z.property
  rw [hz] at h
  refine ⟨?_,?_,h.1.2.2⟩
  · intro σ τ
    obtain ⟨a,ha⟩ := AlgEquiv.restrictNormalHom_surjective (F:=K) (K₁:=H) (L K) σ
    obtain ⟨b,hb⟩ := AlgEquiv.restrictNormalHom_surjective (F:=K) (K₁:=H) (L K) τ
    change res H a = σ at ha
    change res H b = τ at hb
    subst σ;subst τ
    have hc := h.1.2.1 a b
    unfold rise at hc
    rw [map_mul,act_embed] at hc
    apply Affine.Point.map_injective (W':=E.toAffine) H.val
    rw [map_add]
    exact hc
  intro σ
  obtain ⟨a,ha⟩ := AlgEquiv.restrictNormalHom_surjective (F:=K) (K₁:=H) (L K) σ
  change res H a = σ at ha
  subst σ
  apply Affine.Point.map_injective (W':=E.toAffine) H.val
  rw [map_nsmul,map_zero]
  exact h.2 a

variable [E.IsElliptic]
private lemma liftTors (d : SplitData E (4*m) M H) (P : B E) (ht : m • P = 0) :
    ∃ t : Tors E H (4*m), m • t.val = 0 ∧ embed E H.val t.val = P := by
  have h4 : (4*m) • P = 0 := by rw [mul_smul,ht];rfl
  obtain ⟨u,hu⟩ := d.lift_division P ⟨0,by rw [map_zero,h4]⟩
  change embed E H.val u = P at hu
  have hm : m • u = 0 := by
    apply Affine.Point.map_injective (W':=E.toAffine) H.val
    change embed E H.val (m • u) = embed E H.val 0
    rw [map_nsmul,hu,map_zero,ht]
  exact ⟨⟨u, show (4*m) • u = 0 by rw [mul_smul,hm];rfl⟩,hm,hu⟩

private lemma descent_res (d : SplitData E (4*m) M H) (z : C E m)
    (σ τ : G K) (h : res H σ = res H τ) : z.val σ = z.val τ := by
  let z' : C E (4*m) := ⟨z.val,z.property.1,fun ρ => by
    rw [mul_smul,z.property.2];rfl⟩
  have hz : z.val (τ⁻¹ * σ) = 0 := by
    apply d.vanish z'
    rw [H.mem_fixingSubgroup_iff]
    intro x hx
    have hs : res H (τ⁻¹ * σ) = 1 := by rw [map_mul,map_inv,h,inv_mul_cancel]
    have t := (AlgEquiv.restrictNormalHom_apply H (τ⁻¹ * σ) ⟨x,hx⟩).symm
    rw [show AlgEquiv.restrictNormalHom H (τ⁻¹ * σ) = 1 from hs] at t
    exact t
  have he := z.property.1.2.1 τ (τ⁻¹ * σ)
  rw [mul_inv_cancel_left,hz,map_zero,add_zero] at he
  exact he

lemma represent (d : SplitData E (4*m) M H) (s : Sel E m) :
    ∃ (c : Cand E H (4*m)) (hc : Eligible E m c), asSel hc = s := by
  induction s using Quot.ind with
  | _ z =>
    choose ρ hρ using AlgEquiv.restrictNormalHom_surjective (F:=K) (K₁:=H) (L K)
    choose c _ hc using fun σ => liftTors d (z.val (ρ σ)) (z.property.2 _)
    have hz : z.val = rise E c := by
      funext σ
      exact (descent_res d z _ σ (hρ (res H σ))).symm.trans (hc _).symm
    have he := realized (z:=z) c hz
    exact ⟨c,he,congrArg (Quot.mk _) (show ofEligible he = z from Subtype.ext hz.symm)⟩

def sameClass (a b : Cand E H (4*m)) :=
  ∃ t : Tors E H (4*m), m • t.val = 0 ∧
    ∀ σ, (a σ).val - (b σ).val = Action E σ t.val - t.val

lemma sameClass_iff (d : SplitData E (4*m) M H) {a b : Cand E H (4*m)}
    (ha : Eligible E m a) (hb : Eligible E m b) :
    sameClass a b ↔ asSel ha = asSel hb := by
  constructor
  · rintro ⟨t,ht,h⟩
    refine Quot.sound ⟨embed E H.val t.val,?_,fun σ => ?_⟩
    · rw [← map_nsmul,ht,map_zero]
    change embed E H.val _ - embed E H.val _ =
      act E σ (embed E H.val t.val) - embed E H.val t.val
    rw [act_embed,← map_sub,← map_sub,h]
  intro h
  obtain ⟨t,ht,ht'⟩ := ArithmeticFibre.lift_difference (diff E) (fun z : C E m => z.val)
    (tors E m) (fun z w ⟨t,h1,h2⟩ => ⟨t,h1,funext h2⟩) h
  obtain ⟨u,hu,hut⟩ := liftTors d t ht
  refine ⟨u,hu,fun σ => ?_⟩
  obtain ⟨ρ,hρ⟩ := AlgEquiv.restrictNormalHom_surjective (F:=K) (K₁:=H) (L K) σ
  change res H ρ = σ at hρ
  subst σ
  have hs := congrFun ht' ρ
  change rise E a ρ - rise E b ρ = act E ρ t - t at hs
  rw [← hut,act_embed] at hs
  apply Affine.Point.map_injective (W':=E.toAffine) H.val
  rw [map_sub,map_sub]
  exact hs

end
end SelOrder.Count
