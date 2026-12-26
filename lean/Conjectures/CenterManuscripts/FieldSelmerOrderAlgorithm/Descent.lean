import Mathlib
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.DescentSpec

namespace SelOrder.Places
noncomputable section
open scoped Classical Pointwise
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open IntegralOrbit (Place)

variable {K F : Type} [Field K] [Field F] [NumberField F] [Algebra K F] {D n : ℕ}
variable (Γ : Subgroup (GalH K F)) [Fintype Γ]

private def avg (a : F) : F := (∑ γ : Γ, γ.val a) / (Fintype.card Γ : F)

omit [NumberField F] in
private lemma avg_fixed (a : F) (γ : Γ) : γ.val (avg Γ a) = avg Γ a := by
  rw [avg,map_div₀,map_natCast,map_sum]
  exact congrArg (· / (Fintype.card Γ : F))
    (Equiv.sum_comp (Equiv.mulLeft γ) (fun δ : Γ => δ.val a))

private def widen (n : ℕ) (b : S F D → F) (w : S F (D*n)) :=
  if hw : (D : 𝓞 F) ∈ w.val.asIdeal then b ⟨w.val,hw⟩ else 0

private lemma widen_int (b : S F D → F) (hb : ∀ w, IsIntegral ℤ (b w))
    (w : S F (D*n)) : IsIntegral ℤ (widen n b w) := by
  unfold widen
  split
  · exact hb _
  · exact isIntegral_zero

private lemma widen_push [NumberField K] (b : S F D → F) (γ : GalH K F)
    (he : ∀ w, γ (b w) = b (push γ w)) (w : S F (D*n)) :
    γ (widen n b w) = widen n b (push γ w) := by
  have eq : (D : 𝓞 F) ∈ (push γ w).val.asIdeal ↔ (D : 𝓞 F) ∈ w.val.asIdeal := by
    rw [push_ideal, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    exact iff_of_eq (congrArg (· ∈ w.val.asIdeal)
      (show γ⁻¹ • (D : 𝓞 F) = _ from map_natCast (MulSemiringAction.toRingHom _ _ γ⁻¹) D))
  by_cases hw : (D : 𝓞 F) ∈ w.val.asIdeal
  · rw [widen,widen,dite_eq_left hw,dite_eq_left (eq.mpr hw)]
    exact he ⟨w.val,hw⟩
  rw [widen,widen,dite_eq_right hw,dite_eq_right (mt eq.mp hw),map_zero]

private lemma avg_close [NumberField K] (a : F) (b : S F (D * Fintype.card Γ) → F)
    (he : ∀ (γ : Γ) w, γ.val (b w) = b (push γ.val w))
    (hc : ∀ w : S F (D * Fintype.card Γ), close w.val (D * Fintype.card Γ) a (b w))
    (w : S F (D * Fintype.card Γ)) : close w.val D (avg Γ a) (b w) := by
  have huv (γ : Γ) : close w.val (D * Fintype.card Γ) (γ.val a) (b w) := by
    have t := (hc (push γ.val⁻¹ w)).move γ.val
    rw [he,← push_mul,mul_inv_cancel,push_one] at t
    exact t
  have t := (w.val.valuation F).map_sum_le (s:=Finset.univ)
    (f:=fun γ : Γ => (γ.val a - b w) / (↑(D * Fintype.card Γ) : F))
    (g:=1) (fun γ _ => huv γ)
  have h : (Fintype.card Γ : F) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at t
  rw [close,avg,div_sub' h,div_div,mul_comm _ (D : F),← Nat.cast_mul]
  exact t

private lemma avg_int (hD : D ≠ 0) (a : 𝓞 F) (b : S F (D * Fintype.card Γ) → F)
    (hb : ∀ w, IsIntegral ℤ (b w))
    (hc : ∀ w : S F (D * Fintype.card Γ), close w.val D (avg Γ a) (b w)) :
    IsIntegral ℤ (avg Γ a) := by
  apply divided
  · exact IsIntegral.sum _ (fun γ _ => IsIntegral.map γ.val a.property)
  intro w
  let u : S F (D * Fintype.card Γ) := ⟨w.val, by
    rw [Nat.cast_mul];exact w.val.asIdeal.mul_mem_left _ w.property⟩
  have t : w.val.valuation F (avg Γ a - b u) ≤ 1 := by
    have hv : ((D : F)) ≠ 0 := Nat.cast_ne_zero.mpr hD
    have hv' : w.val.valuation F (D : F) ≤ 1 := by
      exact bounded _ (isIntegral_natCast D)
    rw [← div_mul_cancel₀ (avg Γ a - b u) hv,map_mul]
    exact (mul_le_of_le_one_left zero_le (hc u)).trans hv'
  change w.val.valuation F (avg Γ a) ≤ 1
  rw [← sub_add_cancel (avg Γ a) (b u)]
  exact (w.val.valuation F).map_add _ _ |>.trans (max_le t (bounded _ (hb u)))

lemma equivariantCrt [NumberField K] (hD : D ≠ 0) (b : S F D → F)
    (hb : ∀ w, IsIntegral ℤ (b w))
    (he : ∀ (γ : Γ) w, γ.val (b w) = b (push γ.val w)) :
    ∃ a : F, IsIntegral ℤ a ∧ (∀ γ : Γ, γ.val a = a) ∧ ∀ w : S F D, close w.val D a (b w) := by
  let n := Fintype.card Γ
  have h : D * n ≠ 0 := mul_ne_zero hD Fintype.card_ne_zero
  let f (w : S F (D*n)) : 𝓞 F := ⟨widen n b w,widen_int b hb w⟩
  obtain ⟨a,ha⟩ := crt h h f
  have t := avg_close Γ a (widen n b) (fun γ => widen_push b γ.val (he γ)) ha
  refine ⟨avg Γ a,avg_int Γ hD a _ (widen_int _ hb) t,avg_fixed Γ a,fun w => ?_⟩
  let u : S F (D*n) := ⟨w.val, by
    rw [Nat.cast_mul];exact w.val.asIdeal.mul_mem_right _ w.property⟩
  have eq : widen n b u = b w := by
    rw [widen,dite_eq_left (show (D : 𝓞 F) ∈ u.val.asIdeal from w.property)]
  have t' : close u.val D (avg Γ a) (widen n b u) := t u
  rw [eq] at t'
  exact t'

theorem descent : descentSpec := by
  intro K _ _ H J _ _ _ _ D h hD b hb he
  have := over_finite (K:=K) (H:=J)
  let Γ := (res H).ker.map (res J)
  letI := Fintype.ofFinite Γ
  have t (γ : Γ) (w : S J D) : γ.val (b w) = b (push γ.val w) := by
    obtain ⟨σ,hσ,e⟩ := Subgroup.mem_map.mp γ.property
    rw [← e]
    exact he σ hσ w
  obtain ⟨x,hx,hg,hc⟩ := equivariantCrt Γ hD b hb t
  have hm : (x : L K) ∈ H := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup H,IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have heq : res H σ = 1 := by
      apply AlgEquiv.ext
      intro y
      apply Subtype.ext
      exact (AlgEquiv.restrictNormalHom_apply H σ y).trans
        ((H.mem_fixingSubgroup_iff _).mp hσ y y.property)
    let γ : Γ := ⟨res J σ,Subgroup.mem_map.mpr ⟨σ,heq,rfl⟩⟩
    exact (AlgEquiv.restrictNormalHom_apply J σ x).symm.trans (congrArg J.val (hg γ))
  refine ⟨⟨x,hm⟩,?_,hc⟩
  exact IsIntegral.tower_bot_of_field (B:=L K) (IsIntegral.map J.val hx)

end
end SelOrder.Places
