import Mathlib

namespace GD
variable {k L Ω I : Type} [Field k] [Field L] [Field Ω] [Algebra k L] [Algebra k Ω]
variable (u : I → L →ₐ[k] Ω) (φ : L ≃ₐ[k] L)
    (W : Subgroup ((L ≃ₐ[k] L) × Multiplicative ℤ))

def Matches (g : (Ω ≃ₐ[k] Ω) × (I → Multiplicative ℤ)) (w : I → W) : Prop :=
  ∀ i, (w i).val.2 = g.2 i ∧ ∀ z, u i ((w i).val.1 z) =
    g.1 (u i ((φ ^ (-(g.2 i).toAdd)) z))

variable {u φ W}

theorem uniqueMatch {g : (Ω ≃ₐ[k] Ω) × (I → Multiplicative ℤ)}
    {v w : I → W} (h : Matches u φ W g v) (j : Matches u φ W g w) : v = w := by
  funext i
  apply Subtype.ext
  refine Prod.ext ?_ ((h i).1.trans (j i).1.symm)
  ext z
  exact (u i).injective (((h i).2 z).trans ((j i).2 z).symm)

theorem matchOne (u : I → L →ₐ[k] Ω) (φ : L ≃ₐ[k] L)
    (W : Subgroup ((L ≃ₐ[k] L) × Multiplicative ℤ)) :
    Matches u φ W 1 1 := by
  intro i
  refine ⟨rfl,fun z => ?_⟩
  change u i z = u i ((φ ^ (-(0 : ℤ))) z)
  simp

theorem matchMul {q : ℕ} (hφ : ∀ z, φ z = z ^ q)
    {g h : (Ω ≃ₐ[k] Ω) × (I → Multiplicative ℤ)} {v w : I → W}
    (hv : Matches u φ W g v) (hw : Matches u φ W h w) :
    Matches u φ W (g*h) (v*w) := by
  intro i
  constructor
  · exact congrArg₂ (· * ·) (hv i).1 (hw i).1
  intro z
  let a := (g.2 i).toAdd
  let b := (h.2 i).toAdd
  have hc : Commute φ (w i).val.1 := by
    ext x
    simp [AlgEquiv.mul_apply,hφ]
  change u i ((v i).val.1 ((w i).val.1 z)) = g.1 (h.1 (u i ((φ ^ (-(a+b))) z)))
  rw [(hv i).2, show φ ^ (-(a+b)) = φ ^ (-b) * φ ^ (-a) by rw [neg_add_rev,zpow_add]]
  have e := DFunLike.congr_fun (hc.zpow_left (-a)).eq z
  change (φ ^ (-a)) ((w i).val.1 z) = (w i).val.1 ((φ ^ (-a)) z) at e
  change g.1 (u i ((φ ^ (-a)) ((w i).val.1 z))) = _
  rw [e,(hw i).2]
  rfl

theorem matchInv {q : ℕ} (hφ : ∀ z, φ z = z ^ q)
    {g : (Ω ≃ₐ[k] Ω) × (I → Multiplicative ℤ)} {v : I → W}
    (hv : Matches u φ W g v) : Matches u φ W g⁻¹ v⁻¹ := by
  intro i
  refine ⟨congrArg Inv.inv (hv i).1,?_⟩
  intro z
  let a := (g.2 i).toAdd
  let b := (v i).val.1
  have hc : Commute φ b := by
    ext x
    simp [AlgEquiv.mul_apply,hφ]
  change u i (b⁻¹ z) = g.1⁻¹ (u i ((φ ^ (- -a)) z))
  rw [neg_neg]
  apply g.1.injective
  rw [show g.1 (g.1⁻¹ (u i ((φ ^ a) z))) = u i ((φ ^ a) z) from g.1.apply_symm_apply _]
  have h := (hv i).2 ((φ ^ a) (b⁻¹ z))
  have he : b ((φ ^ a) (b⁻¹ z)) = (φ ^ a) z := by
    change (b * φ ^ a * b⁻¹) z = _
    rw [← (hc.zpow_left a).eq,mul_inv_cancel_right]
  have hh : (φ ^ (-a)) ((φ ^ a) (b⁻¹ z)) = b⁻¹ z := by
    rw [zpow_neg]
    exact (φ ^ a).symm_apply_apply _
  change u i (b ((φ ^ a) (b⁻¹ z))) = g.1 (u i ((φ ^ (-a)) ((φ ^ a) (b⁻¹ z)))) at h
  rw [he,hh] at h
  exact h.symm

theorem action {q : ℕ} (hφ : ∀ z, φ z = z ^ q) (u : I → L →ₐ[k] Ω)
    (W : Subgroup ((L ≃ₐ[k] L) × Multiplicative ℤ)) :
    ∃ (D : Subgroup ((Ω ≃ₐ[k] Ω) × (I → Multiplicative ℤ))) (π : D →* (I → W)),
      (∀ g, g ∈ D ↔ ∃ w, Matches u φ W g w) ∧
      ∀ g : D, Matches u φ W g.val (π g) := by
  classical
  let D : Subgroup ((Ω ≃ₐ[k] Ω) × (I → Multiplicative ℤ)) :=
    { carrier := {g | ∃ w, Matches u φ W g w}
      one_mem' := ⟨1,matchOne u φ W⟩
      mul_mem' := by
        rintro a b ⟨v,hv⟩ ⟨w,hw⟩
        exact ⟨_,matchMul hφ hv hw⟩
      inv_mem' := by
        rintro a ⟨v,hv⟩
        exact ⟨_,matchInv hφ hv⟩ }
  have hx (g : D) : ∃ w, Matches u φ W g.val w := g.property
  choose t ht using hx
  refine ⟨D,⟨⟨t,?_⟩,?_⟩,fun _ => Iff.rfl,ht⟩
  · exact uniqueMatch (ht 1) (matchOne u φ W)
  · intro g h
    exact uniqueMatch (ht (g*h)) (matchMul hφ (ht g) (ht h))

end GD
