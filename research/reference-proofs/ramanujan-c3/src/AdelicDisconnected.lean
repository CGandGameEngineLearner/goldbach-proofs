import GlueBasis
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
noncomputable section
variable {F : Type} [Field F] {n : ℕ} (H : GroupModel F n)

theorem field_separated (v : Ramanujan.Place F) : TotallySeparatedSpace (LocalField v) := by
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro a b h
  let r := Valued.v.restrict (b - a)
  have hr : 0 < r := by
    rw [pos_iff_ne_zero]
    simp [r,sub_ne_zero.mpr h.symm]
  refine ⟨_,(Valued.isClopen_ball (LocalField v) r).preimage
    (show Continuous (fun x => x - a) by fun_prop),?_,?_⟩
  · simpa using hr
  · exact lt_irrefl r

theorem adelic_disconnected : TotallyDisconnectedSpace H.adelic := by
  let f : H.adelic → ∀ v : Ramanujan.Place F, Fin n → Fin n → LocalField v :=
    fun x v => (x v).val.val
  have hc : Continuous f := continuous_pi fun v => by
    change Continuous (fun x : H.adelic => ((x v).val.val : Matrix (Fin n) (Fin n) (LocalField v)))
    exact Units.continuous_val.comp (continuous_subtype_val.comp (RestrictedProduct.continuous_eval v))
  have hi : Function.Injective f := by
    intro a b h
    apply RestrictedProduct.ext
    intro v
    exact Subtype.ext (Units.ext (congrFun h v))
  let : ∀ v : Ramanujan.Place F, TotallyDisconnectedSpace (LocalField v) := fun v => by
    let := field_separated v
    infer_instance
  rw [totallyDisconnectedSpace_iff]
  exact isTotallyDisconnected_of_image hc.continuousOn hi
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
