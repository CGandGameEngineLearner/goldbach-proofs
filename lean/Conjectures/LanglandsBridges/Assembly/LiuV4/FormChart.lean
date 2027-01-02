import Conjectures.LanglandsBridges.Assembly.LiuV4.FormEquiv
namespace LiuGlobalTransfer.Form
open TMA EnvB Extension
set_option maxHeartbeats 5000000
variable {F E J : Type} [Field F] [Field E] [Fintype J] [DecidableEq J]
  [TopologicalSpace E] [T2Space E] [IsTopologicalDivisionRing E]
  {σ : G F →* Equiv.Perm J} {d : G F → U J (B F)}
  {Q : Subgroup (U J (B F))}
  {S : Set (MvPolynomial (ICv.Z J) ℤ)}
theorem chartConj (e : B F →+* E) (hq : ∀ x, x ∈ Q ↔ ICv.good S x)
    (j : U J E) (hj : ICv.good S j) (A D : Subgroup (U J E))
    (ha : Chart e S d σ 1 A) (hd : Chart e S d σ j D) :
    ∃ u : A ≃ₜ* D, ∀ x, (u x).val = j*x.val*j⁻¹ := by
  let := e.toAlgebra
  obtain ⟨R,hR⟩ := ICv.groupE e S Q hq
  have jr := (hR _).mpr hj
  have mem (x : U J E) : x ∈ A ↔ j*x*j⁻¹ ∈ D := by
    rw [ha,hd,← hR,← hR]
    have conj : j*x*j⁻¹ ∈ R ↔ x ∈ R := by
      refine ⟨fun h => ?_,fun h => R.mul_mem (R.mul_mem jr h) (R.inv_mem jr)⟩
      simpa [mul_assoc] using R.mul_mem (R.inv_mem jr) (R.mul_mem h jr)
    rw [conj]
    simp [mul_assoc]
  let f : A → D := fun x => ⟨_,(mem _).mp x.property⟩
  let b : D → A := fun y => ⟨j⁻¹*y.val*j,(mem _).mpr (by simpa [mul_assoc] using y.property)⟩
  have li (x) : b (f x) = x := by apply Subtype.ext; simp [b,f,mul_assoc]
  have ri (x) : f (b x) = x := by apply Subtype.ext; simp [b,f,mul_assoc]
  have hm (x y) : f (x*y) = f x * f y := by apply Subtype.ext; simp [f,mul_assoc]
  let u : A ≃* D := { toFun := f, invFun := b, left_inv := li, right_inv := ri, map_mul' := hm }
  have cf : Continuous f := Continuous.subtype_mk
    ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  have cb : Continuous b := Continuous.subtype_mk
    ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  exact ⟨⟨u,cf,cb⟩,fun _ => rfl⟩
end LiuGlobalTransfer.Form
