import SeparateCoset
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} {F : Type} [Field F] (B : MatrixFrame F m)
open scoped Classical
attribute [local instance] DualFrame.groupDelta DualFrame.finiteDelta


def outerMatrix : B.G →* GLPoints m ℂ :=
  (asGL m).symm.toMonoidHom.comp B.G.subtype

theorem outer_kernel (x : B.G) : outerMatrix B x ∈ neutral B ↔ B.proj x = 1 := by
  change asGL m ((asGL m).symm x.val) ∈ B.J ↔ _
  rw [MulEquiv.apply_symm_apply, B.kernel]

theorem separate_outer (hc : ZClosed (neutral B)) (a : B.G) (ha : B.proj a ≠ 1) :
    ∃ p : Reg m ℂ, (∀ x : B.G, B.proj x = 1 → eval (entriesInv (outerMatrix B x)) p = 1) ∧
      ∀ x : B.G, B.proj x = B.proj a → eval (entriesInv (outerMatrix B x)) p = 0 := by
  obtain ⟨p,h,h'⟩ := separate_coset _ hc (outerMatrix B a) (mt (outer_kernel B a).mp ha)
  refine ⟨p,fun x hx => h _ ((outer_kernel B x).mpr hx),fun x hx => ?_⟩
  have e : outerMatrix B (a⁻¹*x) ∈ neutral B :=
    (outer_kernel B _).mpr (by rw [map_mul,map_inv,hx,inv_mul_cancel])
  simpa only [map_mul,map_inv,mul_inv_cancel_left] using h' _ e

theorem neutral_indicator (hc : ZClosed (neutral B)) :
    ∃ p : Reg m ℂ, ∀ x : B.G, eval (entriesInv (outerMatrix B x)) p =
      if B.proj x = 1 then 1 else 0 := by
  let S := {d : B.proj.range // d.val ≠ 1}
  let := Fintype.ofFinite S
  choose a ha using fun d : S => d.val.property
  choose p hp he using fun d : S => separate_outer B hc (a d) (by rw [ha];exact d.property)
  refine ⟨∏ d, p d,fun x => ?_⟩
  rw [map_prod]
  split
  · rename_i h
    exact Finset.prod_eq_one fun d _ => hp d x h
  · rename_i h
    let d : S := ⟨⟨B.proj x,x,rfl⟩,h⟩
    exact Finset.prod_eq_zero (Finset.mem_univ d) (he d x (ha d).symm)
