import TraceIndex
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Matrix.GeneralLinearGroup Field
noncomputable section
variable {F K E : Type} [Field F] [Field K] [Field E] {n : ℕ} (H : GroupModel F n)

theorem eval_change (j : F →+* K) (i : K →+* E) (x : MatGroup n K) (p : Reg n F) :
    i (MvPolynomial.eval₂ j (entriesInv x) p) =
      MvPolynomial.eval₂ (i.comp j) (entriesInv (map i x)) p := by
  rw [MvPolynomial.eval₂_comp_left]
  have h : i ∘ entriesInv x = entriesInv (map i x) := by
    funext a
    unfold entriesInv
    rw [Function.comp_apply]
    split
    · rfl
    · rw [← map_inv]
      rfl
  rw [h]

theorem base_point [Algebra F E] (x : H.points F) :
    map (algebraMap F E) x.val ∈ H.points E := by
  apply (H.cut E _).mpr
  intro p hp
  have e := congrArg (algebraMap F E) ((H.cut F x.val).mp x.property p hp)
  rw [eval_change,map_zero] at e
  exact e

theorem char_natural [Algebra F K] [Algebra F E] (c : RationalCharacter H)
    (i : K →+* E) (hi : i.comp (algebraMap F K) = algebraMap F E)
    (x : H.points K) (y : H.points E) (h : map i x.val = y.val) :
    i (c.χ K x).val = (c.χ E y).val := by
  rw [c.value,c.value,eval_change,hi,h]

theorem char_conj [Algebra F E] (c : RationalCharacter H)
    (x y z : H.points E) (h : z.val⁻¹ * x.val * z.val = y.val) :
    c.χ E y = c.χ E x := by
  rw [show y = z⁻¹*x*z from Subtype.ext h.symm]
  simp [mul_comm]
