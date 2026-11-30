import Lib.CM.Colmez.FaltingsHeightReindex

/-!
# The chart of a product of group schemes

For commutative group schemes `A`, `B` over a scheme `S`, with functions `z_A` on an open `V_A`
of `A` and `z_B` on an open `V_B` of `B`, the product `A ⊗ B` (the fibre product over `S`)
carries the functions `z_A ∘ pr_A`, `z_B ∘ pr_B` on the open `pr_A⁻¹ V_A ∩ pr_B⁻¹ V_B`
(`prodOpen`, `prodChart`), indexed by the sum of the index types.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat MonoidalCategory CartesianMonoidalCategory

variable {S : Scheme.{0}} {A B : Over S} {ιA ιB : Type} {VA : A.left.Opens} {VB : B.left.Opens}

/-- The open `pr_A⁻¹ V_A ∩ pr_B⁻¹ V_B` of the product `A ⊗ B`. -/
def prodOpen (VA : A.left.Opens) (VB : B.left.Opens) : (A ⊗ B).left.Opens :=
  (fst A B).left ⁻¹ᵁ VA ⊓ (snd A B).left ⁻¹ᵁ VB

/-- The functions `z_A ∘ pr_A`, `z_B ∘ pr_B` on the product. -/
def prodChart (zA : ιA → Γ(A.left, VA)) (zB : ιB → Γ(B.left, VB)) :
    ιA ⊕ ιB → Γ((A ⊗ B).left, prodOpen VA VB) :=
  Sum.elim (fun i ↦ (fst A B).left.appLE VA (prodOpen VA VB) inf_le_left (zA i))
    (fun j ↦ (snd A B).left.appLE VB (prodOpen VA VB) inf_le_right (zB j))

lemma landsIn_prodOpen_iff {Y : Scheme.{0}} {x : Y ⟶ (A ⊗ B).left} :
    LandsIn x (prodOpen VA VB) ↔
      LandsIn (x ≫ (fst A B).left) VA ∧ LandsIn (x ≫ (snd A B).left) VB :=
  landsIn_inf

lemma ofSection_prodChart_inl (zA : ιA → Γ(A.left, VA)) (zB : ιB → Γ(B.left, VB))
    {C : CommRingCat} {x : Spec C ⟶ (A ⊗ B).left} (hx : LandsIn x (prodOpen VA VB)) (i : ιA) :
    PointFn.ofSection (prodChart zA zB (Sum.inl i)) C x =
      PointFn.ofSection (zA i) C (x ≫ (fst A B).left) :=
  PointFn.ofSection_appLE (fst A B).left inf_le_left (zA i) hx

lemma ofSection_prodChart_inr (zA : ιA → Γ(A.left, VA)) (zB : ιB → Γ(B.left, VB))
    {C : CommRingCat} {x : Spec C ⟶ (A ⊗ B).left} (hx : LandsIn x (prodOpen VA VB)) (j : ιB) :
    PointFn.ofSection (prodChart zA zB (Sum.inr j)) C x =
      PointFn.ofSection (zB j) C (x ≫ (snd A B).left) :=
  PointFn.ofSection_appLE (snd A B).left inf_le_right (zB j) hx

end New.Arakelov
