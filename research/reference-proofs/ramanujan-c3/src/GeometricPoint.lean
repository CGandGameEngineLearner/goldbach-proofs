import Characters
namespace ResearchSupport.Defs.Ramanujan.C3
open Module GroupModel MvPolynomial
variable {K : Type} [Field K] {n r : ℕ}

noncomputable def geometricPoint (H : GroupModel K n) (x : H.points K) : H.geom :=
  let f := Algebra.ofId K (AlgebraicClosure K)
  ⟨Matrix.GeneralLinearGroup.map f.toRingHom x.val,(modelBaseChange H f x.val).mpr x.property⟩

theorem geometric_character (H : GroupModel K n) (c : RationalCharacter H)
    (x : H.points K) :
    Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom (c.χ K x) =
      c.χ (AlgebraicClosure K) (geometricPoint H x) := by
  let f := Algebra.ofId K (AlgebraicClosure K)
  apply Units.ext
  change f.toRingHom (c.χ K x).val = _
  rw [c.value,c.value]
  have eq : entriesInv (geometricPoint H x).val = f.toRingHom ∘ entriesInv x.val := by
    change entriesInv (Matrix.GeneralLinearGroup.map f.toRingHom x.val) = _
    funext i
    unfold entriesInv
    rw [← map_inv,Function.comp_apply]
    split <;> rfl
  rw [eq,eval₂_comp_left]
  rfl

variable [TopologicalSpace K] {A : Subgroup (MatGroup n K)} {S : StandardLevi A r}

theorem whole_levi (h : S.G.group.geom ≤ S.L.geom) : S.analytic.L = ⊤ := by
  have ht : A ≤ S.L.points K := le_trans (le_of_eq S.realization.symm) (geometricInclusion S.G.group S.L h)
  apply top_unique
  intro x _
  have hx := ht x.property
  rw [← S.leviPoints] at hx
  obtain ⟨y,hy,he⟩ := hx
  exact (Subtype.ext he : y = x) ▸ hy
