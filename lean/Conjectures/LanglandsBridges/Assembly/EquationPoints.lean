import Conjectures.LanglandsBridges.Assembly.IntegralMatrices
namespace V1Assembly
open MvPolynomial
noncomputable section
variable {O R I Z : Type} [CommRing O] [CommRing R] [Algebra O R]
abbrev eqRing (P : Set (MvPolynomial I O)) := MvPolynomial I O ⧸ Ideal.span P


theorem pointsOfEquations (P : Set (MvPolynomial I O)) (c : Z → I → R)
    (inj : Function.Injective c)
    (im : ∀ v, (∀ f ∈ P, aeval v f = 0) ↔ ∃ z, c z = v) :
    ∃ e : Z ≃ (eqRing P →ₐ[O] R),
      ∀ z, (e z).comp (Ideal.Quotient.mkₐ O (Ideal.span P)) = aeval (c z) := by
  let π := Ideal.Quotient.mkₐ O (Ideal.span P)
  have van (z : Z) : Ideal.span P ≤ RingHom.ker (aeval (R:=O) (c z)) :=
    Ideal.span_le.mpr (fun _ hf => (im _).mpr ⟨z,rfl⟩ _ hf)
  let e := fun z => Ideal.Quotient.liftₐ (Ideal.span P) (aeval (R:=O) (c z))
    (fun _ hf => van z hf)
  have law (z : Z) : (e z).comp π = aeval (c z) := Ideal.Quotient.liftₐ_comp _ _ _
  have bij : Function.Bijective e := by
    constructor
    · intro z y eq
      apply inj
      funext i
      have h := congrArg (fun f => f.comp π) eq
      rw [law,law] at h
      simpa using DFunLike.congr_fun h (X i)
    · intro f
      let v := (f.comp π) ∘ X
      have hv : f.comp π = aeval v := aeval_unique _
      obtain ⟨z,hz⟩ := (im v).mp (by
        intro P₀ hp
        rw [← hv,AlgHom.comp_apply]
        have hπ : π P₀ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)
        rw [hπ,map_zero])
      refine ⟨z,?_⟩
      have hh : (e z).comp π = f.comp π := by rw [law,hz,← hv]
      apply AlgHom.ext
      intro x
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective O (Ideal.span P) x
      exact DFunLike.congr_fun hh a
  exact ⟨Equiv.ofBijective e bij,law⟩

theorem matrixEquations {m : ℕ} (P : Set (MvPolynomial (Fin m × Fin m) O))
    (c : Z → Matrix (Fin m) (Fin m) R) (inj : Function.Injective c)
    (im : ∀ A : Matrix (Fin m) (Fin m) R,
      (∀ f ∈ P, aeval (fun a : Fin m × Fin m => A a.1 a.2) f = 0) ↔ ∃ z, c z = A) :
    ∃ e : Z ≃ (eqRing P →ₐ[O] R),
      ∀ z i j, e z (Ideal.Quotient.mk (Ideal.span P) (X (i,j))) = c z i j := by
  let f := fun z (a : Fin m × Fin m) => c z a.1 a.2
  have fi : Function.Injective f := fun _ _ h => inj (by ext i j; exact congrFun h (i,j))
  have hf (v : Fin m × Fin m → R) :
      (∀ g ∈ P, aeval v g = 0) ↔ ∃ z, f z = v := by
    apply (im (Matrix.of (fun i j => v (i,j)))).trans
    exact exists_congr fun z =>
      ⟨fun h => by funext i; unfold f; rw [h]; rfl,
       fun h => by ext i j; exact congrFun h (i,j)⟩
  obtain ⟨e,he⟩ := pointsOfEquations P f fi hf
  exact ⟨e,fun z i j => (DFunLike.congr_fun (he z) (X (i,j))).trans (aeval_X _ _)⟩

theorem point_ext {m : ℕ} {P : Set (MvPolynomial (Fin m × Fin m) O)}
    {f g : eqRing P →ₐ[O] R}
    (h : ∀ i j, f (Ideal.Quotient.mk (Ideal.span P) (X (i,j))) =
      g (Ideal.Quotient.mk (Ideal.span P) (X (i,j)))) : f = g := by
  let π := Ideal.Quotient.mkₐ O (Ideal.span P)
  have he : f.comp π = g.comp π := MvPolynomial.algHom_ext (fun i => h i.1 i.2)
  ext x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective O (Ideal.span P) x
  exact DFunLike.congr_fun he a
#print axioms matrixEquations
end
end V1Assembly
