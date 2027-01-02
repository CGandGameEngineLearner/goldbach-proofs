import Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev
import Conjectures.LanglandsBridges.Assembly.BoundaryCharacter

namespace LiuSpherical
set_option maxHeartbeats 2400000

/-- Boundary exclusion at arbitrary large degrees, outside a prescribed finite set. -/
theorem boundaryFromChebotarev :
  (by
  classical
  exact
    ∀ (k₀ F₀ : Type) [Field k₀] [Finite k₀] [Field F₀]
      [Algebra (RatFunc k₀) F₀] [FunctionField k₀ F₀],
    let P := {v : ValuationSubring F₀ // IsDiscreteValuationRing v}
    let q := Nat.card k₀
    let size := fun v : P => Nat.card (IsLocalRing.ResidueField v.val)
    let above := fun (L : Type) [Field L] [Algebra F₀ L]
      (v : P) (T : ValuationSubring L) =>
      T.comap (algebraMap F₀ L) = v.val
    let invariant := fun (L : Type) [Field L] [Algebra F₀ L]
      (T : ValuationSubring L) (s : L ≃ₐ[F₀] L) =>
      (∀ x : L, s x ∈ T ↔ x ∈ T)
    let geom := fun (L : Type) [Field L] [Algebra F₀ L]
      (v : P) (T : ValuationSubring L) (s : L ≃ₐ[F₀] L) =>
      invariant L T s ∧ ∀ x ∈ T, T.valuation ((s x) ^ size v - x) < 1
    let E := AlgebraicClosure F₀
    let Γ := E ≃ₐ[F₀] E
    let isConstElt := fun x : E => ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x
    let degree := fun (s : Γ) (n : ℕ) =>
      ∀ x : E, isConstElt x → (s x) ^ (q ^ n) = x
    let isLift := fun (v : P) (s : Γ) =>
      ∃ T : ValuationSubring E, above E v T ∧ geom E v T s

    let S := separableClosure F₀ E
    let G := S ≃ₐ[F₀] S
    let res := AlgEquiv.restrictNormalHom (F := F₀) (K₁ := E) S
    ∀ (bad : Finset P) (frobenius : P → Γ),
    let Y := {v : P // v ∉ bad}
    ∀ (l n : ℕ) [Fact l.Prime] (k : Type) [NormedField k]
      [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k]
      (W : Type) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
      (i : W →* G) (d : W →* Multiplicative ℤ) (φ : W) (F : Y → W),
    let I := Fin n
    let M := Matrix I I k
    let J := Bool × I × I
    let coords := fun (a b : M) (q : J) =>
      if q.1 then b q.2.1 q.2.2 else a q.2.1 q.2.2
    ∀ (D : Subgroup Mˣ) (L : Submodule k M)
      (ρ σ : W →* Mˣ) (A B : Representation k W L) (w : I → ℤ),
    let van := fun p : MvPolynomial J k =>
      ∀ g ∈ D, MvPolynomial.eval (coords g.val g.inv) p = 0
    let tangent := fun X : M => ∀ p, van p →
      (MvPolynomial.eval₂ (Polynomial.C : k →+* Polynomial k) (fun q : J =>
        Polynomial.C (coords 1 1 q) + (Polynomial.X : Polynomial k) * Polynomial.C (coords X (-X) q)) p).coeff 1 = 0
    let tr := fun (R : Representation k W L) (g : W) => LinearMap.trace k L (R g)
    let tor := fun t : kˣ => Matrix.diagonal (fun i => ((t ^ w i : kˣ) : k))
    let stable := fun E : Submodule k L => ∀ g, ∀ x ∈ E, A g x ∈ E

    ∀ (m : ℕ) (basis : Module.Basis (Fin m) k (↥L × ↥L)),
    let T := LinearMap.toMatrixAlgEquiv basis
    let R := (Units.map T.toMonoidHom).comp (A.prod B).asGroupHom
    let deg := fun w => (d w).toAdd
    Continuous i → Function.Injective i →
    deg φ = 1 → IsOpen (d.ker : Set W) → IsCompact (d.ker : Set W) →
    (∀ m : ℕ, 0 < m → ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧
      ∀ w : W, i w ∈ U → (m : ℤ) ∣ deg w) →
    (∀ v, isLift v (frobenius v)) →
    (∀ y : Y, i (F y) = res (frobenius y.val)) →
    (∀ g j, degree g j → ∃ w, i w = res g ∧ deg w = (j : ℤ)) →
    (∀ a b : Fin m, Continuous (fun w => (R w).val a b)) →
    (∀ a b : M, (∀ p, van p → MvPolynomial.eval (coords a b) p = 0) →
      ∃ g ∈ D, g.val = a ∧ g.inv = b) →
    (∀ X : M, X ∈ L ↔ tangent X) →
    (∀ g x, (A g x).val = (ρ g).val * x.val * (ρ g).inv) →
    (∀ g x, (B g x).val = (σ g).val * x.val * (σ g).inv) →
    (∀ g, σ g * (ρ g)⁻¹ ∈ D) →
    (∃ S : Finset Mˣ, ∀ g ∈ D, (∀ a : W, Commute g (ρ a)) →
      ∃ u ∈ S, ∀ h ∈ D, Commute (u⁻¹*g) h) →
    (∀ t : kˣ, ∃ g ∈ D, g.val = tor t ∧ ∀ a : W, Commute g (σ a)) →
    (∃ h ∈ D, ∃ i j : I, h.val i j ≠ 0 ∧ w i ≠ w j) →
    (∀ E, stable E → ∃ E', stable E' ∧ IsCompl E E') →
    Continuous (tr A) → Continuous (tr B) →
    ∀ (H : Type) (Z : Type) [CommRing Z] [Algebra ℂ Z]
      (ι : k →+* ℂ) (χ : Z →ₐ[ℂ] ℂ) (b : H → Z) (c : H → ℂ)
      (test : Y → H →₀ ℂ) (N : ℕ),
    (∀ y, (N : ℤ) ≤ deg (F y) →
      ι (tr A (F y)) = ∑ h ∈ (test y).support, test y h * c h) →
    (∀ y, (N : ℤ) ≤ deg (F y) →
      ι (tr B (F y)) = χ (∑ h ∈ (test y).support, test y h • b h)) →
    (∀ M : ℕ, ∃ y : Y, (M : ℤ) ≤ deg (F y) ∧
      ∃ h ∈ (test y).support, χ (b h) ≠ c h) ∧
    ∃ h, χ (b h) ≠ c h) := by
  classical
  intro k₀ F₀ _ _ _ _ _ P q size above invariant geom E Γ consts degree isLift S G res
    bad frobenius Y l n _ k _ _ _ _ W _ _ _ i d φ F
    I M J coords D L ρ σ A B w van tangent tr tor stable
    m basis T R deg ci inj one op cp mods lifts hf realize cr
    closed lie adjA adjB coset fin cochar proper ss ca cb
  have cheb := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev k₀ F₀
  have pos (y : Y) : 0 < deg (F y) := by
    obtain ⟨j,hj,_,_,_,h⟩ := cheb.1 y.val
    obtain ⟨z,hz,hdeg⟩ := realize _ j (h _ (lifts y.val))
    rw [inj ((hf y).trans hz.symm), hdeg]
    exact_mod_cast hj
  let family := fun p : Y × W => p.2 * F p.1 * p.2⁻¹
  have dens : DenseRange (fun p => i (family p)) := by
    have ds := cheb.2.2 bad 0 frobenius lifts
    have c : Continuous res := InfiniteGalois.restrictNormalHom_continuous S
    have onto : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective E
    have dr := onto.denseRange.dense_image c ds
    apply dr.mono
    rintro _ ⟨g, ⟨v,hv,_,a,⟨j,ha⟩,rfl⟩,rfl⟩
    obtain ⟨z,hz,_⟩ := realize a j ha
    refine ⟨(⟨v,hv⟩,z), ?_⟩
    change i (z * F ⟨v,hv⟩ * z⁻¹) = _
    rw [map_mul, map_mul, map_inv, hz, hf, map_mul, map_mul, map_inv]
  have dense : DenseRange i := dens.mono (by rintro _ ⟨p,rfl⟩; exact ⟨family p,rfl⟩)
  apply boundaryCharacter l n k W G Y i d φ F D L ρ σ A B w m basis ci inj dense one op cp
    _ mods pos dens cr closed lie adjA adjB coset fin cochar proper ss ca cb
  intro U ho h1
  obtain ⟨K,hfinite,hnormal,hK⟩ := (krullTopology_mem_nhds_one_iff_of_normal F₀ S U).mp (ho.mem_nhds h1)
  exact ⟨K.fixingSubgroup, by rw [← K.restrictNormalHom_ker]; infer_instance, K.fixingSubgroup_isOpen, hK⟩

#print axioms boundaryFromChebotarev
end LiuSpherical
