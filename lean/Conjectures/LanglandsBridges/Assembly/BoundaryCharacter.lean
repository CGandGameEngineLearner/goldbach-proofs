import Conjectures.LanglandsBridges.Assembly.BoundaryPlaces

namespace LiuSpherical
set_option maxHeartbeats 2400000

/-- A boundary character cannot agree with the proposed spherical character
when both evaluate the local adjoint tests at the indicated Frobenius traces.
Comparison at bounded degree places is unnecessary. -/
theorem boundaryCharacter :
  (by
  classical
  exact
    ∀ (l n : ℕ) [Fact l.Prime] (k : Type) [NormedField k]
      [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k]
      (W G Y : Type) [Group W] [Group G] [TopologicalSpace W] [TopologicalSpace G]
      [IsTopologicalGroup W] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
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
    let fixed := fun R : Representation k W L =>
      ⨅ g : W, LinearMap.ker (R g - (1 : Module.End k L))
    let tr := fun (R : Representation k W L) (g : W) => LinearMap.trace k L (R g)
    let tor := fun t : kˣ => Matrix.diagonal (fun i => ((t ^ w i : kˣ) : k))
    let stable := fun E : Submodule k L => ∀ g, ∀ x ∈ E, A g x ∈ E

    ∀ (m : ℕ) (basis : Module.Basis (Fin m) k (↥L × ↥L)),
    let T := LinearMap.toMatrixAlgEquiv basis
    let R := (Units.map T.toMonoidHom).comp (A.prod B).asGroupHom
    let deg := fun w => (d w).toAdd
    let fr := fun p : Y × W => p.2 * F p.1 * p.2⁻¹
    Continuous i → Function.Injective i → DenseRange i →
    deg φ = 1 → IsOpen (d.ker : Set W) → IsCompact (d.ker : Set W) →
    (∀ U : Set G, IsOpen U → 1 ∈ U → ∃ K : Subgroup G, K.Normal ∧
      IsOpen (K : Set G) ∧ (K : Set G) ⊆ U) →
    (∀ m : ℕ, 0 < m → ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧
      ∀ w : W, i w ∈ U → (m : ℤ) ∣ deg w) →
    (∀ y : Y, 0 < deg (F y)) → DenseRange (fun p => i (fr p)) →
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
  intro l n _ k _ _ _ _ W G Y _ _ _ _ _ _ _ _ i d φ F
    I M J coords D L ρ σ A B w van tangent fixed tr tor stable
    m basis T R deg fr ci inj dense one op cp nb mods pos dens cr
    closed lie adjA adjB coset fin cochar proper ss ca cb
    H Z _ _ ι χ b c test N target source
  have find (M : ℕ) : ∃ y : Y, (M : ℤ) ≤ deg (F y) ∧
      ∃ h ∈ (test y).support, χ (b h) ≠ c h := by
    obtain ⟨y,hy,ne⟩ := (boundaryPlaces l n k W G Y i d φ F D L ρ σ A B w m basis
      ci inj dense one op cp nb mods pos dens cr closed lie adjA adjB coset
      fin cochar proper ss ca cb).2 (max M N)
    have hN : (N : ℤ) ≤ deg (F y) := le_trans (by exact_mod_cast le_max_right M N) hy
    refine ⟨y,le_trans (by exact_mod_cast le_max_left M N) hy,?_⟩
    by_contra! equal
    apply ne
    apply ι.injective
    rw [target y hN,source y hN,map_sum]
    apply Finset.sum_congr rfl
    intro h hh
    rw [map_smul,equal h hh,smul_eq_mul]
  obtain ⟨_,_,h,_,ne⟩ := find N
  exact ⟨find,h,ne⟩

#print axioms boundaryCharacter
end LiuSpherical
