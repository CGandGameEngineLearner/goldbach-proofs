import Conjectures.LanglandsBridges.Assembly.BoundaryCharacter
import Conjectures.LanglandsBridges.V4TwistedCurveFrobeniusDensity

namespace LiuSpherical
set_option maxHeartbeats 2400000

/-- Eliminate density from the boundary test using uniform finite cover counts. -/
theorem boundaryFromCovers :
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
    ∀ (q C : ℕ) (dy : Y → ℕ) (P : ℕ → Finset Y), 1 < q →
    (∀ y, deg (F y) = (dy y : ℤ)) →
    (∀ y, 0 < dy y) → (∀ e y, y ∈ P e ↔ dy y = e) →
    (∀ e, e * (P e).card ≤ C * q ^ e) →
    (∀ (H : Type) [Group H] [Fintype H] (π : G →* H),
      Function.Surjective π → IsOpen (π.ker : Set G) →
      ∀ g : H,
      let lifts := fun (t : ℕ) (h : H) =>
        ∑ e ∈ Finset.Icc 1 t, if e ∣ t then
          ∑ y ∈ P e, e * (Finset.univ.filter (fun a : H =>
            a * π (i (F y)) ^ (t / e) * a⁻¹ = h)).card
        else 0
      ∃ (m n err : ℕ) (α : Fin n → ℂ) (A : ℕ → ℕ), 0 < m ∧
        (∀ j, α j ^ 2 ≠ ((q : ℂ) ^ m) ^ 2) ∧
        ∀ r : ℕ, 0 < r →
          (A r : ℂ) = 1 + (q : ℂ) ^ (m * r) - ∑ j, α j ^ r ∧
          A r ≤ lifts (m * r) (g ^ r) + err) →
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
    m basis T R deg fr ci inj dense one op cp nb mods q C dy P hq hdy pos counts bound covers cr
    closed lie adjA adjB coset fin cochar proper ss ca cb
    H Z _ _ ι χ b c test N target source
  have dc := Conjectures.LanglandsBridges.V4TwistedCurveFrobeniusDensity
    q C G W Y i F dy P hq dense nb pos counts bound covers 0
  have dens : DenseRange (fun p => i (fr p)) := by
    apply dc.mono
    rintro x ⟨y,_,w,rfl⟩
    exact ⟨(y,w),rfl⟩
  have positive (y : Y) : 0 < deg (F y) := by
    rw [hdy]
    exact_mod_cast pos y
  exact boundaryCharacter l n k W G Y i d φ F D L ρ σ A B w m basis
    ci inj dense one op cp nb mods positive dens cr closed lie adjA adjB coset
    fin cochar proper ss ca cb H Z ι χ b c test N target source

#print axioms boundaryFromCovers
end LiuSpherical
