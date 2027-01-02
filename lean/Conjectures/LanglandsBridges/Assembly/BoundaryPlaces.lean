import Conjectures.LanglandsBridges.V4BoundaryAdjointTangentTraceSeparation
import Conjectures.LanglandsBridges.V4WeilUniformTwistedFrobeniusSpan

open Conjectures.LanglandsBridges
namespace LiuSpherical
set_option maxHeartbeats 2400000

/-- Separate the adjoint traces at actual good Frobenius elements of arbitrarily
large degree. Density is only required in the compact group G. -/
theorem boundaryPlaces :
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
    fixed A < fixed B ∧ ∀ N : ℕ, ∃ y : Y, (N : ℤ) ≤ deg (F y) ∧
      tr A (F y) ≠ tr B (F y)) := by
  classical
  intro l n _ k _ _ _ _ W G Y _ _ _ _ _ _ _ _ i d φ F
    I M J coords D L ρ σ A B w van tangent fixed tr tor stable
    m basis T R deg fr ci inj dense one op cp nb mods pos dens cr
    closed lie adjA adjB coset fin cochar proper ss ca cb
  have : CharZero k := by
    constructor
    intro a b h
    apply Nat.cast_injective (R := Padic l)
    apply (algebraMap (Padic l) k).injective
    simpa using h
  have all : Dense {g : W | ∃ y : W, ∃ a : W, g = a * id y * a⁻¹} := by
    intro g
    exact subset_closure ⟨g,1,by simp⟩
  obtain ⟨_,_,lt,h,diff⟩ := V4BoundaryAdjointTangentTraceSeparation k W W n id D L
    ρ σ A B w closed lie adjA adjB coset fin cochar proper ss ca cb all
  refine ⟨lt,?_⟩
  intro N
  obtain ⟨S,high,span⟩ := V4WeilUniformTwistedFrobeniusSpan l m k W G Y i d φ F R ci
    inj dense one op cp nb mods pos dens cr N
  by_contra! bad
  have conj (P : Representation k W L) (x a : W) : tr P (a*x*a⁻¹) = tr P x := by
    unfold tr
    rw [map_mul P,map_mul P]
    exact LinearMap.trace_conj k (P x) (P.asGroupHom a)
  let t₁ := fun X : Module.End k (↥L × ↥L) =>
    LinearMap.trace k L ((LinearMap.fst k ↥L ↥L).comp (X.comp (LinearMap.inl k ↥L ↥L)))
  let t₂ := fun X : Module.End k (↥L × ↥L) =>
    LinearMap.trace k L ((LinearMap.snd k ↥L ↥L).comp (X.comp (LinearMap.inr k ↥L ↥L)))
  let H : Submodule k (Matrix (Fin m) (Fin m) k) :=
    { carrier := {x | t₁ (T.symm x) = t₂ (T.symm x)}
      zero_mem' := by simp [t₁,t₂]
      add_mem' := by
        intro x y hx hy
        change t₁ _ = t₂ _ at hx hy ⊢
        simp only [map_add,t₁,t₂,LinearMap.add_comp,LinearMap.comp_add] at hx hy ⊢
        rw [hx,hy]
      smul_mem' := by
        intro c x hx
        change t₁ _ = t₂ _ at hx ⊢
        simp [t₁,t₂,LinearMap.smul_comp,LinearMap.comp_smul] at hx ⊢
        rw [hx];exact Or.inl rfl }
  have mem (x : W) : (R x).val ∈ H ↔ tr A x = tr B x := by
    change (t₁ (T.symm (T ((A.prod B) x))) = t₂ (T.symm (T ((A.prod B) x)))) ↔ _
    rw [T.symm_apply_apply]
    rfl
  have sp : Submodule.span k ((fun p => (R (fr p)).val) '' (S : Set (Y × W))) =
      Submodule.span k (Set.range fun x => (R x).val) := by
    have aux := span (fun _ => 1)
    simp only [one_zpow, Units.val_one, one_mul] at aux
    exact aux
  have sub : Submodule.span k (Set.range fun x => (R x).val) ≤ H := by
    rw [← sp]
    apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    apply (mem _).mpr
    unfold fr
    rw [conj,conj]
    exact bad p.1 (high p hp)
  exact diff ((mem h).mp (sub (Submodule.subset_span ⟨h,rfl⟩)))

#print axioms boundaryPlaces
end LiuSpherical
