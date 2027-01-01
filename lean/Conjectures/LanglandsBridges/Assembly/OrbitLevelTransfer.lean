import Conjectures.LanglandsBridges.Assembly.Direct
import Conjectures.LanglandsBridges.BridgeV1RestrictedProductCyclicAdmissibility
import Conjectures.LanglandsBridges.BridgeV1OnePlaceFiniteGenerationAndAutomorphy

open Conjectures.LanglandsBridges
namespace V1Assembly
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
set_option linter.unusedVariables false in
example : (by
  classical
  exact
    ∀ (X I : Type) (G : X → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      (K : ∀ i, Subgroup (G i)) (U : Set X),
      let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
      let loc := fun i => RestrictedProduct.mulSingleMonoidHom K i
      U.Infinite →
      (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →
      ∀ (Γ J : Subgroup A) (σ : Representation ℂ A (A → ℂ))
        (n : I → ℕ) (g : ∀ t, Fin (n t) → A) (w : ∀ t, Fin (n t) → ℂ) (c : I → ℂ),
      let fixed := fun (L : Subgroup A) (f : A → ℂ) => ∀ k ∈ L, σ k f = f
      let cyc := fun f : A → ℂ => Submodule.span ℂ (Set.range (fun a => σ a f))
      let eig := fun f : A → ℂ => (∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ fixed J f ∧
        ∀ t, ∑ j, w t j • σ (g t j) f = c t • f
      let pts := fun L : Subgroup A => DoubleCoset.Quotient (Γ : Set A) (L : Set A)
      let δ := fun (L : Subgroup A) (a : A) => Finsupp.single (DoubleCoset.mk Γ L a) (1 : ℂ)
      IsOpen (J : Set A) → IsCompact (J : Set A) →
      (∀ a ∈ J, ∀ i ∈ U, a i ∈ K i) →
      (∀ i ∈ U, ∀ k ∈ K i, loc i k ∈ J) →
      (∀ a f x, σ a f x = f (x*a)) →
      ∀ (test : ∀ i : U, G i.val → I)
        (p : ∀ (i : U) (h : G i.val), Fin (n (test i h)) → G i.val),
      (∀ i h, (∀ x, Iff (x ∈ DoubleCoset.doubleCoset h (K i.val) (K i.val))
          (∃ j, (p i h j)⁻¹*x ∈ K i.val)) ∧
        (∀ j k, (p i h j)⁻¹*p i h k ∈ K i.val → j = k) ∧
        ∀ j, g (test i h) j = loc i.val (p i h j) ∧ w (test i h) j = 1) →
      (∀ (L : Subgroup A), L ≤ J → IsOpen (L : Set A) →
        ∀ i : U, (∀ k ∈ K i.val, loc i.val k ∈ L) →
        ∃ (_ : Module (MvPolynomial (G i.val) ℂ) (pts L →₀ ℂ))
          (_ : IsScalarTower ℂ (MvPolynomial (G i.val) ℂ) (pts L →₀ ℂ)),
          Module.Finite (MvPolynomial (G i.val) ℂ) (pts L →₀ ℂ) ∧
          ∀ h a, (MvPolynomial.X h : MvPolynomial (G i.val) ℂ) • δ L a =
            ∑ j, δ L (a * loc i.val (p i h j))) →
      (∀ i : U, ∀ f, eig f → ∀ y ∈ cyc f,
        (∀ k ∈ K i.val, σ (loc i.val k) y = y) →
        ∀ h, (∑ j, σ (loc i.val (p i h j)) y) = c (test i h) • y) ∧
      (∀ L : Subgroup A, IsOpen (L : Set A) → IsCompact (L : Set A) →
        ∃ (i : U) (D : Submodule ℂ (A → ℂ)) (S : Finset A),
          (∀ k ∈ K i.val, loc i.val k ∈ L) ∧ FiniteDimensional ℂ D ∧
          (∀ f, eig f → ∀ y ∈ cyc f, fixed L y → y ∈ D) ∧
          (∀ y ∈ D, (∀ a ∈ S, y a = 0) → y = 0)) ∧
      ∀ f, eig f → ∀ L : Subgroup A, IsOpen (L : Set A) → IsCompact (L : Set A) →
        ∃ D : Submodule ℂ (A → ℂ), FiniteDimensional ℂ D ∧
          ∀ y, Iff (y ∈ D) (y ∈ cyc f ∧ fixed L y)
) := Conjectures.LanglandsBridges.BridgeV1RestrictedProductCyclicAdmissibility
#print axioms Conjectures.LanglandsBridges.BridgeV1RestrictedProductCyclicAdmissibility
set_option linter.unusedVariables false in
example : (by
  classical
  exact
    ∀ (G I X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (Γ J : Subgroup G) (cl : G → X)
      (σ : Representation ℂ G (G → ℂ)) (B : Submodule ℂ (G → ℂ))
      (n : I → ℕ) (g : ∀ i, Fin (n i) → G) (w : ∀ i, Fin (n i) → ℂ),
      let fixed := fun f : G → ℂ => (∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, σ j f = f
      let op := fun (i : I) (f : G → ℂ) => ∑ l, w i l • σ (g i l) f
      ∀ [Module (MvPolynomial I ℂ) (X →₀ ℂ)] [IsScalarTower ℂ (MvPolynomial I ℂ) (X →₀ ℂ)],
      (∀ i f, fixed f → fixed (op i f)) →
      ∀ (S : Type) (place dual : S → I) (Q : Type) [Finite Q] (r : Q → ℕ)
        (Y R T W : Q → Type) [∀ q, CommRing (R q)] [∀ q, CommRing (T q)]
        [∀ q, Group (W q)] [∀ q, Finite (W q)] [∀ q, MulSemiringAction (W q) (T q)]
        [∀ q, Algebra ℂ (R q)] [∀ q, Algebra (MvPolynomial S ℂ) (R q)]
        [∀ q, IsScalarTower ℂ (MvPolynomial S ℂ) (R q)]
        [∀ q, Algebra (MvPolynomial S ℂ) (T q)]
        [∀ q, SMulCommClass (W q) (MvPolynomial S ℂ) (T q)]
        [∀ q, Algebra.IsInvariant (MvPolynomial S ℂ) (T q) (W q)],
      let Z := fun q : Q => Fin (r q) → ℤ
      ∀ (inc : ∀ q, R q →ₐ[MvPolynomial S ℂ] T q)
        (ρ : ∀ q, R q →ₐ[ℂ] Module.End ℂ (Y q → ℂ))
        (L : ∀ q, Multiplicative (Z q) →* R q)
        (C : ∀ q, (G → ℂ) →ₗ[ℂ] (Y q → ℂ))
        (V : ∀ q, Submodule ℂ (Y q → ℂ)) (θ : ∀ q, ↥(V q) →ₗ[ℂ] (X →₀ ℂ))
        (deg : ∀ q, Y q → Z q) (shift : ∀ q, Z q → Y q → Y q),
      let tr := fun q a => ρ q (L q (Multiplicative.ofAdd a))
      let act := fun q p => ρ q (algebraMap (MvPolynomial S ℂ) (R q) p)
      (∀ q, Function.Injective (inc q)) →
      (∀ q a y, deg q (shift q a y) = a + deg q y) →
      (∀ q a f y, Iff (tr q a f y = 0) (f (shift q a y) = 0)) →
      (∀ q, ∀ f ∈ V q, (Function.support f).Finite ∧
        (∀ a, tr q a f ∈ V q) ∧ (∀ p, act q p f ∈ V q) ∧
        (fun y => if deg q y = 0 then f y else 0) ∈ V q) →
      (∀ q, ∃ A : Finset (Y q), ∀ f ∈ V q, ∀ y, deg q y = 0 → f y ≠ 0 → y ∈ A) →
      (∀ q p (f h : ↥(V q)), h.val = act q p f.val →
        θ q h = (MvPolynomial.rename dual p) • θ q f) →
      (Submodule.span ℂ (⋃ q, Set.range (θ q)) = ⊤) →
      (∀ q j f, fixed f → C q (op (place j) f) = act q (MvPolynomial.X j) (C q f)) →
      (∀ f, fixed f →
        (∀ q, ∃ (b : ℕ) (χ : Fin b → (Multiplicative (Z q) →* ℂˣ)),
          ∀ a : Fin b → Z q,
            (List.ofFn (fun i => tr q (a i) -
              (χ i (Multiplicative.ofAdd (a i)) : ℂ) • (1 : Module.End ℂ (Y q → ℂ)))).prod
              (C q f) = 0) → f ∈ B) →
      (∃ A : Finset (X →₀ ℂ), ∀ z : X →₀ ℂ, ∃ p : (X →₀ ℂ) → MvPolynomial S ℂ,
        z = ∑ a ∈ A, (MvPolynomial.rename dual (p a)) • a) ∧
      Module.Finite (MvPolynomial I ℂ) (X →₀ ℂ) ∧
      (∀ f, fixed f → (∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧ f ∈ D ∧
        ∀ i, ∀ h ∈ D, op i h ∈ D) → f ∈ B)
) := Conjectures.LanglandsBridges.BridgeV1OnePlaceFiniteGenerationAndAutomorphy
#print axioms Conjectures.LanglandsBridges.BridgeV1OnePlaceFiniteGenerationAndAutomorphy

theorem restrictedProductTransfer : (by
  classical
  exact
    ∀ (X I : Type) (G : X → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      (K : ∀ i, Subgroup (G i)) (U : Set X),
      let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
      let loc := fun i => RestrictedProduct.mulSingleMonoidHom K i
      U.Infinite →
      (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →
      ∀ (Γ J : Subgroup A) (σ : Representation ℂ A (A → ℂ))
        (n : I → ℕ) (g : ∀ t, Fin (n t) → A) (w : ∀ t, Fin (n t) → ℂ) (c : I → ℂ),
      let pts := fun L : Subgroup A => DoubleCoset.Quotient (Γ : Set A) (L : Set A)
      let δ := fun (L : Subgroup A) (a : A) => Finsupp.single (DoubleCoset.mk Γ L a) (1 : ℂ)
      IsOpen (J : Set A) → IsCompact (J : Set A) →
      (∀ a ∈ J, ∀ i ∈ U, a i ∈ K i) →
      (∀ i ∈ U, ∀ k ∈ K i, loc i k ∈ J) →
      (∀ a f x, σ a f x = f (x*a)) →
      ∀ (test : ∀ i : U, G i.val → I)
        (p : ∀ (i : U) (h : G i.val), Fin (n (test i h)) → G i.val),
      (∀ i h, (∀ x, Iff (x ∈ DoubleCoset.doubleCoset h (K i.val) (K i.val))
          (∃ j, (p i h j)⁻¹*x ∈ K i.val)) ∧
        (∀ j k, (p i h j)⁻¹*p i h k ∈ K i.val → j = k) ∧
        ∀ j, g (test i h) j = loc i.val (p i h j) ∧ w (test i h) j = 1) →
      (∀ (L : Subgroup A), L ≤ J → IsOpen (L : Set A) →
        ∀ i : U, (∀ k ∈ K i.val, loc i.val k ∈ L) →
        ∃ (_ : Module (MvPolynomial (G i.val) ℂ) (pts L →₀ ℂ))
          (_ : IsScalarTower ℂ (MvPolynomial (G i.val) ℂ) (pts L →₀ ℂ)),
          Module.Finite (MvPolynomial (G i.val) ℂ) (pts L →₀ ℂ) ∧
          ∀ h a, (MvPolynomial.X h : MvPolynomial (G i.val) ℂ) • δ L a =
            ∑ j, δ L (a * loc i.val (p i h j))) →

      ∀ (V₀ : Type) [AddCommGroup V₀] [Module ℂ V₀] (P : Subgroup A)
        (H : I → Subgroup A) (τ : Representation ℂ (↥P) V₀) (v : V₀),
      v ≠ 0 → (∀ p : ↥P, p.val ∈ J → τ p v = v) →
      (∀ i, ∀ x ∈ H i, ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val) →
      (∀ i, ∀ j ∈ J, ∀ x ∈ H i, j*x*j⁻¹ ∈ H i) →
      (∀ i l, g i l ∈ H i) →
      (∀ i, ∀ j ∈ J, ∃ σ : Equiv.Perm (Fin (n i)), ∀ l,
        w i (σ l) = w i l ∧ (g i (σ l))⁻¹ * j * g i l ∈ J) →
      (∀ i, ∀ p : Fin (n i) → ↥P, (∀ l, (p l).val⁻¹ * g i l ∈ J) →
        ∑ l, w i l • τ (p l) v = c i • v) →

      ∀ a : I → A, (∀ i l, w i l = 1) →
      (∀ i, (∀ z, Iff (z ∈ DoubleCoset.doubleCoset (a i) J J) (∃ j, (g i j)⁻¹ * z ∈ J)) ∧
        (∀ j k, (g i j)⁻¹ * g i k ∈ J → j = k)) →
      ∀ (C : Subgroup A) (ℓ : V₀ →ₗ[ℂ] ℂ) (N : ℕ) (Ω : Set (Fin N → ℂ)) (O : Type)
      [CommRing O] [IsDomain O] [Algebra ℂ O]
      (e : AddMonoidAlgebra ℂ (Fin N → ℤ) ≃ₐ[ℂ] O) (ev : Ω → O →ₐ[ℂ] ℂ)
      (pt : O →ₐ[ℂ] ℂ) (h : ↥P →* Multiplicative (Fin N → ℤ)),
      let mon := fun p : ↥P => e (AddMonoidAlgebra.single (Multiplicative.toAdd (h p)) 1)
      let sectionAt := fun (x : Ω) (f : A → V₀) =>
        (∀ p : ↥P, ∀ a, f (p.val * a) = (ev x (mon p) / pt (mon p)) • τ p (f a)) ∧
        ∀ a, ∀ k ∈ J, f (a*k) = f a
      IsCompact (C : Set A) → J ≤ C → IsClosed (P : Set A) →
      (∀ a : A, ∃ p : ↥P, ∃ c : ↥C, a = p.val * c.val) →
      (∀ p : ↥P, p.val ∈ C → h p = 1) →
      (∀ p : ↥P, p.val ∈ Γ → h p = 1 ∧ ∀ v, ℓ (τ p v) = ℓ v) →
      (∀ K : Subgroup (↥P), IsOpen (K : Set (↥P)) → IsCompact (K : Set (↥P)) →
        ∃ D : Submodule ℂ V₀, FiniteDimensional ℂ D ∧
          ∀ x, Iff (x ∈ D) (∀ k ∈ K, τ k x = x)) →
      ∀ (D : Type) (rep : D → ↥Γ),
      (∀ γ : ↥Γ, ∃! i, γ.val * (rep i).val⁻¹ ∈ P) →
      (∀ x f, sectionAt x f → ∀ a : A, Summable (fun i => ℓ (f ((rep i).val * a)))) →

      (∀ x f, sectionAt x f → (∀ a, HasSum (fun i => ℓ (f ((rep i).val * a))) 0) → f = 0) →
      IsOpen Ω → Ω.Nonempty → (∀ (x : Ω) (j : Fin N), x.val j ≠ 0) →
      (∀ (x : Ω) (v : Fin N → ℤ) (a : ℂ),
        ev x (e (AddMonoidAlgebra.single v a)) = a * ∏ j, x.val j ^ v j) →

      ∀ B : Submodule ℂ (A → ℂ),
      let fixed := fun f : A → ℂ => (∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, σ j f = f
      let cyc := fun f : A → ℂ => Submodule.span ℂ (Set.range (fun a => σ a f))
      let op := fun (i : I) (f : A → ℂ) => ∑ l, w i l • σ (g i l) f
      (∀ f ∈ B, (∀ a, σ a f ∈ B) ∧ IsLocallyConstant (fun a => σ a f)) →
      ∀ [Module (MvPolynomial I ℂ) (pts J →₀ ℂ)] [IsScalarTower ℂ (MvPolynomial I ℂ) (pts J →₀ ℂ)],
      (∀ i f, fixed f → fixed (op i f)) →
      (∀ i a, (MvPolynomial.X i : MvPolynomial I ℂ) • δ J a =
        ∑ l, w i l • δ J (a * g i l)) →
      ∀ (S : Type) (place dual : S → I) (Q : Type) [Finite Q] (r : Q → ℕ)
        (Y R T W : Q → Type) [∀ q, CommRing (R q)] [∀ q, CommRing (T q)]
        [∀ q, Group (W q)] [∀ q, Finite (W q)] [∀ q, MulSemiringAction (W q) (T q)]
        [∀ q, Algebra ℂ (R q)] [∀ q, Algebra (MvPolynomial S ℂ) (R q)]
        [∀ q, IsScalarTower ℂ (MvPolynomial S ℂ) (R q)]
        [∀ q, Algebra (MvPolynomial S ℂ) (T q)]
        [∀ q, SMulCommClass (W q) (MvPolynomial S ℂ) (T q)]
        [∀ q, Algebra.IsInvariant (MvPolynomial S ℂ) (T q) (W q)],
      let Z := fun q : Q => Fin (r q) → ℤ
      ∀ (inc : ∀ q, R q →ₐ[MvPolynomial S ℂ] T q)
        (ρ : ∀ q, R q →ₐ[ℂ] Module.End ℂ (Y q → ℂ))
        (L : ∀ q, Multiplicative (Z q) →* R q)
        (C : ∀ q, (A → ℂ) →ₗ[ℂ] (Y q → ℂ))
        (V : ∀ q, Submodule ℂ (Y q → ℂ)) (θ : ∀ q, ↥(V q) →ₗ[ℂ] (pts J →₀ ℂ))
        (deg : ∀ q, Y q → Z q) (shift : ∀ q, Z q → Y q → Y q),
      let tr := fun q a => ρ q (L q (Multiplicative.ofAdd a))
      let act := fun q p => ρ q (algebraMap (MvPolynomial S ℂ) (R q) p)
      (∀ q, Function.Injective (inc q)) →
      (∀ q a y, deg q (shift q a y) = a + deg q y) →
      (∀ q a f y, Iff (tr q a f y = 0) (f (shift q a y) = 0)) →
      (∀ q, ∀ f ∈ V q, (Function.support f).Finite ∧
        (∀ a, tr q a f ∈ V q) ∧ (∀ p, act q p f ∈ V q) ∧
        (fun y => if deg q y = 0 then f y else 0) ∈ V q) →
      (∀ q, ∃ A : Finset (Y q), ∀ f ∈ V q, ∀ y, deg q y = 0 → f y ≠ 0 → y ∈ A) →
      (∀ q p (f h : ↥(V q)), h.val = act q p f.val →
        θ q h = (MvPolynomial.rename dual p) • θ q f) →
      (Submodule.span ℂ (⋃ q, Set.range (θ q)) = ⊤) →
      (∀ q j f, fixed f → C q (op (place j) f) = act q (MvPolynomial.X j) (C q f)) →
      (∀ f, fixed f →
        (∀ q, ∃ (b : ℕ) (χ : Fin b → (Multiplicative (Z q) →* ℂˣ)),
          ∀ a : Fin b → Z q,
            (List.ofFn (fun i => tr q (a i) -
              (χ i (Multiplicative.ofAdd (a i)) : ℂ) • (1 : Module.End ℂ (Y q → ℂ)))).prod
              (C q f) = 0) → f ∈ B) →
      (∀ p : MvPolynomial I ℂ, (∀ z : pts J →₀ ℂ, p • z = 0) → MvPolynomial.aeval c p = 0) ∧
      ∃ f : A → ℂ, f ≠ 0 ∧ fixed f ∧ f ∈ B ∧ (∀ i, op i f = c i • f) ∧
      let U := cyc f
      U ≤ B ∧
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (π : Representation ℂ A W) (q : U →ₗ[ℂ] W) (v : W),
        Function.Surjective q ∧
        (∀ a (x y : U), y.val = σ a x.val → q y = π a (q x)) ∧
        (∃ x : U, x.val = f ∧ q x = v) ∧ v ≠ 0 ∧
        (∀ x : W, IsLocallyConstant (fun a => π a x)) ∧
        (∀ x : W, x ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a x)) = ⊤) ∧
        (∀ j ∈ J, π j v = v) ∧
        (∀ i, ∑ l, w i l • π (g i l) v = c i • v) ∧
        (∀ K : Subgroup A, IsOpen (K : Set A) → IsCompact (K : Set A) →
          ∃ D : Submodule ℂ W, FiniteDimensional ℂ D ∧
            ∀ x, Iff (x ∈ D) (∀ k ∈ K, π k x = x))
) := by
  classical
  intro X I G _ _ _ _ K U A loc hU hK Γ J σ n g w c pts δ hJ hjc hJK hKJ hσ test p htest hsmall
    V₀ _ _ P H τ v hv hp hi hj hg hw hc a hw1 hrep C ℓ N Ω O _ _ _ e ev pt h mon sectionAt
    hC hJC hclosed hiw htr hrat had D rep hrepD hsum hzero ho hn hne hev B fixed cyc op hsmooth
    _ _ hstable hδ S place dual Q _ r Y R T W _ _ _ _ _ _ _ _ _ _ _ Z inc ρ L C₁ V θ deg shift
    tr act hinc hdeg hshift hV hbound hθ hspan heq hcrit
  let _ : Fact (∀ i, IsOpen (K i : Set (G i))) := ⟨fun i => (hK i).1⟩
  let _ : IsTopologicalGroup A := RestrictedProduct.isTopologicalGroup (R := G) (B := K)
  have hlocal := BridgeV1RestrictedProductCyclicAdmissibility X I G K U hU hK Γ J σ n g w c
    hJ hjc hJK hKJ hσ test p htest hsmall
  obtain ⟨_, hfinite, hauto⟩ := BridgeV1OnePlaceFiniteGenerationAndAutomorphy A I (pts J)
    Γ J (DoubleCoset.mk Γ J) σ B n g w hstable S place dual Q r Y R T W inc ρ L C₁ V θ deg shift hinc hdeg hshift
    hV hbound hθ hspan heq hcrit
  let _ := hfinite
  refine seriesToQuotient A V₀ I P J H τ v n g w c hJ hv hp hi hj hg hw hc a hw1 hrep C Γ ℓ N Ω O
    e ev pt h hC hJC hclosed hiw htr hrat had D rep hrepD hsum hzero (pts J) (DoubleCoset.mk Γ J)
    σ B (fun q => ⟨q.out, DoubleCoset.out_eq' q⟩) ?_ hσ hauto hsmooth ?_ hδ ho hn hne hev
  · intro x y
    rw [DoubleCoset.eq]
    constructor
    · rintro ⟨γ,hγ,j,hj',he⟩
      exact ⟨⟨γ,hγ⟩,⟨j,hj'⟩,he⟩
    · rintro ⟨γ,j,he⟩
      exact ⟨γ.val,γ.property,j.val,j.property,he⟩
  · exact fun f _ hf he => hlocal.2.2 f ⟨hf.1,hf.2,he⟩
#print axioms restrictedProductTransfer
end V1Assembly
