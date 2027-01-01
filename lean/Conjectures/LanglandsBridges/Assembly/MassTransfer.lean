import Conjectures.LanglandsBridges.Assembly.OrbitLevelTransfer
import Conjectures.LanglandsBridges.BridgeV1AdelicCosetModuleAndInverseConvolution
open Conjectures.LanglandsBridges
namespace V1Assembly
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
example : (by
  classical
  exact
    ∀ (X I : Type) (G : X → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      (K : ∀ i, Subgroup (G i)) (U : Set X),
      let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
      let loc := fun i => RestrictedProduct.mulSingleMonoidHom K i
      (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →
      ∀ (Γ J : Subgroup A) [DiscreteTopology (↥Γ)] (σ : Representation ℂ A (A → ℂ)),
      let Q := DoubleCoset.Quotient (Γ : Set A) (J : Set A)
      let E := Q →₀ ℂ
      let cl := DoubleCoset.mk Γ J
      let δ := fun a => Finsupp.single (cl a) (1 : ℂ)
      let wt := fun x : Q => Nat.card {γ : ↥Γ // x.out⁻¹ * γ.val * x.out ∈ J}
      let fixed := fun f : A → ℂ => (∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, σ j f = f
      IsCompact (J : Set A) →
      (∀ a ∈ J, ∀ i ∈ U, a i ∈ K i) →
      (∀ i ∈ U, ∀ k ∈ K i, loc i k ∈ J) →
      (∀ a f x, σ a f x = f (x*a)) →
      (∀ i : U, ∃ ι : G i.val → G i.val, Function.Involutive ι ∧
        (∀ x y, ι (x*y) = ι y * ι x) ∧
        ∀ x, ι x ∈ DoubleCoset.doubleCoset x (K i.val) (K i.val)) →
      ∀ (u : I → U) (b : ∀ t, G (u t).val) (n : I → ℕ)
        (p : ∀ t, Fin (n t) → G (u t).val) (rev : I → I),
      let g := fun t j => loc (u t).val (p t j)
      let a := fun t => loc (u t).val (b t)
      let op := fun t (f : A → ℂ) => ∑ j, σ (g t j) f
      (∀ t, (∀ x, Iff (x ∈ DoubleCoset.doubleCoset (b t) (K (u t).val) (K (u t).val))
          (∃ j, (p t j)⁻¹*x ∈ K (u t).val)) ∧
        (∀ j k, (p t j)⁻¹*p t k ∈ K (u t).val → j = k)) →
      (∀ t, a (rev t) = (a t)⁻¹) →
      (∀ t, (∀ x, Iff (x ∈ DoubleCoset.doubleCoset (a t) J J) (∃ j, (g t j)⁻¹*x ∈ J)) ∧
        (∀ j k, (g t j)⁻¹*g t k ∈ J → j = k) ∧
        ∀ y ∈ J, ∃ e : Equiv.Perm (Fin (n t)), ∀ j, (g t (e j))⁻¹*y*g t j ∈ J) ∧
      (∀ i f, fixed f → fixed (op i f)) ∧
      (∀ i j f, fixed f → op i (op j f) = op j (op i f)) ∧
      (∀ x, 0 < wt x) ∧
      ∃ (_ : Module (MvPolynomial I ℂ) E) (_ : IsScalarTower ℂ (MvPolynomial I ℂ) E)
        (μ : E ≃ₗ[ℂ] E),
        (∀ i x, (MvPolynomial.X i : MvPolynomial I ℂ) • δ x =
          ∑ j, δ (x * g i j)) ∧
        (∀ f x, μ f x = f x / (wt x : ℂ)) ∧
        (∀ i (f : E), ∃ h : E,
          (∀ x, h (cl x) = ∑ j, f (cl (x * g (rev i) j))) ∧
          (MvPolynomial.X i : MvPolynomial I ℂ) • μ f = μ h) ∧
        (∀ i (f : A → ℂ), fixed f → ∀ z : E,
          Finsupp.linearCombination ℂ (fun x : Q => f x.out)
            ((MvPolynomial.X i : MvPolynomial I ℂ) • z) =
          Finsupp.linearCombination ℂ (fun x : Q => op i f x.out) z)) := BridgeV1AdelicCosetModuleAndInverseConvolution
#print axioms BridgeV1AdelicCosetModuleAndInverseConvolution

theorem finiteOfConvolution {S Y A : Type} (cl : A → Y) (onto : Function.Surjective cl)
    (n : S → ℕ) (p : ∀ s, A → Fin (n s) → A)
    [Module (MvPolynomial S ℂ) (Y →₀ ℂ)] [IsScalarTower ℂ (MvPolynomial S ℂ) (Y →₀ ℂ)]
    (μ : (Y →₀ ℂ) ≃ₗ[ℂ] (Y →₀ ℂ)) (rev : S → S) (hinv : Function.Involutive rev)
    (hμ : ∀ s f, ∃ g : Y →₀ ℂ, (∀ x, g (cl x) = ∑ j, f (cl (p (rev s) x j))) ∧
      (MvPolynomial.X s : MvPolynomial S ℂ) • μ f = μ g)
    (h : ∃ B : Finset (Y →₀ ℂ), ∀ D : Submodule ℂ (Y →₀ ℂ), (∀ f ∈ B, f ∈ D) →
      (∀ s f g, f ∈ D → (∀ x, g (cl x) = ∑ j, f (cl (p s x j))) → g ∈ D) → D = ⊤) :
    Module.Finite (MvPolynomial S ℂ) (Y →₀ ℂ) := by
  classical
  obtain ⟨B, gen⟩ := h
  let M := Submodule.span (MvPolynomial S ℂ) (↑(B.image μ) : Set (Y →₀ ℂ))
  let D := (M.restrictScalars ℂ).comap μ.toLinearMap
  have hD : D = ⊤ := by
    apply gen
    · intro f hf
      exact show μ f ∈ M from Submodule.subset_span (Finset.mem_image.mpr ⟨f,hf,rfl⟩)
    · intro s f g hf hg
      obtain ⟨w, hw, eq⟩ := hμ (rev s) f
      rw [hinv s] at hw
      have ew : w = g := by
        ext y
        obtain ⟨x,rfl⟩ := onto y
        exact (hw x).trans (hg x).symm
      change μ g ∈ M
      rw [← ew, ← eq]
      exact M.smul_mem _ (show μ f ∈ M from hf)
  refine ⟨B.image μ, ?_⟩
  apply top_unique
  intro z _
  obtain ⟨x,rfl⟩ := μ.surjective z
  exact show x ∈ D from hD.symm ▸ (show x ∈ (⊤ : Submodule ℂ (Y →₀ ℂ)) from trivial)

#print axioms finiteOfConvolution

theorem adelicMassTransfer : (by
  classical
  exact
    ∀ (X : Type) (G : X → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      (K : ∀ i, Subgroup (G i)) (U : Set X),
      let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
      let loc := fun i => RestrictedProduct.mulSingleMonoidHom K i
      ∀ U₀ : Set X, U₀.Infinite → ∀ incl : U₀ ⊆ U,
      (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →

      let lift := fun i : U₀ => (⟨i.val, incl i.property⟩ : U)
      let I := Σ i : U, G i.val
      ∀ (Γ J : Subgroup A) [DiscreteTopology (↥Γ)] (σ : Representation ℂ A (A → ℂ))
        (n : I → ℕ) (p : ∀ (i : U) (h : G i.val), Fin (n ⟨i,h⟩) → G i.val) (c : I → ℂ),
      let g := fun (t : I) (j : Fin (n t)) => loc t.1.val (p t.1 t.2 j)
      let w := fun (t : I) (_ : Fin (n t)) => (1 : ℂ)
      let rev := fun t : I => (⟨t.1,t.2⁻¹⟩ : I)
      let pts := fun L : Subgroup A => DoubleCoset.Quotient (Γ : Set A) (L : Set A)
      let δ := fun (L : Subgroup A) (a : A) => Finsupp.single (DoubleCoset.mk Γ L a) (1 : ℂ)
      IsOpen (J : Set A) → IsCompact (J : Set A) →
      (∀ a ∈ J, ∀ i ∈ U, a i ∈ K i) →
      (∀ i ∈ U, ∀ k ∈ K i, loc i k ∈ J) →
      (∀ a f x, σ a f x = f (x*a)) →

      (∀ i : U, ∃ ι : G i.val → G i.val, Function.Involutive ι ∧
        (∀ x y, ι (x*y) = ι y * ι x) ∧
        ∀ x, ι x ∈ DoubleCoset.doubleCoset x (K i.val) (K i.val)) →
      (∀ i h, (∀ x, Iff (x ∈ DoubleCoset.doubleCoset h (K i.val) (K i.val))
          (∃ j, (p i h j)⁻¹*x ∈ K i.val)) ∧
        (∀ j k, (p i h j)⁻¹*p i h k ∈ K i.val → j = k)) →
      (∀ (L : Subgroup A), L ≤ J → IsOpen (L : Set A) →
        ∀ i : U₀, (∀ k ∈ K i.val, loc i.val k ∈ L) →

        ∃ F : Finset (pts L →₀ ℂ), ∀ D : Submodule ℂ (pts L →₀ ℂ), (∀ f ∈ F, f ∈ D) →
          (∀ h f z, f ∈ D → (∀ x, z (DoubleCoset.mk Γ L x) =
            ∑ j, f (DoubleCoset.mk Γ L (x * loc i.val (p (lift i) h j)))) → z ∈ D) → D = ⊤) →
      let fixed := fun f : A → ℂ => (∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, σ j f = f
      let op := fun (i : I) (f : A → ℂ) => ∑ l, σ (g i l) f
      ∃ (_ : Module (MvPolynomial I ℂ) (pts J →₀ ℂ))
        (_ : IsScalarTower ℂ (MvPolynomial I ℂ) (pts J →₀ ℂ))
        (μ : (pts J →₀ ℂ) ≃ₗ[ℂ] (pts J →₀ ℂ)),
      (∀ f x, μ f x = f x / (Nat.card {γ : ↥Γ // x.out⁻¹ * γ.val * x.out ∈ J} : ℂ)) ∧
      (∀ i (f : pts J →₀ ℂ), ∃ z : pts J →₀ ℂ,
        (∀ x, z (DoubleCoset.mk Γ J x) = ∑ j, f (DoubleCoset.mk Γ J (x * g (rev i) j))) ∧
        (MvPolynomial.X i : MvPolynomial I ℂ) • μ f = μ z) ∧
      (∀ i f, fixed f → fixed (op i f)) ∧
      (∀ i a, (MvPolynomial.X i : MvPolynomial I ℂ) • δ J a = ∑ l, δ J (a * g i l)) ∧
      (∀ i f, fixed f → ∀ z : pts J →₀ ℂ,
        Finsupp.linearCombination ℂ (fun x : pts J => f x.out)
          ((MvPolynomial.X i : MvPolynomial I ℂ) • z) =
        Finsupp.linearCombination ℂ (fun x : pts J => op i f x.out) z) ∧
      (∀ i j f, fixed f → op i (op j f) = op j (op i f)) ∧
      ∀ (V₀ : Type) [AddCommGroup V₀] [Module ℂ V₀] (P : Subgroup A)
        (τ : Representation ℂ (↥P) V₀) (v : V₀),
      v ≠ 0 → (∀ p : ↥P, p.val ∈ J → τ p v = v) →

      (∀ (i : U) (x : G i.val), ∃ y : G i.val, loc i.val y ∈ P ∧ y⁻¹*x ∈ K i.val) →
      (∀ i : I, ∃ r : Fin (n i) → ↥P, (∀ l, (r l).val⁻¹ * g i l ∈ J) ∧
        ∑ l, τ (r l) v = c i • v) →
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
      let cyc := fun f : A → ℂ => Submodule.span ℂ (Set.range (fun a => σ a f))
      (∀ f ∈ B, (∀ a, σ a f ∈ B) ∧ IsLocallyConstant (fun a => σ a f)) →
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
  intro X G _ _ _ _ K U A loc U₀ hU incl hK lift I Γ J _ σ n p c g w rev pts δ hJ hjc hJK hKJ hσ anti reps hgen fixed op
  let _ : Fact (∀ i, IsOpen (K i : Set (G i))) := ⟨fun i => (hK i).1⟩
  let _ : IsTopologicalGroup A := RestrictedProduct.isTopologicalGroup (R := G) (B := K)
  obtain ⟨cosets, stable, commute, _, M, tower, μ₀, law, hwt, hrev, pair⟩ :=
    BridgeV1AdelicCosetModuleAndInverseConvolution X I G K U hK Γ J σ hjc hJK hKJ hσ anti
      (fun t => t.1) (fun t => t.2) n (fun t => p t.1 t.2) rev (fun t => reps t.1 t.2)
      (fun t => map_inv (loc t.1.val) t.2)
  refine ⟨M, tower, μ₀, hwt, hrev, stable, law, pair, commute, ?_⟩
  intro V₀ _ _ P τ v hv hp hlocal hscalar C ℓ N Ω O _ _ _ e ev pt h mon sectionAt hC hJC hclosed hiw htr
    hrat had D rep hrepD hsum hzero ho hn hne hev B cyc hsmooth S place dual Q _ r Y R T W _ _ _ _ _ _ _ _ _ _ _
    Z inc ρ L C₁ V θ deg shift tr act hinc hdeg hshift hV hbound hθ hspan heq hcrit
  let a : I → A := fun t => loc t.1.val t.2
  let H : I → Subgroup A := fun i => (loc i.1.val).range
  have hi : ∀ i, ∀ x ∈ H i, ∃ y : ↥P, ∃ j : ↥J, x = y.val * j.val := by
    rintro i _ ⟨x,rfl⟩
    obtain ⟨y,hy,hx⟩ := hlocal i.1 x
    refine ⟨⟨_,hy⟩,⟨_,hKJ _ i.1.property _ hx⟩,?_⟩
    change loc i.1.val x = loc i.1.val y * loc i.1.val (y⁻¹*x)
    rw [← map_mul, mul_inv_cancel_left]
  have hj : ∀ i, ∀ j ∈ J, ∀ x ∈ H i, j*x*j⁻¹ ∈ H i := by
    rintro i j _ _ ⟨x,rfl⟩
    refine ⟨j i.1.val * x * (j i.1.val)⁻¹, ?_⟩
    refine RestrictedProduct.ext _ _ fun k => ?_
    change Pi.mulSingle i.1.val _ k = j k * Pi.mulSingle i.1.val x k * (j k)⁻¹
    by_cases hk : k = i.1.val
    · subst k; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne hk, Pi.mulSingle_eq_of_ne hk, mul_one, mul_inv_cancel]
  have hg : ∀ i l, g i l ∈ H i := fun i l => ⟨p i.1 i.2 l,rfl⟩
  have hc : ∀ i, ∀ r : Fin (n i) → ↥P, (∀ l, (r l).val⁻¹ * g i l ∈ J) →
        ∑ l, w i l • τ (r l) v = c i • v := by
    intro i r hr
    obtain ⟨s,hs,he⟩ := hscalar i
    rw [← he]
    apply Finset.sum_congr rfl
    intro l _
    have hmul : ((r l)⁻¹ * s l).val ∈ J := by
      simpa [mul_assoc] using J.mul_mem (hr l) (J.inv_mem (hs l))
    have hact := congrArg (τ (r l)) (hp _ hmul)
    simp only [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left] at hact
    exact (one_smul ℂ _).trans hact.symm
  have small :
      (∀ (L : Subgroup A), L ≤ J → IsOpen (L : Set A) →
        ∀ i : U₀, (∀ k ∈ K i.val, loc i.val k ∈ L) →
        ∃ (_ : Module (MvPolynomial (G i.val) ℂ) (pts L →₀ ℂ))
          (_ : IsScalarTower ℂ (MvPolynomial (G i.val) ℂ) (pts L →₀ ℂ)),
          Module.Finite (MvPolynomial (G i.val) ℂ) (pts L →₀ ℂ) ∧
          ∀ h a, (MvPolynomial.X h : MvPolynomial (G i.val) ℂ) • δ L a =
            ∑ j, δ L (a * loc i.val (p (lift i) h j))) := by
    intro L' hsub hlo i hfull
    let u : G i.val → ↥({i.val} : Set X) := fun _ => ⟨i.val,rfl⟩
    have ha : ∀ j : ↥({i.val} : Set X), ∃ ι : G j.val → G j.val, Function.Involutive ι ∧
        (∀ x y, ι (x*y) = ι y * ι x) ∧
        ∀ x, ι x ∈ DoubleCoset.doubleCoset x (K j.val) (K j.val) := by
      rintro ⟨j,hj'⟩
      change j = i.val at hj'
      subst j
      exact anti (lift i)
    have hclosedL : IsClosed (L' : Set A) := Subgroup.isClosed_of_isOpen L' hlo
    obtain ⟨_, _, _, _, m, st, μ, hmass, _, hμ, _⟩ :=
      BridgeV1AdelicCosetModuleAndInverseConvolution X (G i.val) G K {i.val} hK Γ L' σ
        (hjc.of_isClosed_subset hclosedL (show (L' : Set A) ⊆ J from hsub))
        (by intro x hx j hj'; obtain rfl : j = i.val := hj'; exact hJK x (hsub hx) _ (incl i.property))
        (by intro j hj'; obtain rfl : j = i.val := hj'; exact hfull)
        hσ ha u (fun x => x) (fun x => n ⟨lift i,x⟩) (p (lift i)) Inv.inv (reps (lift i))
        (fun x => map_inv (loc i.val) x)
    refine ⟨m, st, ?_, hmass⟩
    exact finiteOfConvolution (DoubleCoset.mk Γ L') (fun q => ⟨q.out, DoubleCoset.out_eq' q⟩)
      (fun x => n ⟨lift i,x⟩) (fun x y j => y * loc i.val (p (lift i) x j)) μ Inv.inv inv_inv hμ
      (hgen L' hsub hlo i hfull)
  have trf := restrictedProductTransfer X I G K U₀ hU hK Γ J σ n g w c hJ hjc
    (fun x hx i hi => hJK x hx i (incl hi)) (fun i hi => hKJ i (incl hi)) hσ
    (fun i h => ⟨lift i,h⟩) (fun i => p (lift i))
    (fun i h => ⟨(reps (lift i) h).1, (reps (lift i) h).2, fun _ => ⟨rfl, rfl⟩⟩)
    small V₀ P H τ v hv hp hi hj hg
    (fun i j hj => by
      obtain ⟨s,hs⟩ := (cosets i).2.2 j hj
      exact ⟨s,fun l => ⟨rfl, hs l⟩⟩)
    hc a (fun _ _ => rfl) (fun i => ⟨(cosets i).1,(cosets i).2.1⟩)
    C ℓ N Ω O e ev pt h hC hJC hclosed hiw htr hrat had D rep hrepD hsum hzero ho hn hne hev B hsmooth
    (by simpa only [w,one_smul] using stable)
    (by simpa only [w,one_smul] using law)
    S place dual Q r Y R T W inc ρ L C₁ V θ deg shift hinc hdeg hshift hV hbound hθ hspan
    (by simpa only [w,one_smul] using heq) hcrit
  simpa only [w,one_smul,op] using trf
#print axioms adelicMassTransfer
end V1Assembly
