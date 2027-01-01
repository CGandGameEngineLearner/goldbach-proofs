import Conjectures.LanglandsBridges.BridgeV1OnePlaceFiniteGenerationAndAutomorphy
import Conjectures.LanglandsBridges.BridgeV1ConstantTermTransposeSpanning

open Conjectures.LanglandsBridges
namespace V1Assembly
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
example : (by
  classical
  exact
    ∀ (G I X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (Γ J : Subgroup G) (_cl : G → X)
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
        ∀ i, ∀ h ∈ D, op i h ∈ D) → f ∈ B)) := Conjectures.LanglandsBridges.BridgeV1OnePlaceFiniteGenerationAndAutomorphy
#print axioms Conjectures.LanglandsBridges.BridgeV1OnePlaceFiniteGenerationAndAutomorphy
example : (by
  classical
  exact
    ∀ (X I S Q : Type) [PartialOrder Q] [OrderTop Q] [Finite Q] (Y Z : Q → Type)
      [∀ q, Zero (Z q)] (deg : ∀ q, Y q → Z q)
      [Module (MvPolynomial I ℂ) (X →₀ ℂ)] [IsScalarTower ℂ (MvPolynomial I ℂ) (X →₀ ℂ)]
      (place : S → I) (rev : S → S) (op : I → Module.End ℂ (X → ℂ))
      (act : ∀ q, MvPolynomial S ℂ →ₐ[ℂ] Module.End ℂ (Y q → ℂ))
      (row : ∀ q, Y q → (X →₀ ℂ))
      (step : ∀ p q, p < q → Y p → (Y q →₀ ℂ))
      (mass : ∀ q, Y q → ℝ) (ker : ∀ q, S → Y q → (Y q →₀ ℂ)),
      let pair := fun (f : X → ℂ) (z : X →₀ ℂ) => Finsupp.linearCombination ℂ f z
      let C := fun q (f : X → ℂ) (y : Y q) => pair f (row q y)
      let D := fun p q (h : p < q) (f : Y q → ℂ) (x : Y p) =>
        Finsupp.linearCombination ℂ f (step p q h x)
      let cusp := fun q f => ∀ p (h : p < q), D p q h f = 0
      let T := fun q j => act q (MvPolynomial.X j)
      Function.Involutive rev →
      (∀ i f z, pair f ((MvPolynomial.X i : MvPolynomial I ℂ) • z) = pair (op i f) z) →
      (∀ x : X, ∃ y : Y ⊤, row ⊤ y = Finsupp.single x 1) →
      (∀ p q h f, D p q h (C q f) = C p f) →
      (∀ p q h x y, step p q h x y ≠ 0 →
        (∀ z, step p q h x z ≠ 0 → deg q y = deg q z) ∧ star (step p q h x y) = step p q h x y) →
      (∀ q a, ∃ s : Finset (Y q), ∀ f, cusp q f → ∀ y, deg q y = a → f y ≠ 0 → y ∈ s) →
      (∀ q y, 0 < mass q y) →
      (∀ q j f y, T q j f y = Finsupp.linearCombination ℂ f (ker q j y)) →
      (∀ q j x y, (mass q x : ℂ) * ker q j x y = (mass q y : ℂ) * ker q (rev j) y x) →
      (∀ q j f, C q (op (place j) f) = T q j (C q f)) →
      (∀ p q h j f, D p q h (T q j f) = T p j (D p q h f)) →
      ∃ (V : ∀ q, Submodule ℂ (Y q → ℂ)) (θ : ∀ q, ↥(V q) →ₗ[ℂ] (X →₀ ℂ)),
        (∀ q f, Iff (f ∈ V q) (cusp q f ∧ (Function.support f).Finite)) ∧
        (∀ q, ∀ f ∈ V q, (∀ p, act q p f ∈ V q) ∧
          ∀ a, (fun y => if deg q y = a then f y else 0) ∈ V q) ∧
        (∀ q, ∃ A : Finset (Y q), ∀ f ∈ V q, ∀ y, deg q y = 0 → f y ≠ 0 → y ∈ A) ∧
        (∀ q (f : ↥(V q)) (s : Finset (Y q)), Function.support f.val ⊆ (s : Set (Y q)) →
          θ q f = ∑ y ∈ s, ((mass q y : ℂ) * f.val y) • row q y) ∧
        (∀ q p (f g : ↥(V q)), g.val = act q p f.val →
          θ q g = (MvPolynomial.rename (fun j => place (rev j)) p) • θ q f) ∧
        (∀ f : X → ℂ, f ≠ 0 → ∃ (q : Q) (a : Z q) (v : ↥(V q)),
          (∀ y, v.val y = if deg q y = a then star (C q f y) else 0) ∧
          0 < (pair f (θ q v)).re) ∧
        Submodule.span ℂ (⋃ q, Set.range (θ q)) = ⊤) := Conjectures.LanglandsBridges.BridgeV1ConstantTermTransposeSpanning
#print axioms Conjectures.LanglandsBridges.BridgeV1ConstantTermTransposeSpanning
theorem constantTermFiniteGeneration : (by
  classical
  exact
    ∀ (G I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (Γ J : Subgroup G),
      let X := DoubleCoset.Quotient (Γ : Set G) (J : Set G)
      let cl := DoubleCoset.mk Γ J
      let δ := fun a => Finsupp.single (cl a) (1 : ℂ)
      ∀ (σ : Representation ℂ G (G → ℂ)) (B : Submodule ℂ (G → ℂ))
      (n : I → ℕ) (g : ∀ i, Fin (n i) → G) (w : ∀ i, Fin (n i) → ℂ),
      let fixed := fun f : G → ℂ => (∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, σ j f = f
      let op := fun (i : I) (f : G → ℂ) => ∑ l, w i l • σ (g i l) f
      ∀ [Module (MvPolynomial I ℂ) (X →₀ ℂ)] [IsScalarTower ℂ (MvPolynomial I ℂ) (X →₀ ℂ)],

      (∀ a f x, σ a f x = f (x*a)) →
      (∀ i a, (MvPolynomial.X i : MvPolynomial I ℂ) • δ a =
        ∑ l, w i l • δ (a * g i l)) →
      let opX := fun i (f : X → ℂ) (x : X) => ∑ l, w i l * f (cl (x.out * g i l))
      ∀ (S : Type) (place : S → I) (rev : S → S) (Q : Type) [PartialOrder Q] [OrderTop Q] [Finite Q] (r : Q → ℕ)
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
        (deg : ∀ q, Y q → Z q) (shift : ∀ q, Z q → Y q → Y q)
      (row : ∀ q, Y q → (X →₀ ℂ))
      (step : ∀ p q, p < q → Y p → (Y q →₀ ℂ))
      (mass : ∀ q, Y q → ℝ) (ker : ∀ q, S → Y q → (Y q →₀ ℂ)),
      let tr := fun q a => ρ q (L q (Multiplicative.ofAdd a))
      let pair := fun (f : X → ℂ) (z : X →₀ ℂ) => Finsupp.linearCombination ℂ f z
      let C := fun q (f : X → ℂ) (y : Y q) => pair f (row q y)
      let D := fun p q (h : p < q) (f : Y q → ℂ) (x : Y p) =>
        Finsupp.linearCombination ℂ f (step p q h x)
      let cusp := fun q f => ∀ p (h : p < q), D p q h f = 0

      let act := fun q p => ρ q (algebraMap (MvPolynomial S ℂ) (R q) p)
      let T₁ := fun q j => act q (MvPolynomial.X j)
      (∀ q, Function.Injective (inc q)) →
      (∀ q a y, deg q (shift q a y) = a + deg q y) →
      (∀ q a f y, Iff (tr q a f y = 0) (f (shift q a y) = 0)) →

      (∀ q a f, cusp q f → cusp q (tr q a f)) →
      Function.Involutive rev →
      (∀ x : X, ∃ y : Y ⊤, row ⊤ y = Finsupp.single x 1) →
      (∀ p q h f, D p q h (C q f) = C p f) →
      (∀ p q h x y, step p q h x y ≠ 0 →
        (∀ z, step p q h x z ≠ 0 → deg q y = deg q z) ∧ star (step p q h x y) = step p q h x y) →
      (∀ q a, ∃ s : Finset (Y q), ∀ f, cusp q f → ∀ y, deg q y = a → f y ≠ 0 → y ∈ s) →
      (∀ q y, 0 < mass q y) →
      (∀ q j f y, T₁ q j f y = Finsupp.linearCombination ℂ f (ker q j y)) →
      (∀ q j x y, (mass q x : ℂ) * ker q j x y = (mass q y : ℂ) * ker q (rev j) y x) →
      (∀ q j f, C q (opX (place j) f) = T₁ q j (C q f)) →
      (∀ p q h j f, D p q h (T₁ q j f) = T₁ p j (D p q h f)) →
      (∀ f, fixed f →
        (∀ q, ∃ (b : ℕ) (χ : Fin b → (Multiplicative (Z q) →* ℂˣ)),
          ∀ a : Fin b → Z q,
            (List.ofFn (fun i => tr q (a i) -
              (χ i (Multiplicative.ofAdd (a i)) : ℂ) • (1 : Module.End ℂ (Y q → ℂ)))).prod
              (C q (fun x : X => f x.out)) = 0) → f ∈ B) →
      (∃ A : Finset (X →₀ ℂ), ∀ z : X →₀ ℂ, ∃ p : (X →₀ ℂ) → MvPolynomial S ℂ,
        z = ∑ a ∈ A, (MvPolynomial.rename (fun j => place (rev j)) (p a)) • a) ∧
      Module.Finite (MvPolynomial I ℂ) (X →₀ ℂ) ∧
      (∀ f, fixed f → (∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧ f ∈ D ∧
        ∀ i, ∀ h ∈ D, op i h ∈ D) → f ∈ B)
) := by
  classical
  intro G I _ _ _ _ Γ J X cl δ σ B n g w fixed op _ _ hσ hδ opX S place rev Q _ _ _ r Y R T W
    _ _ _ _ _ _ _ _ _ _ _ Z inc ρ L deg shift row step mass ker tr pair C D cusp act T₁
    hinc hdeg hshift hcus hrev htop htrans hstep hbound hpos hker hbal hCop hDop hcrit
  let OX : I → Module.End ℂ (X → ℂ) := fun i =>
    { toFun := opX i
      map_add' := by intro f g; funext x; simp [opX, mul_add, Finset.sum_add_distrib]
      map_smul' := by intro a f; funext x; simp [opX, Finset.mul_sum, mul_left_comm] }
  let A : ∀ q, MvPolynomial S ℂ →ₐ[ℂ] Module.End ℂ (Y q → ℂ) :=
    fun q => (ρ q).comp (IsScalarTower.toAlgHom ℂ (MvPolynomial S ℂ) (R q))
  have point (i : I) (f : X → ℂ) (a : G) :
      pair f ((MvPolynomial.X i : MvPolynomial I ℂ) • δ a) =
        ∑ l, w i l * f (cl (a * g i l)) := by
    rw [hδ]
    simp [pair, δ, map_sum, Finsupp.linearCombination_single, smul_eq_mul]
  have hpair (i : I) (f : X → ℂ) (z : X →₀ ℂ) :
      pair f ((MvPolynomial.X i : MvPolynomial I ℂ) • z) = pair (OX i f) z := by
    induction z using Finsupp.induction_linear with
    | zero => simp [pair]
    | add x y hx hy =>
      simp only [pair, smul_add, map_add] at *
      rw [hx, hy]
    | single x a =>
      have he : Finsupp.single x a = a • δ x.out := by
        simp [δ, cl, DoubleCoset.out_eq', Finsupp.smul_single]
      rw [he, smul_comm]
      simp only [pair, map_smul]
      congr 1
      refine (point i f x.out).trans ?_
      have hclass : cl x.out = x := DoubleCoset.out_eq' x
      simp only [δ, hclass, Finsupp.linearCombination_single, one_smul]
      rfl
  have hinv (f : G → ℂ) (hf : fixed f) (a : G) : f (cl a).out = f a := by
    obtain ⟨γ,hγ,j,hj,he⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' (cl a)).symm
    rw [he, ← hσ j f (γ*a), hf.2 j hj, hf.1 γ hγ]
  have hdown (f : G → ℂ) (hf : fixed f) (i : I) (a : G) :
      op i f a = OX i (fun x => f x.out) (cl a) := by
    let f₀ := fun x : X => f x.out
    have he := hpair i f₀ (δ a)
    rw [point] at he
    simp [pair, δ, Finsupp.linearCombination_single, f₀, hinv f hf] at he
    simpa [op, Finset.sum_apply, hσ] using he
  have hstable (i : I) (f : G → ℂ) (hf : fixed f) : fixed (op i f) := by
    constructor
    · intro γ hγ a
      rw [hdown f hf, hdown f hf]
      have hc : cl a = cl (γ*a) := DoubleCoset.eq.mpr ⟨γ,hγ,1,J.one_mem,by simp⟩
      rw [hc]
    · intro j hj
      funext a
      rw [hσ, hdown f hf, hdown f hf]
      have hc : cl a = cl (a*j) := DoubleCoset.eq.mpr ⟨1,Γ.one_mem,j,hj,by simp⟩
      rw [hc]
  obtain ⟨V, θ, hmem, hact, hzero, _, heq, _, hspan⟩ :=
    BridgeV1ConstantTermTransposeSpanning X I S Q Y Z deg place rev OX A row step mass ker
      hrev hpair htop htrans hstep hbound hpos hker hbal hCop hDop
  let C₀ : ∀ q, (G → ℂ) →ₗ[ℂ] (Y q → ℂ) := fun q =>
    { toFun := fun f => C q (fun x : X => f x.out)
      map_add' := by
        intro f h; funext y
        simp [C, pair, Finsupp.linearCombination_apply, Finsupp.sum, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a f; funext y
        simp [C, pair, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm] }
  refine BridgeV1OnePlaceFiniteGenerationAndAutomorphy G I X Γ J cl σ B n g w hstable S place
    (fun j => place (rev j)) Q r Y R T W inc ρ L C₀ V θ deg shift hinc hdeg hshift ?_
    hzero heq hspan ?_ hcrit
  · intro q f hf
    obtain ⟨hcf, hsf⟩ := (hmem q f).mp hf
    refine ⟨hsf, ?_, (hact q f hf).1, ?_⟩
    case refine_2 =>
      convert (hact q f hf).2 0 using 1
      funext y
      by_cases hy : deg q y = 0 <;> simp [hy]
    intro a
    have hct := hcus q a f hcf
    refine (hmem q _).mpr ⟨hct, ?_⟩
    choose supp hs using hbound q
    have hfin := (hsf.image (fun y => deg q y - a)).biUnion
      (fun z _ => (supp z).finite_toSet)
    refine hfin.subset ?_
    intro y hy
    have ht : tr q a f y ≠ 0 := hy
    have hh : f (shift q a y) ≠ 0 := mt (hshift q a f y).mpr ht
    refine Set.mem_iUnion₂.mpr ⟨deg q y, ?_, hs _ _ hct y rfl ht⟩
    exact ⟨shift q a y, hh, by simp [hdeg]⟩
  · intro q j f hf
    change C q (fun x : X => op (place j) f x.out) = T₁ q j (C q (fun x => f x.out))
    rw [← hCop]
    congr 1
    funext x
    rw [hdown f hf]
    simp [cl, DoubleCoset.out_eq', OX]
#print axioms constantTermFiniteGeneration
end V1Assembly
