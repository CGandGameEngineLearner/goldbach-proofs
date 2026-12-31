import Conjectures.LanglandsBridges.Assembly.IntegralOrbit
namespace V1Assembly

set_option maxHeartbeats 4500000
set_option maxRecDepth 6000

/-- Geometric data at a single level, independent of the ambient polynomial module. -/
def IntegralInput (G : Type) [Group G] [TopologicalSpace G] (Γ J : Subgroup G)
    (σ : Representation ℂ G (G → ℂ)) (Aut : Submodule ℂ (G → ℂ))
    (S : Type) (ns : S → ℕ) (gs : ∀ j, Fin (ns j) → G) (rev : S → S) : Prop := by
  classical
  exact
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : OrderTop Q) (_ : Finite Q) (H : Q → Subgroup G) (r : Q → ℕ),
      H ⊤ = Γ ∧
      let Z := fun q : Q => Fin (r q) → ℤ
      let Y := fun q => DoubleCoset.Quotient (H q : Set G) (J : Set G)
      let cl := fun q => DoubleCoset.mk (H q) J
      ∃ (D : Q → Q → Type) (_ : ∀ p q, TopologicalSpace (D p q))
        (_ : ∀ p q, CompactSpace (D p q)) (_ : ∀ p q, MeasurableSpace (D p q))
        (_ : ∀ p q, BorelSpace (D p q)) (_ : ∀ p q, SecondCountableTopology (D p q))
        (μ : ∀ p q, MeasureTheory.Measure (D p q))
        (_ : ∀ p q, MeasureTheory.IsProbabilityMeasure (μ p q))
        (u : ∀ p q, D p q → G) (deg : ∀ q, Y q → Z q),
      (∀ p q, p ≤ q → Continuous (u p q)) ∧
      (∀ q t, u q q t ∈ H q) ∧
      (∀ p q, p ≤ q → ∀ γ ∈ H p, ∃ k : D p q → D p q,
        MeasureTheory.MeasurePreserving k (μ p q) (μ p q) ∧
        ∀ t, u p q t * γ * (u p q (k t))⁻¹ ∈ H q) ∧
      (∀ p q, p < q → ∃ k : D p q × D q ⊤ → D p ⊤,
        MeasureTheory.MeasurePreserving k ((μ p q).prod (μ q ⊤)) (μ p ⊤) ∧
        ∀ t s, u q ⊤ s * u p q t * (u p ⊤ (k (t,s)))⁻¹ ∈ H ⊤) ∧
      (∀ p q, p < q → ∀ t a, deg q (cl q (u p q t * a)) = deg q (cl q a)) ∧
      Function.Involutive rev ∧
      (∀ i, ∀ k ∈ J, ∃ e : Equiv.Perm (Fin (ns i)), ∀ j, (gs i (e j))⁻¹*k*gs i j ∈ J) ∧
      (∀ i, ∃ e : Fin (ns i) ≃ Fin (ns (rev i)), ∀ j, ∃ a : ↥J, ∃ b : ↥J,
        (gs i j)⁻¹ = a.val * gs (rev i) (e j) * b.val) ∧
      ∃ (B : Q → Type) (_ : ∀ q, MeasurableSpace (B q))
        (ν : ∀ q, MeasureTheory.Measure (B q))
        (proj : ∀ q, G → B q) (π : ∀ q, B q → Y q) (right : ∀ q, G → B q → B q),
      let cell := fun q y => {b : B q | π q b = y}
      (∀ q, Function.Surjective (proj q) ∧ ∀ x, π q (proj q x) = cl q x) ∧
      (∀ q a, MeasureTheory.MeasurePreserving (right q a) (ν q) (ν q) ∧
        ∀ x, right q a (proj q x) = proj q (x*a)) ∧
      (∀ q y, MeasurableSet (cell q y) ∧ 0 < ν q (cell q y) ∧ ν q (cell q y) ≠ ⊤) ∧
      let X := Y ⊤
      let fixed := fun f : G → ℂ => (∀ γ ∈ H ⊤, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, σ j f = f
      ∃ (R T W : Q → Type) (_ : ∀ q, CommRing (R q)) (_ : ∀ q, CommRing (T q))
        (_ : ∀ q, Group (W q)) (_ : ∀ q, Finite (W q)) (_ : ∀ q, MulSemiringAction (W q) (T q))
        (_ : ∀ q, Algebra ℂ (R q)) (_ : ∀ q, Algebra (MvPolynomial S ℂ) (R q))
        (_ : ∀ q, IsScalarTower ℂ (MvPolynomial S ℂ) (R q))
        (_ : ∀ q, Algebra (MvPolynomial S ℂ) (T q))
        (_ : ∀ q, SMulCommClass (W q) (MvPolynomial S ℂ) (T q))
        (_ : ∀ q, Algebra.IsInvariant (MvPolynomial S ℂ) (T q) (W q))
        (inc : ∀ q, R q →ₐ[MvPolynomial S ℂ] T q)
        (ρ : ∀ q, R q →ₐ[ℂ] Module.End ℂ (Y q → ℂ))
        (L : ∀ q, Multiplicative (Z q) →* R q)
        (shift : ∀ q, Z q → Y q → Y q),
      let tr := fun q a => ρ q (L q (Multiplicative.ofAdd a))
      let act := fun q p => ρ q (algebraMap (MvPolynomial S ℂ) (R q) p)
      let T₁ := fun q j => act q (MvPolynomial.X j)
      (∀ q, Function.Injective (inc q)) ∧
      (∀ q a y, deg q (shift q a y) = a + deg q y) ∧
      (∀ q a f y, Iff (tr q a f y = 0) (f (shift q a y) = 0)) ∧

      (∀ q j f a, T₁ q j f (cl q a) = ∑ l, f (cl q (a * gs j l))) ∧
      let cusp := fun q (f : Y q → ℂ) => ∀ p, p < q → ∀ a : G,
        (∫ t, f (cl q (u p q t * a)) ∂(μ p q)) = 0
      (∀ q a f, cusp q f → cusp q (tr q a f)) ∧
      (∀ q : Q, ∃ (r : ℕ) (t : (Fin r → ℕ) → G) (p : Fin r → Q)
        (N : Fin r → Subgroup G)
        (F : Type) (_ : NormedField F) (ϖ : F) (m : Fin r → ℕ)
        (w : ∀ i, Fin (m i) → Fin r → ℕ)
        (B : Fin r → Type) (_ : ∀ i, Group (B i)) (_ : ∀ i, TopologicalSpace (B i))
        (_ : ∀ i, IsTopologicalGroup (B i))
        (away : ∀ i, ↥(N i) →* B i) (loc : ∀ i, ↥(N i) → (Fin (m i) → F))
        (conj : ∀ i, (Fin r → ℕ) → ↥(N i) → ↥(N i)),
      (∀ i, p i < q) ∧
      (∀ i b, u (p i) q b ∈ N i) ∧
      ϖ ≠ 0 ∧ ‖ϖ‖ < 1 ∧
      (∀ i a, 0 < w i a i) ∧
      (∀ i, Topology.IsEmbedding (fun x => (loc i x, away i x))) ∧
      (∀ i, loc i 1 = 0) ∧
      (∀ i, Dense (away i '' {x : ↥(N i) | x.val ∈ H q})) ∧
      (∀ i n x, (conj i n x).val = (t n)⁻¹ * x.val * t n ∧
        away i (conj i n x) = away i x ∧
        ∀ a, loc i (conj i n x) a = ϖ ^ (∑ j, w i a j * n j) * loc i x a) ∧
      (∀ z : Z q, ∃ C : Set G, IsCompact C ∧
        ∀ y, deg q y = z → ∃ n, ∃ x ∈ C, y = cl q (t n * x))) ∧
      let C := fun q (f : X → ℂ) (y : Y q) =>
        ∫ t, f (cl ⊤ (u q ⊤ t * y.out)) ∂(μ q ⊤)
      (∀ f, fixed f →
        (∀ q, ∃ (b : ℕ) (χ : Fin b → (Multiplicative (Z q) →* ℂˣ)),
          ∀ a : Fin b → Z q,
            (List.ofFn (fun i => tr q (a i) -
              (χ i (Multiplicative.ofAdd (a i)) : ℂ) • (1 : Module.End ℂ (Y q → ℂ)))).prod
              (C q (fun x : X => f x.out)) = 0) → f ∈ Aut)

theorem finiteFromData (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (Γ J : Subgroup G) (σ : Representation ℂ G (G → ℂ)) (Aut : Submodule ℂ (G → ℂ))
    (S I : Type) (n : I → ℕ) (g : ∀ i, Fin (n i) → G) (place : S → I) (rev : S → S)
    [Module (MvPolynomial I ℂ) (DoubleCoset.Quotient (Γ : Set G) (J : Set G) →₀ ℂ)]
    [IsScalarTower ℂ (MvPolynomial I ℂ) (DoubleCoset.Quotient (Γ : Set G) (J : Set G) →₀ ℂ)]
    (hData : IntegralInput G Γ J σ Aut S (fun j => n (place j)) (fun j => g (place j)) rev)
    (hJ : IsOpen (J : Set G))
    (hσ : ∀ a f x, σ a f x = f (x*a))
    (hδ : ∀ i a, (MvPolynomial.X i : MvPolynomial I ℂ) • Finsupp.single (DoubleCoset.mk Γ J a) (1 : ℂ) =
      ∑ l, Finsupp.single (DoubleCoset.mk Γ J (a * g i l)) (1 : ℂ)) :
      let X := DoubleCoset.Quotient (Γ : Set G) (J : Set G)
      let fixed := fun f : G → ℂ => (∀ γ ∈ Γ, ∀ a, f (γ*a) = f a) ∧ ∀ j ∈ J, σ j f = f
      let op := fun (i : I) (f : G → ℂ) => ∑ l, σ (g i l) f
      Module.Finite (MvPolynomial I ℂ) (X →₀ ℂ) ∧
      (∀ f, fixed f → (∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧ f ∈ D ∧
        ∀ i, ∀ h ∈ D, op i h ∈ D) → f ∈ Aut)
      := by
  classical
  unfold IntegralInput at hData
  obtain ⟨Q, _, _, _, H, r, htop, D, _, _, _, _, _, μ, _, u, deg, hcont, hid, hchange,
    hprod, hdeg, hrev, hperm, hinv, B, _, ν, proj, π, right, hproj, hr, hcell,
    R, T, W, _, _, _, _, _, _, _, _, _, _, _, inc, ρ, L, shift, hinc, hshift, htr, hT,
    hcus, hred, hcrit⟩ := hData
  subst Γ
  have h := integralFiniteGeneration G Q I H J r hJ D μ u deg hcont hid hchange hprod hdeg
    S place rev n g hrev hperm hinv B ν proj π right hproj hr hcell σ Aut hσ
    (by simpa only [one_smul] using hδ) R T W inc ρ L shift hinc hshift htr hT hcus hred hcrit
  simpa only [one_smul] using h.2

#print axioms finiteFromData
end V1Assembly
