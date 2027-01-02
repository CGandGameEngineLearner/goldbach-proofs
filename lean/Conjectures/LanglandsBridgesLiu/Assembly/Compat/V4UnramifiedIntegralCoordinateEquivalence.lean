-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedIntegralCoordinateEquivalence.
-- Source revision 578e535535c53c13b13acd41c6a8bd1bfa124c2b, original SHA256 79e0571f423cfe808d079eccb68600f1bbb418c87a18bc57f2511536c6666fd2.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4IntegralAutomorphismInnerNormalization

theorem Conjectures.LanglandsBridges.V4UnramifiedIntegralCoordinateEquivalence : (by
  classical
  exact
    ∀ (p n : ℕ) [Fact p.Prime] (F : Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let I := Fin n
    let M := fun R : Type => Matrix I I R
    let Z := fun m : ℕ => Bool × Fin m × Fin m
    let pt := fun {R : Type} [Field R] {m : ℕ} (x : (Matrix (Fin m) (Fin m) R)ˣ) (i : Z m) =>
      if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
    ∀ (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
      (V : ValuationSubring B) (S : Set (MvPolynomial (Z n) ℤ))
      (G : Subgroup (M B)ˣ) (σ : Γ →* Equiv.Perm I),
    let E := V.valuation.Completion
    let OE := (Valued.v (R := E)).valuationSubring
    let inc := fun x : B => (↑(WithVal.toVal V.valuation x) : E)
    let D := Subfield.closure (closure (Set.range fun x : F => inc (algebraMap F B x)))
    let O := OE.comap D.subtype
    let κ := IsLocalRing.ResidueField O
    let k := AlgebraicClosure κ
    let red := (algebraMap κ k).comp (IsLocalRing.residue O)
    let eqs := fun {R : Type} [Field R] (g : (M R)ˣ) =>
      ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom R) (pt g) f = 0
    let van := fun f : MvPolynomial (Z n) B => ∀ g ∈ G, MvPolynomial.eval (pt g) f = 0
    let desc := fun a : M B => (∀ i j, IsSeparable F (a i j)) ∧
      ∀ g : Γ, ∀ i j, a (σ g i) (σ g j) = g (a i j)
    let loc := closure {a : M E | ∃ b, desc b ∧ ∀ i j, a i j = inc (b i j)}
    0 < n → V.comap (algebraMap F B) = v.val →
    (∀ x, x ∈ G ↔ eqs x) →
    (∀ f h, van (f*h) → van f ∨ van h) →
    (∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val - 1)^n = 0) → N = ⊥) →
    IsOpen (σ.ker : Set Γ) →
    (∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) →
    (∀ g ∈ V.inertiaSubgroup F, σ g.val = 1) →
    ∀ (H : Subgroup (M E)ˣ),
    (∀ x, x ∈ H ↔ eqs x ∧ x.val ∈ loc) →
    ∀ (m : ℕ) (ρ : H →* (Matrix (Fin m) (Fin m) D)ˣ)
      (J : Ideal (MvPolynomial (Z m) O))
      (R : Subgroup (Matrix (Fin m) (Fin m) k)ˣ),
    let fiber := Ideal.map (MvPolynomial.map red) J
    let emb := fun (x : H) (i : Z m) => D.subtype (pt (ρ x) i)
    0 < m →
    (∀ i : Z m, ∃ f : MvPolynomial (Z n) E,
      ∀ x : H, emb x i = MvPolynomial.eval (pt x.val) f) →
    (∀ i : Z n, ∃ f : MvPolynomial (Z m) E,
      ∀ x : H, pt x.val i = MvPolynomial.eval (emb x) f) →
    (∀ f, f ∈ J ↔ ∀ x : H, MvPolynomial.eval₂ O.subtype (pt (ρ x)) f = 0) →
    fiber.IsPrime →
    (∀ y, y ∈ R ↔ ∀ f ∈ fiber, MvPolynomial.eval (pt y) f = 0) →
    (∀ N : Subgroup R, N.Normal → (∀ x ∈ N, (x.val.val - 1)^m = 0) → N = ⊥) →
    ∃ d : ℕ,
      let q := Nat.card κ
      let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d) = x})
      let OL := OE.comap L.subtype
      let inclL := L.subtype.comp OL.subtype
      0 < d ∧ ∃ (a : (M E)ˣ)
        (f : Z n → MvPolynomial (Z m) OL) (h : Z m → MvPolynomial (Z n) OL),
        eqs a ∧ ∀ x : H,
          let y := a*x.val*a⁻¹
          (∀ i, pt y i = MvPolynomial.eval₂ inclL (emb x) (f i)) ∧
          (∀ i, emb x i = MvPolynomial.eval₂ inclL (pt y) (h i))) := by
  classical
  intro p n hp F fF alg ff B Γ I M Z pt v V S G σ E OE in0 D O κ k red eqs van desc loc
    hn hv hg hirr hred ho hs hi H hH m ρ J R fiber emb
    hm hf_fwd hf_bwd hJ_iff hfib_prime hR_eq hR_red
  exact Conjectures.LanglandsBridges.V4IntegralAutomorphismInnerNormalization
    p n F v V S G σ hn hv hg hirr hred ho hs hi H hH m ρ
    (Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism
      p n F v V S G σ hn hv hg hirr hred ho hs hi H hH m ρ J R
      hm hf_fwd hf_bwd hJ_iff hfib_prime hR_eq hR_red)
