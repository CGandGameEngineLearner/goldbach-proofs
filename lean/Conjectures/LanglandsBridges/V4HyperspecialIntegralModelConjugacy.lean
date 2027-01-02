import Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism
import Conjectures.LanglandsBridges.V4IntegralAutomorphismInnerNormalization
import Conjectures.LanglandsBridges.V4HyperspecialIntegralModelConjugacy.Descent

set_option maxHeartbeats 9000000 in

theorem Conjectures.LanglandsBridges.V4HyperspecialIntegralModelConjugacy : (by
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
    ∀ (H : Subgroup (M E)ˣ) (K K' : Subgroup H),
    (∀ x, x ∈ H ↔ eqs x ∧ x.val ∈ loc) →
    (∀ x : H, x ∈ K ↔ ∀ i j, x.val.val i j ∈ OE ∧ x.val.inv i j ∈ OE) →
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
    (∀ x : H, x ∈ K' ↔ ∀ i : Z m, pt (ρ x) i ∈ O) →
    ∃ a : (M E)ˣ, eqs a ∧
      ∃ ha : ∀ x : (M E)ˣ, (x ∈ H ↔ a*x*a⁻¹ ∈ H),
      ∀ x : H, (x ∈ K' ↔ (⟨a*x.val*a⁻¹, (ha x.val).mp x.property⟩ : H) ∈ K)) := by
  classical
  intro p n hp F _ _ _ B Γ I M Z pt v V S G σ E OE inc D O κ k red eqs van desc loc
    hn hv hg hirr hred ho hs hi H K K' hH hK m ρ J R fiber emb hm hf hb hJ hpr hR hN hK'
  -- Normalize the common integral coordinate comparison to a single inner action.
  obtain ⟨d,hd,a,f,h,ha,both⟩ :=
    Conjectures.LanglandsBridges.V4IntegralAutomorphismInnerNormalization
      p n F v V S G σ hn hv hg hirr hred ho hs hi H hH m ρ
      (Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism
        p n F v V S G σ hn hv hg hirr hred ho hs hi H hH m ρ J R hm hf hb hJ hpr hR hN)
  let L := Subfield.closure
    (Set.range D.subtype ∪ {x : E | x ^ (Nat.card κ ^ d) = x})
  let OL := OE.comap L.subtype
  let j := L.subtype.comp OL.subtype
  have coeff (r : OL) : j r ∈ OE.toSubring := r.property
  -- Both lists include the inverse entries. Integral evaluation in each direction
  -- therefore identifies the entire level subgroup, including the inverse test.
  have level (x : H) : x ∈ K' ↔ ∀ i, pt (a*x.val*a⁻¹) i ∈ OE := by
    rw [hK']
    constructor
    · intro hx i
      have e : pt (a*x.val*a⁻¹) i = MvPolynomial.eval₂ j (emb x) (f i) := (both x).1 i
      rw [e]
      exact DescJ.evalIn OE.toSubring j coeff (emb x) (fun l => hx l) (f i)
    · intro hx i
      change emb x i ∈ OE
      have e : emb x i = MvPolynomial.eval₂ j (pt (a*x.val*a⁻¹)) (h i) := (both x).2 i
      rw [e]
      exact DescJ.evalIn OE.toSubring j coeff _ (fun l => hx l) (h i)
  -- Rational descent preserves this test while correcting the conjugator.
  obtain ⟨c,hc,_,fixed,identified⟩ :=
    HypLocal.descend p n F v V S G σ hn hv hg hirr hred ho hs hi H K K' hH hK m d
      (fun x i => pt (ρ x) i) a hd ha f h (fun x => ⟨(both x).1,(both x).2,level x⟩)
  exact ⟨c,hc,fixed,identified⟩
