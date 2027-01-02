import Conjectures.LanglandsBridges.Assembly.LiuV4.InnerDone
namespace LiuGlobalTransfer
set_option maxHeartbeats 23000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 200000
def DominantIntegralTask : Prop := (by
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
    ∃ (P : Subgroup (M E)ˣ) (sub : ∀ x : H, x.val ∈ P) (e : P ≃* P),
    (∀ z, z ∈ P ↔ eqs z) ∧
    (∀ i : Z n, ∃ b : MvPolynomial (Z n) E, ∀ z : P,
      pt (e z).val i = MvPolynomial.eval (pt z.val) b) ∧
    (∀ i : Z n, ∃ b : MvPolynomial (Z n) E, ∀ z : P,
      pt (e.symm z).val i = MvPolynomial.eval (pt z.val) b) ∧
    ∃ d : ℕ,
      let q := Nat.card κ
      let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d) = x})
      let OL := OE.comap L.subtype
      let inclL := L.subtype.comp OL.subtype
      let y := fun x : H => pt (e ⟨x.val, sub x⟩).val
      0 < d ∧ ∃ (π : OL) (ξ : OL →+* k) (f : Z n → MvPolynomial (Z m) OL),
        inclL π ≠ 0 ∧ ξ π = 0 ∧
        (∀ x : H, ∀ i, y x i = MvPolynomial.eval₂ inclL (emb x) (f i)) ∧
        (∀ i : Z m, ∃ (b : ℕ) (g : MvPolynomial (Z n) OL), ∀ x : H,
          inclL π ^ b * emb x i = MvPolynomial.eval₂ inclL (y x) g) ∧
        ∀ g : MvPolynomial (Z n) OL,
        (∀ z : Z m → k,
          (∀ q : MvPolynomial (Z m) OL, (∀ x : H, MvPolynomial.eval₂ inclL (emb x) q = 0) →
            MvPolynomial.eval₂ ξ z q = 0) →
          MvPolynomial.eval₂ ξ (fun i => MvPolynomial.eval₂ ξ z (f i)) g = 0) →
        ∃ h : MvPolynomial (Z n) OL, ∀ x : H,
          MvPolynomial.eval₂ inclL (y x) g = inclL π * MvPolynomial.eval₂ inclL (y x) h)
namespace IntegralDenominator
open MvPolynomial
theorem remove {A B k X I J : Type} [CommRing A] [Field B] [Field k]
    (j : A →+* B) (π : A) (ξ : A →+* k)
    (x : X → I → B) (y : X → J → B) (f : J → MvPolynomial I A)
    (hp : j π ≠ 0) (hz : ξ π = 0)
    (fw : ∀ t : X, ∀ i, y t i = eval₂ j (x t) (f i))
    (dense : ∀ g : MvPolynomial J A,
      (∀ z : I → k,
        (∀ q : MvPolynomial I A, (∀ t : X, eval₂ j (x t) q = 0) →
          eval₂ ξ z q = 0) →
        eval₂ ξ (fun i => eval₂ ξ z (f i)) g = 0) →
      ∃ h : MvPolynomial J A, ∀ t : X, eval₂ j (y t) g = j π * eval₂ j (y t) h)
    (i : I) (b : ℕ) (g : MvPolynomial J A)
    (hg : ∀ t : X, j π ^ b * x t i = eval₂ j (y t) g) :
    ∃ h : MvPolynomial J A, ∀ t : X, x t i = eval₂ j (y t) h := by
  induction b generalizing g with
  | zero => exact ⟨g, fun t => by simpa using hg t⟩
  | succ b ih =>
    have substEval {K : Type} [Field K] (u : A →+* K) (z : I → K) :
        eval₂ u z (bind₁ f g) = eval₂ u (fun a => eval₂ u z (f a)) g :=
      eval₂Hom_bind₁ u z f g
    have vanish : ∀ z : I → k,
        (∀ q : MvPolynomial I A, (∀ t : X, eval₂ j (x t) q = 0) →
          eval₂ ξ z q = 0) →
        eval₂ ξ (fun a => eval₂ ξ z (f a)) g = 0 := by
      intro z hz'
      have hq := hz' (bind₁ f g - C (π ^ (b+1)) * MvPolynomial.X i) (by
        intro t
        rw [eval₂_sub, substEval, ← funext (fw t), eval₂_mul, eval₂_C,
          eval₂_X, map_pow, hg, sub_self])
      rw [eval₂_sub, substEval, eval₂_mul, eval₂_C, map_pow, hz,
        zero_pow (Nat.succ_ne_zero b), zero_mul, sub_zero] at hq
      exact hq
    obtain ⟨h,hh⟩ := dense g vanish
    refine ih h (fun t => mul_left_cancel₀ hp ?_)
    rw [← mul_assoc, ← pow_succ', hg, hh]
end IntegralDenominator
theorem autoOfDominant (a : DominantIntegralTask) : AutoTask := by
  classical
  unfold AutoTask
  intro p n hp F hf alg ff B Γ I M Z pt v V S G σ E OE inc D O κ k red eqs van desc loc
    hn hv hg irr redG op act iner H hH m ρ J R fiber emb hm reg inv hj pr hr redR
  obtain ⟨P, sub, e, he, ef, ei, d, hd, π, ξ, f, hπ, hz, fw, bw, dense⟩ :=
    a p n F v V S G σ hn hv hg irr redG op act iner H hH m ρ J R hm reg inv hj pr hr redR
  let y := fun x : H => pt (e ⟨x.val,sub x⟩).val
  let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (Nat.card κ ^ d) = x})
  let OL := OE.comap L.subtype
  let j := L.subtype.comp OL.subtype
  have unscaled : ∀ i : Z m, ∃ h : MvPolynomial (Z n) OL,
      ∀ x : H, emb x i = MvPolynomial.eval₂ j (y x) h := by
    intro i
    obtain ⟨b,g,hg'⟩ := bw i
    exact IntegralDenominator.remove j π ξ emb y f hπ hz fw dense i b g hg'
  choose h hh using unscaled
  exact ⟨P,sub,e,he,ef,ei,d,hd,f,h,fun x => ⟨fw x,fun i => hh i x⟩⟩
theorem integralOfDominant (a : DominantIntegralTask) : Current1 :=
  integralByAuto (autoOfDominant a)
#print axioms IntegralDenominator.remove
#print axioms autoOfDominant
#print axioms integralOfDominant
end LiuGlobalTransfer
