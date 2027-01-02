import Conjectures.LanglandsBridges.Assembly.CoreReduction
import Conjectures.LanglandsBridges.V4UnramifiedIntegralModelDescent
namespace LiuGlobalTransfer
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
theorem descentProved : ModelDescent :=
  Conjectures.LanglandsBridges.V4UnramifiedIntegralModelDescent
def IntegralPolynomials : Prop := (by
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
          (∀ i, emb x i = MvPolynomial.eval₂ inclL (pt y) (h i)))
theorem polynomialsByComparison (hc : ModelComparison) : IntegralPolynomials := by
  classical
  unfold IntegralPolynomials
  unfold ModelComparison at hc
  intro p n hp F hf alg ff B Γ I M Z pt v V S G σ E OE inc D O κ k red eqs van desc loc
    hn hv eq prime reductive op equiv inertia H hH m ρ J R fiber emb hm fw bw hj hprime hr hred
  have closed : ∀ x y : H, (∀ i : Z m, pt (ρ x) i ∈ O) → (∀ i : Z m, pt (ρ y) i ∈ O) →
      ∀ i : Z m, pt (ρ (x*y)) i ∈ O := by
    intro x y hx hy i
    rw [map_mul]
    rcases i with ⟨b,i,j⟩
    cases b
    · change ((ρ y).inv * (ρ x).inv) i j ∈ O
      rw [Matrix.mul_apply]
      exact O.sum_mem (fun t _ => O.toSubring.mul_mem (hy (false,i,t)) (hx (false,t,j)))
    · change ((ρ x).val * (ρ y).val) i j ∈ O
      rw [Matrix.mul_apply]
      exact O.sum_mem (fun t _ => O.toSubring.mul_mem (hx (true,i,t)) (hy (true,t,j)))
  let K' : Subgroup H := {
    carrier := {x | ∀ i : Z m, pt (ρ x) i ∈ O}
    mul_mem' := fun {x y} => closed x y
    one_mem' := by
      intro i
      rw [map_one]
      rcases i with ⟨b,i,j⟩
      cases b <;> change (1 : Matrix (Fin m) (Fin m) D) i j ∈ O <;> rw [Matrix.one_apply] <;> split <;> simp
    inv_mem' := by
      intro x hx i
      rw [map_inv]
      rcases i with ⟨b,i,j⟩
      cases b
      · exact hx (true,i,j)
      · exact hx (false,i,j) }
  obtain ⟨d,hd,_,j,a,f,h,_,ha,pts,_⟩ :=
    hc p n F v V S G σ hn hv eq prime reductive op equiv inertia H K' hH m ρ J R
      hm fw bw hj hprime hr hred (fun _ => Iff.rfl)
  exact ⟨d,hd,a,f,h,ha,fun x => ⟨(pts x).2.1,(pts x).2.2.1⟩⟩
theorem integralByPolynomials (hc : IntegralPolynomials) : IntegralConjugacy := by
  classical
  unfold IntegralConjugacy
  unfold IntegralPolynomials at hc
  have hd := descentProved
  unfold ModelDescent at hd
  intro p n hp F hf alg ff B Γ I M Z pt v V S G σ E OE inc D O κ k red eqs van desc loc
    hn hv eq prime reductive op equiv inertia H K K' hH hK m ρ J R fiber emb hm fw bw hj hprime hr hred lev
  obtain ⟨d,hd₀,a,f,h,ha,pts⟩ :=
    hc p n F v V S G σ hn hv eq prime reductive op equiv inertia H hH m ρ J R hm fw bw hj hprime hr hred
  obtain ⟨c,hc',_,hcH,hcK⟩ :=
    hd p n F v V S G σ hn hv eq prime reductive op equiv inertia H K K' hH hK m d
      (fun x => pt (ρ x)) a hd₀ ha f h (fun x => ⟨(pts x).1,(pts x).2,by
        rw [lev]
        constructor
        · intro hx i
          rw [(pts x).1 i]
          exact DescJ.evalIn OE.toSubring _ (fun t => t.property) _ hx _
        · intro hy i
          change emb x i ∈ OE
          have hi : emb x i = _ := (pts x).2 i
          rw [hi]
          exact DescJ.evalIn OE.toSubring _ (fun t => t.property) _ hy _⟩)
  exact ⟨c,hc',hcH,hcK⟩
#print axioms descentProved
#print axioms polynomialsByComparison
#print axioms integralByPolynomials
end LiuGlobalTransfer
