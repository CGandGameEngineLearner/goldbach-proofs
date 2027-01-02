import Conjectures.LanglandsBridgesLiu.Assembly.RecoveredRemoveCentral
namespace LiuGlobalTransfer
set_option maxHeartbeats 24000000
set_option maxRecDepth 30000

private def integralPoints {H K : Type} [Group H] [Field K] {m : ℕ}
    (O : ValuationSubring K) (ρ : H →* (Matrix (Fin m) (Fin m) K)ˣ) : Subgroup H where
  carrier := {x | ∀ i j, (ρ x).val i j ∈ O ∧ (ρ x).inv i j ∈ O}
  one_mem' := by
    intro i j
    rw [map_one]
    change (1 : Matrix (Fin m) (Fin m) K) i j ∈ O ∧ (1 : Matrix (Fin m) (Fin m) K) i j ∈ O
    rw [Matrix.one_apply]
    split <;> simp
  mul_mem' := by
    intro x y hx hy i j
    rw [map_mul]
    change ((ρ x).val * (ρ y).val) i j ∈ O ∧ ((ρ y).inv * (ρ x).inv) i j ∈ O
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact ⟨O.sum_mem fun k _ => mul_mem (hx i k).1 (hy k j).1,
      O.sum_mem fun k _ => mul_mem (hy i k).2 (hx k j).2⟩
  inv_mem' := by
    intro x hx i j
    rw [map_inv]
    exact ⟨(hx i j).2,(hx i j).1⟩

-- L-langlands-bridges-v4-unramified-integral-model-comparison ed3d96e09e032926672dea49ac20c77a4f45eee3594c725382b9bbeb5b5bda08
def DeskComparison : Prop := (by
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
    ∀ (H : Subgroup (M E)ˣ) (K' : Subgroup H),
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
    (∀ x : H, x ∈ K' ↔ ∀ i : Z m, pt (ρ x) i ∈ O) →
    ∃ d : ℕ,
      let q := Nat.card κ
      let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d) = x})
      let OL := OE.comap L.subtype
      let inclL := L.subtype.comp OL.subtype
      0 < d ∧ Nat.card (IsLocalRing.ResidueField OL) = q ^ d ∧
      ∃ (j : O →+* OL) (a : (M E)ˣ)
        (f : Z n → MvPolynomial (Z m) OL) (h : Z m → MvPolynomial (Z n) OL),
        (∀ t : O, inclL (j t) = D.subtype (O.subtype t)) ∧ eqs a ∧
        (∀ x : H,
          let y := a*x.val*a⁻¹
          eqs y ∧
          (∀ i, pt y i = MvPolynomial.eval₂ inclL (emb x) (f i)) ∧
          (∀ i, emb x i = MvPolynomial.eval₂ inclL (pt y) (h i)) ∧
          (x ∈ K' ↔ ∀ i, pt y i ∈ OE)) ∧
        ∀ (T : Type) [Field T] (ξ : OL →+* T),
          let U := (Matrix (Fin m) (Fin m) T)ˣ
          let V₀ := (M T)ˣ
          let src := fun x : U => ∀ p ∈ J, MvPolynomial.eval₂ (ξ.comp j) (pt x) p = 0
          let graph := fun (x : U) (y : V₀) =>
            src x ∧ eqs y ∧
            (∀ i, pt y i = MvPolynomial.eval₂ ξ (pt x) (f i)) ∧
            (∀ i, pt x i = MvPolynomial.eval₂ ξ (pt y) (h i))
          (∀ x, src x → ∃! y, graph x y) ∧
          (∀ y : V₀, eqs y → ∃! x, graph x y) ∧
          graph 1 1 ∧
          (∀ x y, graph x y → graph x⁻¹ y⁻¹) ∧
          ∀ x y z w, graph x y → graph z w → graph (x*z) (y*w))

theorem levelsFromComparison (cmp : DeskComparison) : DeskCurrent1 := by
  classical
  unfold DeskCurrent1
  intro p n hp F hf alg ff B Γ I M Z pt v V S G σ E OE inc D O κ k red eqs van desc loc
    hn hv hg irr redG op act iner H hH m ρ J R fiber emb hm reg inv hj pr hr redR
  have hk : ∀ x : H, x ∈ integralPoints O ρ ↔ ∀ i : Z m, pt (ρ x) i ∈ O := by
    intro x
    constructor
    · intro hx i
      rcases i with ⟨b,i,j⟩
      cases b
      · exact (hx i j).2
      · exact (hx i j).1
    · intro hx i j
      exact ⟨hx (true,i,j),hx (false,i,j)⟩
  obtain ⟨d,hd,_,j,a,f,h,_,ha,matchAll,_⟩ :=
    cmp p n F v V S G σ hn hv hg irr redG op act iner H (integralPoints O ρ)
      hH m ρ J R hm reg inv hj pr hr redR hk
  exact ⟨d,hd,a,f,h,ha,fun x => ⟨(matchAll x).2.1,(matchAll x).2.2.1⟩⟩

theorem bothFromComparison (cmp : DeskComparison) (w : DeskCurrent3) (r : DeskRootedTask) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  bothFromPublished (levelsFromComparison cmp) w r

#print axioms levelsFromComparison
#print axioms bothFromComparison
end LiuGlobalTransfer
