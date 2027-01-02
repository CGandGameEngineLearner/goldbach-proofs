import Conjectures.LanglandsBridges.Assembly.FiniteWindows
namespace LiuGlobalTransfer
set_option maxHeartbeats 6500000
set_option maxRecDepth 7500
def EnvelopeBases : Prop := (by
  classical
  exact
    ∀ (p n:ℕ) [Fact p.Prime]
      (F:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F],
    let I:=Fin n
    let M:=fun R:Type=>Matrix I I R
    let Z:=Bool × I × I
    let coord:=fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
    ∀ (S:Set (MvPolynomial Z ℤ))
      (G:Subgroup (M B)ˣ) (d:Γ→ G)
      (V:P→ ValuationSubring B) (σ:Γ →* Equiv.Perm I),
    let E:=fun v:P=>(V v).valuation.Completion
    let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
    let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
    let tw:=fun (a:G) (g:Γ) (x:M B)=>a.val.val * (Matrix.of fun i j =>
      g (x (σ g⁻¹ i) (σ g⁻¹ j))) * a.val.inv
    let sep:=fun x:M B=>∀ i j,IsSeparable F (x i j)
    let desc:=fun (e:Γ→ G) x=>sep x∧∀ g,tw (e g) g x=x
    let loc:=fun e v=>closure {a:M (E v) | ∃ b,desc e b∧∀ i j,a i j=inc v (b i j)}
    let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let van := fun f : MvPolynomial Z B =>
      ∀ g ∈ G, MvPolynomial.eval (coord g.val g.inv) f = 0
    let A := Submodule.span B (Set.range fun x : G => x.val.val)
    let d₀ := fun _ : Γ => (1 : G)
    let emb := fun (v : P) (b : M B) => Matrix.of fun i j => inc v (b i j)
    let base := fun v : P => closure (Set.range fun x : F => inc v (algebraMap F B x))
    let qs := fun v (a : (M (E v))ˣ) => eqs a ∧ ∀ x : (M (E v))ˣ, eqs x →
      (a.inv*x.val*a.val ∈ loc d v ↔ x.val ∈ loc d₀ v)
    0 < n → (∀ g, g ∈ G ↔ eqs g) →
    (∀ f h, van (f*h) → van f ∨ van h) →
    IsOpen (σ.ker : Set Γ) →
    (∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) →
    IsLocallyConstant d →
    (∀ g x, x ∈ G → sep x.val → sep (tw (d g) g x.val)) →
    (∀ g h, ∀ x ∈ G, tw (d (g*h)) (g*h) x.val = tw (d g) g (tw (d h) h x.val)) →
    (∀ v, (V v).comap (algebraMap F B) = v.val) →
    (∀ g x, x ∈ A → tw (d g) g x ∈ A ∧ (sep x → sep (tw (d g) g x))) ∧
    (∀ g h x, x ∈ A → tw (d (g*h)) (g*h) x = tw (d g) g (tw (d h) h x)) ∧
    ∃ (m : ℕ) (L : IntermediateField F B) (b c : Fin m → M B),
      let atV := fun (v : P) (z : Fin m → M B) => fun i => emb v (z i)
      let comb := fun (v : P) (z : Fin m → M B) (u : Fin m → E v) =>
        ∑ i, u i • atV v z i
      let side := fun (e : Γ → G) (z : Fin m → M B) =>
        LinearIndependent B z ∧ Submodule.span B (Set.range z) = A ∧
        (∀ i, desc e (z i) ∧ ∀ j k, z i j k ∈ L) ∧
        (∀ x ∈ A, desc e x ↔ ∃ u : (Fin m → F), x = ∑ i, algebraMap F B (u i) • z i) ∧
        (∀ v : P, LinearIndependent (E v) (atV v z) ∧
          (∀ u, comb v z u ∈ loc e v ↔ ∀ i, u i ∈ base v) ∧
          (∀ x : (M (E v))ˣ, eqs x → ∃! u, x.val = comb v z u)) ∧
        (∀ᶠ v in Filter.cofinite, ∀ u : (Fin m → E v),
          (∀ j k, comb v z u j k ∈ O v) ↔ ∀ i, u i ∈ O v)
      0 < m ∧ m ≤ n*n ∧ FiniteDimensional F L ∧ IsGalois F L ∧
      side d₀ b ∧ side d c ∧
      (∀ g : Γ, (∀ y ∈ L, g y = y) →
        σ g = 1 ∧ ∀ x ∈ A, (d g).val.val * x = x * (d g).val.val) ∧
      (∀ g : Γ, ∀ i j k, tw (d g) g (b i) j k ∈ L) ∧
      (∀ᶠ v in Filter.cofinite, (∀ g ∈ (V v).inertiaSubgroup F,
        σ g.val = 1 ∧ ∀ y ∈ L, g.val y = y) ∧
        (∀ g : Γ, ∀ i j, inc v ((d g).val.val i j) ∈ O v ∧
          inc v ((d g).val.inv i j) ∈ O v)) ∧
      ∀ (v : P) (a : (M (E v))ˣ), eqs a →
        ∃! Q : (Matrix (Fin m) (Fin m) (E v))ˣ,
          (∀ i, a.inv * atV v b i * a.val = comb v c (fun j => Q.val j i)) ∧
          (qs v a ↔ ∀ i j, Q.val i j ∈ base v) ∧
          (∀ u, a.inv * comb v b u * a.val ∈ loc d v ↔
            ∀ i, Q.val.mulVec u i ∈ base v))
def IntegralComparison : Prop := (by
  classical
  exact
    ∀ (p n m : ℕ) [Fact p.Prime] (F : Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let I := Fin n
    let M := fun R : Type => Matrix I I R
    let Z := Bool × I × I
    let coord := fun {R : Type} (a b : M R) (i : Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    ∀ (S : Set (MvPolynomial Z ℤ)) (G : Subgroup (M B)ˣ)
      (σ : Γ →* Equiv.Perm I) (d : Γ → G) (L : IntermediateField F B)
      (b c : Fin m → M B) (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
      (V : ValuationSubring B),
    let E := V.valuation.Completion
    let O := (Valued.v (R := E)).valuationSubring
    let inc := fun x : B => (↑(WithVal.toVal V.valuation x) : E)
    let base := closure (Set.range fun x : F => inc (algebraMap F B x))
    let eqs := fun {R : Type} [Field R] (g : (M R)ˣ) =>
      ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f = 0
    let van := fun f : MvPolynomial Z B =>
      ∀ g ∈ G, MvPolynomial.eval (coord g.val g.inv) f = 0
    let A := Submodule.span B (Set.range fun x : G => x.val.val)
    let tw := fun (a : G) (g : Γ) (x : M B) =>
      a.val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * a.val.inv
    let atV := fun (z : Fin m → M B) (i : Fin m) =>
      Matrix.of fun j k => inc (z i j k)
    let comb := fun (z : Fin m → M B) (u : Fin m → E) =>
      ∑ i, u i • atV z i
    let side := fun (e : Γ → G) (z : Fin m → M B) =>
      LinearIndependent B z ∧ Submodule.span B (Set.range z) = A ∧
      (∀ i, (∀ g, tw (e g) g (z i) = z i) ∧ ∀ j k, z i j k ∈ L) ∧
      (∀ u : (Fin m → E), (∀ j k, comb z u j k ∈ O) ↔ ∀ i, u i ∈ O)
    let cols := fun (a : (M E)ˣ) (Q : (Matrix (Fin m) (Fin m) E)ˣ) =>
      ∀ i, a.inv * atV b i * a.val = comb c (fun j => Q.val j i)
    0 < n → 0 < m → (∀ g, g ∈ G ↔ eqs g) →
    (∀ f h, van (f*h) → van f ∨ van h) →
    (∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) →
    FiniteDimensional F L → IsGalois F L →
    (∀ g : Γ, (∀ y ∈ L, g y = y) → σ g = 1) →
    V.comap (algebraMap F B) = v.val →
    (∀ g ∈ V.inertiaSubgroup F, ∀ y ∈ L, g.val y = y) →
    side (fun _ => 1) b → side d c →
    ∃ a : (M E)ˣ, eqs a ∧ (∀ i j, a.val i j ∈ O ∧ a.inv i j ∈ O) ∧
      (∃! Q, cols a Q) ∧
      ∀ Q, cols a Q → ∀ i j,
        Q.val i j ∈ base ∧ Q.inv i j ∈ base ∧ Q.val i j ∈ O ∧ Q.inv i j ∈ O)
def ModelComparison : Prop := (by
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
def ModelDescent : Prop := (by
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
    ∀ (m d : ℕ) (z : H → Z m → D) (a : (M E)ˣ),
    let q := Nat.card κ
    let L := Subfield.closure (Set.range D.subtype ∪ {x : E | x ^ (q ^ d) = x})
    let OL := OE.comap L.subtype
    let inclL := L.subtype.comp OL.subtype
    let emb := fun (x : H) (i : Z m) => D.subtype (z x i)
    0 < d → eqs a →
    ∀ (f : Z n → MvPolynomial (Z m) OL) (h : Z m → MvPolynomial (Z n) OL),
    (∀ x : H,
      let y := a*x.val*a⁻¹
      (∀ i, pt y i = MvPolynomial.eval₂ inclL (emb x) (f i)) ∧
      (∀ i, emb x i = MvPolynomial.eval₂ inclL (pt y) (h i)) ∧
      (x ∈ K' ↔ ∀ i, pt y i ∈ OE)) →
    ∃ c : (M E)ˣ, eqs c ∧
      (∃ b : (M E)ˣ, eqs b ∧ (∀ i, pt b i ∈ OE) ∧ c = b*a) ∧
      ∃ hc : ∀ x : (M E)ˣ, (x ∈ H ↔ c*x*c⁻¹ ∈ H),
      ∀ x : H, (x ∈ K' ↔ (⟨c*x.val*c⁻¹, (hc x.val).mp x.property⟩ : H) ∈ K))

theorem integralByDescent (hc : ModelComparison) (hd : ModelDescent) : IntegralConjugacy := by
  classical
  unfold IntegralConjugacy
  unfold ModelComparison at hc
  unfold ModelDescent at hd
  intro p n hp F hf alg ff B Γ I M Z pt v V S G σ E OE inc D O κ k red eqs van desc loc
    hn hv eq prime reductive op equiv inertia H K K' hH hK m ρ J R fiber emb hm fw bw hj hprime hr hred lev
  obtain ⟨d,hd₀,_,j,a,f,h,_,ha,pts,_⟩ :=
    hc p n F v V S G σ hn hv eq prime reductive op equiv inertia H K' hH m ρ J R hm fw bw hj hprime hr hred lev
  obtain ⟨c,hc',_,hcH,hcK⟩ :=
    hd p n F v V S G σ hn hv eq prime reductive op equiv inertia H K K' hH hK m d
      (fun x => pt (ρ x)) a hd₀ ha f h (fun x => (pts x).2)
  exact ⟨c,hc',hcH,hcK⟩

theorem twistByBases (hb : EnvelopeBases) (hc : IntegralComparison) : IntegralTwist := by
  classical
  unfold IntegralTwist
  unfold EnvelopeBases at hb
  unfold IntegralComparison at hc
  intro p n r hp F hf alg ff I J X M pair ev T Z coord pin model B Γ P
    S w u D h G d V σ τ E O inc tw sep desc loc C eqs deg pos fix simple
    hn eq gm weights reg op fx equiv pinG dc ds dg hv qs
  refine ⟨?_,?_⟩
  · intro v f hmem
    let φ : B →+* E v :=
      UniformSpace.Completion.coeRingHom.comp (WithVal.equiv (V v).valuation).symm.toRingHom
    have he := (eq 1).mp G.one_mem f hmem
    have mapped := congrArg φ he
    rw [MvPolynomial.eval₂_comp_left,map_zero] at mapped
    have heq : φ.comp (Int.castRingHom B) = Int.castRingHom (E v) := Subsingleton.elim _ _
    have ept : φ ∘ coord (1:M B) 1 = coord (1:M (E v)) 1 := by
      funext i
      simp [coord,M,Matrix.one_apply,apply_ite φ]
    rw [heq] at mapped
    change MvPolynomial.eval₂ _ (φ ∘ coord (1:M B) 1) f = 0 at mapped
    rw [ept] at mapped
    exact mapped
  have perm := fun g => (equiv g).2.1
  obtain ⟨_,_,m,L,b,c,hm,_,fd,gal,s₁,s₂,fixL,_,almost,compare⟩ :=
    hb p n F S G d V σ hn eq gm.1 op perm dc ds dg hv
  filter_upwards [almost,s₁.2.2.2.2.2,s₂.2.2.2.2.2] with v good ib ic
  obtain ⟨a,ha,hint,_,col⟩ :=
    hc p n m F S G σ d L b c v (V v) hn hm eq gm.1 perm fd gal
      (fun g hg => (fixL g hg).1) (hv v) (fun g hg => (good.1 g hg).2)
      ⟨s₁.1,s₁.2.1,fun i => ⟨(s₁.2.2.1 i).1.2,(s₁.2.2.1 i).2⟩,ib⟩
      ⟨s₂.1,s₂.2.1,fun i => ⟨(s₂.2.2.1 i).1.2,(s₂.2.2.1 i).2⟩,ic⟩
  obtain ⟨Q,⟨cols,hqs,_⟩,_⟩ := compare v a ha
  exact ⟨fun g hg => (good.1 g hg).1,a,hqs.mpr (fun i j => (col Q cols i j).1),hint⟩
#print axioms integralByDescent
#print axioms twistByBases
end LiuGlobalTransfer
