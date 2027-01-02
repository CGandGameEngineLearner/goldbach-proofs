import Conjectures.LanglandsBridges.Assembly.LiuV4.LeviCompat
import Conjectures.LanglandsBridges.Assembly.LiuV4.LeviPlaces
import Conjectures.LanglandsBridges.Assembly.LiuV4.DualParameter
namespace LiuGlobalTransfer.Levi
set_option maxHeartbeats 16000000
set_option maxRecDepth 14000
theorem standard : (by
  classical
  exact
    ∀ (p l n r: ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k: Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι: k ≃+* ℂ),
    let I := Fin n
    let J := Fin r
    let X := J → ℤ
    let M := fun R: Type => Matrix I I R
    let pair := fun a b: X => ∑ i, a i * b i
    let ev := fun {R: Type} [Field R] (t: J → Rˣ) (x: X) => ∏ i, t i ^ x i
    let T := fun {R: Type} [Field R] (w: I → X) (t: J → Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R: Type} (a b: M R) (i: Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R: Type} [Field R] (H: Subgroup (M R)ˣ) (m: I → X) a (t: M R) => t ≠ 0 ∧
      (∀ i j, t i j ≠ 0 → m i - m j=a) ∧
      ∀ f: MvPolynomial Z R, (∀ x∈H, MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C: R →+* Polynomial R)
          (fun i => Polynomial.C (coord (1: M R) 1 i) +
          (Polynomial.X: Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R: Type) [Field R] (G: Subgroup (M R)ˣ)
        (w: I → X) (D: Finset (X × X)) =>
      let van := fun f: MvPolynomial Z R =>
        ∀ g∈G, MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a: X => a ≠ 0 ∧ ∃ A, pin G w a A
      (∀ f h, van (f*h) → van f ∨ van h) ∧
      (∀ g: (M R)ˣ, (∀ f, van f → MvPolynomial.eval (coord g.val g.inv) f=0) → g∈G) ∧
      (∀ N: Subgroup G, N.Normal → (∀ g∈N, (g.val.val-1)^n=0) → N=⊥) ∧
      (∀ a: X, ∃ e: I → ℤ, ∀ j, a j=∑ i, e i * w i j) ∧
      (∀ t: (J → Rˣ), ∃ g∈G, g.val=T w t) ∧
      (∀ g∈G, (∀ t: (J → Rˣ), Commute g.val (T w t)) → ∃ t, g.val=T w t) ∧
      (∀ a b: X, (a,b)∈D ↔ (root a ∧ pair a b=2 ∧
        ∃ g∈G, ∀ t: (J → Rˣ), g.val * T w t * g.inv =
          T w (fun i => t i / ev t a ^ b i)))
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v: ValuationSubring F // IsDiscreteValuationRing v}
    let q := fun v: P => Nat.card (IsLocalRing.ResidueField v.val)
    let c := fun x: B => ∃ d: ℕ, 0 < d ∧ x ^ (p ^ d)=x
    let geom := {g: Γ | ∀ x, c x → g x=x}
    let W := {g: Γ | ∃ d: ℕ, (∀ x, c x → g x=x ^ (p ^ d)) ∨
      (∀ x, c x → (g⁻¹) x=x ^ (p ^ d))}
    ∀ (S: Set (MvPolynomial Z ℤ)) (w u: I → X) (D: Finset (X × X)) (h: X)
      (G: Subgroup (M B)ˣ) (L: Subgroup (M k)ˣ) (ρ: Γ → L)
      (V: P → ValuationSubring B) (σ τ: Γ →* Equiv.Perm I),
    let E := fun v: P => (V v).valuation.Completion
    let O := fun v: P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x: B) => (↑(WithVal.toVal (V v).valuation x): E v)
    let desc := fun a: M B => (∀ i j, IsSeparable F (a i j)) ∧ ∀ g: Γ, ∀ i j, a (σ g i) (σ g j)=g (a i j)
    let loc := fun v => closure {a: M (E v) | ∃ b, desc b ∧ ∀ i j, a i j=inc v (b i j)}
    let act := fun (g: Γ) (a: M k) => Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
    let C := fun g => σ g=1
    let eqs := fun {R: Type} [Field R] (g: (M R)ˣ) =>
      ∀ f∈S, MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let U := {v: P | ∀ g∈(V v).inertiaSubgroup F, C g.val ∧ ρ g.val=1}
    let stable := fun Y: Submodule k (I → k) =>
      ∀ g∈W, C g → ∀ x∈Y, (ρ g).val.val.mulVec x∈Y
    let deg := fun (a: X) i => pair (w i) a
    let pos := D.filter fun d => 0 < pair d.1 h
    let fix := fun a => ∀ g i, deg a (σ g i)=deg a i
    let simple := fun d: X × X => d∈pos ∧ ∀ a∈pos, ∀ b∈pos, d.1 ≠ a.1 + b.1
    D ≠ ∅ → p ≠ l → 0 < n → (∀ g, g∈G ↔ eqs g) →
    model B G w D → model k L u (D.image Prod.swap) →
    (∀ d∈D, pair d.1 h ≠ 0) →
    IsOpen (σ.ker: Set Γ) → fix h →
    (∀ g: Γ, (C g ↔ τ g=1) ∧
      (∀ x∈G, ∃ y∈G, ∀ i j, y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L, ∃ y∈L, y.val=act g x.val) ∧
      (∀ i j, pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i, w (σ g i)=w i) → C g)) →
    (∀ d, simple d → ∀ t, pin L u d.2 t → ∀ g,
      (∀ i, pair (w (σ g i)) d.2=pair (w i) d.2) → act g t=t) →
    (∀ d, simple d → ∀ t, pin G w d.1 t → ∀ g,
      (∀ i, pair d.1 (u (τ g i))=pair d.1 (u i)) → ∀ i j, t (σ g i) (σ g j)=t i j) →
    (∀ g∈W, ∀ a∈W, (ρ (g*a)).val.val=(ρ g).val.val * act g (ρ a).val.val) →
    (∀ i j, ContinuousOn (fun g => (ρ g).val.val i j) geom) →
    (∃ A: Subalgebra (Padic l) k, FiniteDimensional (Padic l) A ∧
      ∀ g∈W, ∀ i j, (ρ g).val.val i j∈A) →
    let elliptic := ∃ R: Finset L, ∀ b: L,
      (∀ g∈W, b.val.val * (ρ g).val.val=(ρ g).val.val * act g b.val.val) →
      ∃ a∈R, b*a⁻¹∈Subgroup.center L ∧ ∀ g, act g (b*a⁻¹).val.val=(b*a⁻¹).val.val
    (∀ v, (V v).comap (algebraMap F B)=v.val) → Uᶜ.Finite →
    (∀ Y, stable Y → ∃ Y', stable Y' ∧ IsCompl Y Y') → ¬elliptic →
    ∃ (b c:X) (a:L) (G₀:Subgroup (M B)ˣ) (L₀:Subgroup (M k)ˣ) (ψ:Γ → L₀),
      let wt := fun i => pair b (u i)
      let D₀ := D.filter fun d => pair b d.2=0
      fix c ∧ (∀ g i, wt (τ g i)=wt i) ∧ D₀ ≠ D ∧
      (∀ d∈pos, 0 ≤ pair d.1 c ∧ 0 ≤ pair b d.2) ∧
      (∀ d∈D, pair d.1 c=0 ↔ pair b d.2=0) ∧
      (∀ x, x∈G₀ ↔ (x∈G ∧ (∀ i j, deg c i ≠ deg c j → x.val i j=0))) ∧
      (∀ x, x∈L₀ ↔ (x∈L ∧ (∀ i j, wt i ≠ wt j → x.val i j=0))) ∧
      model B G₀ w D₀ ∧ model k L₀ u (D₀.image Prod.swap) ∧
      (∀ g∈W, (ψ g).val.val=a.val.val * (ρ g).val.val * act g a.val.inv) ∧
      ∃ R:Finset L₀, ∀ x:L₀,
        (∀ g∈W, x.val.val * (ψ g).val.val=(ψ g).val.val * act g x.val.val) →
        ∃ y∈R, x*y⁻¹∈Subgroup.center L₀ ∧ ∀ g, act g (x*y⁻¹).val.val=(x*y⁻¹).val.val) := Conjectures.LanglandsBridges.V4NonellipticWeilStandardLevi
theorem ellipticReduction : (by
  classical
  exact
    ∀ (p l n r: ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k: Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι: k ≃+* ℂ),
    let I := Fin n
    let J := Fin r
    let X := J → ℤ
    let M := fun R: Type => Matrix I I R
    let pair := fun a b: X => ∑ i, a i * b i
    let ev := fun {R: Type} [Field R] (t: J → Rˣ) (x: X) => ∏ i, t i ^ x i
    let T := fun {R: Type} [Field R] (w: I → X) (t: J → Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R: Type} (a b: M R) (i: Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R: Type} [Field R] (H: Subgroup (M R)ˣ) (m: I → X) a (t: M R) => t ≠ 0 ∧
      (∀ i j, t i j ≠ 0 → m i - m j=a) ∧
      ∀ f: MvPolynomial Z R, (∀ x∈H, MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C: R →+* Polynomial R)
          (fun i => Polynomial.C (coord (1: M R) 1 i) +
          (Polynomial.X: Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R: Type) [Field R] (G: Subgroup (M R)ˣ)
        (w: I → X) (D: Finset (X × X)) =>
      let van := fun f: MvPolynomial Z R =>
        ∀ g∈G, MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a: X => a ≠ 0 ∧ ∃ A, pin G w a A
      (∀ f h, van (f*h) → van f ∨ van h) ∧
      (∀ g: (M R)ˣ, (∀ f, van f → MvPolynomial.eval (coord g.val g.inv) f=0) → g∈G) ∧
      (∀ N: Subgroup G, N.Normal → (∀ g∈N, (g.val.val-1)^n=0) → N=⊥) ∧
      (∀ a: X, ∃ e: I → ℤ, ∀ j, a j=∑ i, e i * w i j) ∧
      (∀ t: (J → Rˣ), ∃ g∈G, g.val=T w t) ∧
      (∀ g∈G, (∀ t: (J → Rˣ), Commute g.val (T w t)) → ∃ t, g.val=T w t) ∧
      (∀ a b: X, (a,b)∈D ↔ (root a ∧ pair a b=2 ∧
        ∃ g∈G, ∀ t: (J → Rˣ), g.val * T w t * g.inv =
          T w (fun i => t i / ev t a ^ b i)))
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v: ValuationSubring F // IsDiscreteValuationRing v}
    let q := fun v: P => Nat.card (IsLocalRing.ResidueField v.val)
    let c := fun x: B => ∃ d: ℕ, 0 < d ∧ x ^ (p ^ d)=x
    let geom := {g: Γ | ∀ x, c x → g x=x}
    let W := {g: Γ | ∃ d: ℕ, (∀ x, c x → g x=x ^ (p ^ d)) ∨
      (∀ x, c x → (g⁻¹) x=x ^ (p ^ d))}
    ∀ (S: Set (MvPolynomial Z ℤ)) (w u: I → X) (D: Finset (X × X)) (h: X)
      (G: Subgroup (M B)ˣ) (L: Subgroup (M k)ˣ) (ρ: Γ → L)
      (V: P → ValuationSubring B) (σ τ: Γ →* Equiv.Perm I),
    let E := fun v: P => (V v).valuation.Completion
    let O := fun v: P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x: B) => (↑(WithVal.toVal (V v).valuation x): E v)
    let desc := fun a: M B => (∀ i j, IsSeparable F (a i j)) ∧ ∀ g: Γ, ∀ i j, a (σ g i) (σ g j)=g (a i j)
    let loc := fun v => closure {a: M (E v) | ∃ b, desc b ∧ ∀ i j, a i j=inc v (b i j)}
    let act := fun (g: Γ) (a: M k) => Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
    let C := fun g => σ g=1
    let eqs := fun {R: Type} [Field R] (g: (M R)ˣ) =>
      ∀ f∈S, MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let U := {v: P | ∀ g∈(V v).inertiaSubgroup F, C g.val ∧ ρ g.val=1}
    let stable := fun Y: Submodule k (I → k) =>
      ∀ g∈W, C g → ∀ x∈Y, (ρ g).val.val.mulVec x∈Y
    let deg := fun (a: X) i => pair (w i) a
    let pos := D.filter fun d => 0 < pair d.1 h
    let fix := fun a => ∀ g i, deg a (σ g i)=deg a i
    let simple := fun d: X × X => d∈pos ∧ ∀ a∈pos, ∀ b∈pos, d.1 ≠ a.1 + b.1
    D ≠ ∅ → p ≠ l → 0 < n → (∀ g, g∈G ↔ eqs g) →
    model B G w D → model k L u (D.image Prod.swap) →
    (∀ d∈D, pair d.1 h ≠ 0) →
    IsOpen (σ.ker: Set Γ) → fix h →
    (∀ g: Γ, (C g ↔ τ g=1) ∧
      (∀ x∈G, ∃ y∈G, ∀ i j, y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L, ∃ y∈L, y.val=act g x.val) ∧
      (∀ i j, pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i, w (σ g i)=w i) → C g)) →
    (∀ d, simple d → ∀ t, pin L u d.2 t → ∀ g,
      (∀ i, pair (w (σ g i)) d.2=pair (w i) d.2) → act g t=t) →
    (∀ d, simple d → ∀ t, pin G w d.1 t → ∀ g,
      (∀ i, pair d.1 (u (τ g i))=pair d.1 (u i)) → ∀ i j, t (σ g i) (σ g j)=t i j) →
    (∀ g∈W, ∀ a∈W, (ρ (g*a)).val.val=(ρ g).val.val * act g (ρ a).val.val) →
    (∀ i j, ContinuousOn (fun g => (ρ g).val.val i j) geom) →
    let elliptic := ∃ R: Finset L, ∀ b: L,
      (∀ g∈W, b.val.val * (ρ g).val.val=(ρ g).val.val * act g b.val.val) →
      ∃ a∈R, b*a⁻¹∈Subgroup.center L ∧ ∀ g, act g (b*a⁻¹).val.val=(b*a⁻¹).val.val
    (∀ v, (V v).comap (algebraMap F B)=v.val) → Uᶜ.Finite →
    (∀ Y, stable Y → ∃ Y', stable Y' ∧ IsCompl Y Y') → ¬elliptic →
    ∃ (b c:X) (a:L) (G₀:Subgroup (M B)ˣ) (L₀:Subgroup (M k)ˣ) (ψ:Γ → L₀),
      let wt := fun i => pair b (u i)
      let D₀ := D.filter fun d => pair b d.2=0
      fix c ∧ (∀ g i, wt (τ g i)=wt i) ∧ D₀ ≠ D ∧
      (∀ d∈pos, 0 ≤ pair d.1 c ∧ 0 ≤ pair b d.2) ∧
      (∀ d∈D, pair d.1 c=0 ↔ pair b d.2=0) ∧
      (∀ x, x∈G₀ ↔ (x∈G ∧ (∀ i j, deg c i ≠ deg c j → x.val i j=0))) ∧
      (∀ x, x∈L₀ ↔ (x∈L ∧ (∀ i j, wt i ≠ wt j → x.val i j=0))) ∧
      model B G₀ w D₀ ∧ model k L₀ u (D₀.image Prod.swap) ∧
      (∀ g∈W, (ψ g).val.val=a.val.val * (ρ g).val.val * act g a.val.inv) ∧
      Dual.Param (Padic l) W geom τ ψ ∧
      {v:P | ∀ g∈(V v).inertiaSubgroup F, C g.val ∧ ψ g.val=1} = U ∧
      ∃ R:Finset L₀, ∀ x:L₀,
        (∀ g∈W, x.val.val * (ψ g).val.val=(ψ g).val.val * act g x.val.val) →
        ∃ y∈R, x*y⁻¹∈Subgroup.center L₀ ∧ ∀ g, act g (x*y⁻¹).val.val=(x*y⁻¹).val.val) := by
  classical
  intro p l n r hp hl F k hF hRat hFun hk hPad hAlg hak ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L ρ V σ τ E O inc desc loc act C eqs U stable deg pos fix simple
    hD hpl hn heq hG hL hr ho hh hd hpL hpG hco hcon elliptic hv hu hs hne
  have cc : Dual.Cocy W τ ρ := by simpa only [Dual.Cocy,PinEquivariant.act,act,map_inv] using hco
  have field := Trace.fieldOfCocycle p l F k τ ρ cc hcon
  obtain ⟨b,c₀,a,G₀,L₀,ψ,fx,wt,sm,dom,fit,cutG,cutL,mg,ml,move,ell⟩ :=
    standard p l n r F k ι S w u D h G L ρ V σ τ hD hpl hn heq hG hL hr ho hh hd hpL hpG
      hco hcon field hv hu hs hne
  have mv : Moves W τ ρ ψ a.val := by
    intro g hg
    simpa only [PinEquivariant.act,act,map_inv] using move g hg
  have key : ∀ g, σ g = 1 ↔ τ g = 1 := fun g => (hd g).1
  have op : IsOpen (τ.ker : Set Γ) := by
    rwa [show (τ.ker : Set Γ) = (σ.ker : Set Γ) from Set.ext fun g => (key g).symm]
  have co := cocycle mv (fun _ x _ y => LB4.weil_mul x y) cc
  have ct := Levi.geom mv op geom (fun _ h => LB4.geometric_in_weil h) hcon
  have cr : Dual.Complete W τ ρ := by
    intro Y hY
    obtain ⟨Z,hZ,cp⟩ := hs Y (fun g hg hk => hY g hg ((key g).mp hk))
    exact ⟨Z,fun g hg hk => hZ g hg ((key g).mpr hk),cp⟩
  exact ⟨b,c₀,a,G₀,L₀,ψ,fx,wt,sm,dom,fit,cutG,cutL,mg,ml,move,
    ⟨co,ct,Trace.fieldOfCocycle p l F k τ ψ co ct,complete mv cr⟩,good p mv key V,ell⟩
#print axioms standard
#print axioms ellipticReduction
end LiuGlobalTransfer.Levi
