import Conjectures.LanglandsBridges.Assembly.WeilScalarTransfer
namespace LiuGlobalTransfer
set_option maxHeartbeats 6000000
set_option maxRecDepth 7000
theorem complementOnKernel {Γ k : Type} [Group Γ] [Field k] [CharZero k] [IsAlgClosed k]
    {n : ℕ} (W : Subgroup Γ) (d : Γ →* Equiv.Perm (Fin n))
    (ρ : Γ → (Matrix (Fin n) (Fin n) k)ˣ)
    (coc : ∀ g ∈ W, ∀ a ∈ W, (ρ (g*a)).val = (ρ g).val *
      (Matrix.of fun i j => (ρ a).val (d g⁻¹ i) (d g⁻¹ j)))
    (red : ReductiveClosure (fun g => g ∈ W) (fun g => ρ g * TJ.perm k d g))
    (Y : Submodule k (Fin n → k))
    (hy : ∀ g ∈ W, d g = 1 → ∀ x ∈ Y, (ρ g).val.mulVec x ∈ Y) :
    ∃ Z : Submodule k (Fin n → k),
      (∀ g ∈ W, d g = 1 → ∀ x ∈ Z, (ρ g).val.mulVec x ∈ Z) ∧ IsCompl Y Z := by
  let P := TJ.perm k d
  let R : W → (Matrix (Fin n) (Fin n) k)ˣ := fun g => ρ g.val * P g.val
  have hm (g a : W) : R (g*a) = R g * R a := by
    apply Units.ext
    exact (TwW.coc P g.val a.val _ _ _).mp
      ((coc g.val g.property a.val a.property).trans
        (congrArg ((ρ g.val).val * ·) (TJ.permAct d g.val (ρ a.val).val).symm))
  let r := MonoidHom.mk' R hm
  let T : W →* Module.End k (Fin n → k) :=
    Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp r)
  have spl : Exc1198.splitOn T ⊤ := by
    intro X _ hx
    obtain ⟨Z,hz,hc⟩ := complementOfClosure _ _ red X (fun g hg => hx ⟨g,hg⟩)
    exact ⟨Z,fun g => hz _ g.property,hc.disjoint,hc.sup_eq_top⟩
  let N := (d.comp W.subtype).ker
  have eq (g : W) (hg : g ∈ N) (x : Fin n → k) : T g x = (ρ g.val).val.mulVec x := by
    change (ρ g.val * P g.val).val.mulVec x = _
    rw [show P g.val = 1 from TwW.perOne d g.val hg,mul_one]
  obtain ⟨Z,hz,disj,sup⟩ := Exc1198.clifford T N (by infer_instance) (U:=⊤)
    (fun _ _ _ => Submodule.mem_top) spl Y le_top (by
      intro g x hx
      rw [eq _ g.property]
      exact hy _ g.val.property g.property x hx)
  refine ⟨Z,?_,disj,codisjoint_iff.mpr sup⟩
  intro g hg hd x hx
  rw [← eq (⟨g,hg⟩ : W) hd]
  exact hz ⟨⟨g,hg⟩,hd⟩ x hx

def FullMonodromyReciprocity : Prop := (by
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
      (∀ a b: X, (a,b)∈D ↔ root a ∧ pair a b=2 ∧
        ∃ g∈G, ∀ t: (J → Rˣ), g.val * T w t * g.inv =
          T w (fun i => t i / ev t a ^ b i))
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
    let deg := fun (a: X) i => pair (w i) a
    let pos := D.filter fun d => 0 < pair d.1 h
    let fix := fun a => ∀ g i, deg a (σ g i)=deg a i
    let simple := fun d: X × X => d∈pos ∧ ∀ a∈pos, ∀ b∈pos, d.1 ≠ a.1 + b.1
    p ≠ l → 0 < n → (∀ g, g∈G ↔ eqs g) →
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
    ReductiveClosure (fun g : Γ => g ∈ W) (fun g => (ρ g).val * TJ.perm k τ g) →
    let elliptic := ∃ R: Finset L, ∀ b: L,
      (∀ g∈W, b.val.val * (ρ g).val.val=(ρ g).val.val * act g b.val.val) →
      ∃ a∈R, b*a⁻¹∈Subgroup.center L ∧ ∀ g, act g (b*a⁻¹).val.val=(b*a⁻¹).val.val
    (∀ v, (V v).comap (algebraMap F B)=v.val) → Uᶜ.Finite →
    ∃ (H: ∀ v, Subgroup (M (E v))ˣ) (K: ∀ v, Subgroup ↥(H v)),
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v: Set (H v))) Filter.cofinite
    let rat := fun x: A => ∃ y, desc y ∧ ∀ v i j, (x v).val.val i j=inc v (y i j)
    let tr := fun (a: A) (f: A → ℂ) (x: A) => f (x*a)
    let span := fun f => Submodule.span ℂ (Set.range fun a => tr a f)
    let rad := fun b (x: A) => ∀ v i j, deg b i ≤ deg b j →
      (x v).val.val i j=(1: M (E v)) i j
    (∀ v g, g∈H v ↔ eqs g ∧ g.val∈loc v) ∧
    (∀ v, ∀ g: H v, g∈K v ↔ ∀ i j, g.val.val i j∈O v ∧ g.val.inv i j∈O v) ∧
    ∃ (f: A → ℂ) (N: Submodule ℂ (A → ℂ)),
      N ≤ span f ∧ f ∉ N ∧ (∀ g∈N, ∀ a, tr a g∈N) ∧ (∀ b, rat b → ∀ x, f (b*x)=f x) ∧
      (∀ a: A, (∀ v∈U, a v∈K v) → (∀ v ∉ U, a v=1) → tr a f=f) ∧
      (∀ g∈span f, IsLocallyConstant (fun a => tr a g) ∧ (g ∉ N → span g ⊔ N=span f)) ∧
      (∀ J: Subgroup A, IsOpen (J: Set A) → ∃ Y: Submodule ℂ (A → ℂ),
        FiniteDimensional ℂ Y ∧ ∀ g∈span f, (∀ j∈J, tr j g=g) → g∈Y) ∧
      (elliptic → N=⊥ ∧
      (∀ b, fix b → (∃ d∈D, pair d.1 b ≠ 0) → ∀ x: A, ∃ R: Finset A,
        R.Nonempty ∧ (∀ y∈R, rad b y) ∧ ∀ z, rad b z → (∑ y∈R, f (y*z*x))=0)) ∧
      ∀ v∈U,
        let fr := fun g: (V v).decompositionSubgroup F =>
          ∀ x: V v, (V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
        let base := closure (Set.range fun x: F => inc v (algebraMap F B x))
        let unif := fun t: E v => t∈base ∧ t ≠ 0 ∧ (∀ x∈base,
          (x∈O v ∧ (x=0 ∨ x⁻¹ ∉ O v)) ↔ ∃ y∈base, y∈O v ∧ x=t*y)
        (∃ g, fr g) ∧ (∃ t, unif t) ∧ ∀ g, fr g → g.val∈W ∧ ∀ t, unif t →
        let upper := fun (b: H v) (e: X) => ∀ i j, deg h i ≤ deg h j →
          b.val.val i j=if i=j then t ^ deg e i else 0
        (∀ x: H v, ∃ b e, upper b e ∧ ∃ a∈K v, x=b*a) ∧
        ∃ (z: J → kˣ) (φ: H v → ℂ),
          (∃ a b: L, let s := a.val.val * T u z * act g.val a.val.inv
            (b.val.val-1)^n=0 ∧ b.val.val*s=s*act g.val b.val.val ∧ (ρ g.val).val.val=b.val.val*s) ∧
          (∀ b e, upper b e →
            ∀ a∈K v, φ (b*a)=(∏ i, ι (z i).val ^ e i) *
              (Real.sqrt (q v: ℝ): ℂ) ^ (-(∑ d∈pos, pair d.1 e))) ∧
          ∀ b: H v,
            let reps := fun R: Finset (H v) =>
              (∀ a∈R, a∈DoubleCoset.doubleCoset b (K v) (K v)) ∧
              ∀ a: H v, a∈DoubleCoset.doubleCoset b (K v) (K v) →
                ∃! y: ↥R, y.val⁻¹ * a∈K v
            (∃ R, reps R) ∧ ∀ R, reps R →
              (∑ y∈R, tr (RestrictedProduct.mulSingle K v y) f) - (∑ y∈R, φ y) • f∈N)

theorem reciprocityOfFullMonodromy (hd : TargetCriterion) : FullMonodromyReciprocity := by
  classical
  have hu := uniformFromDetection (targetDetection hd)
  unfold UniformReciprocity at hu
  unfold FullMonodromyReciprocity
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L ρ V σ τ E O inc desc loc act C eqs U deg pos fix simple
    hpl hn eq gm lm reg op fx equiv pinL pinG coc cont coeff red elliptic hv fin
  refine hu p l n r F k ι S w u D h G L ρ V σ τ hpl hn eq gm lm reg op fx equiv pinL pinG
    coc cont coeff ?_ hv fin
  intro Y hy
  let _ : CharZero k := ⟨by
    intro a b hab
    have h := congrArg ι hab
    simpa using h⟩
  obtain ⟨W₀,hw⟩ := AC.weilGroup p F
  have ew : ∀ g : Γ, g ∈ W₀ ↔ g ∈ W := fun g => Set.ext_iff.mp hw g
  have hred : ReductiveClosure (fun g => g ∈ W₀) (fun g => (ρ g).val * TJ.perm k τ g) := by
    change ReductiveClosure (fun g => g ∈ (W₀ : Set Γ)) _
    rw [hw]
    exact red
  obtain ⟨Z,hz,co⟩ := complementOnKernel W₀ τ (fun g => (ρ g).val)
    (fun g hg a ha => coc g ((ew _).mp hg) a ((ew _).mp ha)) hred Y
    (fun g hg e => hy g ((ew _).mp hg) ((equiv g).1.mpr e))
  exact ⟨Z,fun g hg e => hz g ((ew _).mpr hg) ((equiv g).1.mp e),co⟩
#print axioms complementOnKernel
#print axioms reciprocityOfFullMonodromy
end LiuGlobalTransfer
