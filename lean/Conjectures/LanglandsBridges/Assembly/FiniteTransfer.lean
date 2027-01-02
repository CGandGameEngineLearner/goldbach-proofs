import Conjectures.LanglandsBridges.Assembly.LiuInnerTransfer
import Conjectures.LanglandsBridges.V4SphericalShortSumsGlobalConstituent
namespace LiuGlobalTransfer
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

def ShortSums : Prop := (by
  classical
  exact
    ∀ (A I B : Type) [Group A] [TopologicalSpace A]
      (rat good : A → Prop) (rad : B → A → Prop) (elliptic : Prop)
      (X V : Submodule ℂ (A → ℂ)) [FiniteDimensional ℂ V]
      (R : I → Finset A) (c : I → ℂ),
    let tr := fun (a : A) (f : A → ℂ) (x : A) => f (x*a)
    let span := fun f => Submodule.span ℂ (Set.range fun a => tr a f)
    let stable := fun Y : Submodule ℂ (A → ℂ) => ∀ f∈Y, ∀ a, tr a f∈Y
    let adm := fun Y : Submodule ℂ (A → ℂ) =>
      ∀ J : Subgroup A, IsOpen (J : Set A) → ∃ L : Submodule ℂ (A → ℂ),
        FiniteDimensional ℂ L ∧ ∀ f∈Y, (∀ j∈J, tr j f=f) → f∈L
    let cusp := fun f : A → ℂ => ∀ b : B, ∀ x : A, ∃ S : Finset A,
      S.Nonempty ∧ (∀ y∈S, rad b y) ∧ ∀ z, rad b z → (∑ y∈S, f (y*z*x))=0
    let T := fun i (f : A → ℂ) => ∑ a∈R i, tr a f
    V ≤ X → stable X → adm X →
    (∀ f∈X, (∀ b, rat b → ∀ x, f (b*x)=f x) ∧ IsLocallyConstant (fun a => tr a f)) →
    (∀ f∈V, ∀ a, good a → tr a f=f) →
    (∀ i, ∀ f∈V, T i f∈V ∧ ∀ j, T i (T j f)=T j (T i f)) →
    (elliptic →
      (∀ f∈X, cusp f) ∧
      ∀ Y : Submodule ℂ (A → ℂ), Y ≤ X → stable Y →
        ∃ Z : Submodule ℂ (A → ℂ), stable Z ∧ Disjoint Y Z ∧ Y ⊔ Z = X) →
    (∀ m : ℕ, m ≤ Module.finrank ℂ V → ∀ a : Fin m → I,
      ∃ (w : A → ℂ) (Z : Submodule ℂ (A → ℂ)), w∈V ∧ Z ≤ X ∧ stable Z ∧ w∉Z ∧
        (∑ j, (T (a j) w - c (a j) • w))∈Z) →
    ∃ (w f : A → ℂ) (N : Submodule ℂ (A → ℂ)),
      w∈V ∧ w ≠ 0 ∧ (∀ i, T i w = c i • w) ∧
      f∈span w ∧ span f ≤ X ∧ N ≤ span f ∧ f∉N ∧ stable N ∧
      (∀ b, rat b → ∀ x, f (b*x)=f x) ∧
      (∀ a, good a → tr a f=f) ∧
      (∀ g∈span f, IsLocallyConstant (fun a => tr a g) ∧ (g∉N → span g ⊔ N=span f)) ∧
      adm (span f) ∧ (elliptic → N=⊥ ∧ ∀ g∈span f, cusp g) ∧
      (∀ i, T i f = c i • f) ∧
      ∀ (m : ℕ) (b : Fin m → A) (z : Fin m → ℂ),
        (∑ j, z j • tr (b j) w)=0 → (∑ j, z j • tr (b j) f)=0)
def FiniteDetection : Prop := (by
  classical
  exact
    ∀ (p l n r:ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι:k ≃+* ℂ),
    let I := Fin n
    let J := Fin r
    let X := J→ ℤ
    let M := fun R:Type => Matrix I I R
    let pair := fun a b:X => ∑ i,a i * b i
    let ev := fun {R:Type} [Field R] (t:J→ Rˣ) (x:X) => ∏ i,t i ^ x i
    let T := fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R) => t≠0∧
      (∀ i j,t i j≠0→ m i - m j=a)∧
      ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0)→
        (MvPolynomial.eval₂ (Polynomial.C:R →+*  Polynomial R)
          (fun i => Polynomial.C (coord (1:M R) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
        (w:I→ X) (D:Finset (X × X)) =>
      let van := fun f:MvPolynomial Z R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a:X => a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f ∨ van h)∧
      (∀ g:(M R)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G)∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥)∧
      (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i * w i j)∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t)∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t)∧
      (∀ a b:X,(a,b)∈D↔root a∧pair a b=2∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv=
          T w (fun i => t i / ev t a ^ b i))
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v:ValuationSubring F // IsDiscreteValuationRing v}
    let q := fun v:P => Nat.card (IsLocalRing.ResidueField v.val)
    let c := fun x:B => ∃ d:ℕ,0 < d∧x ^ (p ^ d)=x
    let geom := {g:Γ | ∀ x,c x→ g x=x}
    let W := {g:Γ | ∃ d:ℕ,(∀ x,c x→ g x=x ^ (p ^ d)) ∨
      (∀ x,c x→ (g⁻¹) x=x ^ (p ^ d))}
    ∀ (S:Set (MvPolynomial Z ℤ)) (w u:I→ X) (D:Finset (X × X)) (h:X)
      (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ) (ρ:Γ→ L)
      (V:P→ ValuationSubring B) (σ τ:Γ →*  Equiv.Perm I),
    let E := fun v:P => (V v).valuation.Completion
    let O := fun v:P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x:B) => (↑(WithVal.toVal (V v).valuation x):E v)
    let desc := fun a:M B => (∀ i j,IsSeparable F (a i j))∧∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
    let loc := fun v => closure {a:M (E v) | ∃ b,desc b∧∀ i j,a i j=inc v (b i j)}
    let act := fun (g:Γ) (a:M k) => Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
    let C := fun g => σ g=1
    let eqs := fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let U := {v:P | ∀ g∈(V v).inertiaSubgroup F,C g.val∧ρ g.val=1}
    let stable := fun Y:Submodule k (I→ k) =>
      ∀ g∈W,C g→ ∀ x∈Y,(ρ g).val.val.mulVec x∈Y
    let deg := fun (a:X) i => pair (w i) a
    let pos := D.filter fun d => 0 < pair d.1 h
    let fix := fun a => ∀ g i,deg a (σ g i)=deg a i
    let simple := fun d:X × X => d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    p≠l→0 < n→ (∀ g,g∈G↔eqs g)→
    model B G w D→ model k L u (D.image Prod.swap)→
    (∀ d∈D,pair d.1 h≠0)→
    IsOpen (σ.ker:Set Γ)→ fix h→
    (∀ g:Γ,(C g↔τ g=1)∧
      (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j)∧
      (∀ x∈L,∃ y∈L,y.val=act g x.val)∧
      (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j))∧
      ((∀ i,w (σ g i)=w i)→ C g))→
    (∀ d,simple d→ ∀ t,pin L u d.2 t→ ∀ g,
      (∀ i,pair (w (σ g i)) d.2=pair (w i) d.2)→ act g t=t)→
    (∀ d,simple d→ ∀ t,pin G w d.1 t→ ∀ g,
      (∀ i,pair d.1 (u (τ g i))=pair d.1 (u i))→ ∀ i j,t (σ g i) (σ g j)=t i j)→
    (∀ g∈W,∀ a∈W,(ρ (g*a)).val.val=(ρ g).val.val * act g (ρ a).val.val)→
    (∀ i j,ContinuousOn (fun g => (ρ g).val.val i j) geom)→
    (∃ A:Subalgebra (Padic l) k,FiniteDimensional (Padic l) A∧
      ∀ g∈W,∀ i j,(ρ g).val.val i j∈A)→
    (∀ Y,stable Y→ ∃ Y',stable Y'∧IsCompl Y Y')→
    let elliptic := ∃ R:Finset L,∀ b:L,
      (∀ g∈W,b.val.val * (ρ g).val.val=(ρ g).val.val * act g b.val.val)→
      ∃ a∈R,b*a⁻¹∈Subgroup.center L∧∀ g,act g (b*a⁻¹).val.val=(b*a⁻¹).val.val
    (∀ v,(V v).comap (algebraMap F B)=v.val)→ Uᶜ.Finite→
    ∃ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
    let rat := fun x:A => ∃ y,desc y∧∀ v i j,(x v).val.val i j=inc v (y i j)
    let tr := fun (a:A) (f:A→ ℂ) (x:A) => f (x*a)
    let rad := fun b (x:A) => ∀ v i j,deg b i≤deg b j→
      (x v).val.val i j=(1:M (E v)) i j
    (∀ v g,g∈H v↔eqs g∧g.val∈loc v)∧
    (∀ v,∀ g:H v,g∈K v↔ ∀ i j,g.val.val i j∈O v∧g.val.inv i j∈O v)∧
    let Y := Submodule ℂ (A→ ℂ)
    let st := fun W:Y => ∀ f∈W,∀ a,tr a f∈W
    let Op := fun (R:Finset A) (f:A→ ℂ) => ∑ a∈R,tr a f
    ∃ (Z Q:Y) (Λ:Set (Finset A × ℂ)),
    Q≤Z∧FiniteDimensional ℂ Q∧st Z∧
    (∀ f∈Z,(∀ b,rat b→ ∀ x,f (b*x)=f x)∧IsLocallyConstant (fun a => tr a f))∧
    (∀ J:Subgroup A,IsOpen (J:Set A)→ ∃ L:Y,
      FiniteDimensional ℂ L∧∀ g∈Z,(∀ j∈J,tr j g=g)→ g∈L)∧
    (∀ f∈Q,∀ a:A,(∀ v∈U,a v∈K v)→ (∀ v∉U,a v=1)→ tr a f=f)∧
    (∀ i∈Λ,∀ f∈Q,Op i.1 f∈Q∧∀ j∈Λ,Op i.1 (Op j.1 f)=Op j.1 (Op i.1 f))∧
    (elliptic→
      (∀ W:Y,W≤Z→ st W→ ∃ L:Y,st L∧Disjoint W L∧W⊔L=Z)∧
      ∀ f∈Z,∀ b,fix b→ (∃ d∈D,pair d.1 b≠0)→ ∀ x:A,∃ R:Finset A,
      R.Nonempty∧(∀ y∈R,rad b y)∧∀ z,rad b z→ (∑ y∈R,f (y*z*x))=0)∧
    (∀ m:ℕ,m≤Module.finrank ℂ Q→ ∀ a:Fin m→ Λ,∃ (f:A→ ℂ) (N:Y),
      f∈Q∧N≤Z∧st N∧f∉N∧(∑ j,(Op (a j).val.1 f-(a j).val.2 • f))∈N)∧
      ∀ v∈U,
        let fr := fun g:(V v).decompositionSubgroup F =>
          ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
        let base := closure (Set.range fun x:F => inc v (algebraMap F B x))
        let unif := fun t:E v => t∈base∧t≠0∧(∀ x∈base,
          (x∈O v∧(x=0 ∨ x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
        (∃ g,fr g)∧(∃ t,unif t)∧∀ g,fr g→ g.val∈W∧∀ t,unif t→
        let upper := fun (b:H v) (e:X) => ∀ i j,deg h i≤deg h j→
          b.val.val i j=if i=j then t ^ deg e i else 0
        (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a)∧
        ∃ (z:J→ kˣ) (φ:H v→ ℂ),
          (∃ a b:L,let s := a.val.val * T u z * act g.val a.val.inv
            (b.val.val-1)^n=0∧b.val.val*s=s*act g.val b.val.val∧(ρ g.val).val.val=b.val.val*s)∧
          (∀ b e,upper b e→
            ∀ a∈K v,φ (b*a)=(∏ i,ι (z i).val ^ e i) *
              (Real.sqrt (q v:ℝ):ℂ) ^ (-(∑ d∈pos,pair d.1 e)))∧
          ∀ b:H v,
            let reps := fun R:Finset (H v) =>
              (∀ a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v))∧
              ∀ a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v)→
                ∃! y:↥R,y.val⁻¹ * a∈K v
            (∃ R,reps R)∧∀ R,reps R→
              (R.image (RestrictedProduct.mulSingle K v),∑ y∈R,φ y)∈Λ)
def UniformReciprocity : Prop := (by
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
    let stable := fun Y: Submodule k (I → k) =>
      ∀ g∈W, C g → ∀ x∈Y, (ρ g).val.val.mulVec x∈Y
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
    (∀ Y, stable Y → ∃ Y', stable Y' ∧ IsCompl Y Y') →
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

private theorem self_span {A : Type} [Group A] (f : A → ℂ) :
    f ∈ Submodule.span ℂ (Set.range fun a : A => fun x => f (x*a)) := by
  apply Submodule.subset_span
  exact ⟨1,by simp⟩

theorem uniformFromDetection (hd : FiniteDetection) : UniformReciprocity := by
  classical
  unfold UniformReciprocity
  unfold FiniteDetection at hd
  have hs : ShortSums := Conjectures.LanglandsBridges.V4SphericalShortSumsGlobalConstituent
  unfold ShortSums at hs
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L ρ V σ τ E O inc desc loc act C eqs U stable deg pos fix simple
    hpl hn eq gm lm reg op fx equiv pinL pinG coc cont coeff ss elliptic hv fin
  obtain ⟨H,K,hH,hK,Z₀,Q,Λ,hq,fd,st,sm,adm,good,comm,ell,test,places⟩ :=
    hd p l n r F k ι S w u D h G L ρ V σ τ hpl hn eq gm lm reg op fx equiv pinL pinG
      coc cont coeff ss hv fin
  refine ⟨H,K,?_⟩
  intro A rat tr span rad
  refine ⟨hH,hK,?_⟩
  let B₁ := {b : X // fix b ∧ ∃ d∈D, pair d.1 b ≠ 0}
  let ok := fun a : A => (∀ v∈U, a v∈K v) ∧ (∀ v ∉ U, a v=1)
  let _ : FiniteDimensional ℂ Q := fd
  obtain ⟨_,f,N,_,_,_,_,_,sub,ne,inv,left,right,smooth,ad,cusp,eigen,_⟩ :=
    hs A Λ B₁ rat ok (fun b => rad b.val) elliptic Z₀ Q
      (fun i => i.val.1) (fun i => i.val.2) hq st adm sm
      (fun f hf a ha => good f hf a ha.1 ha.2)
      (fun i f hf => ⟨(comm _ i.property f hf).1,fun j => (comm _ i.property f hf).2 _ j.property⟩)
      (fun he => ⟨fun f hf b => (ell he).2 f hf b.val b.property.1 b.property.2,(ell he).1⟩) test
  refine ⟨f,N,sub,ne,inv,left,fun a ha hb => right a ⟨ha,hb⟩,smooth,ad,?_,?_⟩
  · intro he
    have hf : f ∈ span f := self_span f
    exact ⟨(cusp he).1,fun b hb hD => (cusp he).2 f hf ⟨b,hb,hD⟩⟩
  intro v h fr base unif
  obtain ⟨fr₀,t₀,pg⟩ := places v h
  refine ⟨fr₀,t₀,?_⟩
  intro g hg
  refine ⟨(pg g hg).1,?_⟩
  intro t ht upper
  obtain ⟨iwa,z,φ,cls,norm,reps⟩ := (pg g hg).2 t ht
  refine ⟨iwa,z,φ,cls,norm,?_⟩
  intro b rep
  refine ⟨(reps b).1,?_⟩
  intro R hr
  have inj := RestrictedProduct.mulSingle_injective K v
  have e : (∑ a ∈ R.image (RestrictedProduct.mulSingle K v), tr a f) = (∑ y∈R, φ y) • f :=
    eigen ⟨_,(reps b).2 R hr⟩
  rw [Finset.sum_image inj.injOn] at e
  rw [e,sub_self]
  exact N.zero_mem

#print axioms uniformFromDetection
theorem transferFromDetection (ha : InnerParameter) (hd : FiniteDetection) :
  (by
  classical
  exact
    ∀ (p l n r:ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι:k ≃+* ℂ),
    let I:=Fin n
    let J:=Fin r
    let X:=J→ ℤ
    let M:=fun R:Type=>Matrix I I R
    let pair:=fun a b:X=>∑ i,a i * b i
    let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
    let T:=fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i=>(ev t (w i)).val
    let Z:=Bool × I × I
    let coord:=fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin:=fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R)=>t≠0 ∧
      (∀ i j,t i j≠0→ m i - m j=a) ∧
      ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
          (fun i=>Polynomial.C (coord (1:M R) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
        (w:I→ X) (D:Finset (X × X)) =>
      let van:=fun f:MvPolynomial Z R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root:=fun a:X=>a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f∨van h) ∧
      (∀ g:(M R)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G) ∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥) ∧
      (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i))
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
    let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
    let c:=fun x:B=>∃ d:ℕ,0 < d∧x ^ (p ^ d)=x
    let geom:={g:Γ | ∀ x,c x→ g x=x}
    let W:={g:Γ | ∃ d:ℕ,(∀ x,c x→ g x=x ^ (p ^ d)) ∨
      (∀ x,c x→ (g⁻¹) x=x ^ (p ^ d))}
    ∀ (S:Set (MvPolynomial Z ℤ)) (w u:I→ X) (D:Finset (X × X)) (h:X)
      (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ) (d:Γ→ G)
      (V:P→ ValuationSubring B) (σ τ:Γ →* Equiv.Perm I),
    let E:=fun v:P=>(V v).valuation.Completion
    let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
    let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
    let tw:=fun (a:G) (g:Γ) (x:M B)=>a.val.val * (Matrix.of fun i j =>
      g (x (σ g⁻¹ i) (σ g⁻¹ j))) * a.val.inv
    let sep:=fun x:M B=>∀ i j,IsSeparable F (x i j)
    let desc:=fun (e:Γ→ G) x=>sep x∧∀ g,tw (e g) g x=x
    let loc:=fun e v=>closure {a:M (E v) | ∃ b,desc e b∧∀ i j,a i j=inc v (b i j)}
    let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
    let C:=fun g=>σ g=1
    let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg:=fun (a:X) i=>pair (w i) a
    let pos:=D.filter fun d=>0 < pair d.1 h
    let fix:=fun a=>∀ g i,deg a (σ g i)=deg a i
    let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    p≠l→ 0 < n→ (∀ g,g∈G↔eqs g) →
    model B G w D→ model k L u (D.image Prod.swap) →
    (∀ d∈D,pair d.1 h≠0) →
    IsOpen (σ.ker:Set Γ)→ fix h →
    (∀ g:Γ,(C g↔τ g=1) ∧
      (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L,∃ y∈L,y.val=act g x.val) ∧
      (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i,w (σ g i)=w i)→ C g)) →
    (∀ d,simple d→ ∀ t,pin L u d.2 t→ ∀ g,
      (∀ i,pair (w (σ g i)) d.2=pair (w i) d.2)→ act g t=t) →
    (∀ d,simple d→ ∀ t,pin G w d.1 t→ ∀ g,
      (∀ i,pair d.1 (u (τ g i))=pair d.1 (u i))→ ∀ i j,t (σ g i) (σ g j)=t i j) →
    IsLocallyConstant d →
    (∀ g x,x∈G→ sep x.val→ sep (tw (d g) g x.val)) →
    (∀ g h,∀ x∈G,tw (d (g*h)) (g*h) x.val=tw (d g) g (tw (d h) h x.val)) →
    (∀ v,(V v).comap (algebraMap F B)=v.val) →
    ∀ (j:∀ v,(M (E v))ˣ) (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let qs:=fun v (a:(M (E v))ˣ)=>eqs a∧∀ x:(M (E v))ˣ,eqs x →
      (a.inv*x.val*a.val∈loc d v↔x.val∈loc (fun _=>1) v)
    (∀ v,eqs (j v)∧((∃ a,qs v a)→ qs v (j v))) →
    (∀ᶠ v in Filter.cofinite,∀ a b,(j v).val a b∈O v∧(j v).inv a b∈O v) →
    (∀ v g,g∈H v↔eqs g∧(j v).inv*g.val*(j v).val∈loc d v) →
    (∀ v,∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v) →
    let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
    let rat:=fun x:A=>∃ y,desc d y∧∀ v,
      (x v).val.val=(j v).val*(Matrix.of fun a b=>inc v (y a b))*(j v).inv
    let tr:=fun (a:A) (f:A→ ℂ) (x:A)=>f (x*a)
    let span:=fun f=>Submodule.span ℂ (Set.range fun a=>tr a f)
    ∀ (f:A→ ℂ) (N:Submodule ℂ (A→ ℂ)),
    let U:={v:P | qs v (j v)∧(∀ g∈(V v).inertiaSubgroup F,C g.val) ∧
      ∃ z∈span f,z∉N∧∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N}
    N ≤ span f→ f∉N→ (∀ g∈N,∀ a,tr a g∈N)→ (∀ b,rat b→ ∀ x,f (b*x)=f x) →
      (∀ g∈span f,IsLocallyConstant (fun a=>tr a g)∧(g∉N→ span g ⊔ N=span f)) →
      (∀ J:Subgroup A,IsOpen (J:Set A)→ ∃ Y:Submodule ℂ (A→ ℂ),
        FiniteDimensional ℂ Y∧∀ g∈span f,(∀ j∈J,tr j g=g)→ g∈Y) →
    let Source := fun ρ : Γ → L =>
      let stable:=fun Y:Submodule k (I→ k) =>
        ∀ g∈W,C g→ ∀ x∈Y,(ρ g).val.val.mulVec x∈Y
      (∀ g∈W,∀ a∈W,(ρ (g*a)).val.val=(ρ g).val.val * act g (ρ a).val.val) ∧
      (∀ i j,ContinuousOn (fun g=>(ρ g).val.val i j) geom) ∧
      (∃ A:Subalgebra (Padic l) k,FiniteDimensional (Padic l) A ∧
        ∀ g∈W,∀ i j,(ρ g).val.val i j∈A) ∧
      (∀ Y,stable Y→ ∃ Y',stable Y'∧IsCompl Y Y') ∧
      (∀ v∈U,∀ g∈(V v).inertiaSubgroup F,ρ g.val=1) ∧
        ∀ v∈U,
          let fr:=fun g:(V v).decompositionSubgroup F =>
            ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
          let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
          let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
            (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
          (∃ g,fr g)∧(∃ t,unif t)∧∀ g,fr g→ g.val∈W∧∀ t,unif t →
          let upper:=fun (b:H v) (e:X)=>∀ i j,deg h i ≤ deg h j →
            b.val.val i j=if i=j then t ^ deg e i else 0
          (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a) ∧
          ∃ (z:J→ kˣ) (φ:H v→ ℂ),
            (∃ a b:L,let s:=a.val.val * T u z * act g.val a.val.inv
              (b.val.val-1)^n=0∧b.val.val*s=s*act g.val b.val.val∧(ρ g.val).val.val=b.val.val*s) ∧
            (∀ b e,upper b e →
              ∀ a∈K v,φ (b*a)=(∏ i,ι (z i).val ^ e i) *
                (Real.sqrt (q v:ℝ):ℂ) ^ (-(∑ d∈pos,pair d.1 e))) ∧
            ∀ b:H v,
              let reps:=fun R:Finset (H v) =>
                (∀ a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v)) ∧
                ∀ a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v) →
                  ∃! y:↥R,y.val⁻¹ * a∈K v
              (∃ R,reps R)∧∀ R,reps R →
                ∀ z∈span f,(∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N) →
                (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) z) - (∑ y∈R,φ y) • z∈N
    Uᶜ.Finite ∧ ∃ ρ : Γ → L, Source ρ ∧
    let orig := U
    let G := L
    let σ := τ
    let M := Matrix I I k
    let D := Γ →* Equiv.Perm I
    let act := fun (d : D) (g : Γ) (x : M) =>
      Matrix.of fun i j => x (d g⁻¹ i) (d g⁻¹ j)
    let coord := fun (x : Mˣ) (i : Bool × I × I) =>
      if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
    let _closed := fun (H : Subgroup Mˣ) =>
      ∀ x : Mˣ, (∀ f : MvPolynomial (Bool × I × I) k,
        (∀ y ∈ H, MvPolynomial.eval (coord y) f = 0) →
          MvPolynomial.eval (coord x) f = 0) → x ∈ H
    let _action := fun (H : Subgroup Mˣ) (d : D) =>
      IsOpen (d.ker : Set Γ) ∧ ∀ g : Γ, ∀ x ∈ H, ∃ y ∈ H, y.val = act d g x.val
    let ss := fun x : M => ∃ b : Mˣ, ∀ i j, i ≠ j → (b.val * x * b.inv) i j = 0
    let twistSS := fun (d : D) (g : Γ) (x : M) =>
      ∃ m : ℕ, 0 < m ∧ d (g^m) = 1 ∧
        ss (((List.range m).map fun i => act d (g^i) x).prod)
    let cocycle := fun (H : Subgroup Mˣ) (d : D) (r : Γ → H) =>
      ∀ g ∈ W, ∀ h ∈ W, (r (g*h)).val.val = (r g).val.val * act d g (r h).val.val
    let jordan := fun (H : Subgroup Mˣ) (d : D) (g : Γ) (x u s : H) =>
      (u.val.val - 1)^n = 0 ∧ twistSS d g s.val.val ∧
      u.val.val * s.val.val = s.val.val * act d g u.val.val ∧ x = u*s
    ∀ (H : Subgroup Mˣ) (τ : D) (f : G →* H) (a : Γ → H),
    let base := {v : P | ∀ g ∈ (V v).inertiaSubgroup F, τ g.val = 1}
    let origGood := {v ∈ orig ∩ base | ∀ g ∈ (V v).inertiaSubgroup F, a g.val = 1}
    let ψ := fun g => f (ρ g) * a g
    (∀ i j, ∃ b : MvPolynomial (Bool × I × I) k,
      ∀ x : G, (f x).val.val i j = MvPolynomial.eval (coord x.val) b) →
    cocycle H τ a →
    (∀ i j, ContinuousOn (fun g => ι ((a g).val.val i j)) geom) →
    (∀ g ∈ W, twistSS τ g (a g).val.val) →
    (∀ g ∈ W, ∀ x y : G, y.val.val = act σ g x.val.val →
      (f y).val.val * (a g).val.val = (a g).val.val * act τ g (f x).val.val) →
    let matched : Prop :=
      origGoodᶜ.Finite ∧
      (∀ g ∈ W, ∀ u s, jordan G σ g (ρ g) u s →
        jordan H τ g (ψ g) (f u) (f s * a g)) ∧

      (∀ g ∈ W, ∀ (b : G) (z : I → kˣ) (u : G) (c : H) (t : I → kˣ) (v : H),
        let x := b.val.val * Matrix.diagonal (fun i => (z i).val) * act σ g b.val.inv
        let y := c.val.val * Matrix.diagonal (fun i => (t i).val) * act τ g c.val.inv
        (u.val.val - 1)^n = 0 → u.val.val*x = x*act σ g u.val.val →
        (ρ g).val.val = u.val.val*x →
        (v.val.val - 1)^n = 0 → v.val.val*y = y*act τ g v.val.val →
        (ψ g).val.val = v.val.val*y →
        ∃ s : G, s.val.val = x ∧ (f s * a g).val.val = y)
    ∀ r : ℕ,
    let J := Fin r
    let X := J → ℤ
    let M := fun R: Type => Matrix I I R
    let pair := fun a b: X => ∑ i, a i * b i
    let ev := fun {R: Type} [Field R] (t: J → Rˣ) (x: X) => ∏ i, t i ^ x i
    let torus := fun {R: Type} [Field R] (w: I → X) (t: J → Rˣ) =>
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
      (∀ t: (J → Rˣ), ∃ g∈G, g.val=torus w t) ∧
      (∀ g∈G, (∀ t: (J → Rˣ), Commute g.val (torus w t)) → ∃ t, g.val=torus w t) ∧
      (∀ a b: X, (a,b)∈D ↔ root a ∧ pair a b=2 ∧
        ∃ g∈G, ∀ t: (J → Rˣ), g.val * torus w t * g.inv =
          torus w (fun i => t i / ev t a ^ b i))
    let q := fun v: P => Nat.card (IsLocalRing.ResidueField v.val)
    let L := H
    ∀ (S: Set (MvPolynomial Z ℤ)) (w u: I → X) (D: Finset (X × X)) (h: X)
      (G: Subgroup (M B)ˣ)
      (σ: Γ →* Equiv.Perm I),
    let ρ := ψ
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
    (∀ g, g∈G ↔ eqs g) →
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
    let elliptic := ∃ R: Finset L, ∀ b: L,
      (∀ g∈W, b.val.val * (ρ g).val.val=(ρ g).val.val * act g b.val.val) →
      ∃ a∈R, b*a⁻¹∈Subgroup.center L ∧ ∀ g, act g (b*a⁻¹).val.val=(b*a⁻¹).val.val
    matched ∧ origGood ⊆ U ∧ Uᶜ.Finite ∧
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
          (∃ a b: L, let s := a.val.val * torus u z * act g.val a.val.inv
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
              (∑ y∈R, tr (RestrictedProduct.mulSingle K v y) f) - (∑ y∈R, φ y) • f∈N) := by
  classical
  unfold InnerParameter at ha
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L d V σ τ E O inc tw sep desc loc act C eqs deg pos fix simple
    hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K qs hj jint hH hK
    A rat tr span f N U sub nonzero inv left smooth adm Source
  obtain ⟨hu, ρ, hρ⟩ := ha p l n r F k ι S w u D h G L d V σ τ hpl hn eq gm lm
    reg op fx equiv pinL pinG dc ds dg hv j H K hj jint hH hK f N sub nonzero inv left smooth adm
  refine ⟨hu, ρ, hρ, ?_⟩
  intro orig G' σ' M' D' act' coord' closed action ss twistSS cocycle jordan
    H' τ' φ a base origGood ψ alg ca cont sa compat matched
    r' J' X' M'' pair' ev' torus Z' coord'' pin' model' q' L'
      S' w' u' roots h' G₀ perm ρ₀ E' O' inc' desc' loc' act₀ C' eqs' U₀ deg' pos' fix' simple'
      eq' gm' lm' reg' op' fx' equiv' pinL' pinG' elliptic
  have sh : action H' τ' := by
    have e : τ'.ker = perm.ker := by ext g; exact (equiv' g).1.symm
    exact ⟨e.symm ▸ op', fun g => (equiv' g).2.2.1⟩
  have ch : closed H' := lm'.2.1
  have hb : baseᶜ.Finite :=
    WP.openInertia V hv (WP.poles p F) τ'.ker sh.1
  let U' := {v : P | ∀ g ∈ (V v).inertiaSubgroup F, σ' g.val = 1 ∧ τ' g.val = 1 ∧ ρ g.val = 1}
  have pg : (cocycle G' σ' ρ ∧
      (∀ i j, ContinuousOn (fun g => (ρ g).val.val i j) geom) ∧
      (∃ A : Subalgebra (Padic l) k, FiniteDimensional (Padic l) A ∧
        ∀ g ∈ W, ∀ i j, (ρ g).val.val i j ∈ A) ∧
      (let st := fun Y : Submodule k (I → k) =>
          ∀ g ∈ W, σ' g = 1 → ∀ x ∈ Y, (ρ g).val.val.mulVec x ∈ Y
       ∀ Y, st Y → ∃ Y', st Y' ∧ IsCompl Y Y')) := by
    refine ⟨hρ.1, hρ.2.1, hρ.2.2.1, ?_⟩
    intro _ Y st
    obtain ⟨Y', st', compl⟩ := hρ.2.2.2.1 Y (fun g hg he => st g hg ((equiv g).1.mp he))
    exact ⟨Y', fun g hg he => st' g hg ((equiv g).1.mpr he), compl⟩
  have sg : action G' σ' := by
    have hker : σ'.ker = σ.ker := by
      ext g
      exact (equiv g).1.symm
    exact ⟨hker.symm ▸ op, fun g => (equiv g).2.2.1⟩
  have incU : orig ∩ base ⊆ U' := by
    intro v hv' g hg
    exact ⟨(equiv g.val).1.mp (hv'.1.2.1 g hg), hv'.2 g hg, hρ.2.2.2.2.1 v hv'.1 g hg⟩
  have hfin : (orig ∩ base)ᶜ.Finite := by
    rw [Set.compl_inter]
    exact hu.union hb
  obtain ⟨ht, _, hψ, good, jordanMap⟩ :=
    composition p l n F k ι V G' H' σ' τ' φ a ρ hn hpl hv lm.2.1 ch sg sh alg ca cont sa compat pg
      (hfin.subset (Set.compl_subset_compl.mpr incU))
  have torMap := fun g hg u s hs => (show ∀ u s, jordan G' σ' g (ρ g) u s →
      jordan H' τ' g (ψ g) (φ u) (φ s * a g) from fun u s hs => ((jordanMap g hg).2 u s hs).1) u s hs
  refine ⟨?_, ?_⟩
  swap
  · have subTarget : {v ∈ U' | ∀ g ∈ (V v).inertiaSubgroup F, a g.val = 1} ⊆ U₀ := by
      intro v hvt γ hγ
      obtain ⟨e, ha'⟩ := good v hvt γ hγ
      exact ⟨(equiv' γ.val).1.mpr e, ha'⟩
    have finTarget : U₀ᶜ.Finite := ht.subset (Set.compl_subset_compl.mpr subTarget)
    refine ⟨fun v h => subTarget ⟨incU h.1,h.2⟩, finTarget, ?_⟩
    have hy := uniformFromDetection hd
    unfold UniformReciprocity at hy
    apply hy p l n r' F k ι S' w' u' roots h' G₀ L' ψ V perm τ' hpl hn eq' gm' lm' reg' op' fx'
      equiv' pinL' pinG' hψ.1 hψ.2.1 hψ.2.2.1 _ hv finTarget
    intro Y st
    obtain ⟨Y', st', compl⟩ := hψ.2.2.2 Y (fun g hg he => st g hg ((equiv' g).1.mpr he))
    exact ⟨Y', fun g hg he => st' g hg ((equiv' g).1.mp he), compl⟩
  refine ⟨?_, torMap, ?_⟩
  · apply (hfin.union ht).subset
    intro v hv'
    by_cases hh : v ∈ orig ∩ base
    · exact Or.inr (fun ht => hv' ⟨hh,ht.2⟩)
    · exact Or.inl hh

  · intro g hg b z u₀ c₀ t v x y un uc ux vn vc vy
    let _ : CharZero k := ⟨by
      intro a b h
      have hh := congrArg ι h
      simpa only [map_natCast, Nat.cast_inj] using hh⟩
    have hjord : TwistedClass := Conjectures.LanglandsBridges.V4TwistedSatakeJordanClass
    unfold TwistedClass at hjord
    have src := (hjord k Γ n σ' g hn).2.1 b.val z
    let s : G' := u₀⁻¹ * ρ g
    have sx : s.val.val = x := by
      change u₀.val.inv * (ρ g).val.val = x
      rw [ux, ← mul_assoc, u₀.val.inv_val, one_mul]
    have hj : jordan G' σ' g (ρ g) u₀ s := by
      refine ⟨un, ?_, ?_, ?_⟩
      · rw [sx]
        exact src.2
      · rw [sx]
        exact uc
      · exact (mul_inv_cancel_left u₀ (ρ g)).symm
    obtain ⟨nu, semi, comm, prod⟩ := torMap g hg u₀ s hj
    have decprod : (ψ g).val.val = (φ u₀).val.val * (φ s * a g).val.val :=
      congrArg (fun q : H' => q.val.val) prod
    have eqj := (hjord k Γ n τ' g hn).2.2.2 (ψ g).val.val (φ u₀).val.val
      (φ s * a g).val.val c₀.val t v.val.val ⟨nu, semi, comm, decprod⟩ vn vc vy
    exact ⟨s, sx, eqj.2⟩

#print axioms transferFromDetection
end LiuGlobalTransfer
