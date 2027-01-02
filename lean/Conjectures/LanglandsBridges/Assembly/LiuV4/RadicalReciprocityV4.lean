import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspIntrinsicRoutes
import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspIntrinsicInput
import Conjectures.LanglandsBridges.Assembly.LiuV4.AdelicRoutesV4
import Conjectures.LanglandsBridges.Assembly.LiuV4.RadicalReciprocity
namespace LiuGlobalTransfer
set_option maxHeartbeats 210000000
set_option maxRecDepth 27000
set_option synthInstance.maxHeartbeats 200000
def RadicalReciprocityV4 : Prop :=
  (by
  classical
  exact
    ∀ (p l:ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι:k ≃+* ℂ),
    p ≠ l →
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
    let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
    let c:=fun x:B=>∃ d:ℕ,0 < d∧x ^ (p ^ d)=x
    let geom:={g:Γ | ∀ x,c x→ g x=x}
    let W:={g:Γ | ∃ d:ℕ,(∀ x,c x→ g x=x ^ (p ^ d)) ∨
      (∀ x,c x→ (g⁻¹) x=x ^ (p ^ d))}
    let M:=fun (R:Type) (s:ℕ)=>Matrix (Fin s) (Fin s) R
    let Z:=fun s:ℕ=>Bool × Fin s × Fin s
    let coord:=fun {R:Type} {s:ℕ} (a b:M R s) (i:Z s) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pt:=fun {s:ℕ} (x:(M B s)ˣ)=>coord x.val x.inv
    ∀ (A : Type) [CommRing A] [HopfAlgebra F A],
      let Pts := WithConv (A →ₐ[F] B)
      let ev := fun (x : Ptsˣ) {n : ℕ} (c : Fin n → B) (a : Fin n → A) =>
        ∑ i, c i * x.val.ofConv (a i)
      let closed := fun (N : Subgroup Ptsˣ) =>
        ∀ y : Ptsˣ, (∀ (n : ℕ) (c : Fin n → B) (a : Fin n → A), (∀ x ∈ N, ev x c a = 0) → ev y c a = 0) → y ∈ N
      let connected := fun (N : Subgroup Ptsˣ) =>
        ∀ (n : ℕ) (c : Fin n → B) (a : Fin n → A), (∀ x ∈ N, ev x c a = 0 ∨ ev x c a = 1) →
          (∀ x ∈ N, ev x c a = 0) ∨ (∀ x ∈ N, ev x c a = 1)
      let unipotent := fun (N : Subgroup Ptsˣ) =>
        ∀ x ∈ N, ∃ r : ℕ, x ^ (ringChar B ^ r) = 1
      Algebra.Smooth F A →
      (∀ e : TensorProduct F B A, e * e = e → e = 0 ∨ e = 1) →
      (∀ N : Subgroup Ptsˣ, N.Normal → closed N → connected N → unipotent N → N = ⊥) →
      ∃ (m:ℕ) (U:(M A m)ˣ) (H:Subgroup (M B m)ˣ) (E₀:Ptsˣ ≃* ↥H),
    let gen:=(MvPolynomial.aeval (coord U.val U.inv) : MvPolynomial (Z m) F →ₐ[F] A)
    0 < m ∧ Function.Surjective gen ∧
    (∀ (C:Type) [CommRing C] [Algebra F C],
      let act:=fun x:WithConv (A →ₐ[F] C)=>Matrix.of fun i j=>x.ofConv (U.val i j)
      act 1=1 ∧ ∀ x y,act (x*y)=act x * act y) ∧
    (∀ x i,pt (E₀ x).val i=x.val.ofConv (coord U.val U.inv i)) ∧
    (∀ f,gen f=0 ↔ ∀ x∈H,MvPolynomial.eval₂ (algebraMap F B) (pt x) f=0) ∧
    let van:=fun f:MvPolynomial (Z m) B=>∀ x∈H,MvPolynomial.eval (pt x) f=0
    (∀ x:(M B m)ˣ,(∀ f,van f→MvPolynomial.eval (pt x) f=0)→x∈H) ∧
    (∀ f g,van (f*g)→van f∨van g) ∧
    (∀ N:Subgroup H,N.Normal→(∀ x∈N,(x.val.val-1)^m=0)→N=⊥) ∧
    (∀ f,van f→f∈Ideal.span {q | van q ∧ ∃ a:MvPolynomial (Z m) F,
      MvPolynomial.map (algebraMap F B) a=q}) ∧
    Hopf.AdelicAgreement F U H ∧
    ∃ r:ℕ,
    let J:=Fin r
    let X:=J→ ℤ
    let pair:=fun a b:X=>∑ i,a i * b i
    ∃ (D:Finset (X × X)) (h:X) (α β:Γ →* (X ≃ₗ[ℤ] X)),
    (∀ d∈D,pair d.1 d.2=2) ∧
    (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) ∧
    (∀ d∈D,∀ e∈D,
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D) ∧
    (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) ∧
    (∀ d∈D,pair d.1 h≠0) ∧
    (∀ g:Γ,∀ x y:X,pair (α g x) (β g y)=pair x y) ∧
    (∀ g:Γ,∀ d∈D,(α g d.1,β g d.2)∈D) ∧
    (∀ g:Γ,β g h=h) ∧
    Set.Finite (Set.range α) ∧ IsOpen (α.ker:Set Γ) ∧
    ∃ n:ℕ,
    let M₀:=M
    let Z₀:=Z
    let I:=Fin n
    let M:=fun R:Type=>Matrix I I R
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
    ∃ (S:Set (MvPolynomial Z ℤ)) (w u:I→ X)
      (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ) (σ τ:Γ →* Equiv.Perm I),
    let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
    let C:=fun g=>σ g=1
    let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg:=fun (a:X) i=>pair (w i) a
    let pos:=D.filter fun d=>0 < pair d.1 h
    let fix:=fun a=>∀ g i,deg a (σ g i)=deg a i
    let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    0 < n ∧ (∀ g,g∈G↔eqs g) ∧
    model B G w D ∧ model k L u (D.image Prod.swap) ∧
    (∀ g i,w (σ g i)=α g (w i) ∧ u (τ g i)=β g (u i)) ∧
    (∀ g:Γ,C g ↔ α g=1) ∧
    IsOpen (σ.ker:Set Γ) ∧ fix h ∧
    (∀ g:Γ,(C g↔τ g=1) ∧
      (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L,∃ y∈L,y.val=act g x.val) ∧
      (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i,w (σ g i)=w i)→ C g)) ∧
    (∀ d,simple d→ ∀ t,pin L u d.2 t→ ∀ g,
      (∀ i,pair (w (σ g i)) d.2=pair (w i) d.2)→ act g t=t) ∧
    (∀ d,simple d→ ∀ t,pin G w d.1 t→ ∀ g,
      (∀ i,pair d.1 (u (τ g i))=pair d.1 (u i))→ ∀ i j,t (σ g i) (σ g j)=t i j) ∧
    (let deg:=fun (b:X) i=>pair (w i) b
    let P:=fun (e:Fin n→ℤ) (x:M₀ B n)=>∀ i j,e i < e j → x i j=0
    let U:=fun (e:Fin n→ℤ) (x:M₀ B n)=>∀ i j,e i ≤ e j → x i j=(1:M₀ B n) i j
    let act:=fun (g:Γ) (x:M₀ B n)=>Matrix.of fun i j=>g (x (σ g⁻¹ i) (σ g⁻¹ j))
    ∀ (c:(M₀ B n)ˣ) (e:Fin n→ℤ),
    let chart:=fun x:M₀ B n=>c.inv*x*c.val
    (∀ i j,IsSeparable F (c.val i j)) →
    (∀ t:Bˣ,∃ x∈G,x.val=c.val * Matrix.diagonal (fun i=>t.val ^ e i) * c.inv) →
    (∃ x∈G,¬P e (chart x.val)) →
    (∀ g:Γ,∀ x∈G,P e (chart x.val) ↔ P e (chart (act g x.val))) →
    ∃ (y:(M₀ B n)ˣ) (b:X),y∈G ∧
    (∀ i j,IsSeparable F (y.val i j)) ∧ (∀ g,act g y.val=y.val) ∧
    (∀ g,β g b=b) ∧ (∀ g i,deg b (σ g i)=deg b i) ∧
    (∀ d∈pos,0 ≤ pair d.1 b) ∧ (∃ d∈D,pair d.1 b≠0) ∧
    ∀ x∈G,(P e (chart x.val) ↔ P (deg b) (y.val*x.val*y.inv)) ∧
      (U e (chart x.val) ↔ U (deg b) (y.val*x.val*y.inv))) ∧
    let poly:=fun {u v:ℕ} {A:Subgroup (M₀ B u)ˣ} {C:Subgroup (M₀ B v)ˣ} (e:A ≃* C)=>
      ∀ i:Z₀ v,∃ f:MvPolynomial (Z₀ u) B,(∀ j,IsSeparable F (f.coeff j)) ∧
        ∀ x:A,MvPolynomial.eval (pt x.val) f=pt (e x).val i
    ∃ (e:H ≃* G) (d:Γ→G),
    let tw:=fun (g:Γ) (x:M₀ B n)=>(d g).val.val *
      (Matrix.of fun i j=>g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
    poly e ∧ poly e.symm ∧ IsLocallyConstant d ∧
    (∀ g,∀ x:H,∃ y:H,(∀ i j,y.val.val i j=g (x.val.val i j)) ∧
      (e y).val.val=tw g (e x).val.val) ∧
    (∀ g x,x∈G→(∀ i j,IsSeparable F (x.val i j))→∀ i j,IsSeparable F (tw g x.val i j)) ∧
    (∀ g k x,x∈G→tw (g*k) x.val=tw g (tw k x.val)) ∧
    (∀ x:H,(∀ i j,∃ a:F,algebraMap F B a=x.val.val i j) ↔
      (∀ i j,IsSeparable F ((e x).val.val i j)) ∧ ∀ g,tw g (e x).val.val=(e x).val.val) ∧
    (∀ x:Ptsˣ, (∃! y:A →ₐ[F] F, ∀ a,algebraMap F B (y a)=x.val.ofConv a) ↔
      (∀ i j,IsSeparable F ((e (E₀ x)).val.val i j)) ∧
      ∀ g,tw g (e (E₀ x)).val.val=(e (E₀ x)).val.val) ∧
    (
      let flag := fun (c:G) (x:M B) => ∀ i j, deg h i < deg h j →
        (c.val.inv*x*c.val) i j=0
      ((∃ c:G,(∀ i j,IsSeparable F (c.val.val i j)) ∧
        ∀ g:Γ,∀ x∈G,flag c x.val ↔ flag c (tw g x.val)) ∨ (IntrinsicFlagTask ∧ HasRationalBorel (F:=F) H)) →
      ∃ z:G, Form.QuasiChart σ (e.trans (MulAut.conj z))) ∧
    let realize := fun (m₀:ℕ) (L₀:Subgroup (Dual.M k m₀)ˣ) (u₀:Fin m₀ → X) (τ₀:Γ →* Equiv.Perm (Fin m₀)) =>
      ∃ η : L₀ ≃* L, Dual.Poly η ∧ Dual.Poly η.symm ∧ Dual.Equivariance τ₀ τ η ∧
      ∀ (ρ:Γ → L₀) (V:P → ValuationSubring B),
      let E := fun v: P => (V v).valuation.Completion
      let O := fun v: P => (Valued.v (R := E v)).valuationSubring
      let inc := fun v (x: B) => (↑(WithVal.toVal (V v).valuation x): E v)
      let desc := fun a: M B => (∀ i j, IsSeparable F (a i j)) ∧ ∀ g: Γ, ∀ i j, a (σ g i) (σ g j)=g (a i j)
      let loc := fun v => closure {a: M (E v) | ∃ b, desc b ∧ ∀ i j, a i j=inc v (b i j)}
      let U := {v: P | ∀ g∈(V v).inertiaSubgroup F, C g.val ∧ ρ g.val=1}
      Dual.Cocy W τ₀ ρ → Dual.Geom geom ρ →
      (Dual.Complete W τ₀ ρ ∨ ReductiveClosure (fun g : Γ => g ∈ W) (fun g => (ρ g).val * TJ.perm k τ₀ g)) →
      let elliptic := Dual.Ell W τ₀ ρ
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
        Form.RealizedQuotient K rat f N ∧ Form.RepCharts G σ V H K f N ∧
        N ≤ span f ∧ f ∉ N ∧ (∀ g∈N, ∀ a, tr a g∈N) ∧ (∀ b, rat b → ∀ x, f (b*x)=f x) ∧
        (∀ a: A, (∀ v∈U, a v∈K v) → (∀ v ∉ U, a v=1) → tr a f=f) ∧
        (∀ g∈span f, IsLocallyConstant (fun a => tr a g) ∧ (g ∉ N → span g ⊔ N=span f)) ∧
        (∀ J: Subgroup A, IsOpen (J: Set A) → ∃ Y: Submodule ℂ (A → ℂ),
          FiniteDimensional ℂ Y ∧ ∀ g∈span f, (∀ j∈J, tr j g=g) → g∈Y) ∧
        (elliptic → (Parabolic.WeightTask ∨ Parabolic.InnerParabolicTask) → Parabolic.IntrinsicCusp G σ V H K rat f) ∧
        (elliptic → N=⊥ ∧ ∀ g ∈ span f,
        (∀ b, fix b → (∃ d∈D, pair d.1 b ≠ 0) → ∀ x: A, ∃ R: Finset A,
          R.Nonempty ∧ (∀ y∈R, rad b y) ∧ ∀ z, rad b z → (∑ y∈R, g (y*z*x))=0) ∧
      let Par:=fun (e:Fin n→ℤ) (x:M B)=>∀ i j,e i < e j → x i j=0
      let act:=fun (g:Γ) (x:M B)=>Matrix.of fun i j=>g (x (σ g⁻¹ i) (σ g⁻¹ j))
      ∀ (c:(M B)ˣ) (e:Fin n→ℤ),
      let chart:=fun x:M B=>c.inv*x*c.val
      (∀ i j,IsSeparable F (c.val i j)) →
      (∀ t:Bˣ,∃ x∈G,x.val=c.val * Matrix.diagonal (fun i=>t.val ^ e i) * c.inv) →
      (∃ x∈G,¬Par e (chart x.val)) →
      (∀ g:Γ,∀ x∈G,Par e (chart x.val) ↔ Par e (chart (act g x.val))) →
      Parabolic.Vanishes g (fun x : A => ∀ v,
        let C := ICv.mp (TMA.coeV (V v)) c
        Parabolic.Radical e (C.inv * (x v).val.val * C.val)) ∧
      Parabolic.MeasuredRadical rat (fun x : A => ∀ v,
        let C := ICv.mp (TMA.coeV (V v)) c
        Parabolic.Radical e (C.inv * (x v).val.val * C.val)) f) ∧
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
            Dual.Sat τ₀ g.val (ρ g.val) (PinBundle.tor u₀ z) ∧
            (∀ b e, upper b e →
              ∀ a∈K v, φ (b*a)=(∏ i, ι (z i).val ^ e i) *
                (Real.sqrt (q v: ℝ): ℂ) ^ (-(∑ d∈pos, pair d.1 e))) ∧
            ∀ b: H v,
              let reps := fun R: Finset (H v) =>
                (∀ a∈R, a∈DoubleCoset.doubleCoset b (K v) (K v)) ∧
                ∀ a: H v, a∈DoubleCoset.doubleCoset b (K v) (K v) →
                  ∃! y: ↥R, y.val⁻¹ * a∈K v
              (∃ R, reps R) ∧ ∀ R, reps R →
                (∑ y∈R, tr (RestrictedProduct.mulSingle K v y) f) - (∑ y∈R, φ y) • f∈N
    realize n L u τ ∧
    ∀ (m₀:ℕ) (L₀:Subgroup (Dual.M k m₀)ˣ) (u₀:Fin m₀ → X) (τ₀:Γ →* Equiv.Perm (Fin m₀)),
    0 < m₀ → Dual.Based D h β L₀ u₀ τ₀ → (∀ g,α g=1 ↔ τ₀ g=1) → realize m₀ L₀ u₀ τ₀)

theorem radicalReciprocityV4 (split : Chevalley)
    (rootInput : RootedTask) :
  RadicalReciprocityV4 := by
  unfold RadicalReciprocityV4
  classical
  intro p l hp hl F k hf halg hff hk hnorm hka hcl ι hpl B Γ P q c geom W

    M Z coord pt A cr hopf Pts eval cls con unip sm conn red
  obtain ⟨m,U,H,E,hm,sur,mul,evU,kerU,closed,prime,reductive,overF⟩ :=
    hopfDone p F A sm conn red
  refine ⟨m,U,H,E,hm,sur,mul,evU,kerU,closed,prime,reductive,overF,?_,?_⟩
  · intro V cl
    exact Hopf.automorphicPoints V cl overF U sur kerU (fun C _ _ => (mul C).2) E evU
  obtain ⟨r,D,h,α,β,two,unique,reflD,reduced,reg,dual,stable,fixed,finite,op,
    n,S,w,u,G,L,σ,τ,hn,eq,gm,lm,wt,ker,opened,fx,equiv,pinL,pinG,par,
    e,d,ef,ei,dc,twist,ds,dg,rational,_,old⟩ :=
    radicalReciprocity split rootInput p l F k ι hpl m H closed prime reductive overF
  refine ⟨r,D,h,α,β,two,unique,reflD,reduced,reg,dual,stable,fixed,finite,op,
    n,S,w,u,G,L,σ,τ,hn,eq,gm,lm,wt,ker,opened,fx,equiv,pinL,pinG,par,
    e,d,ef,ei,dc,twist,ds,dg,rational,?_,?_,old⟩
  · intro x
    exact (rationalPoint (E x).val (coord U.val U.inv) sur x.val.ofConv (evU x)).trans (rational (E x))
  intro flag bor
  have pins := fun a ha t ht g (hg : α g a.1 = a.1) =>
      pinG a ha t ht g (fun i => by
        rw [(wt g i).2]
        have ee := dual g a.1 (u i)
        rw [hg] at ee
        exact ee)
  exact intrinsicChart p m F H closed prime reductive overF r D
      two unique reflD reduced h α β reg dual stable fixed ⟨finite,op⟩
      n w G σ hn gm ⟨S,eq⟩ (fun g i => (wt g i).1) ker (fun g => (equiv g).2.1) pins
      e d ef ei dc twist ds dg bor

theorem radicalReciprocityByLevi (prime : PrimeTask) (ell : EllipticTask) (lift : InductionTask) :
    RadicalReciprocityV4 := radicalReciprocityV4 (chevalleyByPrime prime) (rootedByLevi ell lift)
#print axioms radicalReciprocityV4
#print axioms radicalReciprocityByLevi
end LiuGlobalTransfer
