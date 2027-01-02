import Conjectures.LanglandsBridgesLiu.Assembly.RecoveredElliptic
namespace LiuGlobalTransfer
set_option maxHeartbeats 70000000
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 300000

-- L-langlands-bridges-v4-unramified-integral-coordinate-equivalence  0bc728746ac14656fdc6d989aae3df32dae517beea2a4f67dea0a29a76943e74
def DeskCurrent1 : Prop := (by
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
theorem bindCurrent1 : DeskCurrent1 = Current1 := rfl

-- L-langlands-bridges-v4-automorphic-finite-trace-windows  bee77182d6a02b6d43fa3e215a4764ac20a2efd8b3685223575cb70c1925882e
def DeskCurrent3 : Prop := (by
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
  let pair:=fun a b:X=>∑ i,a i*b i
  let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i^x i
  let T:=fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ)=>
  Matrix.diagonal fun i=>(ev t (w i)).val
  let Z:=Bool×I×I
  let coord:=fun {R:Type} (a b:M R) (i:Z)=>
  if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
  let pin:=fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R)=>t≠0∧
  (∀ i j,t i j≠0→ m i - m j=a)∧
∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0)→
  (MvPolynomial.eval₂ (Polynomial.C:R→+* Polynomial R)
  (fun i=>Polynomial.C (coord (1:M R) 1 i) +
  (Polynomial.X:Polynomial R)*Polynomial.C (coord t (-t) i)) f).coeff 1=0
  let model:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
  (w:I→ X) (D:Finset (X×X))=>
  let van:=fun f:MvPolynomial Z R=>
∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
  let root:=fun a:X=>a≠0∧∃ A,pin G w a A
  (∀ f h,van (f*h)→ van f∨van h)∧
  (∀ g:(M R)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G)∧
  (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥)∧
  (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i*w i j)∧
  (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t)∧
  (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→∃ t,g.val=T w t)∧
  (∀ a b:X,(a,b)∈D↔root a∧pair a b=2∧
∃ g∈G,∀ t:(J→ Rˣ),g.val*T w t*g.inv=
  T w (fun i=>t i / ev t a^b i))
  let B:=AlgebraicClosure F
  let Γ:=B ≃ₐ[F] B
  let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
  let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
  let c:=fun x:B=>∃ d:ℕ,0 < d∧x^(p^d)=x
  let geom:={g:Γ | ∀ x,c x→ g x=x}
  let W:={g:Γ | ∃ d:ℕ,(∀ x,c x→ g x=x^(p^d)) ∨
  (∀ x,c x→ (g⁻¹) x=x^(p^d))}
∀ (S:Set (MvPolynomial Z ℤ)) (w u:I→ X) (D:Finset (X×X)) (h:X)
  (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ) (d:Γ→ G)
  (V:P→ ValuationSubring B) (σ τ:Γ→* Equiv.Perm I),
  let E:=fun v:P=>(V v).valuation.Completion
  let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
  let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
  let tw:=fun (a:G) (g:Γ) (x:M B)=>a.val.val*(Matrix.of fun i j=>
  g (x (σ g⁻¹ i) (σ g⁻¹ j)))*a.val.inv
  let sep:=fun x:M B=>∀ i j,IsSeparable F (x i j)
  let desc:=fun (e:Γ→ G) x=>sep x∧∀ g,tw (e g) g x=x
  let loc:=fun e v=>closure {a:M (E v) | ∃ b,desc e b∧∀ i j,a i j=inc v (b i j)}
  let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
  let C:=fun g=>σ g=1
  let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ)=>
∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
  let deg:=fun (a:X) i=>pair (w i) a
  let pos:=D.filter fun d=>0 < pair d.1 h
  let fix:=fun a=>∀ g i,deg a (σ g i)=deg a i
  let simple:=fun d:X×X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
  p≠l→ 0 < n→ (∀ g,g∈G↔eqs g)→
  model B G w D→ model k L u (D.image Prod.swap)→
  (∀ d∈D,pair d.1 h≠0)→
  IsOpen (σ.ker:Set Γ)→ fix h→
  (∀ g:Γ,(C g↔τ g=1)∧
  (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j)∧
  (∀ x∈L,∃ y∈L,y.val=act g x.val)∧
  (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j))∧
  ((∀ i,w (σ g i)=w i)→ C g))→
  (∀ d,simple d→∀ t,pin L u d.2 t→∀ g,
  (∀ i,pair (w (σ g i)) d.2=pair (w i) d.2)→ act g t=t)→
  (∀ d,simple d→∀ t,pin G w d.1 t→∀ g,
  (∀ i,pair d.1 (u (τ g i))=pair d.1 (u i))→∀ i j,t (σ g i) (σ g j)=t i j)→
  IsLocallyConstant d→
  (∀ g x,x∈G→ sep x.val→ sep (tw (d g) g x.val))→
  (∀ g h,∀ x∈G,tw (d (g*h)) (g*h) x.val=tw (d g) g (tw (d h) h x.val))→
  (∀ v,(V v).comap (algebraMap F B)=v.val)→
∀ (j:∀ v,(M (E v))ˣ) (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
  let qs:=fun v (a:(M (E v))ˣ)=>eqs a∧∀ x:(M (E v))ˣ,eqs x→
  (a.inv*x.val*a.val∈loc d v↔x.val∈loc (fun _=>1) v)
  (∀ v,eqs (j v)∧((∃ a,qs v a)→ qs v (j v)))→
  (∀ᶠ v in Filter.cofinite,∀ a b,(j v).val a b∈O v∧(j v).inv a b∈O v)→
  (∀ v g,g∈H v↔eqs g∧(j v).inv*g.val*(j v).val∈loc d v)→
  (∀ v,∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v)→
  let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
  let rat:=fun x:A=>∃ y,desc d y∧∀ v,
  (x v).val.val=(j v).val*(Matrix.of fun a b=>inc v (y a b))*(j v).inv
  let tr:=fun (a:A) (f:A→ ℂ) (x:A)=>f (x*a)
  let span:=fun f=>Submodule.span ℂ (Set.range fun a=>tr a f)
∀ (f:A→ ℂ) (N:Submodule ℂ (A→ ℂ)),
  let U:={v:P | qs v (j v)∧(∀ g∈(V v).inertiaSubgroup F,C g.val)∧
∃ z∈span f,z∉N∧∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N}
  N≤ span f→ f∉N→ (∀ g∈N,∀ a,tr a g∈N)→ (∀ b,rat b→∀ x,f (b*x)=f x)→
  (∀ g∈span f,IsLocallyConstant (fun a=>tr a g)∧(g∉N→ span g ⊔ N=span f))→
  (∀ J:Subgroup A,IsOpen (J:Set A)→∃ Y:Submodule ℂ (A→ ℂ),
  FiniteDimensional ℂ Y∧∀ g∈span f,(∀ j∈J,tr j g=g)→ g∈Y)→
  Uᶜ.Finite→∀ z:P→ J→ kˣ,(∀ v∈U,
  let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
  let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
  (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
  (∃ t,unif t)∧∀ t,unif t→
  let upper:=fun (b:H v) (e:X)=>∀ i j,deg h i≤deg h j→
  b.val.val i j=if i=j then t^deg e i else 0
  (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a)∧
∃ φ:H v→ ℂ,
  (∀ b e,upper b e→
∀ a∈K v,φ (b*a)=(∏ i,ι (z v i).val^e i) *
  (Real.sqrt (q v:ℝ):ℂ)^(-(∑ d∈pos,pair d.1 e)))∧
∀ b:H v,
  let reps:=fun R:Finset (H v)=>
  (∀ a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v))∧
∀ a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v)→
∃! y:↥R,y.val⁻¹*a∈K v
  (∃ R,reps R)∧∀ R,reps R→
∀ z∈span f,(∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N)→
  (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) z) - (∑ y∈R,φ y) • z∈N)→
  let M:=M k
  let coord:=fun (a:Mˣ) (i:Z)=>
  if i.1 then a.val i.2.1 i.2.2 else a.inv i.2.1 i.2.2
  let inertia:=fun v:U=> {g:Γ | ∃ a∈(V v.val).inertiaSubgroup F,a.val=g}
  let fr:=fun v:U=> {g:Γ | ∃ a:(V v.val).decompositionSubgroup F,a.val=g∧
∀ x:V v.val,(V v.val).valuation ((a⁻¹).val x.val - x.val ^ q v.val) < 1}
  let perm:=fun g:Γ=> (Matrix.of fun i j=> if i=τ g j then 1 else 0:M)
  let X:=fun m:ℕ=> Fin m→ L
  let reg:=fun (m:ℕ) (y:Fin m→ Γ) (f:X m→ k)=>
  (∃ p:MvPolynomial (Fin m × Z) k,∀ x:X m,
  f x=MvPolynomial.eval (fun a=> coord (x a.1).val a.2) p)∧
∀ (a:L) (x b:X m),
  (∀ i,(b i).val.val=a.val.val * (x i).val.val * act (y i) a.val.inv)→ f b=f x
∃ (t:U→ L) (tr:Γ→ k) (B:Subalgebra (Padic l) k),
  (∀ v:U,(t v).val.val=T u (z v.val))∧
  FiniteDimensional (Padic l) B∧(∀ g∈W,tr g∈B)∧
  (∀ a∈W,ContinuousOn (fun x=> tr (x*a)) geom)∧
  (∀ v,∀ g∈inertia v,∀ a∈W,tr (g*a)=tr a)∧
  ∀ m,∀ y:Fin m→Γ,(∀ i,y i∈W)→∃ x:X m,
  (∀ w:List (Fin m),w.length≤n^2 + 2→
  Matrix.trace ((w.map (fun i=> (x i).val.val * perm (y i))).prod)=tr ((w.map y).prod))∧
  ∀ i v,y i∈fr v→∀ f,reg 1 (fun _=>y i) f→f (fun _=>x i)=f (fun _=>t v))
theorem bindCurrent3 : DeskCurrent3 = Current3 := rfl

-- L-langlands-bridges-v4-rooted-weil-simultaneous-eigenfunctions  bc86b6642e6a47f1b8dc3b0663fb576b6dc5ecdba6d681d27c64c66c8fb35d22
def DeskRootedTask : Prop := (by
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
      ((∀ Y, stable Y → ∃ Y', stable Y' ∧ IsCompl Y Y') → elliptic → N=⊥ ∧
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
              (∑ y∈R, tr (RestrictedProduct.mulSingle K v y) f) = (∑ y∈R, φ y) • f)
theorem bindRootedTask : DeskRootedTask = RootedTask := rfl

theorem reciprocityFromPublished (r : DeskRootedTask) : SharpReciprocityV4 :=
  reciprocityOnRooted r

theorem bothFromPublished (a : DeskCurrent1) (b : DeskCurrent3) (r : DeskRootedTask) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  directOnThree a b r

#print axioms bindCurrent1
#print axioms bindCurrent3
#print axioms bindRootedTask
#print axioms reciprocityFromPublished
#print axioms bothFromPublished
end LiuGlobalTransfer
