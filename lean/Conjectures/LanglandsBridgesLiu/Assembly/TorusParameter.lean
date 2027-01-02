import Conjectures.LanglandsBridgesLiu.Assembly.Torus941
namespace LiuGlobalTransfer
set_option maxHeartbeats 80000000
set_option maxRecDepth 40000
set_option synthInstance.maxHeartbeats 300000
def EmptyWindows : Prop := (by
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
  D = ∅ → p≠l→ 0 < n→ (∀ g,g∈G↔eqs g)→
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
def EmptyParameter : Prop := (by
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
    D = ∅ → p≠l→ 0 < n→ (∀ g,g∈G↔eqs g) →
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
    (∀ᶠ v in Filter.cofinite, qs v (j v) ∧ ∀ g∈(V v).inertiaSubgroup F,C g.val) →
    (∀ v,IsOpen (K v:Set (H v)) ∧ IsCompact (K v:Set (H v))) →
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
    Uᶜ.Finite∧∃ ρ:Γ→ L,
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
              (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) z) - (∑ y∈R,φ y) • z∈N)

theorem emptyWindows : EmptyWindows := by
  classical
  unfold EmptyWindows
  intro p l n r hp hl F k hf alg ff nk ak ak' ic ι I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L d V σ τ E O inc tw sep desc loc act C eqs deg pos fix simple
    hd hpl hn heq gm lm hr op fx eq pl pg ld ds dc hv j H K qs hj hi hh hk A rat tr span
    f N U ns fn nt ratf lc adm hu z hz M₁ coord₁ inertia fr perm X₁ reg
  obtain ⟨t,b,ht,hc,ha,hw⟩ := emptyRootTrace p l n r F k ι S w u D h G L d V σ τ hd
    hpl hn heq gm lm hr op fx eq pl pg ld ds dc hv j H K hj hi hh hk f N ns fn nt ratf lc adm hu z hz
  have m : ∀ m, ∀ y : Fin m → Γ, (∀ i, y i ∈ W) →
      ∃ A : Fin m → Matrix (Fin n) (Fin n) k,
        ∀ i j, Matrix.trace (A i * A j) = b (y i * y j) := by
    intro m y hy
    obtain ⟨x,hx,_⟩ := hw m y hy
    refine ⟨fun i => (x i).val.val * perm (y i),?_⟩
    intro i j
    simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      using hx [i,j] (by simp)
  obtain ⟨B₁,fd,hB⟩ := Trace.finite p l n F k b hc m
  exact ⟨t,b,B₁,ht,fd,hB,hc,ha,hw⟩


theorem emptyParameter : EmptyParameter := by
  have hs := packetsByMinimal sphericalDone
  have hi := emptyWindows
  have hjw := coherentWindows
  classical
  unfold EmptyParameter
  unfold EmptyWindows at hi
  have hr := reconstructBounded
  unfold BoundedReconstruction at hr
  unfold TraceCoherence at hjw
  have hpkt := hs
  unfold LocalPackets at hpkt
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L d V σ τ E O inc tw sep desc loc act C eqs deg pos fix simple
    hd hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K qs hj jint hH hK good top
    A rat tr span f N U sub ne inv left smooth adm
  obtain ⟨fin,z,packets⟩ := hpkt p l n r F k ι S w u D h G L d V σ τ
    hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K hj jint hH hK good top
    f N sub ne inv left smooth adm
  obtain ⟨t₀,trace,B₁,tor,fd,coeff₀,cont,itr,windows⟩ :=
    hi p l n r F k ι S w u D h G L d V σ τ hd
      hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K hj jint hH hK
      f N sub ne inv left smooth adm fin z (fun v hv => (packets v hv).2)
  let ram := fun v : U => {g : Γ | ∃ a ∈ (V v.val).inertiaSubgroup F, a.val = g}
  let frob := fun v : U => {g : Γ | ∃ a : (V v.val).decompositionSubgroup F, a.val = g ∧
    ∀ x:V v.val,(V v.val).valuation ((a⁻¹).val x.val - x.val ^ q v.val) < 1}
  obtain ⟨W₀,hw⟩ := AC.weilGroup p F
  have ew : ∀ g : Γ, g ∈ W₀ ↔ g ∈ W := fun g => Set.ext_iff.mp hw g
  have gw : geom ⊆ (W₀ : Set Γ) := by
    intro g hg
    exact (ew g).mpr ⟨0,Or.inl (fun x hx => by simpa using hg x hx)⟩
  have opt : IsOpen (τ.ker : Set Γ) := by
    have e : τ.ker = σ.ker := by ext g; exact (equiv g).1.symm
    rw [e]
    exact op
  have frobW (v:P) (g:(V v).decompositionSubgroup F)
      (hg:∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1) : g.val ∈ W := by
    have hmem (x : B) : g.val x ∈ V v ↔ x ∈ V v := by
      constructor
      · intro hx
        have hh : (g⁻¹).val (g.val x) ∈ V v := (g⁻¹ • (⟨_,hx⟩ : V v)).property
        simpa using hh
      · intro hx
        exact (g • (⟨x,hx⟩ : V v)).property
    obtain ⟨m,_,_,degm⟩ := (DG.cheb (ZMod p) F).2.2 v g.val
      ⟨V v,hv v,hmem,by
        intro x hx
        have hh := hg ⟨_,(hmem x).mpr hx⟩
        change (V v).valuation ((g⁻¹).val (g.val x) - (g.val x)^q v) < 1 at hh
        rw [← neg_sub,Valuation.map_neg] at hh
        simpa [q] using hh⟩
    rw [Nat.card_eq_fintype_card,ZMod.card] at degm
    refine ⟨m,Or.inr ?_⟩
    intro x hx
    have e := congrArg (fun y => g.val.symm y) (degm x hx)
    change g.val.symm x = x ^ (p ^ m)
    simpa using e.symm
  have goodW (v : U) : frob v ⊆ (W₀ : Set Γ) ∧ ram v ⊆ (W₀ : Set Γ) ∧
      ram v ⊆ (τ.ker : Set Γ) := by
    refine ⟨?_,?_,?_⟩
    · rintro _ ⟨a,rfl,h⟩
      exact (ew _).mpr (frobW _ a h)
    · rintro _ ⟨a,ha,rfl⟩
      exact gw (WP.inertiaGeom p F _ ⟨a,ha⟩)
    · rintro _ ⟨a,ha,rfl⟩
      exact (equiv _).1.mp (v.property.2.1 a ha)
  obtain ⟨eigen,cons,mul,reindex,words,sat⟩ :=
    hjw Γ U l n r k L τ W₀ geom ram frob u (fun v => z v.val) t₀ trace B₁ hn
      (by simpa only [Subtype.forall] using lm.1)
      (by simpa only [Subtype.forall] using lm.2.1)
      lm.2.2.1 (by
        intro g x
        obtain ⟨y,hy,h⟩ := (equiv g).2.2.1 x.val x.property
        exact ⟨⟨y,hy⟩,h⟩) opt gw goodW tor fd
      (fun g hg => coeff₀ g ((ew _).mp hg)) (fun g hg => cont g ((ew _).mp hg))
      (fun v g hg a ha => itr v g hg a ((ew _).mp ha))
      (fun m y hy => windows m y (fun i => (ew _).mp (hy i)))
  obtain ⟨ρ,cy,ct,⟨B₂,fd₂,coeff⟩,_,_,inert,localJ,ss⟩ :=
    hr Γ U l n r k L τ W₀ geom ram frob u (fun v => z v.val) t₀ trace B₁ hn
      (by simpa only [Subtype.forall] using lm.1)
      (by simpa only [Subtype.forall] using lm.2.1)
      lm.2.2.1 (by
        intro g x
        obtain ⟨y,hy,h⟩ := (equiv g).2.2.1 x.val x.property
        exact ⟨⟨y,hy⟩,h⟩) opt gw goodW tor fd
      (fun g hg => coeff₀ g ((ew _).mp hg)) (fun g hg => cont g ((ew _).mp hg))
      (fun v g hg a ha => itr v g hg a ((ew _).mp ha)) eigen
      cons mul reindex words sat
  refine ⟨fin,ρ,?_⟩
  intro stable
  refine ⟨fun g hg a ha => cy g ((ew g).mpr hg) a ((ew a).mpr ha),ct,
    ⟨B₂,fd₂,fun g hg => coeff g ((ew g).mpr hg)⟩,?_,?_,?_⟩
  · intro X sx
    obtain ⟨X',sx',cp⟩ := ss X (fun g hg he => sx g ((ew g).mp hg) ((equiv g).1.mpr he))
    exact ⟨X',fun g hg he => sx' g ((ew g).mpr hg) ((equiv g).1.mp he),cp⟩
  · intro v hv' a ha
    exact inert ⟨v,hv'⟩ a.val ⟨a,ha,rfl⟩
  intro v hv' fr base unif
  obtain ⟨existsFr,existsT,ps⟩ := packets v hv'
  refine ⟨existsFr,existsT,?_⟩
  intro g hg
  refine ⟨frobW v g hg,?_⟩
  intro t ht upper
  obtain ⟨iwa,φ,norm,eig⟩ := ps t ht
  obtain ⟨a,b,jordan⟩ := localJ ⟨v,hv'⟩ g.val ⟨g,rfl,hg⟩
  rw [tor] at jordan
  exact ⟨iwa,z v,φ,⟨a,b,jordan⟩,norm,eig⟩

#print axioms emptyWindows
#print axioms emptyParameter
end LiuGlobalTransfer
