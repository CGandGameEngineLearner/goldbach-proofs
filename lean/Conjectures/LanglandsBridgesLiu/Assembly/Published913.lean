import Conjectures.LanglandsBridgesLiu.Assembly.RecoveredLevels
import Conjectures.LanglandsBridges.Assembly.LiuV4.NullDone
namespace LiuGlobalTransfer.Published
set_option maxHeartbeats 110000000
set_option maxRecDepth 38000
set_option synthInstance.maxHeartbeats 300000

-- L-langlands-bridges-v4-automorphic-finite-trace-windows bee77182d6a02b6d43fa3e215a4764ac20a2efd8b3685223575cb70c1925882e
def PDeskCurrent3 : Prop := (by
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
theorem checkDeskCurrent3 : PDeskCurrent3 = DeskCurrent3 := rfl

-- L-langlands-bridges-v4-inner-form-weil-parameter bff4a0e2edafe5cf41989b05d0af9817c07e76cc3674098ea58cfe6f765bd61f
def PInnerParameter : Prop := (by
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
theorem checkInnerParameter : PInnerParameter = InnerParameter := rfl

-- L-langlands-bridges-v4-finite-weil-interpolation fd74e6f362eec95deec8ae55e728862a5bf5917f773e93d26941f33fb8cdb251
def PInterpolation : Prop := (by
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
  let T:=fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ) =>
   Matrix.diagonal fun i=>(ev t (w i)).val
  let Z:=Bool×I×I
  let coord:=fun {R:Type} (a b:M R) (i:Z) =>
   if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
  let pin:=fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R)=>t≠0∧
   (∀ i j,t i j≠0→ m i - m j=a)∧
   ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0)→
    (MvPolynomial.eval₂ (Polynomial.C:R→+* Polynomial R)
     (fun i=>Polynomial.C (coord (1:M R) 1 i) +
     (Polynomial.X:Polynomial R)*Polynomial.C (coord t (-t) i)) f).coeff 1=0
  let model:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
    (w:I→ X) (D:Finset (X×X)) =>
   let van:=fun f:MvPolynomial Z R =>
    ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
   let root:=fun a:X=>a≠0∧∃ A,pin G w a A
   (∀ f h,van (f*h)→ van f∨van h)∧
   (∀ g:(M R)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G)∧
   (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥)∧
   (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i*w i j)∧
   (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t)∧
   (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t)∧
   (∀ a b:X,(a,b)∈D↔root a∧pair a b=2∧
    ∃ g∈G,∀ t:(J→ Rˣ),g.val*T w t*g.inv =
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
  let tw:=fun (a:G) (g:Γ) (x:M B)=>a.val.val*(Matrix.of fun i j =>
   g (x (σ g⁻¹ i) (σ g⁻¹ j)))*a.val.inv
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
  (∀ d,simple d→ ∀ t,pin L u d.2 t→ ∀ g,
   (∀ i,pair (w (σ g i)) d.2=pair (w i) d.2)→ act g t=t)→
  (∀ d,simple d→ ∀ t,pin G w d.1 t→ ∀ g,
   (∀ i,pair d.1 (u (τ g i))=pair d.1 (u i))→ ∀ i j,t (σ g i) (σ g j)=t i j)→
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
  N ≤ span f→ f∉N→ (∀ g∈N,∀ a,tr a g∈N)→ (∀ b,rat b→ ∀ x,f (b*x)=f x)→
   (∀ g∈span f,IsLocallyConstant (fun a=>tr a g)∧(g∉N→ span g ⊔ N=span f))→
   (∀ J:Subgroup A,IsOpen (J:Set A)→ ∃ Y:Submodule ℂ (A→ ℂ),
    FiniteDimensional ℂ Y∧∀ g∈span f,(∀ j∈J,tr j g=g)→ g∈Y)→
  Uᶜ.Finite→ ∀ z:P→ J→ kˣ,(∀ v∈U,
    let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
    let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
     (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
    (∃ t,unif t)∧∀ t,unif t→
    let upper:=fun (b:H v) (e:X)=>∀ i j,deg h i ≤ deg h j→
     b.val.val i j=if i=j then t^deg e i else 0
    (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a)∧
    ∃ φ:H v→ ℂ,
     (∀ b e,upper b e→
      ∀ a∈K v,φ (b*a)=(∏ i,ι (z v i).val^e i) *
       (Real.sqrt (q v:ℝ):ℂ)^(-(∑ d∈pos,pair d.1 e)))∧
     ∀ b:H v,
      let reps:=fun R:Finset (H v) =>
       (∀ a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v))∧
       ∀ a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v)→
        ∃! y:↥R,y.val⁻¹*a∈K v
      (∃ R,reps R)∧∀ R,reps R→
       ∀ z∈span f,(∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N)→
       (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) z) - (∑ y∈R,φ y) • z∈N)→
  ∃ (B1:Subalgebra (Padic l) k) (Y:Γ→ Set L) (D1:P→ Γ→ Set (L×L)) (O1:Γ→ ℝ→ Set Γ),
  FiniteDimensional (Padic l) B1∧(∀ g,IsCompact (Y g))∧
  (∀ v g,IsCompact (D1 v g))∧(∀ x∈geom,∀ e:ℝ,0<e→ O1 x e∈nhds x)∧
  ∀ R:Finset Γ,∃ ρ:Γ→ L,
  (∀ g,ρ g∈Y g)∧(∀ g∈R,∀ i j,(ρ g).val.val i j∈B1)∧
  (∀ g∈R,∀ a∈R,g∈W→ a∈W→ (ρ (g*a)).val.val=(ρ g).val.val*act g (ρ a).val.val)∧
  (∀ x∈R,∀ y∈R,x∈geom→ y∈geom→ ∀ e:ℝ,0<e→ y∈O1 x e→
   ∀ i j,‖(ρ y).val.val i j-(ρ x).val.val i j‖≤e)∧
  ∀ v∈U,(∀ g∈(V v).inertiaSubgroup F,g.val∈R→ ρ g.val=1)∧
   ∀ g:(V v).decompositionSubgroup F,g.val∈R→
   (∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val^q v) < 1)→
   ∃ a b:L,(a,b)∈D1 v g.val∧
    let s:=a.val.val*T u (z v)*act g.val a.val.inv
    (b.val.val-1)^n=0∧b.val.val*s=s*act g.val b.val.val∧(ρ g.val).val.val=b.val.val*s)
theorem checkInterpolation : PInterpolation = Interpolation := rfl

-- L-langlands-bridges-v4-automorphic-bounded-excursion-characters 4fab6ab5a16b6ac630ec472c57a4043a075f84074a394f945572a5bac94778aa
def PBoundedCharacters : Prop := (by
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
  let small:=fun (m:ℕ) (y:Fin m→ Γ)=> m≤n^2 + 2∧∀ i,y i∈W
∃ (t:U→ L) (tr:Γ→ k) (B:Subalgebra (Padic l) k)
  (E:∀ m:ℕ,(Fin m→ Γ)→ (X m→ k)→ k),
  (∀ v:U,(t v).val.val=T u (z v.val))∧
  FiniteDimensional (Padic l) B∧(∀ g∈W,tr g∈B)∧
  (∀ a∈W,ContinuousOn (fun x=> tr (x*a)) geom)∧
  (∀ v,∀ g∈inertia v,∀ a∈W,tr (g*a)=tr a)∧
  (∀ m y,small m y→∀ c:k,E m y (fun _=> c)=c)∧
  (∀ m y,small m y→∀ f h,reg m y f→ reg m y h→
  E m y (f+h)=E m y f + E m y h∧E m y (f*h)=E m y f * E m y h)∧
  (∀ m y,small m y→∀ d:ℕ,d≤n^2 + 2→
∀ (s:Fin d→ Fin m) (f:X d→ k),reg d (y ∘ s) f→
  E m y (fun x=> f (x ∘ s))=E d (y ∘ s) f)∧
  (∀ m y,small m y→∀ w:List (Fin m),w.length≤n^2 + 2→
  E m y (fun x=> Matrix.trace ((w.map (fun i=> (x i).val.val * perm (y i))).prod))=
  tr ((w.map y).prod))∧
  (∀ v,∀ g∈fr v,∀ f,reg 1 (fun _=> g) f→
  E 1 (fun _=> g) f=f (fun _=> t v)))
theorem checkBoundedCharacters : PBoundedCharacters = BoundedCharacters := rfl

-- L-langlands-bridges-v4-cuspidal-source-trace-windows 7020a2fcde2330f18fce25cdce000b89fe8ddd6b17fcb059a053a86863ac2798
def PCuspTraceTask : Prop := (by
  classical
  exact
  let claim : Prop → Prop := fun cp => (
∀ (p l n r:ℕ) [Fact p.Prime] [Fact l.Prime]
  (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
  [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
  [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι:k ≃+* ℂ),
  let I:=Fin n
  let J:=Fin r
  let X:=J→ ℤ
  let M:=fun R:Type=>Matrix I I R
  let pr:=fun a b:X=>∑ i,a i*b i
  let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i^x i
  let T:=fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ)=>
  Matrix.diagonal fun i=>(ev t (w i)).val
  let Z:=Bool×I×I
  let cd:=fun {R:Type} (a b:M R) (i:Z)=>
  if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
  let pin:=fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R)=>t≠0∧
  (∀ i j,t i j≠0→ m i - m j=a)∧
∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (cd x.val x.inv) f=0)→
  (MvPolynomial.eval₂ (Polynomial.C:R→+* Polynomial R)
  (fun i=>Polynomial.C (cd (1:M R) 1 i) +
  (Polynomial.X:Polynomial R)*Polynomial.C (cd t (-t) i)) f).coeff 1=0
  let md:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
  (w:I→ X) (D:Finset (X×X))=>
  let vn:=fun f:MvPolynomial Z R=>
∀ g∈G,MvPolynomial.eval (cd g.val g.inv) f=0
  let rt:=fun a:X=>a≠0∧∃ A,pin G w a A
  (∀ f h,vn (f*h)→ vn f∨vn h)∧
  (∀ g:(M R)ˣ,(∀ f,vn f→ MvPolynomial.eval (cd g.val g.inv) f=0)→ g∈G)∧
  (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥)∧
  (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i*w i j)∧
  (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t)∧
  (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→∃ t,g.val=T w t)∧
  (∀ a b:X,(a,b)∈D↔rt a∧pr a b=2∧
∃ g∈G,∀ t:(J→ Rˣ),g.val*T w t*g.inv=
  T w (fun i=>t i / ev t a^b i))
  let B:=AlgebraicClosure F
  let Γ:=B ≃ₐ[F] B
  let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
  let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
  let c:=fun x:B=>∃ d:ℕ,0 < d∧x^(p^d)=x
  let gm:={g:Γ | ∀ x,c x→ g x=x}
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
  let ds:=fun (e:Γ→ G) x=>sep x∧∀ g,tw (e g) g x=x
  let lc:=fun e v=>closure {a:M (E v) | ∃ b,ds e b∧∀ i j,a i j=inc v (b i j)}
  let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
  let C:=fun g=>σ g=1
  let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ)=>
∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (cd g.val g.inv) f=0
  let dg:=fun (a:X) i=>pr (w i) a
  let pos:=D.filter fun d=>0 < pr d.1 h
  let fix:=fun a=>∀ g i,dg a (σ g i)=dg a i
  let si:=fun d:X×X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
  p≠l→ 0 < n→ (∀ g,g∈G↔eqs g)→
  md B G w D→ md k L u (D.image Prod.swap)→
  (∀ d∈D,pr d.1 h≠0)→
  IsOpen (σ.ker:Set Γ)→ fix h→
  (∀ g:Γ,(C g↔τ g=1)∧
  (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j)∧
  (∀ x∈L,∃ y∈L,y.val=act g x.val)∧
  (∀ i j,pr (w (σ g i)) (u (τ g j))=pr (w i) (u j))∧
  ((∀ i,w (σ g i)=w i)→ C g))→
  (∀ d,si d→∀ t,pin L u d.2 t→∀ g,
  (∀ i,pr (w (σ g i)) d.2=pr (w i) d.2)→ act g t=t)→
  (∀ d,si d→∀ t,pin G w d.1 t→∀ g,
  (∀ i,pr d.1 (u (τ g i))=pr d.1 (u i))→∀ i j,t (σ g i) (σ g j)=t i j)→
  IsLocallyConstant d→
  (∀ g x,x∈G→ sep x.val→ sep (tw (d g) g x.val))→
  (∀ g h,∀ x∈G,tw (d (g*h)) (g*h) x.val=tw (d g) g (tw (d h) h x.val))→
  (∀ v,(V v).comap (algebraMap F B)=v.val)→
∀ (j:∀ v,(M (E v))ˣ) (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
  let qs:=fun v (a:(M (E v))ˣ)=>eqs a∧∀ x:(M (E v))ˣ,eqs x→
  (a.inv*x.val*a.val∈lc d v↔x.val∈lc (fun _=>1) v)
  (∀ v,eqs (j v)∧((∃ a,qs v a)→ qs v (j v)))→
  (∀ᶠ v in Filter.cofinite,∀ a b,(j v).val a b∈O v∧(j v).inv a b∈O v)→
  (∀ v g,g∈H v↔eqs g∧(j v).inv*g.val*(j v).val∈lc d v)→
  (∀ v,∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v)→
  let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
  let rat:=fun x:A=>∃ y,ds d y∧∀ v,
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
  let upper:=fun (b:H v) (e:X)=>∀ i j,dg h i≤dg h j→
  b.val.val i j=if i=j then t^dg e i else 0
  (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a)∧
∃ φ:H v→ ℂ,
  (∀ b e,upper b e→
∀ a∈K v,φ (b*a)=(∏ i,ι (z v i).val^e i) *
  (Real.sqrt (q v:ℝ):ℂ)^(-(∑ d∈pos,pr d.1 e)))∧
∀ b:H v,
  let reps:=fun R:Finset (H v)=>
  (∀ a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v))∧
∀ a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v)→
∃! y:↥R,y.val⁻¹*a∈K v
  (∃ R,reps R)∧∀ R,reps R→
∀ z∈span f,(∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N)→
  (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) z) - (∑ y∈R,φ y) • z∈N)→
  let ch:=fun (b:X) (a:G) (t:Fˣ)=>a.val.val *
  (Matrix.diagonal fun i=>(algebraMap F B t.val)^dg b i) * a.val.inv
  let rad:=fun (b:X) (a:G) (x:A)=>∀ v:P,
  let y:=(j v).val * (Matrix.of fun i j=>inc v (a.val.val i j))
  let yi:=(Matrix.of fun i j=>inc v (a.val.inv i j)) * (j v).inv
  ∀ i j,dg b i ≤ dg b j→(yi*(x v).val.val*y) i j=(1:M (E v)) i j
  (cp→N=⊥ ∧ ∀ b:X,(∃ e∈D,pr e.1 b ≠ 0)→∀ a:G,
  sep a.val.val→(∀ t:Fˣ,ds d (ch b a t))→∀ x:A,∃ R:Finset A,
  R.Nonempty ∧ (∀ y∈R,rad b a y) ∧ ∀ z:A,rad b a z→(∑ y∈R,f (y*z*x))=0)→
  let M:=M k
  let cd:=fun (a:Mˣ) (i:Z)=>
  if i.1 then a.val i.2.1 i.2.2 else a.inv i.2.1 i.2.2
  let inertia:=fun v:U=> {g:Γ | ∃ a∈(V v.val).inertiaSubgroup F,a.val=g}
  let fr:=fun v:U=> {g:Γ | ∃ a:(V v.val).decompositionSubgroup F,a.val=g∧
∀ x:V v.val,(V v.val).valuation ((a⁻¹).val x.val - x.val ^ q v.val) < 1}
  let pm:=fun g:Γ=> (Matrix.of fun i j=> if i=τ g j then 1 else 0:M)
  let X:=fun m:ℕ=> Fin m→ L
  let reg:=fun (m:ℕ) (y:Fin m→ Γ) (f:X m→ k)=>
  (∃ p:MvPolynomial (Fin m × Z) k,∀ x:X m,
  f x=MvPolynomial.eval (fun a=> cd (x a.1).val a.2) p)∧
∀ (a:L) (x b:X m),
  (∀ i,(b i).val.val=a.val.val * (x i).val.val * act (y i) a.val.inv)→ f b=f x
∃ (t:U→ L) (tr:Γ→ k),
  (∀ v:U,(t v).val.val=T u (z v.val))∧
  (∀ a∈W,ContinuousOn (fun x=> tr (x*a)) gm)∧
  (∀ v,∀ g∈inertia v,∀ a∈W,tr (g*a)=tr a)∧
  ∀ m,∀ y:Fin m→Γ,(∀ i,y i∈W)→∃ x:X m,
  (∀ w:List (Fin m),w.length≤n^2 + 2→
  Matrix.trace ((w.map (fun i=> (x i).val.val * pm (y i))).prod)=tr ((w.map y).prod))∧
  ∀ i v,y i∈fr v→∀ f,reg 1 (fun _=>y i) f→f (fun _=>x i)=f (fun _=>t v))
  claim True)
theorem checkCuspTraceTask : PCuspTraceTask = CuspTraceTask := rfl

-- L-langlands-bridges-v4-finite-central-cuspidal-traces 3c246be28246cd8e9bf2b115c027463c1603f603dc5f4e1d9047636392f6e65b
def PFiniteCentralTask : Prop := (by
  classical
  exact
  let claim :Prop→Prop:=fun cp => (
∀(p l n r:ℕ) [Fact p.Prime] [Fact l.Prime]
  (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
  [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
  [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι:k ≃+* ℂ),
  let I:=Fin n
  let J:=Fin r
  let X:=J→ ℤ
  let M:=fun R:Type=>Matrix I I R
  let pr:=fun a b:X=>∑ i,a i*b i
  let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i^x i
  let T:=fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ)=>
  Matrix.diagonal fun i=>(ev t (w i)).val
  let Z:=Bool×I×I
  let cd:=fun {R:Type} (a b:M R) (i:Z)=>
  if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
  let pin:=fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R)=>t≠0∧
  (∀i j,t i j≠0→ m i - m j=a)∧
∀f:MvPolynomial Z R,(∀x∈H,MvPolynomial.eval (cd x.val x.inv) f=0)→
  (MvPolynomial.eval₂ (Polynomial.C:R→+* Polynomial R)
  (fun i=>Polynomial.C (cd (1:M R) 1 i) +
  (Polynomial.X:Polynomial R)*Polynomial.C (cd t (-t) i)) f).coeff 1=0
  let md:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
  (w:I→ X) (D:Finset (X×X))=>
  let vn:=fun f:MvPolynomial Z R=>
∀g∈G,MvPolynomial.eval (cd g.val g.inv) f=0
  let rt:=fun a:X=>a≠0∧∃A,pin G w a A
  (∀f h,vn (f*h)→ vn f∨vn h)∧
  (∀g:(M R)ˣ,(∀f,vn f→ MvPolynomial.eval (cd g.val g.inv) f=0)→ g∈G)∧
  (∀N:Subgroup G,N.Normal→ (∀g∈N,(g.val.val-1)^n=0)→ N=⊥)∧
  (∀a:X,∃e:I→ ℤ,∀j,a j=∑ i,e i*w i j)∧
  (∀t:(J→ Rˣ),∃g∈G,g.val=T w t)∧
  (∀g∈G,(∀t:(J→ Rˣ),Commute g.val (T w t))→∃t,g.val=T w t)∧
  (∀a b:X,(a,b)∈D↔rt a∧pr a b=2∧
∃g∈G,∀t:(J→ Rˣ),g.val*T w t*g.inv=
  T w (fun i=>t i / ev t a^b i))
  let B:=AlgebraicClosure F
  let Γ:=B ≃ₐ[F] B
  let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
  let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
  let c:=fun x:B=>∃d:ℕ,0 < d∧x^(p^d)=x
  let gm:={g:Γ | ∀x,c x→ g x=x}
  let W:={g:Γ | ∃d:ℕ,(∀x,c x→ g x=x^(p^d)) ∨
  (∀x,c x→ (g⁻¹) x=x^(p^d))}
∀(S:Set (MvPolynomial Z ℤ)) (w u:I→ X) (D:Finset (X×X)) (h:X)
  (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ) (d:Γ→ G)
  (V:P→ ValuationSubring B) (σ τ:Γ→* Equiv.Perm I),
  let E:=fun v:P=>(V v).valuation.Completion
  let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
  let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
  let tw:=fun (a:G) (g:Γ) (x:M B)=>a.val.val*(Matrix.of fun i j=>
  g (x (σ g⁻¹ i) (σ g⁻¹ j)))*a.val.inv
  let sep:=fun x:M B=>∀i j,IsSeparable F (x i j)
  let ds:=fun (e:Γ→ G) x=>sep x∧∀g,tw (e g) g x=x
  let lc:=fun e v=>closure {a:M (E v) | ∃b,ds e b∧∀i j,a i j=inc v (b i j)}
  let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
  let C:=fun g=>σ g=1
  let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ)=>
∀f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (cd g.val g.inv) f=0
  let dg:=fun (a:X) i=>pr (w i) a
  let pos:=D.filter fun d=>0 < pr d.1 h
  let fix:=fun a=>∀g i,dg a (σ g i)=dg a i
  let si:=fun d:X×X=>d∈pos∧∀a∈pos,∀b∈pos,d.1≠a.1 + b.1
  p≠l→ 0 < n→ (∀g,g∈G↔eqs g)→
  md B G w D→ md k L u (D.image Prod.swap)→
  (∀d∈D,pr d.1 h≠0)→
  IsOpen (σ.ker:Set Γ)→ fix h→
  (∀g:Γ,(C g↔τ g=1)∧
  (∀x∈G,∃y∈G,∀i j,y.val (σ g i) (σ g j)=x.val i j)∧
  (∀x∈L,∃y∈L,y.val=act g x.val)∧
  (∀i j,pr (w (σ g i)) (u (τ g j))=pr (w i) (u j))∧
  ((∀i,w (σ g i)=w i)→ C g))→
  (∀d,si d→∀t,pin L u d.2 t→∀g,
  (∀i,pr (w (σ g i)) d.2=pr (w i) d.2)→ act g t=t)→
  (∀d,si d→∀t,pin G w d.1 t→∀g,
  (∀i,pr d.1 (u (τ g i))=pr d.1 (u i))→∀i j,t (σ g i) (σ g j)=t i j)→
  IsLocallyConstant d→
  (∀g x,x∈G→ sep x.val→ sep (tw (d g) g x.val))→
  (∀g h,∀x∈G,tw (d (g*h)) (g*h) x.val=tw (d g) g (tw (d h) h x.val))→
  (∀v,(V v).comap (algebraMap F B)=v.val)→
∀(j:∀v,(M (E v))ˣ) (H:∀v,Subgroup (M (E v))ˣ) (K:∀v,Subgroup ↥(H v)),
  let qs:=fun v (a:(M (E v))ˣ)=>eqs a∧∀x:(M (E v))ˣ,eqs x→
  (a.inv*x.val*a.val∈lc d v↔x.val∈lc (fun _=>1) v)
  (∀v,eqs (j v)∧((∃a,qs v a)→ qs v (j v)))→
  (∀ᶠ v in Filter.cofinite,∀a b,(j v).val a b∈O v∧(j v).inv a b∈O v)→
  (∀v g,g∈H v↔eqs g∧(j v).inv*g.val*(j v).val∈lc d v)→
  (∀v,∀g:H v,g∈K v↔∀a b,g.val.val a b∈O v∧g.val.inv a b∈O v)→
  let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
  let rat:=fun x:A=>∃y,ds d y∧∀v,
  (x v).val.val=(j v).val*(Matrix.of fun a b=>inc v (y a b))*(j v).inv
  let tr:=fun (a:A) (f:A→ ℂ) (x:A)=>f (x*a)
  let span:=fun f=>Submodule.span ℂ (Set.range fun a=>tr a f)
∀(f:A→ ℂ) (N:Submodule ℂ (A→ ℂ)),
  let U:={v:P | qs v (j v)∧(∀g∈(V v).inertiaSubgroup F,C g.val)∧
∃z∈span f,z∉N∧∀b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N}
  N≤ span f→ f∉N→ (∀g∈N,∀a,tr a g∈N)→ (∀b,rat b→∀x,f (b*x)=f x)→
  (∀g∈span f,IsLocallyConstant (fun a=>tr a g)∧(g∉N→ span g ⊔ N=span f))→
  (∀J:Subgroup A,IsOpen (J:Set A)→∃Y:Submodule ℂ (A→ ℂ),
  FiniteDimensional ℂ Y∧∀g∈span f,(∀j∈J,tr j g=g)→ g∈Y)→
  Uᶜ.Finite→∀z:P→ J→ kˣ,(∀v∈U,
  let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
  let unif:=fun t:E v=>t∈base∧t≠0∧(∀x∈base,
  (x∈O v∧(x=0∨x⁻¹∉O v))↔∃y∈base,y∈O v∧x=t*y)
  (∃t,unif t)∧∀t,unif t→
  let upper:=fun (b:H v) (e:X)=>∀i j,dg h i≤dg h j→
  b.val.val i j=if i=j then t^dg e i else 0
  (∀x:H v,∃b e,upper b e∧∃a∈K v,x=b*a)∧
∃φ:H v→ ℂ,
  (∀b e,upper b e→
∀a∈K v,φ (b*a)=(∏ i,ι (z v i).val^e i) *
  (Real.sqrt (q v:ℝ):ℂ)^(-(∑ d∈pos,pr d.1 e)))∧
∀b:H v,
  let reps:=fun R:Finset (H v)=>
  (∀a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v))∧
∀a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v)→
∃! y:↥R,y.val⁻¹*a∈K v
  (∃R,reps R)∧∀R,reps R→
∀z∈span f,(∀b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N)→
  (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) z) - (∑ y∈R,φ y) • z∈N)→
  let ch:=fun (b:X) (a:G) (t:Fˣ)=>a.val.val *
  (Matrix.diagonal fun i=>(algebraMap F B t.val)^dg b i) * a.val.inv
  let rad:=fun (b:X) (a:G) (x:A)=>∀v:P,
  let y:=(j v).val * (Matrix.of fun i j=>inc v (a.val.val i j))
  let yi:=(Matrix.of fun i j=>inc v (a.val.inv i j)) * (j v).inv
  ∀i j,dg b i ≤ dg b j→(yi*(x v).val.val*y) i j=(1:M (E v)) i j
  (N=⊥∧∀b:X,(∃e∈D,pr e.1 b ≠ 0)→∀a:G,
  sep a.val.val→(∀t:Fˣ,ds d (ch b a t))→∀x:A,∃R:Finset A,
  R.Nonempty∧(∀y∈R,rad b a y)∧∀z:A,rad b a z→(∑ y∈R,f (y*z*x))=0)→
  (cp→∃m:ℕ,0 < m∧∀a:A,(∀b:A,Commute a b)→tr (a^m) f=f)→
  let M:=M k
  let cd:=fun (a:Mˣ) (i:Z)=>
  if i.1 then a.val i.2.1 i.2.2 else a.inv i.2.1 i.2.2
  let inertia:=fun v:U=> {g:Γ | ∃a∈(V v.val).inertiaSubgroup F,a.val=g}
  let fr:=fun v:U=> {g:Γ | ∃a:(V v.val).decompositionSubgroup F,a.val=g∧
∀x:V v.val,(V v.val).valuation ((a⁻¹).val x.val - x.val ^ q v.val) < 1}
  let pm:=fun g:Γ=> (Matrix.of fun i j=> if i=τ g j then 1 else 0:M)
  let X:=fun m:ℕ=> Fin m→ L
  let reg:=fun (m:ℕ) (y:Fin m→ Γ) (f:X m→ k)=>
  (∃p:MvPolynomial (Fin m × Z) k,∀x:X m,
  f x=MvPolynomial.eval (fun a=> cd (x a.1).val a.2) p)∧
∀(a:L) (x b:X m),
  (∀i,(b i).val.val=a.val.val * (x i).val.val * act (y i) a.val.inv)→ f b=f x
∃(t:U→ L) (tr:Γ→ k),
  (∀v:U,(t v).val.val=T u (z v.val))∧
  (∀a∈W,ContinuousOn (fun x=> tr (x*a)) gm)∧
  (∀v,∀g∈inertia v,∀a∈W,tr (g*a)=tr a)∧
  ∀m,∀y:Fin m→Γ,(∀i,y i∈W)→∃x:X m,
  (∀w:List (Fin m),w.length≤n^2 + 2→
  Matrix.trace ((w.map (fun i=> (x i).val.val * pm (y i))).prod)=tr ((w.map y).prod))∧
  ∀i v,y i∈fr v→∀f,reg 1 (fun _=>y i) f→f (fun _=>x i)=f (fun _=>t v))
  claim True)
theorem checkFiniteCentralTask : PFiniteCentralTask = FiniteCentralTask := rfl

-- L-langlands-bridges-v4-cuspidal-excursion-proper-ideal 7f77fc861c07b93d33ae00fd012502f306e9dc595075d49cab44168337ce1093
def PCuspIdealTask : Prop := (by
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
 let pr:=fun a b:X=>∑ i,a i*b i
 let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i^x i
 let T:=fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ)=>
 Matrix.diagonal fun i=>(ev t (w i)).val
 let Z:=Bool×I×I
 let cd:=fun {R:Type} (a b:M R) (i:Z)=>
 if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
 let pin:=fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R)=>t≠0∧
 (∀ i j,t i j≠0→ m i - m j=a)∧
∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (cd x.val x.inv) f=0)→
 (MvPolynomial.eval₂ (Polynomial.C:R→+* Polynomial R)
 (fun i=>Polynomial.C (cd (1:M R) 1 i) +
 (Polynomial.X:Polynomial R)*Polynomial.C (cd t (-t) i)) f).coeff 1=0
 let md:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
 (w:I→ X) (D:Finset (X×X))=>
 let vn:=fun f:MvPolynomial Z R=>
∀ g∈G,MvPolynomial.eval (cd g.val g.inv) f=0
 let rt:=fun a:X=>a≠0∧∃ A,pin G w a A
 (∀ f h,vn (f*h)→ vn f∨vn h)∧
 (∀ g:(M R)ˣ,(∀ f,vn f→ MvPolynomial.eval (cd g.val g.inv) f=0)→ g∈G)∧
 (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥)∧
 (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i*w i j)∧
 (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t)∧
 (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→∃ t,g.val=T w t)∧
 (∀ a b:X,(a,b)∈D↔rt a∧pr a b=2∧
∃ g∈G,∀ t:(J→ Rˣ),g.val*T w t*g.inv=
 T w (fun i=>t i / ev t a^b i))
 let B:=AlgebraicClosure F
 let Γ:=B ≃ₐ[F] B
 let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
 let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
 let c:=fun x:B=>∃ d:ℕ,0 < d∧x^(p^d)=x
 let gm:={g:Γ | ∀ x,c x→ g x=x}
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
 let ds:=fun (e:Γ→ G) x=>sep x∧∀ g,tw (e g) g x=x
 let lc:=fun e v=>closure {a:M (E v) | ∃ b,ds e b∧∀ i j,a i j=inc v (b i j)}
 let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
 let C:=fun g=>σ g=1
 let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ)=>
∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (cd g.val g.inv) f=0
 let dg:=fun (a:X) i=>pr (w i) a
 let pos:=D.filter fun d=>0 < pr d.1 h
 let fix:=fun a=>∀ g i,dg a (σ g i)=dg a i
 let si:=fun d:X×X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
 p≠l→ 0 < n→ (∀ g,g∈G↔eqs g)→
 md B G w D→ md k L u (D.image Prod.swap)→
 (∀ d∈D,pr d.1 h≠0)→
 IsOpen (σ.ker:Set Γ)→ fix h→
 (∀ g:Γ,(C g↔τ g=1)∧
 (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j)∧
 (∀ x∈L,∃ y∈L,y.val=act g x.val)∧
 (∀ i j,pr (w (σ g i)) (u (τ g j))=pr (w i) (u j))∧
 ((∀ i,w (σ g i)=w i)→ C g))→
 (∀ d,si d→∀ t,pin L u d.2 t→∀ g,
 (∀ i,pr (w (σ g i)) d.2=pr (w i) d.2)→ act g t=t)→
 (∀ d,si d→∀ t,pin G w d.1 t→∀ g,
 (∀ i,pr d.1 (u (τ g i))=pr d.1 (u i))→∀ i j,t (σ g i) (σ g j)=t i j)→
 IsLocallyConstant d→
 (∀ g x,x∈G→ sep x.val→ sep (tw (d g) g x.val))→
 (∀ g h,∀ x∈G,tw (d (g*h)) (g*h) x.val=tw (d g) g (tw (d h) h x.val))→
 (∀ v,(V v).comap (algebraMap F B)=v.val)→
∀ (j:∀ v,(M (E v))ˣ) (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
 let qs:=fun v (a:(M (E v))ˣ)=>eqs a∧∀ x:(M (E v))ˣ,eqs x→
 (a.inv*x.val*a.val∈lc d v↔x.val∈lc (fun _=>1) v)
 (∀ v,eqs (j v)∧((∃ a,qs v a)→ qs v (j v)))→
 (∀ᶠ v in Filter.cofinite,∀ a b,(j v).val a b∈O v∧(j v).inv a b∈O v)→
 (∀ v g,g∈H v↔eqs g∧(j v).inv*g.val*(j v).val∈lc d v)→
 (∀ v,∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v)→
 let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
 let rat:=fun x:A=>∃ y,ds d y∧∀ v,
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
 let upper:=fun (b:H v) (e:X)=>∀ i j,dg h i≤dg h j→
 b.val.val i j=if i=j then t^dg e i else 0
 (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a)∧
∃ φ:H v→ ℂ,
 (∀ b e,upper b e→
∀ a∈K v,φ (b*a)=(∏ i,ι (z v i).val^e i) *
 (Real.sqrt (q v:ℝ):ℂ)^(-(∑ d∈pos,pr d.1 e)))∧
∀ b:H v,
 let reps:=fun R:Finset (H v)=>
 (∀ a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v))∧
∀ a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v)→
∃! y:↥R,y.val⁻¹*a∈K v
 (∃ R,reps R)∧∀ R,reps R→
∀ z∈span f,(∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N)→
 (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) z) - (∑ y∈R,φ y) • z∈N)→
 let ch:=fun (b:X) (a:G) (t:Fˣ)=>a.val.val *
 (Matrix.diagonal fun i=>(algebraMap F B t.val)^dg b i) * a.val.inv
 let rad:=fun (b:X) (a:G) (x:A)=>∀ v:P,
 let y:=(j v).val * (Matrix.of fun i j=>inc v (a.val.val i j))
 let yi:=(Matrix.of fun i j=>inc v (a.val.inv i j)) * (j v).inv
 ∀ i j,dg b i ≤ dg b j→(yi*(x v).val.val*y) i j=(1:M (E v)) i j
 (N=⊥ ∧ ∀ b:X,(∃ e∈D,pr e.1 b ≠ 0)→∀ a:G,
 sep a.val.val→(∀ t:Fˣ,ds d (ch b a t))→∀ x:A,∃ R:Finset A,
 R.Nonempty ∧ (∀ y∈R,rad b a y) ∧ ∀ z:A,rad b a z→(∑ y∈R,f (y*z*x))=0)→
 let M:=M k
 let cd:=fun (a:Mˣ) (i:Z)=>
 if i.1 then a.val i.2.1 i.2.2 else a.inv i.2.1 i.2.2
 let inertia:=fun v:U=> {g:Γ | ∃ a∈(V v.val).inertiaSubgroup F,a.val=g}
 let fr:=fun v:U=> {g:Γ | ∃ a:(V v.val).decompositionSubgroup F,a.val=g∧
∀ x:V v.val,(V v.val).valuation ((a⁻¹).val x.val - x.val ^ q v.val) < 1}
 let pm:=fun g:Γ=> (Matrix.of fun i j=> if i=τ g j then 1 else 0:M)
 let X:=fun m:ℕ=> Fin m→ L
 let reg:=fun (m:ℕ) (y:Fin m→ Γ) (f:X m→ k)=>
 (∃ p:MvPolynomial (Fin m × Z) k,∀ x:X m,
 f x=MvPolynomial.eval (fun a=> cd (x a.1).val a.2) p)∧
∀ (a:L) (x b:X m),
 (∀ i,(b i).val.val=a.val.val * (x i).val.val * act (y i) a.val.inv)→ f b=f x
∃ (t:U→ L) (tr:Γ→ k),
 (∀ v:U,(t v).val.val=T u (z v.val))∧
 (∀ a∈W,ContinuousOn (fun x=> tr (x*a)) gm)∧
 (∀ v,∀ g∈inertia v,∀ a∈W,tr (g*a)=tr a)∧
 ∀ m,∀ y:Fin m→Γ,(∀ i,y i∈W)→let bad:=fun D:X m→k=>
 (∃ w:List (Fin m),w.length≤n^2+2 ∧ ∀ x:X m,
   D x=Matrix.trace ((w.map (fun i=>(x i).val.val * pm (y i))).prod)-tr ((w.map y).prod)) ∨
 (∃ i v,y i∈fr v ∧ ∃ f,reg 1 (fun _=>y i) f ∧ ∀ x:X m,D x=f (fun _=>x i)-f (fun _=>t v))
 ∀ s:ℕ,∀ D A:Fin s→X m→k,(∀ j,bad (D j))→(∀ j,reg m y (A j))→
 ¬(∀ x,(∑ j,A j x * D j x)=1))
theorem checkCuspIdealTask : PCuspIdealTask = CuspIdealTask := rfl

-- L-langlands-bridges-v4-cuspidal-support-trace-induction 631ef36980372b7ead68f4ddb9ca8304c40ad26522c0c7b2bf5ae160bbb6b294
def PSupportTask : Prop := (by
  classical
  exact
  let claim : Prop → Prop := fun cp => (
∀ (p l n r:ℕ) [Fact p.Prime] [Fact l.Prime]
  (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
  [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
  [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι:k ≃+* ℂ),
  let I:=Fin n
  let J:=Fin r
  let X:=J→ ℤ
  let M:=fun R:Type=>Matrix I I R
  let pr:=fun a b:X=>∑ i,a i*b i
  let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i^x i
  let T:=fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ)=>
  Matrix.diagonal fun i=>(ev t (w i)).val
  let Z:=Bool×I×I
  let cd:=fun {R:Type} (a b:M R) (i:Z)=>
  if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
  let pin:=fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R)=>t≠0∧
  (∀ i j,t i j≠0→ m i - m j=a)∧
∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (cd x.val x.inv) f=0)→
  (MvPolynomial.eval₂ (Polynomial.C:R→+* Polynomial R)
  (fun i=>Polynomial.C (cd (1:M R) 1 i) +
  (Polynomial.X:Polynomial R)*Polynomial.C (cd t (-t) i)) f).coeff 1=0
  let md:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
  (w:I→ X) (D:Finset (X×X))=>
  let vn:=fun f:MvPolynomial Z R=>
∀ g∈G,MvPolynomial.eval (cd g.val g.inv) f=0
  let rt:=fun a:X=>a≠0∧∃ A,pin G w a A
  (∀ f h,vn (f*h)→ vn f∨vn h)∧
  (∀ g:(M R)ˣ,(∀ f,vn f→ MvPolynomial.eval (cd g.val g.inv) f=0)→ g∈G)∧
  (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥)∧
  (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i*w i j)∧
  (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t)∧
  (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→∃ t,g.val=T w t)∧
  (∀ a b:X,(a,b)∈D↔rt a∧pr a b=2∧
∃ g∈G,∀ t:(J→ Rˣ),g.val*T w t*g.inv=
  T w (fun i=>t i / ev t a^b i))
  let B:=AlgebraicClosure F
  let Γ:=B ≃ₐ[F] B
  let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
  let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
  let c:=fun x:B=>∃ d:ℕ,0 < d∧x^(p^d)=x
  let gm:={g:Γ | ∀ x,c x→ g x=x}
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
  let ds:=fun (e:Γ→ G) x=>sep x∧∀ g,tw (e g) g x=x
  let lc:=fun e v=>closure {a:M (E v) | ∃ b,ds e b∧∀ i j,a i j=inc v (b i j)}
  let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
  let C:=fun g=>σ g=1
  let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ)=>
∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (cd g.val g.inv) f=0
  let dg:=fun (a:X) i=>pr (w i) a
  let pos:=D.filter fun d=>0 < pr d.1 h
  let fix:=fun a=>∀ g i,dg a (σ g i)=dg a i
  let si:=fun d:X×X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
  p≠l→ 0 < n→ (∀ g,g∈G↔eqs g)→
  md B G w D→ md k L u (D.image Prod.swap)→
  (∀ d∈D,pr d.1 h≠0)→
  IsOpen (σ.ker:Set Γ)→ fix h→
  (∀ g:Γ,(C g↔τ g=1)∧
  (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j)∧
  (∀ x∈L,∃ y∈L,y.val=act g x.val)∧
  (∀ i j,pr (w (σ g i)) (u (τ g j))=pr (w i) (u j))∧
  ((∀ i,w (σ g i)=w i)→ C g))→
  (∀ d,si d→∀ t,pin L u d.2 t→∀ g,
  (∀ i,pr (w (σ g i)) d.2=pr (w i) d.2)→ act g t=t)→
  (∀ d,si d→∀ t,pin G w d.1 t→∀ g,
  (∀ i,pr d.1 (u (τ g i))=pr d.1 (u i))→∀ i j,t (σ g i) (σ g j)=t i j)→
  IsLocallyConstant d→
  (∀ g x,x∈G→ sep x.val→ sep (tw (d g) g x.val))→
  (∀ g h,∀ x∈G,tw (d (g*h)) (g*h) x.val=tw (d g) g (tw (d h) h x.val))→
  (∀ v,(V v).comap (algebraMap F B)=v.val)→
∀ (j:∀ v,(M (E v))ˣ) (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
  let qs:=fun v (a:(M (E v))ˣ)=>eqs a∧∀ x:(M (E v))ˣ,eqs x→
  (a.inv*x.val*a.val∈lc d v↔x.val∈lc (fun _=>1) v)
  (∀ v,eqs (j v)∧((∃ a,qs v a)→ qs v (j v)))→
  (∀ᶠ v in Filter.cofinite,∀ a b,(j v).val a b∈O v∧(j v).inv a b∈O v)→
  (∀ v g,g∈H v↔eqs g∧(j v).inv*g.val*(j v).val∈lc d v)→
  (∀ v,∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v)→
  let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
  let rat:=fun x:A=>∃ y,ds d y∧∀ v,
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
  let upper:=fun (b:H v) (e:X)=>∀ i j,dg h i≤dg h j→
  b.val.val i j=if i=j then t^dg e i else 0
  (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a)∧
∃ φ:H v→ ℂ,
  (∀ b e,upper b e→
∀ a∈K v,φ (b*a)=(∏ i,ι (z v i).val^e i) *
  (Real.sqrt (q v:ℝ):ℂ)^(-(∑ d∈pos,pr d.1 e)))∧
∀ b:H v,
  let reps:=fun R:Finset (H v)=>
  (∀ a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v))∧
∀ a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v)→
∃! y:↥R,y.val⁻¹*a∈K v
  (∃ R,reps R)∧∀ R,reps R→
∀ z∈span f,(∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N)→
  (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) z) - (∑ y∈R,φ y) • z∈N)→
  let ch:=fun (b:X) (a:G) (t:Fˣ)=>a.val.val *
  (Matrix.diagonal fun i=>(algebraMap F B t.val)^dg b i) * a.val.inv
  let rad:=fun (b:X) (a:G) (x:A)=>∀ v:P,
  let y:=(j v).val * (Matrix.of fun i j=>inc v (a.val.val i j))
  let yi:=(Matrix.of fun i j=>inc v (a.val.inv i j)) * (j v).inv
  ∀ i j,dg b i ≤ dg b j→(yi*(x v).val.val*y) i j=(1:M (E v)) i j
  (cp→N=⊥ ∧ ∀ b:X,(∃ e∈D,pr e.1 b ≠ 0)→∀ a:G,
  sep a.val.val→(∀ t:Fˣ,ds d (ch b a t))→∀ x:A,∃ R:Finset A,
  R.Nonempty ∧ (∀ y∈R,rad b a y) ∧ ∀ z:A,rad b a z→(∑ y∈R,f (y*z*x))=0)→
  let M:=M k
  let cd:=fun (a:Mˣ) (i:Z)=>
  if i.1 then a.val i.2.1 i.2.2 else a.inv i.2.1 i.2.2
  let inertia:=fun v:U=> {g:Γ | ∃ a∈(V v.val).inertiaSubgroup F,a.val=g}
  let fr:=fun v:U=> {g:Γ | ∃ a:(V v.val).decompositionSubgroup F,a.val=g∧
∀ x:V v.val,(V v.val).valuation ((a⁻¹).val x.val - x.val ^ q v.val) < 1}
  let pm:=fun g:Γ=> (Matrix.of fun i j=> if i=τ g j then 1 else 0:M)
  let X:=fun m:ℕ=> Fin m→ L
  let reg:=fun (m:ℕ) (y:Fin m→ Γ) (f:X m→ k)=>
  (∃ p:MvPolynomial (Fin m × Z) k,∀ x:X m,
  f x=MvPolynomial.eval (fun a=> cd (x a.1).val a.2) p)∧
∀ (a:L) (x b:X m),
  (∀ i,(b i).val.val=a.val.val * (x i).val.val * act (y i) a.val.inv)→ f b=f x
∃ (t:U→ L) (tr:Γ→ k),
  (∀ v:U,(t v).val.val=T u (z v.val))∧
  (∀ a∈W,ContinuousOn (fun x=> tr (x*a)) gm)∧
  (∀ v,∀ g∈inertia v,∀ a∈W,tr (g*a)=tr a)∧
  ∀ m,∀ y:Fin m→Γ,(∀ i,y i∈W)→∃ x:X m,
  (∀ w:List (Fin m),w.length≤n^2 + 2→
  Matrix.trace ((w.map (fun i=> (x i).val.val * pm (y i))).prod)=tr ((w.map y).prod))∧
  ∀ i v,y i∈fr v→∀ f,reg 1 (fun _=>y i) f→f (fun _=>x i)=f (fun _=>t v))
  claim True → claim False)
theorem checkSupportTask : PSupportTask = SupportTask := rfl

-- L-langlands-bridges-v4-cuspidal-support-dual-inclusion 42eeb515ab1ed93a188fe9069b24afeb8f85f58d40f85d3e1bc61e25fb230690
def PSupportInclusionTask : Prop := (by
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
  let pr:=fun a b:X=>∑ i,a i*b i
  let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i^x i
  let T:=fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ)=>
  Matrix.diagonal fun i=>(ev t (w i)).val
  let Z:=Bool×I×I
  let cd:=fun {R:Type} (a b:M R) (i:Z)=>
  if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
  let pin:=fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R)=>t≠0∧
  (∀ i j,t i j≠0→ m i - m j=a)∧
∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (cd x.val x.inv) f=0)→
  (MvPolynomial.eval₂ (Polynomial.C:R→+* Polynomial R)
  (fun i=>Polynomial.C (cd (1:M R) 1 i) +
  (Polynomial.X:Polynomial R)*Polynomial.C (cd t (-t) i)) f).coeff 1=0
  let md:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
  (w:I→ X) (D:Finset (X×X))=>
  let vn:=fun f:MvPolynomial Z R=>
∀ g∈G,MvPolynomial.eval (cd g.val g.inv) f=0
  let rt:=fun a:X=>a≠0∧∃ A,pin G w a A
  (∀ f h,vn (f*h)→ vn f∨vn h)∧
  (∀ g:(M R)ˣ,(∀ f,vn f→ MvPolynomial.eval (cd g.val g.inv) f=0)→ g∈G)∧
  (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥)∧
  (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i*w i j)∧
  (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t)∧
  (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→∃ t,g.val=T w t)∧
  (∀ a b:X,(a,b)∈D↔rt a∧pr a b=2∧
∃ g∈G,∀ t:(J→ Rˣ),g.val*T w t*g.inv=
  T w (fun i=>t i / ev t a^b i))
  let B:=AlgebraicClosure F
  let Γ:=B ≃ₐ[F] B
  let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
  let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
∀ (u:I→ X) (V:P→ ValuationSubring B) (τ:Γ→* Equiv.Perm I),
  let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
  let packet:=fun (cp:Prop) (L:Subgroup (M k)ˣ) (U₀:Set P) (z:P→ J→ kˣ) =>
  ∃ (S:Set (MvPolynomial Z ℤ)) (w:I→ X) (D:Finset (X×X)) (h:X)
    (G:Subgroup (M B)ˣ) (d:Γ→ G) (σ:Γ→* Equiv.Perm I),
  let E:=fun v:P=>(V v).valuation.Completion
  let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
  let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
  let tw:=fun (a:G) (g:Γ) (x:M B)=>a.val.val*(Matrix.of fun i j=>
  g (x (σ g⁻¹ i) (σ g⁻¹ j)))*a.val.inv
  let sep:=fun x:M B=>∀ i j,IsSeparable F (x i j)
  let ds:=fun (e:Γ→ G) x=>sep x∧∀ g,tw (e g) g x=x
  let lc:=fun e v=>closure {a:M (E v) | ∃ b,ds e b∧∀ i j,a i j=inc v (b i j)}
  let C:=fun g=>σ g=1
  let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ)=>
∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (cd g.val g.inv) f=0
  let dg:=fun (a:X) i=>pr (w i) a
  let pos:=D.filter fun d=>0 < pr d.1 h
  let fix:=fun a=>∀ g i,dg a (σ g i)=dg a i
  let si:=fun d:X×X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
  p≠l∧ 0 < n∧ (∀ g,g∈G↔eqs g)∧
  md B G w D∧ md k L u (D.image Prod.swap)∧
  (∀ d∈D,pr d.1 h≠0)∧
  IsOpen (σ.ker:Set Γ)∧ fix h∧
  (∀ g:Γ,(C g↔τ g=1)∧
  (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j)∧
  (∀ x∈L,∃ y∈L,y.val=act g x.val)∧
  (∀ i j,pr (w (σ g i)) (u (τ g j))=pr (w i) (u j))∧
  ((∀ i,w (σ g i)=w i)→ C g))∧
  (∀ d,si d→∀ t,pin L u d.2 t→∀ g,
  (∀ i,pr (w (σ g i)) d.2=pr (w i) d.2)→ act g t=t)∧
  (∀ d,si d→∀ t,pin G w d.1 t→∀ g,
  (∀ i,pr d.1 (u (τ g i))=pr d.1 (u i))→∀ i j,t (σ g i) (σ g j)=t i j)∧
  IsLocallyConstant d∧
  (∀ g x,x∈G→ sep x.val→ sep (tw (d g) g x.val))∧
  (∀ g h,∀ x∈G,tw (d (g*h)) (g*h) x.val=tw (d g) g (tw (d h) h x.val))∧
  (∀ v,(V v).comap (algebraMap F B)=v.val)∧
∃ (j:∀ v,(M (E v))ˣ) (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
  let qs:=fun v (a:(M (E v))ˣ)=>eqs a∧∀ x:(M (E v))ˣ,eqs x→
  (a.inv*x.val*a.val∈lc d v↔x.val∈lc (fun _=>1) v)
  (∀ v,eqs (j v)∧((∃ a,qs v a)→ qs v (j v)))∧
  (∀ᶠ v in Filter.cofinite,∀ a b,(j v).val a b∈O v∧(j v).inv a b∈O v)∧
  (∀ v g,g∈H v↔eqs g∧(j v).inv*g.val*(j v).val∈lc d v)∧
  (∀ v,∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v)∧
  let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
  let rat:=fun x:A=>∃ y,ds d y∧∀ v,
  (x v).val.val=(j v).val*(Matrix.of fun a b=>inc v (y a b))*(j v).inv
  let tr:=fun (a:A) (f:A→ ℂ) (x:A)=>f (x*a)
  let span:=fun f=>Submodule.span ℂ (Set.range fun a=>tr a f)
∃ (f:A→ ℂ) (N:Submodule ℂ (A→ ℂ)),
  let U:={v:P | qs v (j v)∧(∀ g∈(V v).inertiaSubgroup F,C g.val)∧
∃ z∈span f,z∉N∧∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N}
  N≤ span f∧ f∉N∧ (∀ g∈N,∀ a,tr a g∈N)∧ (∀ b,rat b→∀ x,f (b*x)=f x)∧
  (∀ g∈span f,IsLocallyConstant (fun a=>tr a g)∧(g∉N→ span g ⊔ N=span f))∧
  (∀ J:Subgroup A,IsOpen (J:Set A)→∃ Y:Submodule ℂ (A→ ℂ),
  FiniteDimensional ℂ Y∧∀ g∈span f,(∀ j∈J,tr j g=g)→ g∈Y)∧
  U = U₀ ∧ Uᶜ.Finite ∧ (∀ v∈U,
  let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
  let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
  (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
  (∃ t,unif t)∧∀ t,unif t→
  let upper:=fun (b:H v) (e:X)=>∀ i j,dg h i≤dg h j→
  b.val.val i j=if i=j then t^dg e i else 0
  (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a)∧
∃ φ:H v→ ℂ,
  (∀ b e,upper b e→
∀ a∈K v,φ (b*a)=(∏ i,ι (z v i).val^e i) *
  (Real.sqrt (q v:ℝ):ℂ)^(-(∑ d∈pos,pr d.1 e)))∧
∀ b:H v,
  let reps:=fun R:Finset (H v)=>
  (∀ a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v))∧
∀ a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v)→
∃! y:↥R,y.val⁻¹*a∈K v
  (∃ R,reps R)∧∀ R,reps R→
∀ z∈span f,(∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N)→
  (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) z) - (∑ y∈R,φ y) • z∈N)∧
  let ch:=fun (b:X) (a:G) (t:Fˣ)=>a.val.val *
  (Matrix.diagonal fun i=>(algebraMap F B t.val)^dg b i) * a.val.inv
  let rad:=fun (b:X) (a:G) (x:A)=>∀ v:P,
  let y:=(j v).val * (Matrix.of fun i j=>inc v (a.val.val i j))
  let yi:=(Matrix.of fun i j=>inc v (a.val.inv i j)) * (j v).inv
  ∀ i j,dg b i ≤ dg b j→(yi*(x v).val.val*y) i j=(1:M (E v)) i j
  (cp→N=⊥ ∧ ∀ b:X,(∃ e∈D,pr e.1 b ≠ 0)→∀ a:G,
  sep a.val.val→(∀ t:Fˣ,ds d (ch b a t))→∀ x:A,∃ R:Finset A,
  R.Nonempty ∧ (∀ y∈R,rad b a y) ∧ ∀ z:A,rad b a z→(∑ y∈R,f (y*z*x))=0)
  ∀ L U z,packet False L U z→
  ∃ L₀ U₀ z₀,packet True L₀ U₀ z₀ ∧ L₀ ≤ L ∧ U ⊆ U₀ ∧
  ∀ v∈U,∀ g:(V v).decompositionSubgroup F,
    (∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1) →
    ∃ a:L,T u (z₀ v)=a.val.val * T u (z v) * act g.val a.val.inv)
theorem checkSupportInclusionTask : PSupportInclusionTask = SupportInclusionTask := rfl

-- L-langlands-bridges-v4-rooted-weil-simultaneous-eigenfunctions bc86b6642e6a47f1b8dc3b0663fb576b6dc5ecdba6d681d27c64c66c8fb35d22
def PDeskRootedTask : Prop := (by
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
theorem checkDeskRootedTask : PDeskRootedTask = DeskRootedTask := rfl

-- L-langlands-bridges-v4-finite-hecke-spectral-detection 1ad75282f8303891076bde6a2cfd11af9a521fb83f2835ae2605d87a4aad0b1a
def PFiniteDetection : Prop := (by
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
theorem checkFiniteDetection : PFiniteDetection = FiniteDetection := rfl

-- L-langlands-bridges-v4-elliptic-standard-levi-cusp 26786a228006300c7482b8e27a8bcd206e146a8f7b1c189ca06bf7ea1d2883dc
def PEllipticTask : Prop := (by
  classical
  exact
  ∀ (p l n r:ℕ) [Fact p.Prime] [Fact l.Prime]
  (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
  [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
  [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι:k ≃+* ℂ),
  let I:= Fin n
  let J:= Fin r
  let X:= J → ℤ
  let M:= fun R:Type => Matrix I I R
  let pair:= fun a b:X => ∑ i,a i * b i
  let ev:= fun {R:Type} [Field R] (t:J → Rˣ) (x:X) => ∏ i,t i ^ x i
  let T:= fun {R:Type} [Field R] (w:I → X) (t:J → Rˣ) =>
  Matrix.diagonal fun i => (ev t (w i)).val
  let Z:= Bool × I × I
  let coord:= fun {R:Type} (a b:M R) (i:Z) =>
  if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
  let pin:= fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I → X) a (t:M R) => t ≠ 0∧
  (∀ i j,t i j ≠ 0 → m i - m j=a)∧
  ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
  (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
  (fun i => Polynomial.C (coord (1:M R) 1 i) +
  (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
  let model:= fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
  (w:I → X) (D:Finset (X × X)) =>
  let van:= fun f:MvPolynomial Z R =>
  ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
  let root:= fun a:X => a ≠ 0∧∃ A,pin G w a A
  (∀ f h,van (f*h) → van f ∨ van h)∧
  (∀ g:(M R)ˣ,(∀ f,van f → MvPolynomial.eval (coord g.val g.inv) f=0) → g∈G)∧
  (∀ N:Subgroup G,N.Normal → (∀ g∈N,(g.val.val-1)^n=0) → N=⊥)∧
  (∀ a:X,∃ e:I → ℤ,∀ j,a j=∑ i,e i * w i j)∧
  (∀ t:(J → Rˣ),∃ g∈G,g.val=T w t)∧
  (∀ g∈G,(∀ t:(J → Rˣ),Commute g.val (T w t)) → ∃ t,g.val=T w t)∧
  (∀ a b:X,(a,b)∈D ↔ (root a∧pair a b=2∧
  ∃ g∈G,∀ t:(J → Rˣ),g.val * T w t * g.inv =
  T w (fun i => t i / ev t a ^ b i)))
  let B:= AlgebraicClosure F
  let Γ:= B ≃ₐ[F] B
  let P:= {v:ValuationSubring F // IsDiscreteValuationRing v}
  let q:= fun v:P => Nat.card (IsLocalRing.ResidueField v.val)
  let c:= fun x:B => ∃ d:ℕ,0 < d∧x ^ (p ^ d)=x
  let geom:= {g:Γ | ∀ x,c x → g x=x}
  let W:= {g:Γ | ∃ d:ℕ,(∀ x,c x → g x=x ^ (p ^ d)) ∨
  (∀ x,c x → (g⁻¹) x=x ^ (p ^ d))}
  ∀ (S:Set (MvPolynomial Z ℤ)) (w u:I → X) (D:Finset (X × X)) (h:X)
  (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ)
  (V:P → ValuationSubring B) (σ τ:Γ →* Equiv.Perm I),
  let E:= fun v:P => (V v).valuation.Completion
  let O:= fun v:P => (Valued.v (R:= E v)).valuationSubring
  let inc:= fun v (x:B) => (↑(WithVal.toVal (V v).valuation x):E v)
  let desc:= fun a:M B => (∀ i j,IsSeparable F (a i j))∧∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
  let loc:= fun v => closure {a:M (E v) | ∃ b,desc b∧∀ i j,a i j=inc v (b i j)}
  let act:= fun (g:Γ) (a:M k) => Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
  let C:= fun g => σ g=1
  let eqs:= fun {R:Type} [Field R] (g:(M R)ˣ) =>
  ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
  let deg:= fun (a:X) i => pair (w i) a
  let pos:= D.filter fun d => 0 < pair d.1 h
  let fix:= fun a => ∀ g i,deg a (σ g i)=deg a i
  let simple:= fun d:X × X => d∈pos∧∀ a∈pos,∀ b∈pos,d.1 ≠ a.1 + b.1
  D ≠ ∅ → p ≠ l → 0 < n → (∀ g,g∈G ↔ eqs g) →
  model B G w D → model k L u (D.image Prod.swap) →
  (∀ d∈D,pair d.1 h ≠ 0) →
  IsOpen (σ.ker:Set Γ) → fix h →
  (∀ g:Γ,(C g ↔ τ g=1)∧
  (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j)∧
  (∀ x∈L,∃ y∈L,y.val=act g x.val)∧
  (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j))∧
  ((∀ i,w (σ g i)=w i) → C g)) →
  (∀ d,simple d → ∀ t,pin L u d.2 t → ∀ g,
  (∀ i,pair (w (σ g i)) d.2=pair (w i) d.2) → act g t=t) →
  (∀ d,simple d → ∀ t,pin G w d.1 t → ∀ g,
  (∀ i,pair d.1 (u (τ g i))=pair d.1 (u i)) → ∀ i j,t (σ g i) (σ g j)=t i j) →
  ∀ (b c:X) (G₀:Subgroup (M B)ˣ) (L₀:Subgroup (M k)ˣ),
  let wt:=fun i=>pair b (u i)
  let D₀:=D.filter fun d=>pair b d.2=0
  let cut:=fun v (x:(M (E v))ˣ)=> (eqs x∧x.val∈loc v)∧
  ∀ i j,deg c i ≠ deg c j → x.val i j=0
  fix c → (∀ g i,wt (τ g i)=wt i) →
  (∀ d∈pos,0 ≤ pair d.1 c∧0 ≤ pair b d.2) →
  (∀ d∈D,pair d.1 c=0 ↔ pair b d.2=0) →
  (∀ x,x∈G₀ ↔ (x∈G∧(∀ i j,deg c i ≠ deg c j → x.val i j=0))) →
  (∀ x,x∈L₀ ↔ (x∈L∧(∀ i j,wt i ≠ wt j → x.val i j=0))) →
  model B G₀ w D₀ → model k L₀ u (D₀.image Prod.swap) →
  ∀ ρ:Γ→L₀,
  let U:= {v:P | ∀ g∈(V v).inertiaSubgroup F,C g.val∧ρ g.val=1}
  let stable:= fun Y:Submodule k (I → k) =>
  ∀ g∈W,C g → ∀ x∈Y,(ρ g).val.val.mulVec x∈Y
  (∀ g∈W,∀ a∈W,(ρ (g*a)).val.val=(ρ g).val.val * act g (ρ a).val.val) →
  (∀ i j,ContinuousOn (fun g => (ρ g).val.val i j) geom) →
  let elliptic:= ∃ R:Finset L₀,∀ b:L₀,
  (∀ g∈W,b.val.val * (ρ g).val.val=(ρ g).val.val * act g b.val.val) →
  ∃ a∈R,b*a⁻¹∈Subgroup.center L₀∧∀ g,act g (b*a⁻¹).val.val=(b*a⁻¹).val.val
  (∀ v,(V v).comap (algebraMap F B)=v.val) → Uᶜ.Finite →
  (∀ Y,stable Y→∃ Y',stable Y'∧IsCompl Y Y') → elliptic →
  let occurs:=fun (test:∀ v,(M (E v))ˣ→Prop) (D:Finset (X×X)) (L:Subgroup (M k)ˣ)
  (ρ:Γ→L) (cusp:Prop)=>
  let pos:=D.filter fun d=>0 < pair d.1 h
  ∃ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
  let A:= RestrictedProduct (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
  let rat:= fun x:A => ∃ y,desc y∧∀ v i j,(x v).val.val i j=inc v (y i j)
  let tr:= fun (a:A) (f:A → ℂ) (x:A) => f (x*a)
  let span:= fun f => Submodule.span ℂ (Set.range fun a => tr a f)
  let rad:= fun b (x:A) => ∀ v i j,deg b i ≤ deg b j →
  (x v).val.val i j=(1:M (E v)) i j
  (∀ v g,g∈H v ↔ test v g)∧
  (∀ v,∀ g:H v,g∈K v ↔ ∀ i j,g.val.val i j∈O v∧g.val.inv i j∈O v)∧
  ∃ (f:A → ℂ) (N:Submodule ℂ (A → ℂ)),
  N ≤ span f∧f ∉ N∧(∀ g∈N,∀ a,tr a g∈N)∧(∀ b,rat b → ∀ x,f (b*x)=f x)∧
  (∀ a:A,(∀ v∈U,a v∈K v) → (∀ v ∉ U,a v=1) → tr a f=f)∧
  (∀ g∈span f,IsLocallyConstant (fun a => tr a g)∧(g ∉ N → span g ⊔ N=span f))∧
  (∀ J:Subgroup A,IsOpen (J:Set A) → ∃ Y:Submodule ℂ (A → ℂ),
  FiniteDimensional ℂ Y∧∀ g∈span f,(∀ j∈J,tr j g=g) → g∈Y)∧
  (cusp → N=⊥∧
  (∀ b,fix b → (∃ d∈D,pair d.1 b ≠ 0) → ∀ x:A,∃ R:Finset A,
  R.Nonempty∧(∀ y∈R,rad b y)∧∀ z,rad b z → (∑ y∈R,f (y*z*x))=0))∧
  ∀ v∈U,
  let fr:= fun g:(V v).decompositionSubgroup F =>
  ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
  let base:= closure (Set.range fun x:F => inc v (algebraMap F B x))
  let unif:= fun t:E v => t∈base∧t ≠ 0∧(∀ x∈base,
  (x∈O v∧(x=0 ∨ x⁻¹ ∉ O v)) ↔ ∃ y∈base,y∈O v∧x=t*y)
  (∃ g,fr g)∧(∃ t,unif t)∧∀ g,fr g → g.val∈W∧∀ t,unif t →
  let upper:= fun (b:H v) (e:X) => ∀ i j,deg h i ≤ deg h j →
  b.val.val i j=if i=j then t ^ deg e i else 0
  (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a)∧
  ∃ (z:J → kˣ) (φ:H v → ℂ),
  (∃ a b:L,let s:= a.val.val * T u z * act g.val a.val.inv
  (b.val.val-1)^n=0∧b.val.val*s=s*act g.val b.val.val∧(ρ g.val).val.val=b.val.val*s)∧
  (∀ b e,upper b e →
  ∀ a∈K v,φ (b*a)=(∏ i,ι (z i).val ^ e i) *
  (Real.sqrt (q v:ℝ):ℂ) ^ (-(∑ d∈pos,pair d.1 e)))∧
  ∀ b:H v,
  let reps:= fun R:Finset (H v) =>
  (∀ a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v))∧
  ∀ a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v) →
  ∃! y:↥R,y.val⁻¹ * a∈K v
  (∃ R,reps R)∧∀ R,reps R →
  (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) f) = (∑ y∈R,φ y) • f
  occurs cut D₀ L₀ ρ elliptic)
theorem checkEllipticTask : PEllipticTask = EllipticTask := rfl

-- L-langlands-bridges-v4-elliptic-levi-finite-abelian-image ab9980f056938efef580f08bd9b8cc674d8104c6423e33910b1e98e813cc4c24
def PFiniteEll : Prop := (by
  classical
  exact
  ∀ (p l n r:ℕ) [Fact p.Prime] [Fact l.Prime]
  (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
  [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
  [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι:k ≃+* ℂ),
  let I:= Fin n
  let J:= Fin r
  let X:= J → ℤ
  let M:= fun R:Type => Matrix I I R
  let pair:= fun a b:X => ∑ i,a i * b i
  let ev:= fun {R:Type} [Field R] (t:J → Rˣ) (x:X) => ∏ i,t i ^ x i
  let T:= fun {R:Type} [Field R] (w:I → X) (t:J → Rˣ) =>
  Matrix.diagonal fun i => (ev t (w i)).val
  let Z:= Bool × I × I
  let coord:= fun {R:Type} (a b:M R) (i:Z) =>
  if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
  let pin:= fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I → X) a (t:M R) => t ≠ 0∧
  (∀ i j,t i j ≠ 0 → m i - m j=a)∧
  ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
  (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
  (fun i => Polynomial.C (coord (1:M R) 1 i) +
  (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
  let model:= fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
  (w:I → X) (D:Finset (X × X)) =>
  let van:= fun f:MvPolynomial Z R =>
  ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
  let root:= fun a:X => a ≠ 0∧∃ A,pin G w a A
  (∀ f h,van (f*h) → van f ∨ van h)∧
  (∀ g:(M R)ˣ,(∀ f,van f → MvPolynomial.eval (coord g.val g.inv) f=0) → g∈G)∧
  (∀ N:Subgroup G,N.Normal → (∀ g∈N,(g.val.val-1)^n=0) → N=⊥)∧
  (∀ a:X,∃ e:I → ℤ,∀ j,a j=∑ i,e i * w i j)∧
  (∀ t:(J → Rˣ),∃ g∈G,g.val=T w t)∧
  (∀ g∈G,(∀ t:(J → Rˣ),Commute g.val (T w t)) → ∃ t,g.val=T w t)∧
  (∀ a b:X,(a,b)∈D ↔ (root a∧pair a b=2∧
  ∃ g∈G,∀ t:(J → Rˣ),g.val * T w t * g.inv =
  T w (fun i => t i / ev t a ^ b i)))
  let B:= AlgebraicClosure F
  let Γ:= B ≃ₐ[F] B
  let P:= {v:ValuationSubring F // IsDiscreteValuationRing v}
  let q:= fun v:P => Nat.card (IsLocalRing.ResidueField v.val)
  let c:= fun x:B => ∃ d:ℕ,0 < d∧x ^ (p ^ d)=x
  let geom:= {g:Γ | ∀ x,c x → g x=x}
  let W:= {g:Γ | ∃ d:ℕ,(∀ x,c x → g x=x ^ (p ^ d)) ∨
  (∀ x,c x → (g⁻¹) x=x ^ (p ^ d))}
  ∀ (S:Set (MvPolynomial Z ℤ)) (w u:I → X) (D:Finset (X × X)) (h:X)
  (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ)
  (V:P → ValuationSubring B) (σ τ:Γ →* Equiv.Perm I),
  let E:= fun v:P => (V v).valuation.Completion
  let O:= fun v:P => (Valued.v (R:= E v)).valuationSubring
  let inc:= fun v (x:B) => (↑(WithVal.toVal (V v).valuation x):E v)
  let desc:= fun a:M B => (∀ i j,IsSeparable F (a i j))∧∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
  let loc:= fun v => closure {a:M (E v) | ∃ b,desc b∧∀ i j,a i j=inc v (b i j)}
  let act:= fun (g:Γ) (a:M k) => Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
  let C:= fun g => σ g=1
  let eqs:= fun {R:Type} [Field R] (g:(M R)ˣ) =>
  ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
  let deg:= fun (a:X) i => pair (w i) a
  let pos:= D.filter fun d => 0 < pair d.1 h
  let fix:= fun a => ∀ g i,deg a (σ g i)=deg a i
  let simple:= fun d:X × X => d∈pos∧∀ a∈pos,∀ b∈pos,d.1 ≠ a.1 + b.1
  D ≠ ∅ → p ≠ l → 0 < n → (∀ g,g∈G ↔ eqs g) →
  model B G w D → model k L u (D.image Prod.swap) →
  (∀ d∈D,pair d.1 h ≠ 0) →
  IsOpen (σ.ker:Set Γ) → fix h →
  (∀ g:Γ,(C g ↔ τ g=1)∧
  (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j)∧
  (∀ x∈L,∃ y∈L,y.val=act g x.val)∧
  (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j))∧
  ((∀ i,w (σ g i)=w i) → C g)) →
  (∀ d,simple d → ∀ t,pin L u d.2 t → ∀ g,
  (∀ i,pair (w (σ g i)) d.2=pair (w i) d.2) → act g t=t) →
  (∀ d,simple d → ∀ t,pin G w d.1 t → ∀ g,
  (∀ i,pair d.1 (u (τ g i))=pair d.1 (u i)) → ∀ i j,t (σ g i) (σ g j)=t i j) →
  ∀ (b c:X) (G₀:Subgroup (M B)ˣ) (L₀:Subgroup (M k)ˣ),
  let wt:=fun i=>pair b (u i)
  let D₀:=D.filter fun d=>pair b d.2=0
  let cut:=fun v (x:(M (E v))ˣ)=> (eqs x∧x.val∈loc v)∧
  ∀ i j,deg c i ≠ deg c j → x.val i j=0
  fix c → (∀ g i,wt (τ g i)=wt i) →
  (∀ d∈pos,0 ≤ pair d.1 c∧0 ≤ pair b d.2) →
  (∀ d∈D,pair d.1 c=0 ↔ pair b d.2=0) →
  (∀ x,x∈G₀ ↔ (x∈G∧(∀ i j,deg c i ≠ deg c j → x.val i j=0))) →
  (∀ x,x∈L₀ ↔ (x∈L∧(∀ i j,wt i ≠ wt j → x.val i j=0))) →
  model B G₀ w D₀ → model k L₀ u (D₀.image Prod.swap) →
  ∀ ρ:Γ→L₀,
  let U:= {v:P | ∀ g∈(V v).inertiaSubgroup F,C g.val∧ρ g.val=1}
  let stable:= fun Y:Submodule k (I → k) =>
  ∀ g∈W,C g → ∀ x∈Y,(ρ g).val.val.mulVec x∈Y
  (∀ g∈W,∀ a∈W,(ρ (g*a)).val.val=(ρ g).val.val * act g (ρ a).val.val) →
  (∀ i j,ContinuousOn (fun g => (ρ g).val.val i j) geom) →
  let elliptic:= ∃ R:Finset L₀,∀ b:L₀,
  (∀ g∈W,b.val.val * (ρ g).val.val=(ρ g).val.val * act g b.val.val) →
  ∃ a∈R,b*a⁻¹∈Subgroup.center L₀∧∀ g,act g (b*a⁻¹).val.val=(b*a⁻¹).val.val
  (∀ v,(V v).comap (algebraMap F B)=v.val) → Uᶜ.Finite →
  (∀ Y,stable Y→∃ Y',stable Y'∧IsCompl Y Y') → elliptic →
  (∃ R:Finset L₀,∀ g∈W,C g → ∃ a∈R,ρ g*a⁻¹∈commutator L₀) →
  let occurs:=fun (test:∀ v,(M (E v))ˣ→Prop) (D:Finset (X×X)) (L:Subgroup (M k)ˣ)
  (ρ:Γ→L) (cusp:Prop)=>
  let pos:=D.filter fun d=>0 < pair d.1 h
  ∃ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
  let A:= RestrictedProduct (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
  let rat:= fun x:A => ∃ y,desc y∧∀ v i j,(x v).val.val i j=inc v (y i j)
  let tr:= fun (a:A) (f:A → ℂ) (x:A) => f (x*a)
  let span:= fun f => Submodule.span ℂ (Set.range fun a => tr a f)
  let rad:= fun b (x:A) => ∀ v i j,deg b i ≤ deg b j →
  (x v).val.val i j=(1:M (E v)) i j
  (∀ v g,g∈H v ↔ test v g)∧
  (∀ v,∀ g:H v,g∈K v ↔ ∀ i j,g.val.val i j∈O v∧g.val.inv i j∈O v)∧
  ∃ (f:A → ℂ) (N:Submodule ℂ (A → ℂ)),
  N ≤ span f∧f ∉ N∧(∀ g∈N,∀ a,tr a g∈N)∧(∀ b,rat b → ∀ x,f (b*x)=f x)∧
  (∀ a:A,(∀ v∈U,a v∈K v) → (∀ v ∉ U,a v=1) → tr a f=f)∧
  (∀ g∈span f,IsLocallyConstant (fun a => tr a g)∧(g ∉ N → span g ⊔ N=span f))∧
  (∀ J:Subgroup A,IsOpen (J:Set A) → ∃ Y:Submodule ℂ (A → ℂ),
  FiniteDimensional ℂ Y∧∀ g∈span f,(∀ j∈J,tr j g=g) → g∈Y)∧
  (cusp → N=⊥∧
  (∀ b,fix b → (∃ d∈D,pair d.1 b ≠ 0) → ∀ x:A,∃ R:Finset A,
  R.Nonempty∧(∀ y∈R,rad b y)∧∀ z,rad b z → (∑ y∈R,f (y*z*x))=0))∧
  ∀ v∈U,
  let fr:= fun g:(V v).decompositionSubgroup F =>
  ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
  let base:= closure (Set.range fun x:F => inc v (algebraMap F B x))
  let unif:= fun t:E v => t∈base∧t ≠ 0∧(∀ x∈base,
  (x∈O v∧(x=0 ∨ x⁻¹ ∉ O v)) ↔ ∃ y∈base,y∈O v∧x=t*y)
  (∃ g,fr g)∧(∃ t,unif t)∧∀ g,fr g → g.val∈W∧∀ t,unif t →
  let upper:= fun (b:H v) (e:X) => ∀ i j,deg h i ≤ deg h j →
  b.val.val i j=if i=j then t ^ deg e i else 0
  (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a)∧
  ∃ (z:J → kˣ) (φ:H v → ℂ),
  (∃ a b:L,let s:= a.val.val * T u z * act g.val a.val.inv
  (b.val.val-1)^n=0∧b.val.val*s=s*act g.val b.val.val∧(ρ g.val).val.val=b.val.val*s)∧
  (∀ b e,upper b e →
  ∀ a∈K v,φ (b*a)=(∏ i,ι (z i).val ^ e i) *
  (Real.sqrt (q v:ℝ):ℂ) ^ (-(∑ d∈pos,pair d.1 e)))∧
  ∀ b:H v,
  let reps:= fun R:Finset (H v) =>
  (∀ a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v))∧
  ∀ a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v) →
  ∃! y:↥R,y.val⁻¹ * a∈K v
  (∃ R,reps R)∧∀ R,reps R →
  (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) f) = (∑ y∈R,φ y) • f
  occurs cut D₀ L₀ ρ elliptic)
theorem checkFiniteEll : PFiniteEll = FiniteEll := rfl

-- L-langlands-bridges-v4-standard-levi-automorphic-induction a04f4fcf7708f640453c6163c57fdc8db95cc86717a6d6a25899b7d51befe4ba
def PInductionTask : Prop := (by
  classical
  exact
  ∀ (p l n r:ℕ) [Fact p.Prime] [Fact l.Prime]
  (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
  [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
  [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι:k ≃+* ℂ),
  let I:= Fin n
  let J:= Fin r
  let X:= J → ℤ
  let M:= fun R:Type => Matrix I I R
  let pair:= fun a b:X => ∑ i,a i * b i
  let ev:= fun {R:Type} [Field R] (t:J → Rˣ) (x:X) => ∏ i,t i ^ x i
  let T:= fun {R:Type} [Field R] (w:I → X) (t:J → Rˣ) =>
  Matrix.diagonal fun i => (ev t (w i)).val
  let Z:= Bool × I × I
  let coord:= fun {R:Type} (a b:M R) (i:Z) =>
  if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
  let pin:= fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I → X) a (t:M R) => t ≠ 0∧
  (∀ i j,t i j ≠ 0 → m i - m j=a)∧
  ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
  (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
  (fun i => Polynomial.C (coord (1:M R) 1 i) +
  (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
  let model:= fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
  (w:I → X) (D:Finset (X × X)) =>
  let van:= fun f:MvPolynomial Z R =>
  ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
  let root:= fun a:X => a ≠ 0∧∃ A,pin G w a A
  (∀ f h,van (f*h) → van f ∨ van h)∧
  (∀ g:(M R)ˣ,(∀ f,van f → MvPolynomial.eval (coord g.val g.inv) f=0) → g∈G)∧
  (∀ N:Subgroup G,N.Normal → (∀ g∈N,(g.val.val-1)^n=0) → N=⊥)∧
  (∀ a:X,∃ e:I → ℤ,∀ j,a j=∑ i,e i * w i j)∧
  (∀ t:(J → Rˣ),∃ g∈G,g.val=T w t)∧
  (∀ g∈G,(∀ t:(J → Rˣ),Commute g.val (T w t)) → ∃ t,g.val=T w t)∧
  (∀ a b:X,(a,b)∈D ↔ (root a∧pair a b=2∧
  ∃ g∈G,∀ t:(J → Rˣ),g.val * T w t * g.inv =
  T w (fun i => t i / ev t a ^ b i)))
  let B:= AlgebraicClosure F
  let Γ:= B ≃ₐ[F] B
  let P:= {v:ValuationSubring F // IsDiscreteValuationRing v}
  let q:= fun v:P => Nat.card (IsLocalRing.ResidueField v.val)
  let c:= fun x:B => ∃ d:ℕ,0 < d∧x ^ (p ^ d)=x
  let geom:= {g:Γ | ∀ x,c x → g x=x}
  let W:= {g:Γ | ∃ d:ℕ,(∀ x,c x → g x=x ^ (p ^ d)) ∨
  (∀ x,c x → (g⁻¹) x=x ^ (p ^ d))}
  ∀ (S:Set (MvPolynomial Z ℤ)) (w u:I → X) (D:Finset (X × X)) (h:X)
  (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ)
  (V:P → ValuationSubring B) (σ τ:Γ →* Equiv.Perm I),
  let E:= fun v:P => (V v).valuation.Completion
  let O:= fun v:P => (Valued.v (R:= E v)).valuationSubring
  let inc:= fun v (x:B) => (↑(WithVal.toVal (V v).valuation x):E v)
  let desc:= fun a:M B => (∀ i j,IsSeparable F (a i j))∧∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
  let loc:= fun v => closure {a:M (E v) | ∃ b,desc b∧∀ i j,a i j=inc v (b i j)}
  let act:= fun (g:Γ) (a:M k) => Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
  let C:= fun g => σ g=1
  let eqs:= fun {R:Type} [Field R] (g:(M R)ˣ) =>
  ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
  let deg:= fun (a:X) i => pair (w i) a
  let pos:= D.filter fun d => 0 < pair d.1 h
  let fix:= fun a => ∀ g i,deg a (σ g i)=deg a i
  let simple:= fun d:X × X => d∈pos∧∀ a∈pos,∀ b∈pos,d.1 ≠ a.1 + b.1
  D ≠ ∅ → p ≠ l → 0 < n → (∀ g,g∈G ↔ eqs g) →
  model B G w D → model k L u (D.image Prod.swap) →
  (∀ d∈D,pair d.1 h ≠ 0) →
  IsOpen (σ.ker:Set Γ) → fix h →
  (∀ g:Γ,(C g ↔ τ g=1)∧
  (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j)∧
  (∀ x∈L,∃ y∈L,y.val=act g x.val)∧
  (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j))∧
  ((∀ i,w (σ g i)=w i) → C g)) →
  (∀ d,simple d → ∀ t,pin L u d.2 t → ∀ g,
  (∀ i,pair (w (σ g i)) d.2=pair (w i) d.2) → act g t=t) →
  (∀ d,simple d → ∀ t,pin G w d.1 t → ∀ g,
  (∀ i,pair d.1 (u (τ g i))=pair d.1 (u i)) → ∀ i j,t (σ g i) (σ g j)=t i j) →
  ∀ (b c:X) (G₀:Subgroup (M B)ˣ) (L₀:Subgroup (M k)ˣ),
  let wt:=fun i=>pair b (u i)
  let D₀:=D.filter fun d=>pair b d.2=0
  let cut:=fun v (x:(M (E v))ˣ)=> (eqs x∧x.val∈loc v)∧
  ∀ i j,deg c i ≠ deg c j → x.val i j=0
  fix c → (∀ g i,wt (τ g i)=wt i) →
  (∀ d∈pos,0 ≤ pair d.1 c∧0 ≤ pair b d.2) →
  (∀ d∈D,pair d.1 c=0 ↔ pair b d.2=0) →
  (∀ x,x∈G₀ ↔ (x∈G∧(∀ i j,deg c i ≠ deg c j → x.val i j=0))) →
  (∀ x,x∈L₀ ↔ (x∈L∧(∀ i j,wt i ≠ wt j → x.val i j=0))) →
  model B G₀ w D₀ → model k L₀ u (D₀.image Prod.swap) →
  D₀ ≠ D →
  ∀ (ρ:Γ→L) (ψ:Γ→L₀) (a:L),
  (∀ g∈W,(ψ g).val.val=a.val.val * (ρ g).val.val * act g a.val.inv) →
  let U:= {v:P | ∀ g∈(V v).inertiaSubgroup F,C g.val∧ρ g.val=1}
  (∀ v,(V v).comap (algebraMap F B)=v.val) → Uᶜ.Finite →
  let occurs:=fun (test:∀ v,(M (E v))ˣ→Prop) (D:Finset (X×X)) (L:Subgroup (M k)ˣ)
  (ρ:Γ→L) (cusp:Prop)=>
  let pos:=D.filter fun d=>0 < pair d.1 h
  ∃ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
  let A:= RestrictedProduct (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
  let rat:= fun x:A => ∃ y,desc y∧∀ v i j,(x v).val.val i j=inc v (y i j)
  let tr:= fun (a:A) (f:A → ℂ) (x:A) => f (x*a)
  let span:= fun f => Submodule.span ℂ (Set.range fun a => tr a f)
  let rad:= fun b (x:A) => ∀ v i j,deg b i ≤ deg b j →
  (x v).val.val i j=(1:M (E v)) i j
  (∀ v g,g∈H v ↔ test v g)∧
  (∀ v,∀ g:H v,g∈K v ↔ ∀ i j,g.val.val i j∈O v∧g.val.inv i j∈O v)∧
  ∃ (f:A → ℂ) (N:Submodule ℂ (A → ℂ)),
  N ≤ span f∧f ∉ N∧(∀ g∈N,∀ a,tr a g∈N)∧(∀ b,rat b → ∀ x,f (b*x)=f x)∧
  (∀ a:A,(∀ v∈U,a v∈K v) → (∀ v ∉ U,a v=1) → tr a f=f)∧
  (∀ g∈span f,IsLocallyConstant (fun a => tr a g)∧(g ∉ N → span g ⊔ N=span f))∧
  (∀ J:Subgroup A,IsOpen (J:Set A) → ∃ Y:Submodule ℂ (A → ℂ),
  FiniteDimensional ℂ Y∧∀ g∈span f,(∀ j∈J,tr j g=g) → g∈Y)∧
  (cusp → N=⊥∧
  (∀ b,fix b → (∃ d∈D,pair d.1 b ≠ 0) → ∀ x:A,∃ R:Finset A,
  R.Nonempty∧(∀ y∈R,rad b y)∧∀ z,rad b z → (∑ y∈R,f (y*z*x))=0))∧
  ∀ v∈U,
  let fr:= fun g:(V v).decompositionSubgroup F =>
  ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
  let base:= closure (Set.range fun x:F => inc v (algebraMap F B x))
  let unif:= fun t:E v => t∈base∧t ≠ 0∧(∀ x∈base,
  (x∈O v∧(x=0 ∨ x⁻¹ ∉ O v)) ↔ ∃ y∈base,y∈O v∧x=t*y)
  (∃ g,fr g)∧(∃ t,unif t)∧∀ g,fr g → g.val∈W∧∀ t,unif t →
  let upper:= fun (b:H v) (e:X) => ∀ i j,deg h i ≤ deg h j →
  b.val.val i j=if i=j then t ^ deg e i else 0
  (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a)∧
  ∃ (z:J → kˣ) (φ:H v → ℂ),
  (∃ a b:L,let s:= a.val.val * T u z * act g.val a.val.inv
  (b.val.val-1)^n=0∧b.val.val*s=s*act g.val b.val.val∧(ρ g.val).val.val=b.val.val*s)∧
  (∀ b e,upper b e →
  ∀ a∈K v,φ (b*a)=(∏ i,ι (z i).val ^ e i) *
  (Real.sqrt (q v:ℝ):ℂ) ^ (-(∑ d∈pos,pair d.1 e)))∧
  ∀ b:H v,
  let reps:= fun R:Finset (H v) =>
  (∀ a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v))∧
  ∀ a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v) →
  ∃! y:↥R,y.val⁻¹ * a∈K v
  (∃ R,reps R)∧∀ R,reps R →
  (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) f) = (∑ y∈R,φ y) • f
  occurs cut D₀ L₀ ψ True →
  occurs (fun v x=>eqs x∧x.val∈loc v) D L ρ False)
theorem checkInductionTask : PInductionTask = InductionTask := rfl

-- L-langlands-bridges-v4-standard-levi-eisenstein-series 9388ed4d07e63976e9c73819a417ab130ede733da0911b87a802405988e877fd
def PEisensteinTask : Prop := (by
  classical
  exact
  ∀(p l n r:ℕ) [Fact p.Prime] [Fact l.Prime]
  (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
  [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
  [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι:k ≃+* ℂ),
  let I:=Fin n
  let J:=Fin r
  let X:=J→ℤ
  let M:=fun R:Type=>Matrix I I R
  let pr:=fun a b:X=>∑ i,a i*b i
  let ev:=fun {R:Type} [Field R] (t:J→Rˣ) (x:X)=>∏ i,t i^x i
  let T:=fun {R:Type} [Field R] (w:I→X) (t:J→Rˣ)=>
  Matrix.diagonal fun i=>(ev t (w i)).val
  let Z:=Bool×I×I
  let cd:=fun {R:Type} (a b:M R) (i:Z)=>
  if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
  let pin:=fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→X) a (t:M R)=>t≠0∧
  (∀i j,t i j≠0→ m i - m j=a)∧
  ∀f:MvPolynomial Z R,(∀x∈H,MvPolynomial.eval (cd x.val x.inv) f=0)→
  (MvPolynomial.eval₂ (Polynomial.C:R→+* Polynomial R)
  (fun i=>Polynomial.C (cd (1:M R) 1 i) +
  (Polynomial.X:Polynomial R)*Polynomial.C (cd t (-t) i)) f).coeff 1=0
  let md:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
  (w:I→X) (D:Finset (X×X))=>
  let van:=fun f:MvPolynomial Z R=>
  ∀g∈G,MvPolynomial.eval (cd g.val g.inv) f=0
  let root:=fun a:X=>a≠0∧∃A,pin G w a A
  (∀f h,van (f*h)→van f ∨ van h)∧
  (∀g:(M R)ˣ,(∀f,van f→ MvPolynomial.eval (cd g.val g.inv) f=0)→ g∈G)∧
  (∀N:Subgroup G,N.Normal→(∀g∈N,(g.val.val-1)^n=0)→N=⊥)∧
  (∀a:X,∃e:I→ℤ,∀j,a j=∑ i,e i*w i j)∧
  (∀t:(J→Rˣ),∃g∈G,g.val=T w t)∧
  (∀g∈G,(∀t:(J→Rˣ),Commute g.val (T w t))→∃t,g.val=T w t)∧
  (∀a b:X,(a,b)∈D↔(root a∧pr a b=2∧
  ∃g∈G,∀t:(J→Rˣ),g.val*T w t*g.inv=
  T w (fun i=>t i / ev t a^b i)))
  let B:=AlgebraicClosure F
  let Γ:=B ≃ₐ[F] B
  let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
  let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
  let c:=fun x:B=>∃d:ℕ,0 < d∧x^(p^d)=x
  let gm:={g:Γ | ∀ x,c x→ g x=x}
  let W:={g:Γ | ∃ d:ℕ,(∀x,c x→ g x=x^(p^d)) ∨
  (∀x,c x→(g⁻¹) x=x^(p^d))}
  ∀(S:Set (MvPolynomial Z ℤ)) (w u:I→X) (D:Finset (X×X)) (h:X)
  (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ)
  (V:P→ValuationSubring B) (σ τ:Γ→* Equiv.Perm I),
  let E:=fun v:P=>(V v).valuation.Completion
  let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
  let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
  let desc:=fun a:M B=>(∀i j,IsSeparable F (a i j))∧∀g:Γ,∀i j,a (σ g i) (σ g j)=g (a i j)
  let loc:=fun v=>closure {a:M (E v) | ∃ b,desc b∧∀i j,a i j=inc v (b i j)}
  let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
  let C:=fun g=>σ g=1
  let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ)=>
  ∀f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (cd g.val g.inv) f=0
  let deg:=fun (a:X) i=>pr (w i) a
  let pos:=D.filter fun d=>0 < pr d.1 h
  let fix:=fun a=>∀g i,deg a (σ g i)=deg a i
  let si:=fun d:X×X=>d∈pos∧∀a∈pos,∀b∈pos,d.1≠a.1 + b.1
  D≠∅→p≠l→0 < n→(∀g,g∈G↔eqs g)→
  md B G w D→ md k L u (D.image Prod.swap)→
  (∀d∈D,pr d.1 h≠0)→
  IsOpen (σ.ker:Set Γ)→fix h→
  (∀g:Γ,(C g↔τ g=1)∧
  (∀x∈G,∃y∈G,∀i j,y.val (σ g i) (σ g j)=x.val i j)∧
  (∀x∈L,∃y∈L,y.val=act g x.val)∧
  (∀i j,pr (w (σ g i)) (u (τ g j))=pr (w i) (u j))∧
  ((∀i,w (σ g i)=w i)→C g))→
  (∀d,si d→∀t,pin L u d.2 t→∀g,
  (∀i,pr (w (σ g i)) d.2=pr (w i) d.2)→act g t=t)→
  (∀d,si d→∀t,pin G w d.1 t→∀g,
  (∀i,pr d.1 (u (τ g i))=pr d.1 (u i))→∀i j,t (σ g i) (σ g j)=t i j)→
  ∀(b c:X) (G1:Subgroup (M B)ˣ) (L1:Subgroup (M k)ˣ),
  let wt:=fun i=>pr b (u i)
  let D1:=D.filter fun d=>pr b d.2=0
  let cut:=fun v (x:(M (E v))ˣ)=>(eqs x∧x.val∈loc v)∧
  ∀i j,deg c i≠deg c j→x.val i j=0
  fix c→(∀g i,wt (τ g i)=wt i)→
  (∀d∈pos,0≤pr d.1 c∧0≤pr b d.2)→
  (∀d∈D,pr d.1 c=0↔pr b d.2=0)→
  (∀x,x∈G1↔(x∈G∧(∀i j,deg c i≠deg c j→x.val i j=0)))→
  (∀x,x∈L1↔(x∈L∧(∀i j,wt i≠wt j→x.val i j=0)))→
  md B G1 w D1→ md k L1 u (D1.image Prod.swap)→
  D1≠D→
  ∀(ρ:Γ→ L) (ψ:Γ→ L1) (a:L),
  (∀g∈W,(ψ g).val.val=a.val.val*(ρ g).val.val*act g a.val.inv)→
  let U:={v:P | ∀ g∈(V v).inertiaSubgroup F,C g.val∧ρ g.val=1}
  (∀v,(V v).comap (algebraMap F B)=v.val)→Uᶜ.Finite→
  let sat:=fun (H:∀v,Subgroup (M (E v))ˣ) (K:∀v,Subgroup ↥(H v))
    (L:Subgroup (M k)ˣ) (ρ:Γ→ L) (D:Finset (X×X))
    (eig:∀v,Finset (H v)→ℂ→Prop)=>
  let pos:=D.filter fun d=>0 < pr d.1 h
  ∀v∈U,
  let fr:=fun g:(V v).decompositionSubgroup F=>
  ∀x:V v,(V v).valuation ((g⁻¹).val x.val - x.val^q v) < 1
  let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
  let unif:=fun t:E v=>t∈base∧t≠0∧(∀x∈base,
  (x∈O v∧(x=0 ∨ x⁻¹ ∉ O v))↔∃y∈base,y∈O v∧x=t*y)
  (∃g,fr g)∧(∃t,unif t)∧∀g,fr g→ g.val∈W∧∀t,unif t→
  let up:=fun (b:H v) (e:X)=>∀i j,deg h i≤deg h j→
  b.val.val i j=if i=j then t^deg e i else 0
  (∀x:H v,∃b e,up b e∧∃a∈K v,x=b*a)∧
  ∃(z:J→kˣ) (φ:H v→ℂ),
  (∃a b:L,let s:=a.val.val*T u z*act g.val a.val.inv
  (b.val.val-1)^n=0∧b.val.val*s=s*act g.val b.val.val∧(ρ g.val).val.val=b.val.val*s)∧
  (∀b e,up b e→
  ∀a∈K v,φ (b*a)=(∏ i,ι (z i).val^e i) *
  (Real.sqrt (q v:ℝ):ℂ)^(-(∑ d∈pos,pr d.1 e)))∧
  ∀b:H v,
  let reps:=fun R:Finset (H v)=>
  (∀a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v))∧
  ∀a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v)→
  ∃! y:↥R,y.val⁻¹*a∈K v
  (∃R,reps R)∧∀R,reps R→
  eig v R (∑ y∈R,φ y)
  let occ:=fun (test:∀v,(M (E v))ˣ→Prop) (D:Finset (X×X)) (L:Subgroup (M k)ˣ)
  (ρ:Γ→ L) (cusp:Prop)=>
  ∃(H:∀v,Subgroup (M (E v))ˣ) (K:∀v,Subgroup ↥(H v)),
  let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
  let rat:=fun x:A=>∃y,desc y∧∀v i j,(x v).val.val i j=inc v (y i j)
  let tr:=fun (a:A) (f:A→ℂ) (x:A)=>f (x*a)
  let span:=fun f=>Submodule.span ℂ (Set.range fun a=>tr a f)
  let rad:=fun b (x:A)=>∀v i j,deg b i≤deg b j→
  (x v).val.val i j=(1:M (E v)) i j
  (∀v g,g∈H v↔test v g)∧
  (∀v,∀g:H v,g∈K v↔∀i j,g.val.val i j∈O v∧g.val.inv i j∈O v)∧
  ∃(f:A→ℂ) (N:Submodule ℂ (A→ℂ)),
  N≤ span f∧f ∉ N∧(∀g∈N,∀a,tr a g∈N)∧(∀b,rat b→∀x,f (b*x)=f x)∧
  (∀a:A,(∀v∈U,a v∈K v)→(∀v ∉ U,a v=1)→tr a f=f)∧
  (∀g∈span f,IsLocallyConstant (fun a=>tr a g)∧(g ∉ N→span g ⊔ N=span f))∧
  (∀J:Subgroup A,IsOpen (J:Set A)→∃Y:Submodule ℂ (A→ℂ),
  FiniteDimensional ℂ Y∧∀g∈span f,(∀j∈J,tr j g=g)→ g∈Y)∧
  (cusp→N=⊥∧
  (∀b,fix b→(∃d∈D,pr d.1 b≠0)→∀x:A,∃R:Finset A,
  R.Nonempty∧(∀y∈R,rad b y)∧∀z,rad b z→(∑ y∈R,f (y*z*x))=0))∧
  sat H K L ρ D fun v R e=>(∑ y∈R,tr (RestrictedProduct.mulSingle K v y) f)=e • f
  occ cut D1 L1 ψ True→
  ∃(H:∀v,Subgroup (M (E v))ˣ) (K:∀v,Subgroup ↥(H v)),
  let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
  let rat:=fun x:A=>∃y,desc y∧∀v i j,(x v).val.val i j=inc v (y i j)
  (∀v g,g∈H v↔eqs g∧g.val∈loc v)∧
  (∀v,∀g:H v,g∈K v↔∀i j,g.val.val i j∈O v∧g.val.inv i j∈O v)∧
  let R1:=PowerSeries ℂ
  ∃Φ:A→R1,
  let tr:=fun (a:A) (f:A→R1) (x:A)=>f (x*a)
  let W1:=Submodule.span ℂ (Set.range fun a=>tr a Φ)
  Φ≠0∧(∀b,rat b→∀x,Φ (b*x)=Φ x)∧
  (∀a:A,(∀v∈U,a v∈K v)→(∀v∉U,a v=1)→tr a Φ=Φ)∧
  (∀f∈W1,IsLocallyConstant (fun a=>tr a f))∧
  (∀J1:Subgroup A,IsOpen (J1:Set A)→
    ∃(d:ℕ) (B1:Fin d→A→R1),∀f∈W1,∃(S:Finset A) (r:Fin d→R1),
    S.Nonempty∧(∀a∈S,a∈J1)∧∀x:A,(∑ a∈S,f (x*a))=∑ i,r i*B1 i x)∧
  sat H K L ρ D fun v R e=>
  ∃evl:R1,PowerSeries.coeff 0 evl=e∧
    ∀x:A,(∑ y∈R,Φ (x*RestrictedProduct.mulSingle K v y))=evl*Φ x)
theorem checkEisensteinTask : PEisensteinTask = EisensteinTask := rfl

-- L-langlands-bridges-v4-adelic-central-quotient-reduction c606f575c5ef600e58e4f6c7bcfd0ea95d7b84b4b436852517af7a9764995944
def PCurrent4 : Prop := (by
  classical
  exact
    ∀ (p n r : ℕ) [Fact p.Prime] (F : Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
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
    ∀ (S : Set (MvPolynomial Z ℤ)) (w : I → X) (D : Finset (X × X))
      (G : Subgroup (M B)ˣ) (V : P → ValuationSubring B) (σ : Γ →* Equiv.Perm I),
    let E := fun v:P => (V v).valuation.Completion
    let O := fun v:P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x:B) => (↑(WithVal.toVal (V v).valuation x):E v)
    let desc := fun a:M B => (∀ i j,IsSeparable F (a i j))∧∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
    let loc := fun v => closure {a:M (E v) | ∃ b,desc b∧∀ i j,a i j=inc v (b i j)}
    let eqs := fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg := fun (a : X) i => pair (w i) a
    let fix := fun a => ∀ g i, deg a (σ g i) = deg a i
    0 < n → (∀ g, g ∈ G ↔ eqs g) → model B G w D →
    IsOpen (σ.ker : Set Γ) →
    (∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) →
    (∀ v, (V v).comap (algebraMap F B) = v.val) →
    ∀ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
    let rat := fun x:A => ∃ y,desc y∧∀ v i j,(x v).val.val i j=inc v (y i j)
    let rad := fun b (x:A) => ∀ v i j,deg b i≤deg b j→
      (x v).val.val i j=(1:M (E v)) i j
    (∀ v g,g∈H v↔eqs g∧g.val∈loc v)→
    (∀ v,∀ g:H v,g∈K v↔ ∀ i j,g.val.val i j∈O v∧g.val.inv i j∈O v)→
    let B₁ := {b : X // fix b ∧ ∃ d∈D, pair d.1 b ≠ 0}
    let N := fun (b : B₁) (x : A) => rad b.val x
    (∃ h : X, fix h ∧ ∀ d∈D, pair d.1 h ≠ 0) →
    (∀ v, IsOpen (K v : Set (H v)) ∧ IsCompact (K v : Set (H v))) →
    ∃ (Q Δ : Subgroup A),
      let B₂ := B₁ × ↥Q
      let U := fun (b : B₂) (x : A) => N b.1 (b.2.val*x*b.2.val⁻¹)
      (∀ x, x∈Q ↔ rat x) ∧ Q ≤ Δ ∧
      (∀ a∈Δ, ∃ g, rat g ∧ g⁻¹*a∈Subgroup.center A) ∧
        (∀ χ : Δ →* ℂˣ, (∀ δ : Δ, δ.val∈Q → χ δ=1) →
          ∃ ν : A →* ℂˣ, Continuous ν ∧ ∀ δ : Δ, ‖(χ δ : ℂ)‖ = ‖(ν δ.val : ℂ)‖) ∧
        (∃ (Y : Type) (ty : TopologicalSpace Y) (meas : MeasurableSpace Y),
          letI := ty
          letI := meas
          ∃ (_ : T2Space Y) (_ : BorelSpace Y) (π : A → Y)
            (act : A → Y → Y) (μ : MeasureTheory.Measure Y),
            MeasureTheory.IsFiniteMeasureOnCompacts μ ∧ MeasureTheory.Measure.IsOpenPosMeasure μ ∧
            Topology.IsQuotientMap π ∧ (∀ x y, π x = π y ↔ x*y⁻¹∈Δ) ∧
            (∀ a, MeasureTheory.MeasurePreserving (act a) μ μ) ∧
            ∀ a x, act a (π x) = π (x*a)) ∧
        ∀ L : Subgroup A, IsOpen (L : Set A) →
          ∃ shell : Finset A, ∀ x : A,
            (∃ δ : Δ, ∃ y∈shell, ∃ j∈L, x=δ.val*y*j) ∨
            ∃ b : B₂, ∀ u, U b u →
              ∃ δ : Δ, δ.val∈Q ∧ U b δ.val ∧ ∃ j∈L, u*x=δ.val*x*j)
theorem checkCurrent4 : PCurrent4 = Current4 := rfl

-- L-langlands-bridges-v4-adelic-cusp-reduction-periods 10c23c2af22fec470993cbe606dceee5a8075cda1cb7a41228d9a5a5f7ef21a6
def PCuspGeometry : Prop := (by
  classical
  exact
    ∀ (p n r : ℕ) [Fact p.Prime] (F : Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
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
    ∀ (S : Set (MvPolynomial Z ℤ)) (w : I → X) (D : Finset (X × X))
      (G : Subgroup (M B)ˣ) (V : P → ValuationSubring B) (σ : Γ →* Equiv.Perm I),
    let E := fun v:P => (V v).valuation.Completion
    let O := fun v:P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x:B) => (↑(WithVal.toVal (V v).valuation x):E v)
    let desc := fun a:M B => (∀ i j,IsSeparable F (a i j))∧∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
    let loc := fun v => closure {a:M (E v) | ∃ b,desc b∧∀ i j,a i j=inc v (b i j)}
    let eqs := fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg := fun (a : X) i => pair (w i) a
    let fix := fun a => ∀ g i, deg a (σ g i) = deg a i
    0 < n → (∀ g, g ∈ G ↔ eqs g) → model B G w D →
    IsOpen (σ.ker : Set Γ) →
    (∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) →
    (∀ v, (V v).comap (algebraMap F B) = v.val) →
    ∀ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
    let rat := fun x:A => ∃ y,desc y∧∀ v i j,(x v).val.val i j=inc v (y i j)
    let rad := fun b (x:A) => ∀ v i j,deg b i≤deg b j→
      (x v).val.val i j=(1:M (E v)) i j
    (∀ v g,g∈H v↔eqs g∧g.val∈loc v)→
    (∀ v,∀ g:H v,g∈K v↔ ∀ i j,g.val.val i j∈O v∧g.val.inv i j∈O v)→
    let B₁ := {b : X // fix b ∧ ∃ d∈D, pair d.1 b ≠ 0}
    let N := fun (b : B₁) (x : A) => rad b.val x
    (∃ h : X, fix h ∧ ∀ d∈D, pair d.1 h ≠ 0) →
    (∀ v, IsOpen (K v : Set (H v)) ∧ IsCompact (K v : Set (H v))) →
    ∀ v₀ : P,
    let base := closure (Set.range fun x : F => inc v₀ (algebraMap F B x))
    let unif := fun t : E v₀ => t∈base ∧ t ≠ 0 ∧ ∀ x∈base,
      ((x∈O v₀ ∧ (x=0 ∨ x⁻¹∉O v₀)) ↔ ∃ y∈base, y∈O v₀ ∧ x=t*y)
    let cen := fun a : X => fix a ∧ ∀ d∈D, pair d.1 a = 0
    let period := fun (t : E v₀) (a : X) (x : A) =>
      (∀ v, v ≠ v₀ → x v = 1) ∧
      (x v₀).val.val = Matrix.diagonal (fun i => t ^ deg a i)
    ∃ (t : E v₀) (Q Ξ : Subgroup A),
      let B₂ := B₁ × ↥Q
      let U := fun (b : B₂) (x : A) => N b.1 (b.2.val*x*b.2.val⁻¹)
      unif t ∧ (∀ x, x∈Q ↔ rat x) ∧
      (∀ a, cen a → ∃! x : A, period t a x) ∧
      (∀ x, x∈Ξ ↔ ∃ a, cen a ∧ period t a x) ∧
      Ξ ≤ Subgroup.center A ∧ Disjoint Q Ξ ∧
      (∀ Λ : Subgroup A, Λ ≤ Ξ → (∃ m : ℕ, 0 < m ∧ ∀ x∈Ξ, x^m∈Λ) →
        let Δ := Q ⊔ Λ
        DiscreteTopology ↥Δ ∧
        (∀ δ : Δ, ∃ γ∈Q, ∃ z∈Λ, δ.val=γ*z) ∧
        (∀ χ : Δ →* ℂˣ, (∀ δ : Δ, δ.val∈Q → χ δ=1) →
          ∃ ν : A →* ℂˣ, Continuous ν ∧ ∀ δ : Δ, ‖(χ δ : ℂ)‖ = ‖(ν δ.val : ℂ)‖) ∧
        (∃ (Y : Type) (ty : TopologicalSpace Y) (meas : MeasurableSpace Y),
          letI := ty
          letI := meas
          ∃ (_ : T2Space Y) (_ : BorelSpace Y) (π : A → Y)
            (act : A → Y → Y) (μ : MeasureTheory.Measure Y),
            MeasureTheory.IsFiniteMeasureOnCompacts μ ∧ MeasureTheory.Measure.IsOpenPosMeasure μ ∧
            Topology.IsQuotientMap π ∧ (∀ x y, π x = π y ↔ x*y⁻¹∈Δ) ∧
            (∀ a, MeasureTheory.MeasurePreserving (act a) μ μ) ∧
            ∀ a x, act a (π x) = π (x*a)) ∧
        ∀ L : Subgroup A, IsOpen (L : Set A) →
          ∃ shell : Finset A, ∀ x : A,
            (∃ δ : Δ, ∃ y∈shell, ∃ j∈L, x=δ.val*y*j) ∨
            ∃ b : B₂, ∀ u, U b u →
              ∃ δ : Δ, δ.val∈Q ∧ U b δ.val ∧ ∃ j∈L, u*x=δ.val*x*j) ∧
      (∀ b : B₁, ∀ x : A, U (b,1) x ↔ N b x) ∧
      ∀ S₀ : B₁ → Finset A → Finset A,
        (∀ b W, (S₀ b W).Nonempty ∧ ∀ a∈S₀ b W, N b a) →
        ∃ S₁ : B₂ → Finset A → Finset A,
          (∀ b W, (S₁ b W).Nonempty ∧ ∀ a∈S₁ b W, U b a) ∧
          (∀ b W, S₁ (b,1) W = S₀ b W) ∧
          ∀ (L : Finset A) (P₀ : Finset B₂),
            ∃ (L' : Finset A) (P' : Finset B₁) (E' : Finset Q),
              L ⊆ L' ∧ ∀ (k : Type) [Field k] (f : A → k),
                (∀ γ∈E', ∀ x∈L', f (γ.val*x) = f x) →
                (∀ b∈P', ∀ W : Finset A, W ⊆ L' → ∀ x∈W, ∀ y∈L', N b y →
                  (∑ a∈S₀ b W, f (a*y*x)) = 0) →
                ∀ b∈P₀, ∀ W : Finset A, W ⊆ L → ∀ x∈W, ∀ y∈L, U b y →
                  (∑ a∈S₁ b W, f (a*y*x)) = 0)
theorem checkCuspGeometry : PCuspGeometry = CuspGeometry := rfl

-- L-langlands-bridges-v4-central-degree-adelic-reduction e2595a5a8ac3c30b6b8777c35599c10ce2cc7363bcf405f047f7262b85c34b46
def PDegreeTask : Prop := (by
  classical
  exact
    ∀ (p n r : ℕ) [Fact p.Prime] (F : Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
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
    ∀ (S : Set (MvPolynomial Z ℤ)) (w : I → X) (D : Finset (X × X))
      (G : Subgroup (M B)ˣ) (V : P → ValuationSubring B) (σ : Γ →* Equiv.Perm I),
    let E := fun v:P => (V v).valuation.Completion
    let O := fun v:P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x:B) => (↑(WithVal.toVal (V v).valuation x):E v)
    let desc := fun a:M B => (∀ i j,IsSeparable F (a i j))∧∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
    let loc := fun v => closure {a:M (E v) | ∃ b,desc b∧∀ i j,a i j=inc v (b i j)}
    let eqs := fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg := fun (a : X) i => pair (w i) a
    let fix := fun a => ∀ g i, deg a (σ g i) = deg a i
    0 < n → (∀ g, g ∈ G ↔ eqs g) → model B G w D →
    IsOpen (σ.ker : Set Γ) →
    (∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) →
    (∀ v, (V v).comap (algebraMap F B) = v.val) →
    ∀ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
    let rat := fun x:A => ∃ y,desc y∧∀ v i j,(x v).val.val i j=inc v (y i j)
    let rad := fun b (x:A) => ∀ v i j,deg b i≤deg b j→
      (x v).val.val i j=(1:M (E v)) i j
    (∀ v g,g∈H v↔eqs g∧g.val∈loc v)→
    (∀ v,∀ g:H v,g∈K v↔ ∀ i j,g.val.val i j∈O v∧g.val.inv i j∈O v)→
    let B₁ := {b : X // fix b ∧ ∃ d∈D, pair d.1 b ≠ 0}
    let N := fun (b : B₁) (x : A) => rad b.val x
    (∃ h : X, fix h ∧ ∀ d∈D, pair d.1 h ≠ 0) →
    (∀ v, IsOpen (K v : Set (H v)) ∧ IsCompact (K v : Set (H v))) →
    ∀ Q : Subgroup A, (∀ x, x∈Q ↔ rat x) → DiscreteTopology Q →
    (letI : MeasurableSpace A := borel A
     ∃ m : MeasureTheory.Measure A, m.IsHaarMeasure ∧ m.IsMulRightInvariant) ∧ ∃ (Λ : Type) (_ : CommGroup Λ) (_ : IsMulTorsionFree Λ)
      (_ : TopologicalSpace Λ) (_ : DiscreteTopology Λ) (d : A →* Λ) (Ξ : Subgroup A),
      let Δ := Q ⊔ Ξ
      let B₂ := B₁ × ↥Q
      let U := fun (b : B₂) (x : A) => N b.1 (b.2.val*x*b.2.val⁻¹)
      Ξ ≤ Subgroup.center A ∧ Continuous d ∧ Q ≤ d.ker ∧ Set.InjOn d (Ξ : Set A) ∧
        ∀ L : Subgroup A, IsOpen (L : Set A) →
          ∃ shell : Finset A, ∀ x : A,
            (∃ δ : Δ, ∃ y∈shell, ∃ j∈L, x=δ.val*y*j) ∨
            ∃ b : B₂, ∀ u, U b u →
              ∃ δ : Δ, δ.val∈Q ∧ U b δ.val ∧ ∃ j∈L, u*x=δ.val*x*j)
theorem checkDegreeTask : PDegreeTask = DegreeTask := rfl

-- L-langlands-bridges-v4-elliptic-finite-cusp-equations 32dd5654d9040e0f5373d83c58c8ecbbeb32c1f6af9777ed237bc7406c63723b
def PCurrent5 : Prop := (by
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
    (∀ v,(V v).comap (algebraMap F B)=v.val)→ Uᶜ.Finite→ elliptic→
    ∀ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
    let rat := fun x:A => ∃ y,desc y∧∀ v i j,(x v).val.val i j=inc v (y i j)
    let rad := fun b (x:A) => ∀ v i j,deg b i≤deg b j→
      (x v).val.val i j=(1:M (E v)) i j
    (∀ v g,g∈H v↔eqs g∧g.val∈loc v)→
    (∀ v,∀ g:H v,g∈K v↔ ∀ i j,g.val.val i j∈O v∧g.val.inv i j∈O v)→
    let Y:={b:X // fix b∧∃ d∈D,pair d.1 b≠0}
    ∀ Δ:Subgroup A,(∀ a,rat a→ a∈Δ)→
    (∀ a∈Δ,∃ g,rat g∧g⁻¹*a∈Subgroup.center A)→
    ∃ (Λ:Set (Finset A × ℂ)) (J₀:Subgroup A) (x₀:A) (C₀:Subring ℂ) (χ:Δ →* C₀ˣ)
      (S₀:Y→ Finset A→ Finset A),
    IsOpen (J₀:Set A)∧IsCompact (J₀:Set A)∧(∀ i:Λ,i.val.2∈C₀)∧
    (∀ a:A,(∀ v∈U,a v∈K v)→ (∀ v∉U,a v=1)→ a∈J₀)∧
    (∀ a:Δ,rat a.val→ χ a=1)∧
    (∀ b W,(S₀ b W).Nonempty∧∀ a∈S₀ b W,rad b.val a)∧
    (∀ (L₀:Finset A) (T₀:Finset Λ) (P₀:Finset Y) (E₀:Finset Δ),
      ∃ y:(A ⧸ J₀)→ ℂ,let f:=fun x:A=>y (QuotientGroup.mk x)
      f x₀=1∧
      (∀ a∈E₀,∀ x∈L₀,f (a.val*x)=((χ a).val:ℂ)*f x)∧
      (∀ i∈T₀,∀ x∈L₀,(∑ a∈i.val.1,f (x*a))=i.val.2*f x)∧
      ∀ b∈P₀,∀ W:Finset A,W⊆L₀→ ∀ x∈W,∀ z∈L₀,rad b.val z→
        (∑ a∈S₀ b W,f (a*z*x))=0)∧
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
theorem checkCurrent5 : PCurrent5 = Current5 := rfl

-- L-langlands-bridges-v4-nonelliptic-finite-hecke-minors 84780830fcec0ac1b3331444999bf779daa962f6d3936fb853f6ea6bc62c2a24
def PCurrent6 : Prop := (by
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
(∀ v g,g∈H v↔eqs g∧g.val∈loc v)∧
(∀ v,∀ g:H v,g∈K v↔ ∀ i j,g.val.val i j∈O v∧g.val.inv i j∈O v)∧
(¬elliptic→
∃ (Λ:Set (Finset A × ℂ)) (D₀:Subgroup A) (x₀:A) (d:Subgroup A→ℕ),
IsOpen (D₀:Set A)∧IsCompact (D₀:Set A)∧
(∀ a:A,(∀ v∈U,a v∈K v)→ (∀ v∉U,a v=1)→ a∈D₀)∧
(∀ (L₀:Finset A) (T₀:Finset Λ) (P₀:Finset (Subgroup A)),
  ∃ f:A→ℂ,f x₀=1∧
  (∀ a,rat a→∀ x,f (a*x)=f x)∧(∀ a∈D₀,∀ x,f (x*a)=f x)∧
  (∀ i∈T₀,∀ x∈L₀,(∑ a∈i.val.1,f (x*a))=i.val.2*f x)∧
  ∀ J∈P₀,IsOpen (J:Set A)→IsCompact (J:Set A)→
  ∀ x g:Fin (d J+1)→A,(∀ i,x i∈L₀∧g i∈L₀)→
  ∀ R:Fin (d J+1)→Finset A,(∀ i,(∀ a∈R i,a∈J)∧
    ∀ h∈J,∃! a:↥(R i),(a.val*g i)⁻¹*(h*g i)∈D₀)→
    (Matrix.of fun i j=>∑ a∈R j,f (x i*a*g j)).det=0)∧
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
          (R.image (RestrictedProduct.mulSingle K v),∑ y∈R,φ y)∈Λ))
theorem checkCurrent6 : PCurrent6 = Current6 := rfl

-- L-langlands-bridges-v4-global-functoriality-full 9e2b84d652498ad4ea04eca6d883621c3737a9d266658c75f5ff09e84b39d8f7
def PSharpTransferV4 : Prop := (by
  exact LiuGlobalTransfer.SharpTransferV4)
theorem checkSharpTransferV4 : PSharpTransferV4 = SharpTransferV4 := rfl

-- L-langlands-bridges-v4-global-reciprocity-full 89a433b34bb57ce8b11ad6e42a524397af9eff82d2c8bb342eefd7d3b9426a85
def PSharpReciprocityV4 : Prop := (by
  exact LiuGlobalTransfer.SharpReciprocityV4)
theorem checkSharpReciprocityV4 : PSharpReciprocityV4 = SharpReciprocityV4 := rfl

-- L-langlands-bridges-v4-hyperspecial-integral-model-conjugacy b12e79b412b75f0e290aaf9c16338aff28b73b7522c94bafb5381b3daf53f18e
def PIntegralConjugacy : Prop := (by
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
    ∀ (H : Subgroup (M E)ˣ) (K K' : Subgroup H),
    (∀ x, x ∈ H ↔ eqs x ∧ x.val ∈ loc) →
    (∀ x : H, x ∈ K ↔ ∀ i j, x.val.val i j ∈ OE ∧ x.val.inv i j ∈ OE) →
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
    ∃ a : (M E)ˣ, eqs a ∧
      ∃ ha : ∀ x : (M E)ˣ, (x ∈ H ↔ a*x*a⁻¹ ∈ H),
      ∀ x : H, (x ∈ K' ↔ (⟨a*x.val*a⁻¹, (ha x.val).mp x.property⟩ : H) ∈ K))
theorem checkIntegralConjugacy : PIntegralConjugacy = IntegralConjugacy := rfl

def Source : Prop :=
  PDeskCurrent3 ∨ PInnerParameter ∨ PInterpolation ∨ PBoundedCharacters ∨
  ((PCuspTraceTask ∨ PFiniteCentralTask ∨ PCuspIdealTask) ∧
   (PSupportTask ∨ PSupportInclusionTask))

def Target : Prop :=
  PDeskRootedTask ∨ PFiniteDetection ∨
  ((PEllipticTask ∨ PFiniteEll) ∧ (PInductionTask ∨ PEisensteinTask)) ∨
  ((PCurrent4 ∨ PCuspGeometry ∨ PDegreeTask) ∧ PCurrent5 ∧ PCurrent6)

theorem conjugacy : PIntegralConjugacy := provedConjugacy

theorem sourceWindows (h : Source) : DeskCurrent3 := by
  rcases h with s | s | s | s | ⟨c,p⟩
  · exact s
  · exact windowsOfInner s
  · exact windowsOfInterpolation s
  · exact windowsOfBounded s
  · have cusp : CuspTraceTask :=
      c.elim (fun t => t) (fun t => t.elim cuspOnFiniteCentral cuspTraceByIdeal)
    exact traceSuffices (p.elim (tracePair cusp) (traceBySupportInclusion cusp))

theorem targetRealization (h : Target) : DeskRootedTask := by
  rcases h with s | s | ⟨e,l⟩ | ⟨g,b,c⟩
  · exact s
  · exact rootedFromDetection s
  · exact rootedByLevi (e.elim (fun t => t) ellipticOnFinite)
      (l.elim (fun t => t) inductionByEisenstein)
  · apply rootedFromDetection
    exact g.elim (fun t => detectionFromShells t b c)
      (fun t => t.elim (fun x => detectionFromPeriods x b c)
        (fun x => detectionFromDegrees x b c))

theorem reciprocity (h : Target) : PSharpReciprocityV4 :=
  reciprocityFromPublished (targetRealization h)

theorem completeFromTwo (source : Source) (target : Target) :
    PSharpTransferV4 ∧ PSharpReciprocityV4 :=
  sharpOnTwo (sourceWindows source) (targetRealization target)

theorem directFromTwo (source : Source) (target : Target) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  directOnTwo (sourceWindows source) (targetRealization target)

theorem directFromJoint (h : PSharpTransferV4) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  ⟨directIffBoth.mpr (sharpTransferIffBoth.mp h), reciprocityOfSharpTransfer h⟩

#print axioms checkDeskCurrent3
#print axioms checkInnerParameter
#print axioms checkInterpolation
#print axioms checkBoundedCharacters
#print axioms checkCuspTraceTask
#print axioms checkFiniteCentralTask
#print axioms checkCuspIdealTask
#print axioms checkSupportTask
#print axioms checkSupportInclusionTask
#print axioms checkDeskRootedTask
#print axioms checkFiniteDetection
#print axioms checkEllipticTask
#print axioms checkFiniteEll
#print axioms checkInductionTask
#print axioms checkEisensteinTask
#print axioms checkCurrent4
#print axioms checkCuspGeometry
#print axioms checkDegreeTask
#print axioms checkCurrent5
#print axioms checkCurrent6
#print axioms checkSharpTransferV4
#print axioms checkSharpReciprocityV4
#print axioms checkIntegralConjugacy
#print axioms conjugacy
#print axioms sourceWindows
#print axioms targetRealization
#print axioms reciprocity
#print axioms completeFromTwo
#print axioms directFromTwo
#print axioms directFromJoint
end LiuGlobalTransfer.Published
