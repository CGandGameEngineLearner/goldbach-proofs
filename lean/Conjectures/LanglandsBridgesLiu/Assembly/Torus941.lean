import Conjectures.LanglandsBridgesLiu.Assembly.Chart921
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces
namespace LiuGlobalTransfer
set_option maxHeartbeats 80000000
set_option maxRecDepth 40000
set_option synthInstance.maxHeartbeats 300000

theorem torusCharacterProved : TorusCharacterTask :=
  Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces

def EmptyRootTrace : Prop := (by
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
  D=∅→ p≠l→ 0 < n→ (∀ g,g∈G↔eqs g)→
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
∃ (t:U→ L) (tr:Γ→ k),
  (∀ v:U,(t v).val.val=T u (z v.val))∧
  (∀ a∈W,ContinuousOn (fun x=> tr (x*a)) geom)∧
  (∀ v,∀ g∈inertia v,∀ a∈W,tr (g*a)=tr a)∧
  ∀ m,∀ y:Fin m→Γ,(∀ i,y i∈W)→∃ x:X m,
  (∀ w:List (Fin m),w.length≤n^2 + 2→
  Matrix.trace ((w.map (fun i=> (x i).val.val * perm (y i))).prod)=tr ((w.map y).prod))∧
  ∀ i v,y i∈fr v→∀ f,reg 1 (fun _=>y i) f→f (fun _=>x i)=f (fun _=>t v))

def RootedCuspTrace : Prop := (by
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
  D.Nonempty→ p≠l→ 0 < n→ (∀ g,g∈G↔eqs g)→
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

theorem emptyRootTrace : EmptyRootTrace := by
  classical
  unfold EmptyRootTrace
  intro p l n r hp hl F k hf alg ff nk ak ak' ic ι I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L d V σ τ E O inc tw sep desc loc act C eqs deg pos fix simple
    empty hpl hn heq gm lm hr op fx eq pl pg ld ds dc hv j H K qs hj hi hh hk A rat tr span
    f N U ns fn nt ratf lc adm hu z hz
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  have modG : TcV.Model G w := by
    have h0 : model B G w ∅ := by rw [← empty]; exact gm
    exact h0
  have eqG : ∀ g,g ∈ G ↔ TcV.Eqs S g := heq
  have comm (v : P) (x y : H v) : x*y = y*x := by
    have : CharP (E v) p := CharP.of_ringHom_of_ne_zero (TMA.coeV (V v)) p hp.out.ne_zero
    have diag (a : H v) : ∃ t : Fin r → (E v)ˣ, a.val.val = TcV.T w t :=
      (TcV.transfer modG eqG a.val (ringChar.eq (E v) p)).mp ((hh v a.val).mp a.property).1
    obtain ⟨b,hb⟩ := diag x
    obtain ⟨a,ha⟩ := diag y
    apply Subtype.ext
    apply Units.ext
    change x.val.val * y.val.val = y.val.val * x.val.val
    rw [hb,ha]
    unfold TcV.T
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    exact funext fun i => mul_comm _ _
  have commA (x y : A) : x*y = y*x :=
    RestrictedProduct.ext _ _ fun v => comm v (x v) (y v)
  have auto : Form.Automorphic rat f N := ⟨ns,fn,nt,ratf,lc,adm⟩
  obtain ⟨χ,lcχ,rtχ,scalar⟩ := auto.abelianCharacter commA
  refine torusCharacterProved p l n r F k ι S w u D h G L d V σ τ empty
    hpl hn heq gm lm hr op fx eq pl pg ld ds dc hv j H K hj hi hh hk U hu
    (fun v hv => ⟨hv.1,hv.2.1⟩) χ lcχ rtχ ?_ z ?_
  · intro v hv a ha
    obtain ⟨g,hg,ng,fixed⟩ := hv.2.2
    apply Units.ext
    apply scalar _ g hg ng
    rw [Units.val_one,one_smul]
    exact fixed a ha
  intro v hv base unif
  obtain ⟨g,hg,ng,fixed⟩ := hv.2.2
  refine ⟨(hz v hv).1,?_⟩
  intro t ht upper
  obtain ⟨iwa,φ,values,hecke⟩ := (hz v hv).2 t ht
  refine ⟨iwa,?_⟩
  intro b e hb a ha
  have rel := (hecke (b*a)).2 {b*a} (Form.abelianReps (K v) (comm v) (b*a)) g hg fixed
  rw [Finset.sum_singleton,Finset.sum_singleton] at rel
  refine (scalar _ g hg ng (φ (b*a)) rel).trans ?_
  have nil : pos = ∅ := by simp only [pos,empty,Finset.filter_empty]
  rw [values b e hb a ha,nil,Finset.sum_empty,neg_zero,zpow_zero,mul_one]

theorem cuspByRooted (c : RootedCuspTrace) : CuspTraceTask := by
  classical
  unfold CuspTraceTask
  intro claim p l n r hp hl F k hf alg ff nk ak ak' ic ι I J X M pr ev T Z cd pin md B Γ P q c₀ gm W
    S w u D h G L d V σ τ E O inc tw sep ds lc act C eqs dg pos fix si
    hpl hn heq mg ml hr op fx eq pl pg ld hs dc hv j H K qs hj hi hh hk A rat tr span
    f N U ns fn nt ratf sm adm hu z hz ch rad cusp
  by_cases hd : D.Nonempty
  · exact c p l n r F k ι S w u D h G L d V σ τ hd
      hpl hn heq mg ml hr op fx eq pl pg ld hs dc hv j H K hj hi hh hk f N ns fn nt ratf sm adm hu z hz cusp
  exact emptyRootTrace p l n r F k ι S w u D h G L d V σ τ (Finset.not_nonempty_iff_eq_empty.mp hd)
    hpl hn heq mg ml hr op fx eq pl pg ld hs dc hv j H K hj hi hh hk f N ns fn nt ratf sm adm hu z hz

theorem sourceByRoots (h : NonemptyRootTrace) : DeskCurrent3 :=
  traceSuffices (traceByTorusCharacter h torusCharacterProved)

theorem bothByRoots (h : NonemptyRootTrace) (t : Published.Target ∨ Published.LocalCases) :
    DirectTransferV4 ∧ SharpReciprocityV4 :=
  Published.directOfEither (.inl (sourceByRoots h)) (t.imp_right Published.byCases)

#print axioms torusCharacterProved
#print axioms emptyRootTrace
#print axioms cuspByRooted
#print axioms sourceByRoots
#print axioms bothByRoots
end LiuGlobalTransfer
