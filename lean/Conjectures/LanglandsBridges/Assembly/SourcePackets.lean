import Mathlib

namespace LiuGlobalTransfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def SourceSpectrum : Prop := (by
  classical
  exact
    ∀ (p n r:ℕ) [Fact p.Prime]
      (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [Field k] [IsAlgClosed k] (ι:k ≃+* ℂ),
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
    ∀ (S:Set (MvPolynomial Z ℤ)) (w u:I→ X) (D:Finset (X × X)) (h:X)
      (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ)
      (V:P→ ValuationSubring B) (σ τ:Γ →* Equiv.Perm I),
    let E:=fun v:P=>(V v).valuation.Completion
    let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
    let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
    let desc:=fun a:M B=>(∀ i j,IsSeparable F (a i j)) ∧
      ∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
    let loc:=fun v=>closure {a:M (E v) | ∃ b,desc b∧∀ i j,a i j=inc v (b i j)}
    let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
    let C:=fun g=>σ g=1
    let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg:=fun (a:X) i=>pair (w i) a
    let pos:=D.filter fun d=>0 < pair d.1 h
    let fix:=fun a=>∀ g i,deg a (σ g i)=deg a i
    let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    0 < n→ (∀ g,g∈G↔eqs g) →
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
    (∀ v,(V v).comap (algebraMap F B)=v.val) →
    ∀ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let good:=fun v:P=>(∀ g∈(V v).inertiaSubgroup F,C g.val) ∧
      (∀ g,g∈H v↔eqs g∧g.val∈loc v) ∧
      (∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v)
    (∀ᶠ v in Filter.cofinite,good v) →
    (∀ v,IsOpen (K v:Set (H v)) ∧ IsCompact (K v:Set (H v))) →
    let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
    let tr:=fun (a:A) (f:A→ ℂ) (x:A)=>f (x*a)
    let span:=fun f=>Submodule.span ℂ (Set.range fun a=>tr a f)
    ∀ (f:A→ ℂ) (N:Submodule ℂ (A→ ℂ)),
    let R:=fun (v:P) (a:H v)=>tr (RestrictedProduct.mulSingle K v a)
    let fixed:=fun (v:P) (y:A→ ℂ)=>∀ b∈K v,R v b y-y∈N
    let U:={v:P | good v ∧ ∃ y∈span f,y∉N∧fixed v y}
    N ≤ span f→ f∉N→ (∀ g∈N,∀ a,tr a g∈N)→
      (∀ g∈span f,IsLocallyConstant (fun a=>tr a g)∧(g∉N→ span g ⊔ N=span f)) →
      (∀ J:Subgroup A,IsOpen (J:Set A)→ ∃ Y:Submodule ℂ (A→ ℂ),
        FiniteDimensional ℂ Y∧∀ g∈span f,(∀ j∈J,tr j g=g)→ g∈Y) →
    Uᶜ.Finite ∧
    (∃ y∈span f,y∉N∧∀ a:A,(∀ v∈U,a v∈K v)→ (∀ v∉U,a v=1)→ tr a y-y∈N) ∧
    ∀ v∈U,
        let fr:=fun g:(V v).decompositionSubgroup F =>
          ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
        let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
        let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
          (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
        let reps:=fun (b:H v) (S:Finset (H v)) =>
          (∀ a∈S,a∈DoubleCoset.doubleCoset b (K v) (K v)) ∧
          ∀ a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v) →
            ∃! y:↥S,y.val⁻¹ * a∈K v
        let eig:=fun (χ:H v→ ℂ) =>∀ b S,reps b S→ ∀ y∈span f,fixed v y→
          (∑ a∈S,R v a y) - χ b • y∈N
        let sat:=fun (χ:H v→ ℂ) (t:E v) (z:J→ kˣ)=>
          let upper:=fun (b:H v) (e:X)=>∀ i j,deg h i ≤ deg h j →
            b.val.val i j=if i=j then t ^ deg e i else 0
          (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a) ∧
          ∃ φ:H v→ ℂ,
            (∀ b e,upper b e → ∀ a∈K v,φ (b*a)=(∏ i,ι (z i).val ^ e i) *
              (Real.sqrt (q v:ℝ):ℂ) ^ (-(∑ d∈pos,pair d.1 e))) ∧
            ∀ b S,reps b S→ (∑ y∈S,φ y)=χ b
        (∃ g,fr g)∧(∃ t,unif t)∧(∀ b,∃ S,reps b S)∧
        (∃! χ,eig χ) ∧ ∀ χ,eig χ →
          χ 1=1 ∧ (∀ a b c:H v,a∈K v→ c∈K v→ χ (a*b*c)=χ b) ∧
          (∀ a b S T₀,reps a S→ reps b T₀→ ∀ y∈span f,fixed v y→
            (∑ x∈S, ∑ t∈T₀,R v (x*t) y) - (χ a * χ b) • y∈N) ∧
          ∃ z:J→ kˣ, (∀ t,unif t→ sat χ t z) ∧
          ∀ g,fr g→ ∀ t,unif t→ ∀ w,(sat χ t w ↔
            ∃ a:L,T u w=a.val.val * T u z * act g.val a.val.inv))
def LocalPackets : Prop := (by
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
    Uᶜ.Finite ∧ ∃ z:P → J → kˣ,
      ∀ v∈U,
        let fr:=fun g:(V v).decompositionSubgroup F =>
          ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
        let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
        let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
          (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
        (∃ g,fr g)∧(∃ t,unif t)∧∀ t,unif t →
        let upper:=fun (b:H v) (e:X)=>∀ i j,deg h i ≤ deg h j →
          b.val.val i j=if i=j then t ^ deg e i else 0
        (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a) ∧
        ∃ φ:H v→ ℂ,
          (∀ b e,upper b e →
            ∀ a∈K v,φ (b*a)=(∏ i,ι (z v i).val ^ e i) *
              (Real.sqrt (q v:ℝ):ℂ) ^ (-(∑ d∈pos,pair d.1 e))) ∧
          ∀ b:H v,
            let reps:=fun R:Finset (H v) =>
              (∀ a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v)) ∧
              ∀ a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v) →
                ∃! y:↥R,y.val⁻¹ * a∈K v
            (∃ R,reps R)∧∀ R,reps R →
              ∀ z∈span f,(∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N) →
              (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) z) - (∑ y∈R,φ y) • z∈N)

theorem packetsAtCharts (hs : SourceSpectrum) : LocalPackets := by
  classical
  unfold LocalPackets
  unfold SourceSpectrum at hs
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L d V σ τ E O inc tw sep desc loc act C eqs deg pos fix simple
    hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K qs hj jint hH hK good top
    A rat tr span f N U sub ne inv left smooth adm
  let desc₀ := fun a:M B => sep a ∧ ∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
  have ed : desc (fun _ => 1) = desc₀ := by
    funext x
    apply propext
    refine and_congr_right fun _ => forall_congr' fun g => ?_
    change (1 : M B) * _ * 1 = x ↔ _
    rw [one_mul,mul_one]
    constructor
    · intro he i j
      have e := congrFun (congrFun he (σ g i)) (σ g j)
      simpa using e.symm
    · intro he
      ext i j
      simpa using (he (σ g⁻¹ i) (σ g⁻¹ j)).symm
  let loc₀ := fun v => closure {a:M (E v) | ∃ b,desc₀ b∧∀ i j,a i j=inc v (b i j)}
  have el : loc (fun _ => 1) = loc₀ := by
    unfold loc
    rw [ed]
  let good₀ := fun v:P => (∀ g∈(V v).inertiaSubgroup F,C g.val) ∧
      (∀ g,g∈H v↔eqs g∧g.val∈loc₀ v) ∧
      (∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v)
  have gl (v : P) (hq : qs v (j v)) (inert : ∀ g∈(V v).inertiaSubgroup F,C g.val) :
      good₀ v := by
    refine ⟨inert,fun g => ?_,hK v⟩
    rw [hH,← el]
    exact and_congr_right (hq.2 g)
  have co : ∀ᶠ v in Filter.cofinite, good₀ v := good.mono fun v hv => gl v hv.1 hv.2
  let U₀ := {v : P | good₀ v ∧ ∃ z∈span f,z∉N∧∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N}
  have incl : U ⊆ U₀ := fun v hv => ⟨gl v hv.1 hv.2.1,hv.2.2⟩
  obtain ⟨fin,_,localData⟩ := hs p n r F k ι S w u D h G L V σ τ hn eq gm lm reg op fx equiv
    pinL pinG hv H K co top f N sub ne inv smooth adm
  have cof : ∀ᶠ v in Filter.cofinite, v ∈ U₀ := fin
  refine ⟨show ∀ᶠ v in Filter.cofinite, v ∈ U from
    (good.and cof).mono fun v hv => ⟨hv.1.1,hv.1.2,hv.2.2⟩,?_⟩
  suffices step : ∀ v ∈ U, ∃ z:J → kˣ,
            let fr:=fun g:(V v).decompositionSubgroup F =>
          ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
        let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
        let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
          (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
        (∃ g,fr g)∧(∃ t,unif t)∧∀ t,unif t →
        let upper:=fun (b:H v) (e:X)=>∀ i j,deg h i ≤ deg h j →
          b.val.val i j=if i=j then t ^ deg e i else 0
        (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a) ∧
        ∃ φ:H v→ ℂ,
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
              (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) z) - (∑ y∈R,φ y) • z∈N by
    choose! z h using step
    exact ⟨z,h⟩
  intro v hv
  obtain ⟨fr₀,t₀,reps₀,⟨χ,hχ,_⟩,spec⟩ := localData v (incl hv)
  obtain ⟨_,_,_,z,hz,_⟩ := spec χ hχ
  refine ⟨z,?_⟩
  intro fr base unif
  refine ⟨fr₀,t₀,?_⟩
  intro t ht upper
  obtain ⟨iwa,φ,norm,sums⟩ := hz t ht
  refine ⟨iwa,φ,norm,?_⟩
  intro b rep
  refine ⟨reps₀ b,?_⟩
  intro R hr y hy fy
  rw [sums b R hr]
  exact hχ b R hr y hy fy

#print axioms packetsAtCharts
end LiuGlobalTransfer
