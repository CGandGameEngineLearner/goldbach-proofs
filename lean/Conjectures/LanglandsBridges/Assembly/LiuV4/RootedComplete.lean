import Conjectures.LanglandsBridges.Assembly.LiuV4.VerifyRooted
import Conjectures.LanglandsBridges.Assembly.LiuV4.LeviReduction
namespace LiuGlobalTransfer
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 22000
def EllipticTask : Prop := (by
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
def InductionTask : Prop := (by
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
def RootedComplete : Prop := (by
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
    (∀ Y, stable Y → ∃ Y', stable Y' ∧ IsCompl Y Y') →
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

theorem rootedComplete (ell : EllipticTask) (lift : InductionTask) : RootedComplete := by
  classical
  unfold RootedComplete
  intro p l n r hp hl F k hF hRat hFun hk hPad hAlg hak ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L ρ V σ τ E O inc desc loc act C eqs U stable deg pos fix simple
    hD hpl hn heq hG hL hr ho hh hd hpL hpG hco hcon field elliptic hv hu hs
  have el := ell p l n r F k ι S w u D h G L V σ τ hD hpl hn heq hG hL hr ho hh hd hpL hpG
  by_cases isEll : elliptic
  · have zero : D.filter (fun d => pair 0 d.2 = 0) = D := by simp [pair,X,J]
    have mg : model B G w (D.filter (fun d => pair 0 d.2 = 0)) := by rw [zero]; exact hG
    have ml : model k L u ((D.filter (fun d => pair 0 d.2 = 0)).image Prod.swap) := by rw [zero]; exact hL
    have out := el 0 0 G L (by simp [fix,deg,pair]) (by simp [pair,X,J]) (by simp [pair,X,J])
      (by simp [pair,X,J]) (by simp [deg,pair]) (by simp [pair,X,J]) mg ml ρ hco hcon hv hu hs isEll
    let full := fun v (x:(M (E v))ˣ) => eqs x ∧ x.val ∈ loc v
    let blk := fun v (x:(M (E v))ˣ) => full v x ∧ ∀ i j,deg 0 i ≠ deg 0 j → x.val i j=0
    have blk_eq : blk = full := by
      funext v x
      simp only [blk,deg,pair,X,J,Pi.zero_apply,mul_zero,Finset.sum_const_zero,ne_eq,not_true_eq_false,
        false_implies,implies_true,and_true]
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
    change occurs blk (D.filter fun d => pair 0 d.2 = 0) L ρ elliptic at out
    rw [zero,blk_eq] at out
    obtain ⟨H,K,mem,cut,f,N,le,nz,inv,left,level,smooth,adm,cusp,spec⟩ := out
    exact ⟨H,K,mem,cut,f,N,le,nz,inv,left,level,smooth,adm,fun _ => cusp,spec⟩
  obtain ⟨b,c₀,a,G₀,L₀,ψ,fx,wt,sm,dom,fit,cutG,cutL,mg,ml,move,par,good,hell⟩ :=
    Levi.ellipticReduction p l n r F k ι S w u D h G L ρ V σ τ hD hpl hn heq hG hL hr ho hh hd hpL hpG
      hco hcon hv hu hs isEll
  have cp : ∀ Y : Submodule k (I → k),
      (∀ g ∈ W, C g → ∀ x∈Y, (ψ g).val.val.mulVec x ∈ Y) →
      ∃ Z : Submodule k (I → k), (∀ g ∈ W, C g → ∀ x∈Z, (ψ g).val.val.mulVec x ∈ Z) ∧ IsCompl Y Z := by
    intro Y hy
    obtain ⟨Z,hz,co⟩ := par.2.2.2 Y (fun g hg e => hy g hg ((hd g).1.mpr e))
    exact ⟨Z,fun g hg e => hz g hg ((hd g).1.mp e),co⟩
  have co : ∀ g∈W, ∀ x∈W, (ψ (g*x)).val.val=(ψ g).val.val * act g (ψ x).val.val := by
    simpa only [Dual.Cocy,act,PinEquivariant.act,map_inv] using par.1
  have small := el b c₀ G₀ L₀ fx wt dom fit cutG cutL mg ml ψ co par.2.1 hv (by rw [good]; exact hu) cp hell
  have ind := lift p l n r F k ι S w u D h G L V σ τ hD hpl hn heq hG hL hr ho hh hd hpL hpG
    b c₀ G₀ L₀ fx wt dom fit cutG cutL mg ml sm ρ ψ a move hv hu
  have big := ind (by
    obtain ⟨H,K,mem,cut,f,N,le,nz,inv,left,level,smooth,adm,cusp,spec⟩ := small
    refine ⟨H,K,mem,cut,f,N,le,nz,inv,left,?_,smooth,adm,fun _ => cusp hell,?_⟩
    · simpa only [good] using level
    · simpa only [good] using! spec)
  obtain ⟨H,K,mem,cut,f,N,le,nz,inv,left,level,smooth,adm,_,spec⟩ := big
  exact ⟨H,K,mem,cut,f,N,le,nz,inv,left,level,smooth,adm,fun _ he => (isEll he).elim,spec⟩
#print axioms rootedComplete
end LiuGlobalTransfer
