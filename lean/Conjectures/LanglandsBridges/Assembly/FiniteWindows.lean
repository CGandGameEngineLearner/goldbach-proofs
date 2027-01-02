import Conjectures.LanglandsBridges.Assembly.EllipticAssembly
import Conjectures.LanglandsBridges.Assembly.ParabolicTests
import Conjectures.LanglandsBridges.V4FiniteTraceWindowCoherence
import Conjectures.LanglandsBridges.V4ExcursionTernaryPacketExtraction
namespace LiuGlobalTransfer
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
def TernaryExtraction : Prop := (by
  classical
  exact
    ∀ (Γ P : Type) [Group Γ] [TopologicalSpace Γ] (W : Subgroup Γ) (geom : Set Γ)
      (l n d : ℕ) [Fact l.Prime] (k : Type) [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k],
    let I := Fin n
    let M := Matrix I I k
    let A := Matrix (Fin d) (Fin d) k
    let Z := Bool × I × I
    let coord := fun (a : Mˣ) (i : Z) =>
      if i.1 then a.val i.2.1 i.2.2 else a.inv i.2.1 i.2.2
    ∀ (L : Subgroup Mˣ) (τ : Γ →* Equiv.Perm I) (δ : Γ →* MulAut L)
      (inertia fr : P → Set Γ) (t : P → L),
    let perm := fun g : Γ => (Matrix.of fun i j => if i = τ g j then 1 else 0 : M)
    let X := fun m : ℕ => Fin m → L
    let Y := fun m : ℕ => Fin m → Γ
    let pol := fun (m : ℕ) (f : X m → k) =>
      ∃ p : MvPolynomial (Fin m × Z) k, ∀ x : X m,
        f x = MvPolynomial.eval (fun a => coord (x a.1).val a.2) p
    let reg := fun (m : ℕ) (y : Y m) (f : X m → k) =>
      pol m f ∧ ∀ (a : L) (x b : X m),
        (∀ i, (b i).val.val = a.val.val * (x i).val.val *
          Matrix.of (fun s r => a.val.inv (τ (y i)⁻¹ s) (τ (y i)⁻¹ r))) → f b = f x
    let bi := fun (m : ℕ) (y : Y m) (f : X m → k) =>
      pol m f ∧ ∀ (a b : L) (x : X m), f (fun i => a * x i * δ (y i) b) = f x
    let small := fun (m : ℕ) (y : Y m) => m ≤ n^2 + 2 ∧ ∀ i, y i ∈ W
    let ok := fun (m : ℕ) (y : Y m) => m ≤ 2*(n^2 + 3) ∧ ∀ i, y i ∈ W
    ∀ S : ∀ m : ℕ, Y m → (X m → k) → A,
    let single := fun (m : ℕ) (y : Y m) (f : X m → k) =>
      S (m+1) (Fin.cons (α := fun _ : Fin (m+1) => Γ) 1 y)
        (fun x => f (fun i => x i.succ * δ (y i) (x 0)⁻¹))
    let one := fun (g : Γ) (f : X 1 → k) => single 1 (fun _ => g) f
    let traceOp := fun g : Γ => one g (fun x => Matrix.trace ((x 0).val.val * perm g))
    0 < n → 0 < d → geom ⊆ (W : Set Γ) →
    (∀ g (a : L) i j, (δ g a).val.val i j = a.val.val (τ g⁻¹ i) (τ g⁻¹ j)) →
    (∀ v, inertia v ⊆ (W : Set Γ) ∧ fr v ⊆ (W : Set Γ)) →
    (∀ m y, ok m y → ∀ c : k, S m y (fun _ => c) = c • (1 : A)) →
    (∀ m y, ok m y → ∀ f h, bi m y f → bi m y h →
      S m y (f+h) = S m y f + S m y h) →
    (∀ m y, ok m y → ∀ (r : ℕ) (s : Fin r → Fin m), ok r (y ∘ s) →
      ∀ f, bi r (y ∘ s) f → S m y (fun x => f (x ∘ s)) = S r (y ∘ s) f) →
    (∀ m y, ok m y → ∀ (r u : ℕ) (s : Fin r → Fin m) (q : Fin u → Fin m),
      Function.Injective s → Function.Injective q → (∀ i j, s i ≠ q j) →
      ∀ f h, bi r (y ∘ s) f → bi u (y ∘ q) h →
        S m y (fun x => f (x ∘ s) * h (x ∘ q)) = S r (y ∘ s) f * S u (y ∘ q) h) →
    (∀ m y, ok m y → ∀ (r : ℕ) (a b c : Fin r → Fin m),
      let z := fun i => y (a i) * (y (b i))⁻¹ * y (c i)
      ok r z → ∀ f, bi r z f →
        S m y (fun x => f (fun i => x (a i) * δ (y (a i) * (y (b i))⁻¹)
          ((x (b i))⁻¹ * x (c i)))) = S r z f) →
    (∃ B : Subalgebra (Padic l) k, FiniteDimensional (Padic l) B ∧
      ∀ g ∈ W, ∀ i j, traceOp g i j ∈ B) →
    (∀ a ∈ W, ∀ i j, ContinuousOn (fun x => traceOp (x*a) i j) geom) →
    (∀ v, ∀ g ∈ inertia v, ∀ a ∈ W, traceOp (g*a) = traceOp a) →
    (∀ (m : ℕ) (v : Fin m → P) (g : Fin m → Γ) (f : Fin m → X 1 → k)
        (c : Fin m → k), (∀ i, g i ∈ fr (v i) ∧ reg 1 (fun _ => g i) (f i)) →
      Matrix.det (∑ i, c i • (one (g i) (f i) - f i (fun _ => t (v i)) • (1 : A))) = 0) →
    ∃ (x : Fin d → k) (tr : Γ → k) (B : Subalgebra (Padic l) k)
      (E : ∀ m : ℕ, Y m → (X m → k) → k),
      x ≠ 0 ∧ (∀ m y, small m y → ∀ f, reg m y f →
        (single m y f).mulVec x = E m y f • x) ∧
      FiniteDimensional (Padic l) B ∧ (∀ g ∈ W, tr g ∈ B) ∧
      (∀ a ∈ W, ContinuousOn (fun h => tr (h*a)) geom) ∧
      (∀ v, ∀ g ∈ inertia v, ∀ a ∈ W, tr (g*a) = tr a) ∧
      (∀ m y, small m y → ∀ c : k, E m y (fun _ => c) = c) ∧
      (∀ m y, small m y → ∀ f h, reg m y f → reg m y h →
        E m y (f+h) = E m y f + E m y h ∧ E m y (f*h) = E m y f * E m y h) ∧
      (∀ m y, small m y → ∀ r : ℕ, r ≤ n^2 + 2 →
        ∀ (s : Fin r → Fin m) (f : X r → k), reg r (y ∘ s) f →
          E m y (fun u => f (u ∘ s)) = E r (y ∘ s) f) ∧
      (∀ m y, small m y → ∀ w : List (Fin m), w.length ≤ n^2 + 2 →
        E m y (fun u => Matrix.trace ((w.map (fun i => (u i).val.val * perm (y i))).prod)) =
          tr ((w.map y).prod)) ∧
      (∀ v, ∀ g ∈ fr v, ∀ f, reg 1 (fun _ => g) f →
        E 1 (fun _ => g) f = f (fun _ => t v)))
theorem extractTernary : TernaryExtraction :=
  Conjectures.LanglandsBridges.V4ExcursionTernaryPacketExtraction
theorem coherentWindows : TraceCoherence :=
  Conjectures.LanglandsBridges.V4FiniteTraceWindowCoherence
theorem parameterByFiniteTraces (hs : SourceSpectrum ∨ SatakeIndependence)
    (hw : FiniteTraceWindows) : ParameterAtCharts :=
  parameterByWindows (hs.elim packetsAtCharts packetsByIndependence) hw coherentWindows
theorem transferByFiniteWindows (hm : IntegralConjugacy) (hc : InnerCoordinates ∨ IntegralTwist) (hs : SourceSpectrum ∨ SatakeIndependence) (hi : Interpolation ∨ BoundedCharacters ∨ FiniteTraceWindows) (hlv : AdelicLevels) (hgeo : CuspGeometry) (heq : EllipticEquations) (hne : NonellipticTests) :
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
    ∃ (j:∀ v,(M (E v))ˣ) (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let qs:=fun v (a:(M (E v))ˣ)=>eqs a∧∀ x:(M (E v))ˣ,eqs x →
      (a.inv*x.val*a.val∈loc d v↔x.val∈loc (fun _=>1) v)
    let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
    let rat:=fun x:A=>∃ y,desc d y∧∀ v,
      (x v).val.val=(j v).val*(Matrix.of fun a b=>inc v (y a b))*(j v).inv
    (∀ v,eqs (j v)∧((∃ a,qs v a)→ qs v (j v))) ∧
    (∀ᶠ v in Filter.cofinite,∀ a b,(j v).val a b∈O v∧(j v).inv a b∈O v) ∧
    (∀ v g,g∈H v↔eqs g∧(j v).inv*g.val*(j v).val∈loc d v) ∧
    (∀ v,∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v) ∧
    (∀ᶠ v in Filter.cofinite, qs v (j v) ∧
      ∀ g∈(V v).inertiaSubgroup F,C g.val) ∧
    (∀ v, IsClosed (H v:Set (M (E v))ˣ) ∧
      IsOpen (K v:Set (H v)) ∧ IsCompact (K v:Set (H v))) ∧
    (∀ y∈G,desc d y.val → ∃! x:A,∀ v,
      (x v).val.val=(j v).val*(Matrix.of fun a b=>inc v (y.val a b))*(j v).inv) ∧
    (∃ U:Set A,IsOpen U ∧ 1∈U ∧ ∀ x∈U,rat x → x=1) ∧
    let tr:=fun (a:A) (f:A→ ℂ) (x:A)=>f (x*a)
    let span:=fun f=>Submodule.span ℂ (Set.range fun a=>tr a f)
    ∀ (f:A→ ℂ) (N:Submodule ℂ (A→ ℂ)),
    let U:={v:P | qs v (j v)∧(∀ g∈(V v).inertiaSubgroup F,C g.val) ∧
      ∃ z∈span f,z∉N∧∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N}
    N ≤ span f→ f∉N→ (∀ g∈N,∀ a,tr a g∈N)→ (∀ b,rat b→ ∀ x,f (b*x)=f x) →
      (∀ g∈span f,IsLocallyConstant (fun a=>tr a g)∧(g∉N→ span g ⊔ N=span f)) →
      (∀ J:Subgroup A,IsOpen (J:Set A)→ ∃ Y:Submodule ℂ (A→ ℂ),
        FiniteDimensional ℂ Y∧∀ g∈span f,(∀ j∈J,tr j g=g)→ g∈Y) →
    let fixed:=fun v (J:Subgroup (H v))=>
      ∃ y∈span f,y∉N∧∀ b∈J,tr (RestrictedProduct.mulSingle K v b) y-y∈N
    let orbit:=fun v (J:Subgroup (H v))=>
      ∃ a:(M (E v))ˣ,eqs a ∧ (∀ x,x∈H v ↔ a*x*a⁻¹∈H v) ∧
      ∀ x:H v,x∈J ↔ a*x.val*a⁻¹∈(K v).map (H v).subtype
    let eligible:=fun v=>qs v (j v)∧∀ g∈(V v).inertiaSubgroup F,C g.val
    let matrixLevel := fun v (K' : Subgroup (H v)) =>
    let E := E v
    let H := H v
    let Z := fun m : ℕ => Bool × Fin m × Fin m
    let pt := fun {R : Type} [Field R] {m : ℕ} (x : (Matrix (Fin m) (Fin m) R)ˣ) (i : Z m) =>
      if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
    let D := Subfield.closure (closure (Set.range fun x : F => inc v (algebraMap F B x)))
    let O := (O v).comap D.subtype
    let κ := IsLocalRing.ResidueField O
    let k := AlgebraicClosure κ
    let red := (algebraMap κ k).comp (IsLocalRing.residue O)
    ∃ (m : ℕ) (ρ : H →* (Matrix (Fin m) (Fin m) D)ˣ)
      (J : Ideal (MvPolynomial (Z m) O))
      (R : Subgroup (Matrix (Fin m) (Fin m) k)ˣ),
    let fiber := Ideal.map (MvPolynomial.map red) J
    let emb := fun (x : H) (i : Z m) => D.subtype (pt (ρ x) i)
    0 < m ∧
    (∀ i : Z m, ∃ f : MvPolynomial (Z n) E,
      ∀ x : H, emb x i = MvPolynomial.eval (pt x.val) f) ∧
    (∀ i : Z n, ∃ f : MvPolynomial (Z m) E,
      ∀ x : H, pt x.val i = MvPolynomial.eval (emb x) f) ∧
    (∀ f, f ∈ J ↔ ∀ x : H, MvPolynomial.eval₂ O.subtype (pt (ρ x)) f = 0) ∧
    fiber.IsPrime ∧
    (∀ y, y ∈ R ↔ ∀ f ∈ fiber, MvPolynomial.eval (pt y) f = 0) ∧
    (∀ N : Subgroup R, N.Normal → (∀ x ∈ N, (x.val.val - 1)^m = 0) → N = ⊥) ∧
    (∀ x : H, x ∈ K' ↔ ∀ i : Z m, pt (ρ x) i ∈ O)
    let presented := fun v (K' : Subgroup (H v)) =>
      let D := Subfield.closure (closure (Set.range fun x : F => inc v (algebraMap F B x)))
      matrixLevel v K' ∨ HopfLevel D.subtype ((O v).comap D.subtype) (H v) K'
    let allGood:={v:P | eligible v ∧ ∃ J,(orbit v J ∨ presented v J) ∧ fixed v J}
    (∀ v, eligible v → ∀ J, presented v J → orbit v J) ∧
    (∀ v, eligible v → ∀ J, presented v J → fixed v J → v∈allGood) ∧
    U ⊆ allGood ∧
    ∃ (Q:∀ v,Subgroup (H v)) (a:∀ v,(M (E v))ˣ) (move:∀ v,H v ≃ₜ* H v),
    (∀ v, orbit v (Q v)) ∧
    (∀ v,v∈allGood ↔ eligible v ∧ fixed v (Q v)) ∧
    (∀ v,v∈U ∨ v∉allGood → Q v=K v ∧ a v=1 ∧ ∀ x,move v x=x) ∧
    (∀ v x,(move v x).val=a v*x.val*(a v)⁻¹) ∧
    (∀ v x,x∈Q v ↔ move v x∈K v) ∧
    (∀ v,IsOpen (Q v:Set (H v)) ∧ IsCompact (Q v:Set (H v))) ∧
    let Source := fun ρ : Γ → L =>
      let stable:=fun Y:Submodule k (I→ k) =>
        ∀ g∈W,C g→ ∀ x∈Y,(ρ g).val.val.mulVec x∈Y
      (∀ g∈W,∀ a∈W,(ρ (g*a)).val.val=(ρ g).val.val * act g (ρ a).val.val) ∧
      (∀ i j,ContinuousOn (fun g=>(ρ g).val.val i j) geom) ∧
      (∃ A:Subalgebra (Padic l) k,FiniteDimensional (Padic l) A ∧
        ∀ g∈W,∀ i j,(ρ g).val.val i j∈A) ∧
      (∀ Y,stable Y→ ∃ Y',stable Y'∧IsCompl Y Y') ∧
      (∀ v∈allGood,∀ g∈(V v).inertiaSubgroup F,ρ g.val=1) ∧
        ∀ v∈allGood,
          let fr:=fun g:(V v).decompositionSubgroup F =>
            ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
          let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
          let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
            (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
          (∃ g,fr g)∧(∃ t,unif t)∧∀ g,fr g→ g.val∈W∧∀ t,unif t →
          let upper:=fun (b:H v) (e:X)=>∀ i j,deg h i ≤ deg h j →
            (move v b).val.val i j=if i=j then t ^ deg e i else 0
          (∀ x:H v,∃ b e,upper b e∧∃ a∈Q v,x=b*a) ∧
          ∃ (z:J→ kˣ) (φ:H v→ ℂ),
            (∃ a b:L,let s:=a.val.val * T u z * act g.val a.val.inv
              (b.val.val-1)^n=0∧b.val.val*s=s*act g.val b.val.val∧(ρ g.val).val.val=b.val.val*s) ∧
            (∀ b e,upper b e →
              ∀ a∈Q v,φ (b*a)=(∏ i,ι (z i).val ^ e i) *
                (Real.sqrt (q v:ℝ):ℂ) ^ (-(∑ d∈pos,pair d.1 e))) ∧
            ∀ b:H v,
              let reps:=fun R:Finset (H v) =>
                (∀ a∈R,a∈DoubleCoset.doubleCoset b (Q v) (Q v)) ∧
                ∀ a:H v,a∈DoubleCoset.doubleCoset b (Q v) (Q v) →
                  ∃! y:↥R,y.val⁻¹ * a∈Q v
              (∃ R,reps R)∧∀ R,reps R →
                ∀ z∈span f,(∀ b∈Q v,tr (RestrictedProduct.mulSingle K v b) z-z∈N) →
                (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) z) - (∑ y∈R,φ y) • z∈N
    allGoodᶜ.Finite ∧ ∃ ρ : Γ → L, Source ρ ∧
    let orig := allGood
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
              (∑ y∈R, tr (RestrictedProduct.mulSingle K v y) f) - (∑ y∈R, φ y) • f∈N) :=
  transferByEquations hm hc hs
    (hi.imp_right (fun h => h.imp_right (fun w => ⟨w,coherentWindows⟩))) hlv hgeo heq hne
#print axioms parameterByFiniteTraces
#print axioms transferByFiniteWindows
end LiuGlobalTransfer
