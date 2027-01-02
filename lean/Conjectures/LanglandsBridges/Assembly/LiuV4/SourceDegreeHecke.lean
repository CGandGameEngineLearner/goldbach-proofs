import Conjectures.LanglandsBridges.Assembly.LiuV4.SourceDegree
import Conjectures.LanglandsBridges.Assembly.LiuV4.SourceInnerAverage
import Conjectures.LanglandsBridges.Assembly.LiuV4.SourceHeckeTwist
import Conjectures.LanglandsBridges.Assembly.LiuV4.BigPairs
import Conjectures.LanglandsBridges.Assembly.LiuV4.SourceNormalize
import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspTorsion
import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspAdeleRadical
namespace LiuGlobalTransfer
open Form Parabolic
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000
theorem degreeHecke (lattice : CenterLattice) : (by
  classical
  exact
∀ (p n r:ℕ) [Fact p.Prime] (F:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
  [FunctionField (ZMod p) F],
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
∀(S:Set (MvPolynomial Z ℤ)) (w:I→ X) (D:Finset (X×X))
  (G:Subgroup (M B)ˣ) (d:Γ→ G)
  (V:P→ ValuationSubring B) (σ:Γ→* Equiv.Perm I),
  let E:=fun v:P=>(V v).valuation.Completion
  let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
  let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
  let tw:=fun (a:G) (g:Γ) (x:M B)=>a.val.val*(Matrix.of fun i j=>
  g (x (σ g⁻¹ i) (σ g⁻¹ j)))*a.val.inv
  let sep:=fun x:M B=>∀i j,IsSeparable F (x i j)
  let ds:=fun (e:Γ→ G) x=>sep x∧∀g,tw (e g) g x=x
  let lc:=fun e v=>closure {a:M (E v) | ∃b,ds e b∧∀i j,a i j=inc v (b i j)}
  let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ)=>
∀f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (cd g.val g.inv) f=0
  0 < n→ (∀g,g∈G↔eqs g)→ md B G w D→
  IsOpen (σ.ker:Set Γ)→
  (∀g:Γ,∀x∈G,∃y∈G,∀i j,y.val (σ g i) (σ g j)=x.val i j)→
  IsLocallyConstant d→
  (∀g x,x∈G→ sep x.val→ sep (tw (d g) g x.val))→
  (∀g h,∀x∈G,tw (d (g*h)) (g*h) x.val=tw (d g) g (tw (d h) h x.val))→
  (∀v,(V v).comap (algebraMap F B)=v.val)→
∀(j:∀v,(M (E v))ˣ) (H:∀v,Subgroup (M (E v))ˣ) (K:∀v,Subgroup ↥(H v)),
  (∀v,eqs (j v))→
  (∀ᶠ v in Filter.cofinite,∀a b,(j v).val a b∈O v∧(j v).inv a b∈O v)→
  (∀v g,g∈H v↔eqs g∧(j v).inv*g.val*(j v).val∈lc d v)→
  (∀v,∀g:H v,g∈K v↔∀a b,g.val.val a b∈O v∧g.val.inv a b∈O v)→
  let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
  let rat:=fun x:A=>∃y,ds d y∧∀v,
  (x v).val.val=(j v).val*(Matrix.of fun a b=>inc v (y a b))*(j v).inv

  ∀ f : A → ℂ, Automorphic rat f ⊥ →
  ∃ ψ : A →* ℂˣ, IsLocallyConstant ψ ∧ (∀ b, rat b → ψ b = 1) ∧
    (∀ a : A, (∀ v, a v ∈ K v) → ψ a = 1) ∧
    (∀ a : A, ∀ m : ℕ, 0 < m → a^m=1 → ψ a=1) ∧
    (∃ m : ℕ, let Λ := Multiplicative (Fin m → ℤ)
              ∃ (δ : A →* Λ) (χ : Λ →* ℂˣ), IsLocallyConstant δ ∧
                (∀ b, rat b → δ b = 1) ∧ (∀ b:A,(∀ v,b v∈K v) → δ b=1) ∧ ψ=χ.comp δ) ∧
    (∀ (c : ∀ v, (M (E v))ˣ) (e : I → ℤ),
      let U := fun x : A => ∀ v, Radical e ((c v).inv * (x v).val.val * (c v).val)
      Vanishes f U → Vanishes (twistLinear ψ f) U) ∧
    (∀ v : P, let i := RestrictedProduct.mulSingleMonoidHom K v
      ((∃ g ∈ cyclic (twistLinear ψ f), g ≠ 0 ∧ ∀ b ∈ K v, rightReg A (i b) g = g) ↔
        ∃ g ∈ cyclic f, g ≠ 0 ∧ ∀ b ∈ K v, rightReg A (i b) g = g) ∧
      ∀ (b : H v) (R : Finset (H v)), (∀ y ∈ R, y ∈ DoubleCoset.doubleCoset b (K v) (K v)) →
      ∀ φ : H v → ℂ,
      (∀ g ∈ cyclic f, (∀ a ∈ K v, rightReg A (i a) g = g) →
        (∑ y ∈ R, rightReg A (i y) g) = (∑ y ∈ R, φ y) • g) →
      ∀ g ∈ cyclic (twistLinear ψ f), (∀ a ∈ K v, rightReg A (i a) g = g) →
        (∑ y ∈ R, rightReg A (i y) g) = (∑ y ∈ R, (ψ (i y)).val * φ y) • g) ∧
    Automorphic rat (twistLinear ψ f) ⊥ ∧
    ∃ m : ℕ, 0 < m ∧ ∀ a : A, (∀ b : A, Commute a b) →
      rightReg A (a^m) (twistLinear ψ f) = twistLinear ψ f) := by
  intro p n r hp F hF alg ff I J X M pr ev T Z cd pin md B Γ P S w D G d V σ
    E O inc tw sep ds lc eqs hn heq gm op perm ld sp comp hv j H K hj hi hh hk A rat f hf
  classical
  obtain ⟨ψ,lcψ,rψ,kψ,tor,factor,_,van,ha,pow⟩ := degreeSource lattice p n r F S w D G d V σ
    hn heq gm op perm ld sp comp hv j H K hj hi hh hk f hf
  refine ⟨ψ,lcψ,rψ,kψ,tor,factor,fun c e => van _ (innerAverage V H K p c e),?_,ha,pow⟩
  intro v i
  have tr (a : H v) (ha : a ∈ K v) : ψ (i a) = 1 := by
    apply kψ
    intro u
    change RestrictedProduct.mulSingle K v a u ∈ K u
    by_cases h : u = v
    · subst u
      rwa [RestrictedProduct.mulSingle_eq_same]
    rw [RestrictedProduct.mulSingle_eq_of_ne K a h]
    exact (K u).one_mem
  exact ⟨twistSpherical ψ i (K v) f tr, twistHecke ψ i (K v) f tr⟩
#print axioms degreeHecke
end LiuGlobalTransfer
