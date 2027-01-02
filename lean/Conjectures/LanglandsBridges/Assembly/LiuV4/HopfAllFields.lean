import Conjectures.LanglandsBridges.Assembly.LiuV4.HopfAllPoints
import Conjectures.LanglandsBridges.Assembly.LiuV4.GlobalHopfDone
namespace LiuGlobalTransfer
open Twisted
set_option maxHeartbeats 30000000
theorem hopfAllFields : (by
  classical
  exact
    ∀ (p:ℕ) [Fact p.Prime] (F:Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let B:=AlgebraicClosure F
    let M:=fun (R:Type) (s:ℕ)=>Matrix (Fin s) (Fin s) R
    let Z:=fun s:ℕ=>Bool × Fin s × Fin s
    let coord:=fun {R:Type} {s:ℕ} (a b:M R s) (i:Z s) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pt:=fun {s:ℕ} (x:(M B s)ˣ)=>coord x.val x.inv
    ∀ (A : Type) [CommRing A] [HopfAlgebra F A],
      let P := WithConv (A →ₐ[F] B)
      let ev := fun (x : Pˣ) {n : ℕ} (c : Fin n → B) (a : Fin n → A) =>
        ∑ i, c i * x.val.ofConv (a i)
      let closed := fun (N : Subgroup Pˣ) =>
        ∀ y : Pˣ, (∀ (n : ℕ) (c : Fin n → B) (a : Fin n → A), (∀ x ∈ N, ev x c a = 0) → ev y c a = 0) → y ∈ N
      let connected := fun (N : Subgroup Pˣ) =>
        ∀ (n : ℕ) (c : Fin n → B) (a : Fin n → A), (∀ x ∈ N, ev x c a = 0 ∨ ev x c a = 1) →
          (∀ x ∈ N, ev x c a = 0) ∨ (∀ x ∈ N, ev x c a = 1)
      let unipotent := fun (N : Subgroup Pˣ) =>
        ∀ x ∈ N, ∃ r : ℕ, x ^ (ringChar B ^ r) = 1
      Algebra.Smooth F A →
      (∀ e : TensorProduct F B A, e * e = e → e = 0 ∨ e = 1) →
      (∀ N : Subgroup Pˣ, N.Normal → closed N → connected N → unipotent N → N = ⊥) →
      ∃ (m:ℕ) (U:(M A m)ˣ) (H:Subgroup (M B m)ˣ) (e:Pˣ ≃* ↥H),
    let gen:=(MvPolynomial.aeval (coord U.val U.inv) : MvPolynomial (Z m) F →ₐ[F] A)
    0 < m ∧ Function.Surjective gen ∧
    (∀ (C:Type) [CommRing C] [Algebra F C],
      let act:=fun x:WithConv (A →ₐ[F] C)=>Matrix.of fun i j=>x.ofConv (U.val i j)
      act 1=1 ∧ ∀ x y,act (x*y)=act x * act y) ∧
    (∀ x i,pt (e x).val i=x.val.ofConv (coord U.val U.inv i)) ∧
    (∀ f,gen f=0 ↔ ∀ x∈H,MvPolynomial.eval₂ (algebraMap F B) (pt x) f=0) ∧
    (∀ (C:Type) [CommRing C] [Algebra F C],
      ∃ j : WithConv (A →ₐ[F] C) →* (M C m)ˣ,
        (∀ x, j x = Hopf.image U x.ofConv) ∧ Function.Injective j ∧
        ∀ g : (M C m)ˣ, ((∃ x,j x=g) ↔ ∀ p:MvPolynomial (Z m) F,
          (∀ y∈H,MvPolynomial.eval₂ (algebraMap F B) (pt y) p=0) →
          MvPolynomial.aeval (coord g.val g.inv) p=0)) ∧
    (∀ x:Pˣ,(∃! y:A →ₐ[F] F, ∀ a,algebraMap F B (y a)=x.val.ofConv a) ↔
      (∀ i j,∃ a:F,algebraMap F B a=(e x).val.val i j)) ∧
    let van:=fun f:MvPolynomial (Z m) B=>∀ x∈H,MvPolynomial.eval (pt x) f=0
    (∀ x:(M B m)ˣ,(∀ f,van f→MvPolynomial.eval (pt x) f=0)→x∈H) ∧
    (∀ f g,van (f*g)→van f∨van g) ∧
    (∀ N:Subgroup H,N.Normal→(∀ x∈N,(x.val.val-1)^m=0)→N=⊥) ∧
    (∀ f,van f→f∈Ideal.span {q | van q ∧ ∃ a:MvPolynomial (Z m) F,
      MvPolynomial.map (algebraMap F B) a=q})) := by
  classical
  intro p hp F hf alg ff B M Z coord pt A cr hopf P eval cls con unip sm conn red
  obtain ⟨m,U,H,E,hm,sur,mul,evU,kerU,rest⟩ := hopfDone p F A sm conn red
  refine ⟨m,U,H,E,hm,sur,mul,evU,kerU,?_,?_,rest⟩
  · intro C cc ac
    obtain ⟨j,hj,inj,im⟩ := Hopf.allPoints (C:=C) U sur (mul C).2
    refine ⟨j,hj,inj,?_⟩
    intro g
    rw [im]
    exact ⟨fun h f hf => h f ((kerU f).mpr hf),fun h f hf => h f ((kerU f).mp hf)⟩
  · intro x
    exact rationalPoint (E x).val (coord U.val U.inv) sur x.val.ofConv (evU x)
#print axioms hopfAllFields
end LiuGlobalTransfer
