import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspPrimeEquations
namespace LiuGlobalTransfer.Parabolic
open Form
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
variable {n : ℕ} {F : Type} [Field F]
  (G : Subgroup (ICv.G (Fin n) (AlgebraicClosure F)))
  (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
  (V : ResearchSupport.Defs.Ramanujan.Place F → ValuationSubring (AlgebraicClosure F))
  (H : ∀ v, Subgroup (ICv.G (Fin n) (TMA.E (V v)))) (K : ∀ v,Subgroup ↥(H v))
  (rat : Restricted (fun v => ↥(H v)) K → Prop)
  (f : Restricted (fun v => ↥(H v)) K → ℂ)

def IntrinsicCusp : Prop := by
  classical
  exact
    let B:=AlgebraicClosure F
    let I:=Fin n
    let M:=Matrix I I B
    let Z:=Bool × I × I
    let pt:=fun (x:Mˣ) (i:Z)=>if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
    let zero:=fun (H:Subgroup Mˣ) (f:MvPolynomial Z B)=>∀ x∈H,MvPolynomial.eval (pt x) f=0
    let closed:=fun H:Subgroup Mˣ=>∀ x:Mˣ,(∀ f,zero H f → MvPolynomial.eval (pt x) f=0) → x∈H
    let conn:=fun H:Subgroup Mˣ=>∀ f g,zero H (f*g) → zero H f ∨ zero H g
    let sep:=fun H:Subgroup Mˣ=>∀ f,zero H f →
      f∈Ideal.span {q | zero H q ∧ ∀ i,IsSeparable F (q.coeff i)}
    ∀ P:Subgroup Mˣ,
    P < G → closed P → sep P →
    let solv:=fun H:Subgroup Mˣ=>H ≤ G ∧ closed H ∧ conn H ∧ Group.IsSolvable H
    (∃ D:Subgroup Mˣ,D ≤ P ∧ solv D ∧ ∀ H,solv H → D ≤ H → H=D) →
    let unip:=fun N:Subgroup Mˣ=>N ≤ P ∧ closed N ∧ conn N ∧
      (∀ x∈P,∀ y∈N,x*y*x⁻¹∈N) ∧ ∀ x∈N,(x.val-1)^n=0
    let Γ:=B ≃ₐ[F] B
    let act:=fun (g:Γ) (x:M)=>Matrix.of fun i j=>g (x (σ g⁻¹ i) (σ g⁻¹ j))
    (∀ g:Γ,∀ x∈G,∃ y∈G,y.val=act g x.val ∧ (x∈P ↔ y∈P)) →
    let A := Restricted (fun v => ↥(H v)) K
    ∃ N:Subgroup Mˣ,unip N ∧ (∀ D,unip D → D ≤ N) ∧
      MeasuredRadical rat (fun x:A => ∀ v, Point (TMA.coeV (V v)) N (x v).val) f

theorem measuredToIntrinsic (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] (weights : WeightTask)
    (S : Set (MvPolynomial (ICv.Z (Fin n)) ℤ))
    (hn : 0 < n) (cl : ClosedModel G)
    (gn : ∀ f g : MvPolynomial (ICv.Z (Fin n)) (AlgebraicClosure F),
      (∀ x∈G,MvPolynomial.eval (ICv.coord x) (f*g)=0) →
      (∀ x∈G,MvPolynomial.eval (ICv.coord x) f=0) ∨ (∀ x∈G,MvPolynomial.eval (ICv.coord x) g=0))
    (red : ∀ N:Subgroup G,N.Normal → (∀ x∈N,(x.val.val-1)^n=0) → N=⊥)
    (eq : ∀ x,x∈G ↔ ICv.good S x)
    (good : ∀ v,∀ x∈H v,ICv.good S x) :
    (by
    classical
    exact
    let B:=AlgebraicClosure F
    let I:=Fin n
    let M:=Matrix I I B
    let Γ:=B ≃ₐ[F] B
    let act:=fun (g:Γ) (x:M)=>Matrix.of fun i j=>g (x (σ g⁻¹ i) (σ g⁻¹ j))
    let A := Restricted (fun v => ↥(H v)) K
    (∀ (c:Mˣ) (e:I→ℤ),
      let chart:=fun x:M=>c.inv*x*c.val
      (∀ i j,IsSeparable F (c.val i j)) →
      (∀ t:Bˣ,∃ x∈G,x.val=c.val * Matrix.diagonal (fun i=>t.val ^ e i) * c.inv) →
      (∃ x∈G,¬Upper e (chart x.val)) →
      (∀ g:Γ,∀ x∈G,Upper e (chart x.val) ↔ Upper e (chart (act g x.val))) →
      MeasuredRadical rat (fun x : A => ∀ v,
        let C := ICv.mp (TMA.coeV (V v)) c
        Radical e (C.inv * (x v).val.val * C.val)) f) →
    IntrinsicCusp G σ V H K rat f) := by
  classical
  let : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  intro B I M Γ act A cusp
  unfold IntrinsicCusp
  intro _ _ _ _ _ _ _ _ _ P lt cp sp solv bor unip _ _ stable
  exact measuredIntrinsic weights p n F G P hn cl gn (primeEquations (F:=F) p eq) red
    lt cp sp bor S σ eq stable V H K good rat f cusp
#print axioms measuredToIntrinsic
end LiuGlobalTransfer.Parabolic
