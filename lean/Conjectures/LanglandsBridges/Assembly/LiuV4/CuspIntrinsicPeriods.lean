import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspRadicalExtension
namespace LiuGlobalTransfer.Parabolic
open Form
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000
def WeightTask : Prop := (by
  classical
  exact
    ∀ (p n:ℕ) [Fact p.Prime] (F:Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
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
    ∀ G P:Subgroup Mˣ,0<n → closed G → conn G → sep G →
    (∀ N:Subgroup G,N.Normal → (∀ x∈N,(x.val.val-1)^n=0) → N=⊥) →
    P < G → closed P → sep P →
    let solv:=fun H:Subgroup Mˣ=>H ≤ G ∧ closed H ∧ conn H ∧ Group.IsSolvable H
    (∃ D:Subgroup Mˣ,D ≤ P ∧ solv D ∧ ∀ H,solv H → D ≤ H → H=D) →
    let unip:=fun N:Subgroup Mˣ=>N ≤ P ∧ closed N ∧ conn N ∧
      (∀ x∈P,∀ y∈N,x*y*x⁻¹∈N) ∧ ∀ x∈N,(x.val-1)^n=0
    ∃ (N:Subgroup Mˣ) (c:Mˣ) (e:I→ℤ),
    unip N ∧ (∀ D,unip D → D ≤ N) ∧
    (∀ i j,IsSeparable F (c.val i j)) ∧
    (∀ t:Bˣ,∃ x∈G,x.val=c.val * Matrix.diagonal (fun i=>t.val ^ e i) * c.inv) ∧
    ∀ x∈G,let a:=c.inv*x.val*c.val
      (x∈P ↔ (∀ i j,e i < e j → a i j=0)) ∧
      (x∈N ↔ (∀ i j,e i ≤ e j → a i j=(1:M) i j)))
theorem intrinsicPeriods (weights : WeightTask) : (by
  classical
  exact
    ∀ (p n:ℕ) [Fact p.Prime] (F:Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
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
    ∀ G P:Subgroup Mˣ,0<n → closed G → conn G → sep G →
    (∀ N:Subgroup G,N.Normal → (∀ x∈N,(x.val.val-1)^n=0) → N=⊥) →
    P < G → closed P → sep P →
    let solv:=fun H:Subgroup Mˣ=>H ≤ G ∧ closed H ∧ conn H ∧ Group.IsSolvable H
    (∃ D:Subgroup Mˣ,D ≤ P ∧ solv D ∧ ∀ H,solv H → D ≤ H → H=D) →
    let unip:=fun N:Subgroup Mˣ=>N ≤ P ∧ closed N ∧ conn N ∧
      (∀ x∈P,∀ y∈N,x*y*x⁻¹∈N) ∧ ∀ x∈N,(x.val-1)^n=0
    let Γ:=B ≃ₐ[F] B
    ∀ (S:Set (MvPolynomial Z ℤ)) (σ:Γ →* Equiv.Perm I),
    (∀ x,x∈G ↔ ICv.good S x) →
    let act:=fun (g:Γ) (x:M)=>Matrix.of fun i j=>g (x (σ g⁻¹ i) (σ g⁻¹ j))
    (∀ g:Γ,∀ x∈G,∃ y∈G,y.val=act g x.val ∧ (x∈P ↔ y∈P)) →
    ∀ (V:ResearchSupport.Defs.Ramanujan.Place F → ValuationSubring B)
      (H:∀ v, Subgroup (ICv.G I (TMA.E (V v)))) (K:∀ v,Subgroup ↥(H v)),
    (∀ v,∀ x∈H v,ICv.good S x) →
    let A := Restricted (fun v => ↥(H v)) K
    ∀ f:A→ℂ,
    (∀ (c:Mˣ) (e:I→ℤ),
      let chart:=fun x:M=>c.inv*x*c.val
      (∀ i j,IsSeparable F (c.val i j)) →
      (∀ t:Bˣ,∃ x∈G,x.val=c.val * Matrix.diagonal (fun i=>t.val ^ e i) * c.inv) →
      (∃ x∈G,¬Upper e (chart x.val)) →
      (∀ g:Γ,∀ x∈G,Upper e (chart x.val) ↔ Upper e (chart (act g x.val))) →
      Vanishes f (fun x : A => ∀ v,
        let C := ICv.mp (TMA.coeV (V v)) c
        Radical e (C.inv * (x v).val.val * C.val))) →
    ∃ N:Subgroup Mˣ,unip N ∧ (∀ D,unip D → D ≤ N) ∧
      ∀ g ∈ cyclic f,Vanishes g (fun x:A => ∀ v, Point (TMA.coeV (V v)) N (x v).val)) := by
  classical
  intro p n hp F hf alg ff B I M Z pt zero closed conn sep G P hn cl gn sg red lt cp sp solv bor unip
    Γ S σ eq act stable V H K good A f cusp
  obtain ⟨N,c,e,uN,maxN,hc,ht,block⟩ := weights p n F G P hn cl gn sg red lt cp sp bor
  have proper : ∃ x∈G,¬Upper e (c.inv*x.val*c.val) := by
    by_contra! neg
    exact lt.not_ge (fun x hx => (block x hx).1.mpr (neg x hx))
  have hs : ∀ g:Γ,∀ x∈G,Upper e (c.inv*x.val*c.val) ↔ Upper e (c.inv*act g x.val*c.val) := by
    intro g x hx
    obtain ⟨y,hy,hxy,st⟩ := stable g x hx
    rw [← hxy]
    exact (block x hx).1.symm.trans (st.trans (block y hy).1)
  have cv := cusp c e hc ht proper hs
  refine ⟨N,uN,maxN,?_⟩
  intro g hg
  have van := everyVector V H K p c e cv hg
  have same : (fun x:A => ∀ v, Point (TMA.coeV (V v)) N (x v).val) =
      (fun x : A => ∀ v, let C := ICv.mp (TMA.coeV (V v)) c
                         Radical e (C.inv * (x v).val.val * C.val)) := by
    funext x
    apply propext
    apply forall_congr'
    intro v
    have z := pointBlock (TMA.coeV (V v)) eq (N:=N) uN.2.1 (uN.1.trans lt.le)
      (fun i j => e i ≤ e j) c⁻¹ (fun y hy => (block y hy).2)
      (x v).val (good v _ (x v).property)
    rw [map_inv] at z
    exact z
  rw [same]
  exact van
#print axioms intrinsicPeriods
end LiuGlobalTransfer.Parabolic
