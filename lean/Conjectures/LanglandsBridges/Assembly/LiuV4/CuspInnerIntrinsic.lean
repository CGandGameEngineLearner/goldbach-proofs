import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspHullTorsion
import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspMeasuredChart
namespace LiuGlobalTransfer.Parabolic
open Form
set_option maxHeartbeats 24000000
set_option maxRecDepth 22000
theorem innerIntrinsic (task : InnerParabolicTask) : (by
  classical
  exact
    ∀ (p:ℕ) [Fact p.Prime] (F:Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let M:=fun (R:Type) (s:ℕ)=>Matrix (Fin s) (Fin s) R
    let Z:=fun s:ℕ=>Bool × Fin s × Fin s
    let coord:=fun {R:Type} {s:ℕ} (a b:M R s) (i:Z s) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pt:=fun {s:ℕ} (x:(M B s)ˣ)=>coord x.val x.inv
    ∀ r:ℕ,
    let J:=Fin r
    let X:=J→ ℤ
    let pair:=fun a b:X=>∑ i,a i * b i
    ∀ (D:Finset (X × X)) (h:X) (α β:Γ →* (X ≃ₗ[ℤ] X)),
    (∀ d∈D,pair d.1 d.2=2) →
    (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) →
    (∀ d∈D,∀ e∈D,
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D) →
    (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) →
    (∀ d∈D,pair d.1 h≠0) →
    (∀ g:Γ,∀ x y:X,pair (α g x) (β g y)=pair x y) →
    (∀ g:Γ,∀ d∈D,(α g d.1,β g d.2)∈D) →
    (∀ g:Γ,β g h=h) →
    Set.Finite (Set.range α) → IsOpen (α.ker:Set Γ) →
    let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
    let T:=fun {R:Type} [Field R] {s:ℕ} (w:Fin s→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i=>(ev t (w i)).val
    let pin:=fun {R:Type} [Field R] {s:ℕ} (H:Subgroup (M R s)ˣ) (m:Fin s→ X) a (t:M R s)=>t≠0 ∧
      (∀ i j,t i j≠0→ m i - m j=a) ∧
      ∀ f:MvPolynomial (Z s) R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
          (fun i=>Polynomial.C (coord (1:M R s) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model:=fun {R:Type} [Field R] {s:ℕ} (G:Subgroup (M R s)ˣ)
        (w:Fin s→ X) (D:Finset (X × X)) =>
      let van:=fun f:MvPolynomial (Z s) R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root:=fun a:X=>a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f∨van h) ∧
      (∀ g:(M R s)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G) ∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^s=0)→ N=⊥) ∧
      (∀ a:X,∃ e:Fin s→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔(root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i)))
    let pos:=D.filter fun d=>0 < pair d.1 h
    let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    ∀ (n:ℕ) (w:Fin n→X) (G:Subgroup (M B n)ˣ) (σ:Γ →* Equiv.Perm (Fin n)),
    0 < n → model G w D →
    ∀ S:Set (MvPolynomial (Z n) ℤ),(∀ x,x∈G↔
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (pt x) f=0) →
    (∀ g i,w (σ g i)=α g (w i)) → (∀ g,σ g=1↔α g=1) →
    (∀ g,∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j) →
    (∀ d,simple d→∀ t,pin G w d.1 t→∀ g,α g d.1=d.1→∀ i j,t (σ g i) (σ g j)=t i j) →
    let deg:=fun (b:X) i=>pair (w i) b
    let P:=fun (e:Fin n→ℤ) (x:M B n)=>∀ i j,e i < e j → x i j=0
    let U:=fun (e:Fin n→ℤ) (x:M B n)=>∀ i j,e i ≤ e j → x i j=(1:M B n) i j
    let act:=fun (g:Γ) (x:M B n)=>Matrix.of fun i j=>g (x (σ g⁻¹ i) (σ g⁻¹ j))
    ∀ (V:ResearchSupport.Defs.Ramanujan.Place F → ValuationSubring B)
      (H:∀ v, Subgroup (ICv.G (Fin n) (TMA.E (V v)))) (K:∀ v,Subgroup ↥(H v)),
    (∀ v,∀ x∈H v,ICv.good S x) →
    let A := Restricted (fun v => ↥(H v)) K
    ∀ (rat : A → Prop) (f:A→ℂ),
    (∀ (c:(M B n)ˣ) (e:Fin n→ℤ),
      let chart:=fun x:M B n=>c.inv*x*c.val
      (∀ i j,IsSeparable F (c.val i j)) →
      (∀ t:Bˣ,∃ x∈G,x.val=c.val * Matrix.diagonal (fun i=>t.val ^ e i) * c.inv) →
      (∃ x∈G,¬Upper e (chart x.val)) →
      (∀ g:Γ,∀ x∈G,Upper e (chart x.val) ↔ Upper e (chart (act g x.val))) →
      MeasuredRadical rat (fun x : A => ∀ v,
        let C := ICv.mp (TMA.coeV (V v)) c
        Radical e (C.inv * (x v).val.val * C.val)) f) →
    IntrinsicCusp G σ V H K rat f) := by
  classical
  intro p hp F hf alg ff B Γ M Z coord pt r J X pair D h α β two unique reflD reduced reg dual stable
    fixed finite op ev T pin model pos simple n w G σ hn gm S eq wt ker perm pinned deg P U act V H K good A rat f cusp
  let : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  have data := task p F r D h α β two unique reflD reduced reg dual stable fixed finite op
    n w G σ hn gm ⟨S,eq⟩ wt ker perm pinned (fun _ => 1) (by exact IsLocallyConstant.const _)
  simp only [Subgroup.coe_one,Units.val_one,show (1:(M B n)ˣ).inv=1 by rfl,one_mul,mul_one] at data
  have sa (g : Γ) (x : (M B n)ˣ) (_ : x ∈ G)
      (sx : ∀ i j,IsSeparable F (x.val i j)) (i j : Fin n) : IsSeparable F (act g x.val i j) := by
    change (minpoly F (g _)).Separable
    rw [minpoly.algEquiv_eq]
    exact sx _ _
  have mult (g k : Γ) (x : (M B n)ˣ) (_ : x ∈ G) :
      act (g*k) x.val = act g (act k x.val) := by
    ext i j
    simp [act,mul_inv_rev]
    rfl
  unfold IntrinsicCusp
  intro _ _ _ _ _ _ _ _ _ Q lt cl sp solv bor unip _ _ stab
  obtain ⟨N,un,mx⟩ := Hull.largest p Q cl
  have le := un.1.trans lt.le
  have st : ∀ g:Γ, ∀ x∈Q, ∃ y∈Q, y.val=act g x.val := by
    intro g x hx
    obtain ⟨y,_,e,iff⟩ := stab g x (lt.le hx)
    exact ⟨y,iff.mp hx,e⟩
  obtain ⟨b,a,_,sep,_,blocks⟩ := (data sa mult Q N lt.le le).mp ⟨lt,cl,sp,st,bor,un,mx⟩
  have tor (t : Bˣ) : ∃ x∈G,x.val=a.val.val * Matrix.diagonal (fun i=>t.val ^ deg b i) * a.val.inv := by
    obtain ⟨x,hx,ex⟩ := RadA.dg w b (H:=G) gm.2.2.2.2.1 t
    refine ⟨_,G.mul_mem (G.mul_mem a.property hx) (G.inv_mem a.property),?_⟩
    change a.val.val*x.val*a.val.inv = _
    rw [ex]
    simp [deg,pair]
  have proper : ∃ x∈G,¬Upper (deg b) (a.val.inv*x.val*a.val.val) := by
    by_contra! neg
    exact lt.not_ge (fun x hx => (blocks x hx).1.mpr (neg x hx))
  have hs : ∀ g:Γ,∀ x∈G,Upper (deg b) (a.val.inv*x.val*a.val.val) ↔
      Upper (deg b) (a.val.inv*act g x.val*a.val.val) := by
    intro g x hx
    obtain ⟨y,hy,ey,st⟩ := stab g x hx
    change y.val = act g x.val at ey
    rw [← ey]
    exact (blocks x hx).1.symm.trans (st.trans (blocks y hy).1)
  refine ⟨N,un,mx,?_⟩
  have h := cusp a.val (deg b) sep tor proper hs
  convert h using 1
  funext x
  apply propext
  apply forall_congr'
  intro v
  have z := pointBlock (TMA.coeV (V v)) (S:=S) (H:=G) eq (N:=N) un.2.1 le
    (fun i j => deg b i ≤ deg b j) a.val⁻¹ (fun y hy => (blocks y hy).2) (x v).val (good v _ (x v).property)
  rw [map_inv] at z
  exact z
#print axioms innerIntrinsic
end LiuGlobalTransfer.Parabolic
