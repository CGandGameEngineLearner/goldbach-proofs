import Conjectures.LanglandsBridges.Assembly.LiuV4.FlagMatrixDescent
import Conjectures.LanglandsBridges.Assembly.LiuV4.IdealRoute
namespace LiuGlobalTransfer
set_option maxHeartbeats 30000000
set_option maxRecDepth 22000
open ICv
def GeometricFlagTask : Prop := (by
  classical
  exact
    ∀ (p m:ℕ) [Fact p.Prime] (F:Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let M:=fun (R:Type) (s:ℕ)=>Matrix (Fin s) (Fin s) R
    let Z:=fun s:ℕ=>Bool × Fin s × Fin s
    let coord:=fun {R:Type} {s:ℕ} (a b:M R s) (i:Z s) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pt:=fun {s:ℕ} (x:(M B s)ˣ)=>coord x.val x.inv
    ∀ (H:Subgroup (M B m)ˣ),
    let van:=fun f:MvPolynomial (Z m) B=>∀ x∈H,MvPolynomial.eval (pt x) f=0
    (∀ x:(M B m)ˣ,(∀ f,van f→MvPolynomial.eval (pt x) f=0)→x∈H) →
    (∀ f g,van (f*g)→van f∨van g) →
    (∀ N:Subgroup H,N.Normal→(∀ x∈N,(x.val.val-1)^m=0)→N=⊥) →
    (∀ f,van f→f∈Ideal.span {q | van q ∧ ∃ a:MvPolynomial (Z m) F,
      MvPolynomial.map (algebraMap F B) a=q}) →
    ∀ r:ℕ,
    let J:=Fin r
    let X:=J→ ℤ
    let pair:=fun a b:X=>∑ i,a i * b i
    ∀ (D:Finset (X × X)),
    (∀ d∈D,pair d.1 d.2=2) →
    (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) →
    (∀ d∈D,∀ e∈D,
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D) →
    (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) →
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
    ∀ (h:X) (α β:Γ →* (X ≃ₗ[ℤ] X)),
    (∀ d∈D,pair d.1 h≠0) →
    (∀ g:Γ,∀ x y:X,pair (α g x) (β g y)=pair x y) →
    (∀ g:Γ,∀ d∈D,(α g d.1,β g d.2)∈D) →
    (∀ g:Γ,β g h=h) →
    Set.Finite (Set.range α) ∧ IsOpen (α.ker:Set Γ) →
    let pos:=D.filter fun d=>0 < pair d.1 h
    let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    ∀ (n:ℕ) (w:Fin n→X) (G:Subgroup (M B n)ˣ) (σ:Γ →* Equiv.Perm (Fin n)),
    0 < n → model G w D →
    (∃ S:Set (MvPolynomial (Z n) ℤ),∀ x,x∈G↔
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (pt x) f=0) →
    (∀ g i,w (σ g i)=α g (w i)) → (∀ g,σ g=1↔α g=1) →
    (∀ g,∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j) →
    (∀ d,simple d→∀ t,pin G w d.1 t→∀ g,α g d.1=d.1→∀ i j,t (σ g i) (σ g j)=t i j) →
    let poly:=fun {u v:ℕ} {A:Subgroup (M B u)ˣ} {C:Subgroup (M B v)ˣ} (e:A ≃* C)=>
      ∀ i:Z v,∃ f:MvPolynomial (Z u) B,(∀ j,IsSeparable F (f.coeff j)) ∧
        ∀ x:A,MvPolynomial.eval (pt x.val) f=pt (e x).val i
    ∀ (e:H ≃* G) (d:Γ→G),
    let tw:=fun (g:Γ) (x:M B n)=>(d g).val.val *
      (Matrix.of fun i j=>g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
    poly e → poly e.symm → IsLocallyConstant d →
    (∀ g,∀ x:H,∃ y:H,(∀ i j,y.val.val i j=g (x.val.val i j)) ∧
      (e y).val.val=tw g (e x).val.val) →
    (∀ g x,x∈G→(∀ i j,IsSeparable F (x.val i j))→∀ i j,IsSeparable F (tw g x.val i j)) →
    (∀ g k x,x∈G→tw (g*k) x.val=tw g (tw k x.val))
    → let deg:=fun i=>pair (w i) h
    let flag:=fun (c:G) (x:M B n)=>∀ i j,deg i < deg j → (c.val.inv*x*c.val) i j=0
    let zeroes:=fun (A:Subgroup (M B m)ˣ) (f:MvPolynomial (Z m) B)=>
      ∀ x∈A,MvPolynomial.eval (pt x) f=0
    let candidate:=fun (A:Subgroup (M B m)ˣ)=>A ≤ H ∧ Group.IsSolvable A ∧
      (∀ x:(M B m)ˣ,(∀ f,zeroes A f → MvPolynomial.eval (pt x) f=0) → x∈A) ∧
      ∀ f g,zeroes A (f*g) → zeroes A f ∨ zeroes A g
    ∀ P:Subgroup (M B m)ˣ,P ≤ H →
    ((candidate P ∧ (∀ A,candidate A → P ≤ A → A=P) ∧
      (∀ f,zeroes P f → f∈Ideal.span {q | zeroes P q ∧ ∀ i,IsSeparable F (q.coeff i)})) ↔
    (∃ c:G,(∀ i j,IsSeparable F (c.val.val i j)) ∧
      (∀ x:H,x.val∈P ↔ flag c (e x).val.val))))

theorem intrinsicByGeometry (geo : GeometricFlagTask) : IntrinsicFlagTask := by
  classical
  unfold IntrinsicFlagTask
  intro p m hp F hf alg ff B Γ M Z coord pt H van closed prime reductive overF
    r J X pair D two unique reflD reduced ev T pin model h α β reg dual stable fixed fo pos simple
    n w G σ hn gm eq wt ker equiv pins poly e d tw ef ei dc twist ds dg deg flag zeroes candidate P le
  have step := geo p m F H closed prime reductive overF r D two unique reflD reduced h α β reg dual stable fixed fo
    n w G σ hn gm eq wt ker equiv pins e d ef ei dc twist ds dg P le
  have image (g : Γ) (x : H) : ∃ y : H, y.val = mp g.toRingEquiv.toRingHom x.val ∧
      (e y).val.val = tw g (e x).val.val := by
    obtain ⟨y,hy,t⟩ := twist g x
    exact ⟨y,Units.ext (Matrix.ext hy),t⟩
  constructor
  · rintro ⟨ca,mx,rat⟩
    obtain ⟨sep,st⟩ := (Parabolic.matrixDescent (F:=F) P ca.2.2.1).mp rat
    obtain ⟨c,hc,fl⟩ := step.mp ⟨ca,mx,sep⟩
    refine ⟨c,hc,fl,?_⟩
    intro g x hx
    let a := e.symm ⟨x,hx⟩
    have ea : (e a).val = x := congrArg Subtype.val (e.apply_symm_apply _)
    obtain ⟨b,hb,t⟩ := image g a
    rw [← ea,← t]
    refine (fl a).symm.trans (Iff.trans ?_ (fl b))
    constructor
    · intro ha
      rw [hb]
      exact st g _ ha
    · intro h
      have u := st g.symm _ h
      rw [hb] at u
      have back : mp g.symm.toRingEquiv.toRingHom (mp g.toRingEquiv.toRingHom a.val) = a.val :=
        Units.ext (Matrix.ext fun i j => g.symm_apply_apply _)
      rwa [back] at u
  · rintro ⟨c,hc,fl,st⟩
    obtain ⟨ca,mx,sep⟩ := step.mpr ⟨c,hc,fl⟩
    refine ⟨ca,mx,(Parabolic.matrixDescent (F:=F) P ca.2.2.1).mpr ⟨sep,?_⟩⟩
    intro g x hx
    let a : H := ⟨x,le hx⟩
    obtain ⟨b,hb,t⟩ := image g a
    change mp g.toRingEquiv.toRingHom a.val ∈ P
    rw [← hb,fl,t]
    exact (st g _ (e a).property).mp ((fl a).mp hx)
#print axioms intrinsicByGeometry
end LiuGlobalTransfer
