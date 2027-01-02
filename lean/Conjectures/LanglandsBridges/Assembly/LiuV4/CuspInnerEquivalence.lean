import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspBlockPair
namespace LiuGlobalTransfer.Parabolic
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000
def InnerParabolicTask : Prop := (by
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
    (∃ S:Set (MvPolynomial (Z n) ℤ),∀ x,x∈G↔
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (pt x) f=0) →
    (∀ g i,w (σ g i)=α g (w i)) → (∀ g,σ g=1↔α g=1) →
    (∀ g,∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j) →
    (∀ d,simple d→∀ t,pin G w d.1 t→∀ g,α g d.1=d.1→∀ i j,t (σ g i) (σ g j)=t i j) →
    let deg:=fun (b:X) i=>pair (w i) b
    let P:=fun (e:Fin n→ℤ) (x:M B n)=>∀ i j,e i < e j → x i j=0
    let U:=fun (e:Fin n→ℤ) (x:M B n)=>∀ i j,e i ≤ e j → x i j=(1:M B n) i j
    let act:=fun (g:Γ) (x:M B n)=>Matrix.of fun i j=>g (x (σ g⁻¹ i) (σ g⁻¹ j))
    ∀ d:Γ→G,
    let tw:=fun g x=>(d g).val.val * act g x * (d g).val.inv
    let sep:=fun x:M B n=>∀ i j,IsSeparable F (x i j)
    IsLocallyConstant d →
    (∀ g,∀ x∈G,sep x.val → sep (tw g x.val)) →
    (∀ g k,∀ x∈G,tw (g*k) x.val=tw g (tw k x.val)) →
    let zero:=fun (H:Subgroup (M B n)ˣ) (f:MvPolynomial (Z n) B)=>∀ x∈H,MvPolynomial.eval (pt x) f=0
    let closed:=fun H:Subgroup (M B n)ˣ=>∀ x:(M B n)ˣ,(∀ f,zero H f → MvPolynomial.eval (pt x) f=0) → x∈H
    let conn:=fun H:Subgroup (M B n)ˣ=>∀ f g,zero H (f*g) → zero H f ∨ zero H g
    let solv:=fun H:Subgroup (M B n)ˣ=>H ≤ G ∧ closed H ∧ conn H ∧ Group.IsSolvable H
    ∀ Q N:Subgroup (M B n)ˣ,Q ≤ G → N ≤ G →
    let unip:=fun H:Subgroup (M B n)ˣ=>H ≤ Q ∧ closed H ∧ conn H ∧
      (∀ x∈Q,∀ y∈H,x*y*x⁻¹∈H) ∧ ∀ x∈H,(x.val-1)^n=0
    ((Q < G ∧ closed Q ∧
      (∀ f,zero Q f → f∈Ideal.span {q | zero Q q ∧ ∀ i,IsSeparable F (q.coeff i)}) ∧
      (∀ g,∀ x∈Q,∃ y∈Q,y.val=tw g x.val) ∧
      (∃ D₀:Subgroup (M B n)ˣ,D₀ ≤ Q ∧ solv D₀ ∧ ∀ H,solv H → D₀ ≤ H → H=D₀) ∧
      unip N ∧ (∀ H,unip H → H ≤ N)) ↔
    ∃ (b:X) (a:G), (∃ e∈D,pair e.1 b≠0) ∧ sep a.val.val ∧
      (∀ t:Fˣ,let z:=a.val.val * Matrix.diagonal (fun i=>(algebraMap F B t.val)^deg b i) * a.val.inv
              sep z ∧ ∀ g,tw g z=z) ∧
      ∀ x∈G,(x∈Q ↔ P (deg b) (a.val.inv*x.val*a.val)) ∧
        (x∈N ↔ U (deg b) (a.val.inv*x.val*a.val))))
theorem innerRadicalTests (task : InnerParabolicTask) : (by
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
    ∀ d:Γ→G,
    let tw:=fun g x=>(d g).val.val * act g x * (d g).val.inv
    let sep:=fun x:M B n=>∀ i j,IsSeparable F (x i j)
    IsLocallyConstant d →
    (∀ g,∀ x∈G,sep x.val → sep (tw g x.val)) →
    (∀ g k,∀ x∈G,tw (g*k) x.val=tw g (tw k x.val)) →
    let zero:=fun (H:Subgroup (M B n)ˣ) (f:MvPolynomial (Z n) B)=>∀ x∈H,MvPolynomial.eval (pt x) f=0
    let closed:=fun H:Subgroup (M B n)ˣ=>∀ x:(M B n)ˣ,(∀ f,zero H f → MvPolynomial.eval (pt x) f=0) → x∈H
    let conn:=fun H:Subgroup (M B n)ˣ=>∀ f g,zero H (f*g) → zero H f ∨ zero H g
    let solv:=fun H:Subgroup (M B n)ˣ=>H ≤ G ∧ closed H ∧ conn H ∧ Group.IsSolvable H
    ∀ (A J₀ : Type) (L : J₀ → Type) [∀ v,Field (L v)]
      (inc : ∀ v, B →+* L v) (z : ∀ v, A → (M (L v) n)ˣ),
    (∀ v x, ICv.good S (z v x)) →
    ∀ test : (A → Prop) → Prop,
    (∀ Q N:Subgroup (M B n)ˣ,Q ≤ G → N ≤ G →
    let unip:=fun H:Subgroup (M B n)ˣ=>H ≤ Q ∧ closed H ∧ conn H ∧
      (∀ x∈Q,∀ y∈H,x*y*x⁻¹∈H) ∧ ∀ x∈H,(x.val-1)^n=0
    ((Q < G ∧ closed Q ∧
      (∀ f,zero Q f → f∈Ideal.span {q | zero Q q ∧ ∀ i,IsSeparable F (q.coeff i)}) ∧
      (∀ g,∀ x∈Q,∃ y∈Q,y.val=tw g x.val) ∧
      (∃ D₀:Subgroup (M B n)ˣ,D₀ ≤ Q ∧ solv D₀ ∧ ∀ H,solv H → D₀ ≤ H → H=D₀) ∧
      unip N ∧ (∀ H,unip H → H ≤ N)) →
    test (fun x => ∀ v, Form.Point (inc v) N (z v x)))) ↔
    (∀ (b:X) (a:G), (∃ e∈D,pair e.1 b≠0) → sep a.val.val →
      (∀ t:Fˣ,let y:=a.val.val * Matrix.diagonal (fun i=>(algebraMap F B t.val)^deg b i) * a.val.inv
              sep y ∧ ∀ g,tw g y=y) →
      test (fun x => ∀ v,
        let c := ICv.mp (inc v) a.val;
        Radical (deg b) (c.inv * (z v x).val * c.val)))) := by
  classical
  intro p hp F hf alg ff B Γ M Z coord pt r J X pair D h α β two unique reflD reduced reg dual stable
    fixed finite op ev T pin model pos simple n w G σ hn gm S eq wt ker perm pinned deg P U act d tw sep
    lc sp comp zero closed conn solv A J₀ L field inc z good test
  let : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  have iff := task p F r D h α β two unique reflD reduced reg dual stable fixed finite op
    n w G σ hn gm ⟨S,eq⟩ wt ker perm pinned d lc sp comp
  have same (N : Subgroup (M B n)ˣ) (le : N ≤ G) (cl : closed N) (b:X) (a:G)
      (block : ∀ x∈G,x∈N ↔ U (deg b) (a.val.inv*x.val*a.val)) :
      (fun x => ∀ v, Form.Point (inc v) N (z v x)) =
      (fun x => ∀ v, let c := ICv.mp (inc v) a.val;
                    Radical (deg b) (c.inv * (z v x).val * c.val)) := by
    funext x
    apply propext
    apply forall_congr'
    intro v
    have t := pointBlock (inc v) (S:=S) (H:=G) eq (N:=N) cl le
      (fun i j => deg b i ≤ deg b j) a.val⁻¹ block (z v x) (good v x)
    rw [map_inv] at t
    exact t
  constructor
  · intro h b a noncent sa ds
    obtain ⟨Q,N,q,n₀,blocks⟩ := blockPair p G a.val (deg b)
    have cond := (iff Q N q n₀).mpr ⟨b,a,noncent,sa,ds,blocks⟩
    have cl := cond.2.2.2.2.2.1.2.1
    have given := h Q N q n₀ cond
    rw [same N n₀ cl b a (fun x hx => (blocks x hx).2)] at given
    exact given
  · intro h Q N q n₀ unip cond
    obtain ⟨b,a,noncent,sa,ds,blocks⟩ := (iff Q N q n₀).mp cond
    rw [same N n₀ cond.2.2.2.2.2.1.2.1 b a (fun x hx => (blocks x hx).2)]
    exact h b a noncent sa ds
#print axioms innerRadicalTests
end LiuGlobalTransfer.Parabolic
