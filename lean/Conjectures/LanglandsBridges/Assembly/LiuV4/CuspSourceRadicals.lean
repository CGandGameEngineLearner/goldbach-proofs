import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspInnerEquivalence
namespace LiuGlobalTransfer.Parabolic
set_option maxHeartbeats 24000000
set_option maxRecDepth 25000
open ResearchSupport.Defs.Ramanujan (Place)
def SourceRadicals {F : Type} [Field F] {n r : ℕ}
    (D : Finset ((Fin r → ℤ) × (Fin r → ℤ))) (w : Fin n → Fin r → ℤ)
    (G : Subgroup (ICv.G (Fin n) (AlgebraicClosure F)))
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (V : Place F → ValuationSubring (AlgebraicClosure F))
    (j : ∀ v, ICv.G (Fin n) (TMA.E (V v)))
    (H : ∀ v, Subgroup (ICv.G (Fin n) (TMA.E (V v)))) (K : ∀ v, Subgroup (H v)) : Prop := by
  classical
  exact
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let M:=fun (R:Type) (s:ℕ)=>Matrix (Fin s) (Fin s) R
    let Z:=fun s:ℕ=>Bool × Fin s × Fin s
    let coord:=fun {R:Type} {s:ℕ} (a b:M R s) (i:Z s) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pt:=fun {s:ℕ} (x:(M B s)ˣ)=>coord x.val x.inv
    let J:=Fin r
    let X:=J→ ℤ
    let pair:=fun a b:X=>∑ i,a i * b i
    let deg:=fun (b:X) i=>pair (w i) b
    let P:=fun (e:Fin n→ℤ) (x:M B n)=>∀ i j,e i < e j → x i j=0
    let U:=fun (e:Fin n→ℤ) (x:M B n)=>∀ i j,e i ≤ e j → x i j=(1:M B n) i j
    let act:=fun (g:Γ) (x:M B n)=>Matrix.of fun i j=>g (x (σ g⁻¹ i) (σ g⁻¹ j))
    let tw:=fun g x=>(d g).val.val * act g x * (d g).val.inv
    let sep:=fun x:M B n=>∀ i j,IsSeparable F (x i j)
    let zero:=fun (H:Subgroup (M B n)ˣ) (f:MvPolynomial (Z n) B)=>∀ x∈H,MvPolynomial.eval (pt x) f=0
    let closed:=fun H:Subgroup (M B n)ˣ=>∀ x:(M B n)ˣ,(∀ f,zero H f → MvPolynomial.eval (pt x) f=0) → x∈H
    let conn:=fun H:Subgroup (M B n)ˣ=>∀ f g,zero H (f*g) → zero H f ∨ zero H g
    let solv:=fun H:Subgroup (M B n)ˣ=>H ≤ G ∧ closed H ∧ conn H ∧ Group.IsSolvable H
    let A := Form.Restricted (fun v => ↥(H v)) K
    let inc := fun v => TMA.coeV (V v)
    ∀ test : (A → Prop) → Prop,
    (∀ Q N:Subgroup (M B n)ˣ,Q ≤ G → N ≤ G →
    let unip:=fun H:Subgroup (M B n)ˣ=>H ≤ Q ∧ closed H ∧ conn H ∧
      (∀ x∈Q,∀ y∈H,x*y*x⁻¹∈H) ∧ ∀ x∈H,(x.val-1)^n=0
    ((Q < G ∧ closed Q ∧
      (∀ f,zero Q f → f∈Ideal.span {q | zero Q q ∧ ∀ i,IsSeparable F (q.coeff i)}) ∧
      (∀ g,∀ x∈Q,∃ y∈Q,y.val=tw g x.val) ∧
      (∃ D₀:Subgroup (M B n)ˣ,D₀ ≤ Q ∧ solv D₀ ∧ ∀ H,solv H → D₀ ≤ H → H=D₀) ∧
      unip N ∧ (∀ H,unip H → H ≤ N)) →
    test (fun x => ∀ v, Form.Point (inc v) N ((j v)⁻¹ * (x v).val * j v)))) ↔
    (∀ (b:X) (a:G), (∃ e∈D,pair e.1 b≠0) → sep a.val.val →
      (∀ t:Fˣ,let y:=a.val.val * Matrix.diagonal (fun i=>(algebraMap F B t.val)^deg b i) * a.val.inv
              sep y ∧ ∀ g,tw g y=y) →
      test (fun x => ∀ v,
        let c := ICv.mp (inc v) a.val;
        Radical (deg b) ((c.inv * (j v).inv) * (x v).val.val * ((j v).val * c.val))))

theorem sourceRadicals (task : InnerParabolicTask) : (by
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
    ∀ (V : Place F → ValuationSubring B)
      (j : ∀ v, ICv.G (Fin n) (TMA.E (V v)))
      (H : ∀ v, Subgroup (ICv.G (Fin n) (TMA.E (V v)))) (K : ∀ v, Subgroup (H v)),
      (∀ v, ICv.good S (j v)) → (∀ v, ∀ x ∈ H v, ICv.good S x) →
      SourceRadicals D w G σ d V j H K) := by
  classical
  intro p hp F hf alg ff B Γ M Z coord pt r J X pair D h α β two unique reflD reduced reg dual stable
    fixed finite op ev T pin model pos simple n w G σ hn gm S eq wt ker perm pinned deg P U act d tw sep
    lc sp comp V j H K hj hh
  let A := Form.Restricted (fun v => ↥(H v)) K
  let z := fun v (x : A) => (j v)⁻¹ * (x v).val * j v
  let : ∀ v, Field (TMA.E (V v)) := fun _ => inferInstance
  have good (v) (x : A) : ICv.good S (z v x) := by
    let : Algebra B (TMA.E (V v)) := (TMA.coeV (V v)).toAlgebra
    obtain ⟨R,hR⟩ := ICv.groupE (TMA.coeV (V v)) S G eq
    have h := (hR _).mpr (hj v)
    exact (hR _).mp (R.mul_mem (R.mul_mem (R.inv_mem h) ((hR _).mpr (hh v _ (x v).property))) h)
  have t := innerRadicalTests task p F r D h α β two unique reflD reduced reg dual stable fixed finite op
    n w G σ hn gm S eq wt ker perm pinned d lc sp comp A (Place F) (fun v => TMA.E (V v))
      (fun v => TMA.coeV (V v)) z good
  unfold SourceRadicals
  dsimp only
  intro test
  refine (t test).trans ?_
  apply forall_congr'
  intro b
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  apply iff_of_eq
  apply congrArg test
  funext x
  apply propext
  apply forall_congr'
  intro v
  change Radical (deg b) ((ICv.mp (TMA.coeV (V v)) a.val).inv * ((j v).inv * (x v).val.val * (j v).val) * (ICv.mp (TMA.coeV (V v)) a.val).val) ↔ _
  simp only [mul_assoc]
  exact Iff.rfl
#print axioms sourceRadicals
end LiuGlobalTransfer.Parabolic
