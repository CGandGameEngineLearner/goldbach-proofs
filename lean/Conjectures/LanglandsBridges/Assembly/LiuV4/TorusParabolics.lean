import Conjectures.LanglandsBridges.Assembly.LiuV4.FlagTorus
namespace LiuGlobalTransfer
open Parabolic Parabolic.Hull
set_option maxHeartbeats 20000000
set_option maxRecDepth 18000
def RootSplitFlagTask : Prop := (by
  classical
  exact
    ∀ (F:Type) [Field F],
    let B:=AlgebraicClosure F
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
    let M:=fun (R:Type) (s:ℕ)=>Matrix (Fin s) (Fin s) R
    let Z:=fun s:ℕ=>Bool × Fin s × Fin s
    let coord:=fun {R:Type} {s:ℕ} (a b:M R s) (i:Z s) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pt:=fun {s:ℕ} (x:(M B s)ˣ)=>coord x.val x.inv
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
    D.Nonempty → ∀ h:X,(∀ d∈D,pair d.1 h≠0) →
    ∀ (n:ℕ) (w:Fin n→X) (G:Subgroup (M B n)ˣ),
    0 < n → model G w D →
    (∃ S:Set (MvPolynomial (Z n) ℤ),∀ x,x∈G↔
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (pt x) f=0) →
    let deg:=fun i=>pair (w i) h
    let flag:=fun (c:G) (x:M B n)=>∀ i j,deg i < deg j → (c.val.inv*x*c.val) i j=0
    ∀ Q:Subgroup (M B n)ˣ,Q ≤ G →
    ((MaxSolv G Q ∧ Defined F Q) ↔
    (∃ c:G,(∀ i j,IsSeparable F (c.val.val i j)) ∧
      (∀ x:G,x.val∈Q ↔ flag c x.val.val))))


theorem splitByRootFlags (a : RootSplitFlagTask) : SplitFlagTask := by
  classical
  unfold SplitFlagTask
  intro F hf B r J X pair D two unique reflD red M Z coord pt ev T pin model h reg n w G hn gm eq deg flag Q le
  rcases D.eq_empty_or_nonempty with nil|ne
  · subst D
    obtain ⟨S,eqS⟩ := eq
    exact torusFlag (w:=w) gm (integerDefined (S:=S) eqS) deg Q le
  · exact a F r D two unique reflD red ne h reg n w G hn gm eq Q le
theorem intrinsicByRootFlags (a : RootSplitFlagTask) : IntrinsicFlagTask :=
  intrinsicBySplit (splitByRootFlags a)
def RootInnerTask : Prop := (by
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
    D.Nonempty →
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

theorem innerByRoots (a : RootInnerTask) : InnerParabolicTask := by
  classical
  unfold InnerParabolicTask
  intro p hp F hf alg ff B Γ M Z coord pt r J X pair D h α β two unique reflD reduced reg dual stable
    fixed finite op ev T pin model pos simple n w G σ hn gm eq wt ker perm pinned deg P U act d tw sep
    lc sp comp zero closed conn solv Q N le ln unip
  rcases D.eq_empty_or_nonempty with nil|ne
  · subst D
    obtain ⟨S,eqS⟩ := eq
    have dg : Defined F G := integerDefined (S:=S) eqS
    have mx : MaxSolv G G := ((torusFlag (w:=w) gm dg (fun _ => 0) G le_rfl).mpr
      ⟨1,by
        intro i j
        change IsSeparable F ((1 : M B n) i j)
        rw [Matrix.one_apply]
        split
        · simpa using (isSeparable_algebraMap (K:=B) (1:F))
        · simpa using (isSeparable_algebraMap (K:=B) (0:F)),
        fun x => ⟨fun _ i j h => False.elim ((lt_irrefl _) h),fun _ => x.property⟩⟩).1
    constructor
    · rintro ⟨lt,_,_,_,⟨A,sub,sa,maxA⟩,_⟩
      have e := maxA G ⟨le_rfl,gm.2.1,gm.1,mx.1.2.1⟩ sa.1
      exact False.elim (lt.not_ge (e.symm ▸ sub))
    · rintro ⟨b,x,⟨e,he,_⟩,_⟩
      exact False.elim (Finset.notMem_empty e he)
  · exact a p F r D h α β two unique reflD reduced reg dual stable fixed finite op ne
      n w G σ hn gm eq wt ker perm pinned d lc sp comp Q N le ln
#print axioms intrinsicByRootFlags
#print axioms innerByRoots
end LiuGlobalTransfer
