import Conjectures.LanglandsBridges.Assembly.LiuV4.TorusAnyDual
import Conjectures.LanglandsBridges.Assembly.LiuV4.GivenFive
import Conjectures.LanglandsBridges.Assembly.LiuV4.CocycleField
namespace LiuGlobalTransfer
set_option maxHeartbeats 85000000
set_option maxRecDepth 26000
set_option synthInstance.maxHeartbeats 200000
theorem torusContinuous :
  (by
  classical
  exact
    ∀ (p l r:ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι:k ≃+* ℂ),
    p ≠ l →
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
    let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
    let c:=fun x:B=>∃ d:ℕ,0 < d∧x ^ (p ^ d)=x
    let geom:={g:Γ | ∀ x,c x→ g x=x}
    let W:={g:Γ | ∃ d:ℕ,(∀ x,c x→ g x=x ^ (p ^ d)) ∨
      (∀ x,c x→ (g⁻¹) x=x ^ (p ^ d))}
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
    D = ∅ → ∃ n:ℕ,
    let I:=Fin n
    let M:=fun R:Type=>Matrix I I R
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
    ∃ (S:Set (MvPolynomial Z ℤ)) (w u:I→ X)
      (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ) (σ τ:Γ →* Equiv.Perm I),
    let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
    let C:=fun g=>σ g=1
    let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg:=fun (a:X) i=>pair (w i) a
    let pos:=D.filter fun d=>0 < pair d.1 h
    let fix:=fun a=>∀ g i,deg a (σ g i)=deg a i
    let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    0 < n ∧ (∀ g,g∈G↔eqs g) ∧
    model B G w D ∧ model k L u (D.image Prod.swap) ∧
    (∀ g i,w (σ g i)=α g (w i) ∧ u (τ g i)=β g (u i)) ∧
    (∀ g:Γ,C g ↔ α g=1) ∧
    IsOpen (σ.ker:Set Γ) ∧ fix h ∧
    (∀ g:Γ,(C g↔τ g=1) ∧
      (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L,∃ y∈L,y.val=act g x.val) ∧
      (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i,w (σ g i)=w i)→ C g)) ∧
    (∀ d,simple d→ ∀ t,pin L u d.2 t→ ∀ g,
      (∀ i,pair (w (σ g i)) d.2=pair (w i) d.2)→ act g t=t) ∧
    (∀ d,simple d→ ∀ t,pin G w d.1 t→ ∀ g,
      (∀ i,pair d.1 (u (τ g i))=pair d.1 (u i))→ ∀ i j,t (σ g i) (σ g j)=t i j) ∧
    let realize := fun (m:ℕ) (L₀:Subgroup (Dual.M k m)ˣ) (u₀:Fin m → X) (τ₀:Γ →* Equiv.Perm (Fin m)) =>
      ∃ e : L₀ ≃* L, Dual.Poly e ∧ Dual.Poly e.symm ∧ Dual.Equivariance τ₀ τ e ∧
      ∀ (ρ:Γ → L₀) (V:P → ValuationSubring B),
      let E := fun v: P => (V v).valuation.Completion
      let O := fun v: P => (Valued.v (R := E v)).valuationSubring
      let inc := fun v (x: B) => (↑(WithVal.toVal (V v).valuation x): E v)
      let desc := fun a: M B => (∀ i j, IsSeparable F (a i j)) ∧ ∀ g: Γ, ∀ i j, a (σ g i) (σ g j)=g (a i j)
      let loc := fun v => closure {a: M (E v) | ∃ b, desc b ∧ ∀ i j, a i j=inc v (b i j)}
      let U := {v: P | ∀ g∈(V v).inertiaSubgroup F, C g.val ∧ ρ g.val=1}
      Dual.Cocy W τ₀ ρ → Dual.Geom geom ρ →
      (Dual.Complete W τ₀ ρ ∨ ReductiveClosure (fun g : Γ => g ∈ W) (fun g => (ρ g).val * TJ.perm k τ₀ g)) →
      let elliptic := Dual.Ell W τ₀ ρ
      (∀ v, (V v).comap (algebraMap F B)=v.val) → Uᶜ.Finite →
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
          R.Nonempty ∧ (∀ y∈R, rad b y) ∧ ∀ z, rad b z → (∑ y∈R, f (y*z*x))=0) ∧
      let Par:=fun (e:Fin n→ℤ) (x:M B)=>∀ i j,e i < e j → x i j=0
      let act:=fun (g:Γ) (x:M B)=>Matrix.of fun i j=>g (x (σ g⁻¹ i) (σ g⁻¹ j))
      ∀ (c:(M B)ˣ) (e:Fin n→ℤ),
      let chart:=fun x:M B=>c.inv*x*c.val
      (∀ i j,IsSeparable F (c.val i j)) →
      (∀ t:Bˣ,∃ x∈G,x.val=c.val * Matrix.diagonal (fun i=>t.val ^ e i) * c.inv) →
      (∃ x∈G,¬Par e (chart x.val)) →
      (∀ g:Γ,∀ x∈G,Par e (chart x.val) ↔ Par e (chart (act g x.val))) →
      Parabolic.Vanishes f (fun x : A => ∀ v,
        let C := ICv.mp (TMA.coeV (V v)) c
        Parabolic.Radical e (C.inv * (x v).val.val * C.val))) ∧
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
            Dual.Sat τ₀ g.val (ρ g.val) (PinBundle.tor u₀ z) ∧
            (∀ b e, upper b e →
              ∀ a∈K v, φ (b*a)=(∏ i, ι (z i).val ^ e i) *
                (Real.sqrt (q v: ℝ): ℂ) ^ (-(∑ d∈pos, pair d.1 e))) ∧
            ∀ b: H v,
              let reps := fun R: Finset (H v) =>
                (∀ a∈R, a∈DoubleCoset.doubleCoset b (K v) (K v)) ∧
                ∀ a: H v, a∈DoubleCoset.doubleCoset b (K v) (K v) →
                  ∃! y: ↥R, y.val⁻¹ * a∈K v
              (∃ R, reps R) ∧ ∀ R, reps R →
                (∑ y∈R, tr (RestrictedProduct.mulSingle K v y) f) - (∑ y∈R, φ y) • f∈N
    realize n L u τ ∧
    ∀ (m:ℕ) (L₀:Subgroup (Dual.M k m)ˣ) (u₀:Fin m → X) (τ₀:Γ →* Equiv.Perm (Fin m)),
    0 < m → Dual.Based D h β L₀ u₀ τ₀ → (∀ g,α g=1 ↔ τ₀ g=1) → realize m L₀ u₀ τ₀) := by
  classical
  intro p l r hp hl F k hf halg hff hk hnorm hka hcl ι hpl B Γ P q c geom W
    J X pair D h α β two unique reflD reduced reg dual stable fixed finite op nil
  obtain ⟨n,S,w,u,G,L,σ,τ,hn,eq,gm,lm,wt,ker,opened,fx,equiv,pinL,pinG,old⟩ :=
    torusAnyDual p l r F k ι hpl D h α β two unique reflD reduced reg dual stable fixed finite op nil
  refine ⟨n,S,w,u,G,L,σ,τ,hn,eq,gm,lm,wt,ker,opened,fx,equiv,pinL,pinG,?_⟩
  intro realize
  have based : Dual.Based D h β L u τ := by
    refine Dual.basedOfPair w σ dual (fun g i => (wt g i).1) lm (fun g i => (wt g i).2) ?_ ?_
    · intro g
      have z := (equiv g).2.2.1
      simp only [map_inv] at z
      exact z
    · intro d hd t ht g hg
      have z := pinL d (Finset.mem_filter.mp hd) t ht g hg
      simp only [map_inv] at z
      exact z
  suffices all : ∀ (a : ℕ) (L₀ : Subgroup (Dual.M k a)ˣ) (u₀ : Fin a → X) (τ₀ : Γ →* Equiv.Perm (Fin a)),
      0 < a → Dual.Based D h β L₀ u₀ τ₀ → (∀ g,α g=1 ↔ τ₀ g=1) → realize a L₀ u₀ τ₀ by
    exact ⟨all n L u τ hn based (fun g => (ker g).symm.trans (equiv g).1),all⟩
  intro a L₀ u₀ τ₀ ha model key
  obtain ⟨η,ef,ei,te,tgt⟩ := old a L₀ u₀ τ₀ ha model key
  refine ⟨η,ef,ei,te,?_⟩
  intro ρ V E O inc desc loc U coc cont
  exact tgt ρ V coc cont (Trace.fieldOfCocycle p l F k τ₀ ρ coc cont)
#print axioms torusContinuous
end LiuGlobalTransfer
