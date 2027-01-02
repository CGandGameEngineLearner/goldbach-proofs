import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity
import Conjectures.LanglandsBridges.V4TorusAdelicMatrixDescent
import Conjectures.LanglandsBridges.V4TorusSimultaneousHecke
namespace LiuGlobalTransfer
set_option maxHeartbeats 10000000
set_option maxRecDepth 9000
theorem torusAutomorphic :
  (by
  classical
  exact
    ∀ (p n r:ℕ) [Fact p.Prime] (F:Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let I := Fin n
    let J := Fin r
    let X := J → ℤ
    let M := fun R:Type => Matrix I I R
    let ev := fun {R:Type} [Field R] (t:J → Rˣ) (x:X) => ∏ i,t i ^ x i
    let T := fun {R:Type} [Field R] (w:I → X) (t:J → Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v:ValuationSubring F // IsDiscreteValuationRing v}
    ∀ (S:Set (MvPolynomial Z ℤ)) (w:I → X)
      (V:P → ValuationSubring B) (σ:Γ →* Equiv.Perm I)
      (L:IntermediateField F B) [FiniteDimensional F L] [IsGalois F L]
      (a:Γ →* (X ≃ₗ[ℤ] X)),
    let E := fun v:P => (V v).valuation.Completion
    let O := fun v:P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x:B) => (↑(WithVal.toVal (V v).valuation x):E v)
    let desc := fun b:M B => (∀ i j,IsSeparable F (b i j)) ∧
      ∀ g:Γ,∀ i j,b (σ g i) (σ g j)=g (b i j)
    let loc := fun v => closure {b:M (E v) | ∃ y,desc y ∧ ∀ i j,b i j=inc v (y i j)}
    let eqs := fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    0 < n →
    (∀ {R:Type} [Field R] (g:(M R)ˣ),ringChar R=p → (eqs g ↔ ∃ t:(J → Rˣ),g.val=T w t)) →
    (∀ m:X,∃ e:I → ℤ,∀ j,m j=∑ i,e i * w i j) →
    IsOpen (σ.ker:Set Γ) →
    (∀ g i,a g (w i)=w (σ g i)) →
    (∀ g:Γ,(∀ y:L,g y.val=y.val) → a g=1) →
    (∀ v,(V v).comap (algebraMap F B)=v.val) →
    ∀ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
    let rat := fun x:A => ∃ y,desc y ∧ ∀ v i j,(x v).val.val i j=inc v (y i j)
    (∀ v g,g∈H v ↔ eqs g ∧ g.val∈loc v) →
    (∀ v,∀ g:H v,g∈K v ↔ ∀ i j,g.val.val i j∈O v ∧ g.val.inv i j∈O v) →
    ∀ (l:ℕ) [Fact l.Prime] (k:Type) [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι:k ≃+* ℂ),
    let Y := X →+ ℤ
    let con := fun x:B => ∃ d:ℕ,0 < d ∧ x ^ (p ^ d)=x
    let geom := {g:Γ | ∀ x,con x → g x=x}
    let W := {g:Γ | ∃ d:ℕ,(∀ x,con x → g x=x ^ (p ^ d)) ∨
      (∀ x,con x → (g⁻¹) x=x ^ (p ^ d))}
    ∀ (h:X) (c:Γ → Y → kˣ) (z:Γ → J → kˣ) (A₀:Subalgebra (Padic l) k),
    let U := {v:P | ∀ γ∈(V v).inertiaSubgroup F,a γ.val=1 ∧ ∀ μ:Y,c γ.val μ=1}
    let q := fun v:P => Nat.card (IsLocalRing.ResidueField v.val)
    let D := fun v:P => (V v).decompositionSubgroup F
    let fr := fun (v:P) (g:D v) => ∀ x:V v,
      (V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
    let base := fun v:P => closure (Set.range fun x:F => inc v (algebraMap F B x))
    let pair:=fun a b:X=>∑ i,a i * b i
    let deg:=fun (e:X) i=>pair (w i) e
    p ≠ l →
    FiniteDimensional (Padic l) A₀ →
    (∀ g∈W,∀ μ:Y,(c g μ).val∈A₀) →
    (∀ μ:Y,ContinuousOn (fun g => (c g μ).val) geom) →
    (∀ g∈W,∀ μ ν:Y,c g (μ+ν)=c g μ*c g ν) →
    (∀ g∈W,∀ t∈W,∀ μ:Y,c (g*t) μ=c g μ*c t (μ.comp (a g).toLinearMap.toAddMonoidHom)) →
    Uᶜ.Finite →
    (∀ g:Γ,∀ μ:Y,c g μ=∏ i,z g i ^ μ (Pi.single i 1)) →
    (∀ μ:Y,∀ m:X,μ m=pair m (fun i=>μ (Pi.single i 1))) →
    (∀ v,IsOpen (K v:Set (H v)) ∧ IsCompact (K v:Set (H v))) ∧
    ∀ Δ:Subgroup A,
    ∃ (Λ:Set (Finset A × ℂ)) (J₀:Subgroup A) (C₀:Subring ℂ) (ξ:Δ →* C₀ˣ)
      (y:(A ⧸ J₀)→ ℂ),
    let ψ:=fun x:A=>y (QuotientGroup.mk x)
    IsOpen (J₀:Set A) ∧ IsCompact (J₀:Set A) ∧ (∀ i:Λ,i.val.2∈C₀) ∧
    (∀ x:A,(∀ v∈U,x v∈K v)→ (∀ v∉U,x v=1)→ x∈J₀) ∧
    (∀ d:Δ,rat d.val→ ξ d=1) ∧
    (∀ x y:A,ψ (x*y)=ψ x*ψ y) ∧ ψ 1=1 ∧
    (∀ d:Δ,∀ x:A,ψ (d.val*x)=((ξ d).val:ℂ)*ψ x) ∧
    (∀ i:Λ,∀ x:A,(∑ b∈i.val.1,ψ (x*b))=i.val.2*ψ x) ∧
    ∀ v∈U,
      let unif:=fun t:E v=>t∈base v ∧ t≠0 ∧ (∀ x∈base v,
        (x∈O v ∧ (x=0 ∨ x⁻¹∉O v)) ↔ ∃ y∈base v,y∈O v ∧ x=t*y)
      (∃ g,fr v g) ∧ (∃ t,unif t) ∧ ∀ g,fr v g→ g.val∈W ∧ ∀ t,unif t→
      let upper:=fun (b:H v) (d:X)=>∀ i j,deg h i≤deg h j→
        b.val.val i j=if i=j then t ^ deg d i else 0
      (∀ x:H v,∃ b d,upper b d ∧ ∃ u∈K v,x=b*u) ∧
      ∃ φ:H v→ ℂ,
        (∀ b,φ b=ψ (RestrictedProduct.mulSingle K v b)) ∧
        (∀ b d,upper b d→ ∀ u∈K v,φ (b*u)=∏ i,ι (z g.val i).val ^ d i) ∧
        ∀ b:H v,
          let reps:=fun R:Finset (H v)=>
            (∀ u∈R,u∈DoubleCoset.doubleCoset b (K v) (K v)) ∧
            ∀ u:H v,u∈DoubleCoset.doubleCoset b (K v) (K v)→
              ∃! y:↥R,y.val⁻¹*u∈K v
          (∃ R,reps R) ∧ ∀ R,reps R→
            (R.image (RestrictedProduct.mulSingle K v),∑ y∈R,φ y)∈Λ) := by
  classical
  intro p n r hp F hf alg ff I J X M ev T Z coord B Γ P S w V σ L fd gal a E O inc desc loc eqs
    hn heq gen op act fix hv H K A rat hH hK l hl k hk hka ha hc ι Y con geom W h c z A₀
    U q D fr base pair deg hpl dim coeff cont add coc fin cz py
  obtain ⟨A',ha',H',hh',χ,near,localχ⟩ :=
    Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity p l r F k ι L a c A₀ V
      hpl fix hv dim coeff cont add coc fin
  obtain ⟨e,Φ,he,_,valΦ,rational,cartan⟩ :=
    Conjectures.LanglandsBridges.V4TorusAdelicMatrixDescent p n r F S w V σ L a
      hn heq gen op act fix hv H K hH hK A' ha' H' hh'
  refine ⟨fun v => ⟨(he v).2.2.2.1,(he v).2.2.1⟩,?_⟩
  intro Δ
  obtain ⟨Λ,J₀,C₀,ξ,y,oj,cj,cl,good,triv,pull,norm,center,eig,places⟩ :=
    Conjectures.LanglandsBridges.V4TorusSimultaneousHecke n r F k ι w h a c z V U W
      fin gen cz py H K A' H' χ e Φ (fun v =>
        ⟨(he v).2.1,(he v).2.2.1,(he v).2.2.2.1,
         fun x => (((he v).2.2.2.2.1 _).mpr ⟨x,rfl⟩).1,
         (he v).2.2.2.2.2.1,(he v).2.2.2.2.2.2.2⟩) valΦ
      (fun v hv t ht x => (cartan v (fun γ hγ => (hv γ hγ).1) t ht.1 ht.2.1 ht.2.2 x).exists)
      near (fun v hv => ⟨(localχ v hv).1,(localχ v hv).2.1,fun g hg =>
        ⟨((localχ v hv).2.2 g hg).1,fun μ hμ t ht => (((localχ v hv).2.2 g hg).2 μ hμ t ht).2⟩⟩) Δ
  refine ⟨Λ,J₀,C₀,ξ,y,oj,cj,cl,good,fun d hd => triv d ((rational _).mp hd),?_,norm,center,eig,places⟩
  intro x y'
  rw [pull,pull,pull]
  simp only [map_mul,Units.val_mul]
#print axioms torusAutomorphic
end LiuGlobalTransfer
