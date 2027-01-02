import Conjectures.LanglandsBridges.Assembly.EllipticAssembly
import Conjectures.LanglandsBridges.Assembly.TorusAutomorphic
import Conjectures.LanglandsBridges.V4TorusDualLatticeCocycle

namespace LiuGlobalTransfer
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 12000

/-- The elliptic equations restricted to a family of root data. -/
def EquationsOn (cond : ∀ r : ℕ, Finset ((Fin r → ℤ) × (Fin r → ℤ)) → Prop) : Prop := (by
  classical
  exact
    ∀ (p l n r:ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι:k ≃+* ℂ),
    let I := Fin n
    let J := Fin r
    let X := J→ ℤ
    let M := fun R:Type => Matrix I I R
    let pair := fun a b:X => ∑ i,a i * b i
    let ev := fun {R:Type} [Field R] (t:J→ Rˣ) (x:X) => ∏ i,t i ^ x i
    let T := fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R) => t≠0∧
      (∀ i j,t i j≠0→ m i - m j=a)∧
      ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0)→
        (MvPolynomial.eval₂ (Polynomial.C:R →+*  Polynomial R)
          (fun i => Polynomial.C (coord (1:M R) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
        (w:I→ X) (D:Finset (X × X)) =>
      let van := fun f:MvPolynomial Z R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a:X => a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f ∨ van h)∧
      (∀ g:(M R)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G)∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥)∧
      (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i * w i j)∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t)∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t)∧
      (∀ a b:X,(a,b)∈D↔root a∧pair a b=2∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv=
          T w (fun i => t i / ev t a ^ b i))
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v:ValuationSubring F // IsDiscreteValuationRing v}
    let q := fun v:P => Nat.card (IsLocalRing.ResidueField v.val)
    let c := fun x:B => ∃ d:ℕ,0 < d∧x ^ (p ^ d)=x
    let geom := {g:Γ | ∀ x,c x→ g x=x}
    let W := {g:Γ | ∃ d:ℕ,(∀ x,c x→ g x=x ^ (p ^ d)) ∨
      (∀ x,c x→ (g⁻¹) x=x ^ (p ^ d))}
    ∀ (S:Set (MvPolynomial Z ℤ)) (w u:I→ X) (D:Finset (X × X)) (h:X)
      (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ) (ρ:Γ→ L)
      (V:P→ ValuationSubring B) (σ τ:Γ →*  Equiv.Perm I),
    let E := fun v:P => (V v).valuation.Completion
    let O := fun v:P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x:B) => (↑(WithVal.toVal (V v).valuation x):E v)
    let desc := fun a:M B => (∀ i j,IsSeparable F (a i j))∧∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
    let loc := fun v => closure {a:M (E v) | ∃ b,desc b∧∀ i j,a i j=inc v (b i j)}
    let act := fun (g:Γ) (a:M k) => Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
    let C := fun g => σ g=1
    let eqs := fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let U := {v:P | ∀ g∈(V v).inertiaSubgroup F,C g.val∧ρ g.val=1}
    let stable := fun Y:Submodule k (I→ k) =>
      ∀ g∈W,C g→ ∀ x∈Y,(ρ g).val.val.mulVec x∈Y
    let deg := fun (a:X) i => pair (w i) a
    let pos := D.filter fun d => 0 < pair d.1 h
    let fix := fun a => ∀ g i,deg a (σ g i)=deg a i
    let simple := fun d:X × X => d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    cond r D → p≠l→0 < n→ (∀ g,g∈G↔eqs g)→
    model B G w D→ model k L u (D.image Prod.swap)→
    (∀ d∈D,pair d.1 h≠0)→
    IsOpen (σ.ker:Set Γ)→ fix h→
    (∀ g:Γ,(C g↔τ g=1)∧
      (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j)∧
      (∀ x∈L,∃ y∈L,y.val=act g x.val)∧
      (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j))∧
      ((∀ i,w (σ g i)=w i)→ C g))→
    (∀ d,simple d→ ∀ t,pin L u d.2 t→ ∀ g,
      (∀ i,pair (w (σ g i)) d.2=pair (w i) d.2)→ act g t=t)→
    (∀ d,simple d→ ∀ t,pin G w d.1 t→ ∀ g,
      (∀ i,pair d.1 (u (τ g i))=pair d.1 (u i))→ ∀ i j,t (σ g i) (σ g j)=t i j)→
    (∀ g∈W,∀ a∈W,(ρ (g*a)).val.val=(ρ g).val.val * act g (ρ a).val.val)→
    (∀ i j,ContinuousOn (fun g => (ρ g).val.val i j) geom)→
    (∃ A:Subalgebra (Padic l) k,FiniteDimensional (Padic l) A∧
      ∀ g∈W,∀ i j,(ρ g).val.val i j∈A)→
    (∀ Y,stable Y→ ∃ Y',stable Y'∧IsCompl Y Y')→
    let elliptic := ∃ R:Finset L,∀ b:L,
      (∀ g∈W,b.val.val * (ρ g).val.val=(ρ g).val.val * act g b.val.val)→
      ∃ a∈R,b*a⁻¹∈Subgroup.center L∧∀ g,act g (b*a⁻¹).val.val=(b*a⁻¹).val.val
    (∀ v,(V v).comap (algebraMap F B)=v.val)→ Uᶜ.Finite→ elliptic→
    ∀ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
    let rat := fun x:A => ∃ y,desc y∧∀ v i j,(x v).val.val i j=inc v (y i j)
    let rad := fun b (x:A) => ∀ v i j,deg b i≤deg b j→
      (x v).val.val i j=(1:M (E v)) i j
    (∀ v g,g∈H v↔eqs g∧g.val∈loc v)→
    (∀ v,∀ g:H v,g∈K v↔ ∀ i j,g.val.val i j∈O v∧g.val.inv i j∈O v)→
    let Y:={b:X // fix b∧∃ d∈D,pair d.1 b≠0}
    ∀ Δ:Subgroup A,(∀ a,rat a→ a∈Δ)→
    (∀ a∈Δ,∃ g,rat g∧g⁻¹*a∈Subgroup.center A)→
    ∃ (Λ:Set (Finset A × ℂ)) (J₀:Subgroup A) (x₀:A) (C₀:Subring ℂ) (χ:Δ →* C₀ˣ)
      (S₀:Y→ Finset A→ Finset A),
    IsOpen (J₀:Set A)∧IsCompact (J₀:Set A)∧(∀ i:Λ,i.val.2∈C₀)∧
    (∀ a:A,(∀ v∈U,a v∈K v)→ (∀ v∉U,a v=1)→ a∈J₀)∧
    (∀ a:Δ,rat a.val→ χ a=1)∧
    (∀ b W,(S₀ b W).Nonempty∧∀ a∈S₀ b W,rad b.val a)∧
    (∀ (L₀:Finset A) (T₀:Finset Λ) (P₀:Finset Y) (E₀:Finset Δ),
      ∃ y:(A ⧸ J₀)→ ℂ,let f:=fun x:A=>y (QuotientGroup.mk x)
      f x₀=1∧
      (∀ a∈E₀,∀ x∈L₀,f (a.val*x)=((χ a).val:ℂ)*f x)∧
      (∀ i∈T₀,∀ x∈L₀,(∑ a∈i.val.1,f (x*a))=i.val.2*f x)∧
      ∀ b∈P₀,∀ W:Finset A,W⊆L₀→ ∀ x∈W,∀ z∈L₀,rad b.val z→
        (∑ a∈S₀ b W,f (a*z*x))=0)∧
      ∀ v∈U,
        let fr := fun g:(V v).decompositionSubgroup F =>
          ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
        let base := closure (Set.range fun x:F => inc v (algebraMap F B x))
        let unif := fun t:E v => t∈base∧t≠0∧(∀ x∈base,
          (x∈O v∧(x=0 ∨ x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
        (∃ g,fr g)∧(∃ t,unif t)∧∀ g,fr g→ g.val∈W∧∀ t,unif t→
        let upper := fun (b:H v) (e:X) => ∀ i j,deg h i≤deg h j→
          b.val.val i j=if i=j then t ^ deg e i else 0
        (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a)∧
        ∃ (z:J→ kˣ) (φ:H v→ ℂ),
          (∃ a b:L,let s := a.val.val * T u z * act g.val a.val.inv
            (b.val.val-1)^n=0∧b.val.val*s=s*act g.val b.val.val∧(ρ g.val).val.val=b.val.val*s)∧
          (∀ b e,upper b e→
            ∀ a∈K v,φ (b*a)=(∏ i,ι (z i).val ^ e i) *
              (Real.sqrt (q v:ℝ):ℂ) ^ (-(∑ d∈pos,pair d.1 e)))∧
          ∀ b:H v,
            let reps := fun R:Finset (H v) =>
              (∀ a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v))∧
              ∀ a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v)→
                ∃! y:↥R,y.val⁻¹ * a∈K v
            (∃ R,reps R)∧∀ R,reps R→
              (R.image (RestrictedProduct.mulSingle K v),∑ y∈R,φ y)∈Λ)

/-- The character from global torus reciprocity solves every finite test at once. -/
theorem torusEquations : EquationsOn (fun _ D => D = ∅) := by
  classical
  unfold EquationsOn
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L ρ V σ τ E O inc desc loc act C eqs U stable deg pos fix simple
    hD hpl hn eq gm lm reg op fx equiv pinL pinG coc cont coeff ss elliptic hv fin he
    H K A rat rad hH hK Y Δ sub central
  have gm₀ : model B G w ∅ := by rw [← hD]; exact gm
  have lm₀ : model k L u ∅ := by simpa only [hD, Finset.image_empty] using lm
  have pos₀ : pos = ∅ := by simp only [pos,hD,Finset.filter_empty]
  have noRad (b : Y) : False := by
    obtain ⟨d,hd,_⟩ := b.property.2
    rw [hD] at hd
    exact Finset.notMem_empty d hd
  obtain ⟨A₀,dim,entries⟩ := coeff
  obtain ⟨tor,_,L₀,a,χ,z,fd,gal,actw,ker,_,_,chars,_,unram,pairing,_,coeffχ,
    contχ,addχ,cocχ,jordan⟩ :=
    Conjectures.LanglandsBridges.V4TorusDualLatticeCocycle p l n r F k S w u G L ρ σ τ A₀
      hn eq gm₀ lm₀ op equiv coc cont dim entries
  letI : FiniteDimensional F L₀ := fd
  letI : IsGalois F L₀ := gal
  let U₀ := {v:P | ∀ γ∈(V v).inertiaSubgroup F, a γ.val=1 ∧ ∀ μ:X →+ ℤ, χ γ.val μ=1}
  have same : U₀ = U := by
    apply Set.ext
    intro v
    constructor
    · intro hv₀ γ hγ
      exact (unram γ.val).mp (hv₀ γ hγ)
    · intro hv₀ γ hγ
      exact (unram γ.val).mpr (hv₀ γ hγ)
  have fin₀ : U₀ᶜ.Finite := by rw [same]; exact fin
  obtain ⟨_,pack⟩ :=
    torusAutomorphic p n r F S w V σ L₀ a hn tor gm.2.2.2.1 op actw ker hv H K hH hK
      l k ι h χ z A₀ hpl dim coeffχ contχ addχ cocχ fin₀ chars pairing
  obtain ⟨Λ,J₀,C₀,ξ,y,oj,cj,cl,good,triv,_,norm,center,eig,places⟩ := pack Δ
  refine ⟨Λ,J₀,1,C₀,ξ,(fun _ _ => ∅),oj,cj,cl,?_,triv,?_,?_,?_⟩
  · intro x gx bx
    apply good x
    · intro v hv₀
      exact gx v (by rw [← same]; exact hv₀)
    · intro v hv₀
      exact bx v (by rw [← same]; exact hv₀)
  · intro b
    exact (noRad b).elim
  · intro L₁ T₁ P₁ E₁
    exact ⟨y,norm,fun d _ x _ => center d x,fun i _ x _ => eig i x,
      fun b => (noRad b).elim⟩
  intro v hv'
  have hv₀ : v ∈ U₀ := by rw [same]; exact hv'
  obtain ⟨frobs,uniforms,allFrob⟩ := places v hv₀
  refine ⟨frobs,uniforms,?_⟩
  intro g hg
  obtain ⟨gw,allUniform⟩ := allFrob g hg
  refine ⟨gw,?_⟩
  intro t ht upper
  obtain ⟨iwa,φ,_,formula,sums⟩ := allUniform t ht
  refine ⟨iwa,z g.val,φ,(jordan g.val (z g.val)).mpr (fun μ _ => chars g.val μ),?_,sums⟩
  intro b e hb u' hu
  rw [formula b e hb u' hu,pos₀,Finset.sum_empty,neg_zero,zpow_zero,mul_one]

/-- After torus reciprocity only the nonempty root systems remain in this branch. -/
theorem equationsByRooted (hroot : EquationsOn (fun _ D => D ≠ ∅)) : EllipticEquations := by
  classical
  unfold EllipticEquations
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L ρ V σ τ E O inc desc loc act C eqs U stable deg pos fix simple
  by_cases hD : D = ∅
  · have ht := torusEquations
    unfold EquationsOn at ht
    exact ht p l n r F k ι S w u D h G L ρ V σ τ hD
  · unfold EquationsOn at hroot
    exact hroot p l n r F k ι S w u D h G L ρ V σ τ hD

#print axioms torusEquations
#print axioms equationsByRooted
end LiuGlobalTransfer
