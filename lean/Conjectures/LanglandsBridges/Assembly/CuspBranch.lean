import Conjectures.LanglandsBridges.Assembly.WeilScalarTransfer
namespace LiuGlobalTransfer
set_option maxHeartbeats 5500000
set_option maxRecDepth 7500

def CuspData {A I B : Type} [Group A] [TopologicalSpace A]
    (rat good : A → Prop) (rad : B → A → Prop) (R : I → Finset A) (eigen : I → ℂ) : Prop := by
  classical
  exact
    ∃ (Ω Y : Type) (_ : Countable Ω) (ty : TopologicalSpace Y) (meas : MeasurableSpace Y),
    letI := ty
    letI := meas
    ∃ (_ : T2Space Y) (_ : BorelSpace Y)
      (D Δ : Subgroup A) (J : ℕ → Subgroup A) (lab : A → Ω) (x₀ : A)
      (pt : ℕ → Ω → A) (C : Subring ℂ) (c : I → C)
      (reps : ℕ → A → Finset A) (S : B → Finset A → Finset A)
      (shell : ℕ → Finset A) (χ : Δ →* Cˣ) (ν : A →* ℂˣ)
      (p : A → Y) (act : A → Y → Y) (μ : MeasureTheory.Measure Y),
    MeasureTheory.IsFiniteMeasureOnCompacts μ ∧ MeasureTheory.Measure.IsOpenPosMeasure μ ∧
    (∀ i, (c i : ℂ) = eigen i) ∧
    IsOpen (D : Set A) ∧ (∀ a, good a → a∈D) ∧
    (∀ x y, lab x = lab y ↔ x⁻¹*y∈D) ∧
    (∀ t, IsOpen (J t : Set A) ∧ IsCompact (J t : Set A)) ∧
    (∀ L : Subgroup A, IsOpen (L : Set A) → ∃ t, J t ≤ L) ∧
    (∀ t x, ∃ i, (pt t i)⁻¹*x∈J t) ∧
    (∀ t g, (∀ a∈reps t g, a∈J t) ∧
      ∀ h∈J t, ∃! a : ↥(reps t g), (a.val*g)⁻¹*(h*g)∈D) ∧
    (∀ a, rat a → ∃ δ : Δ, δ.val = a ∧ χ δ = 1) ∧
    Topology.IsQuotientMap p ∧
    (∀ x y, p x = p y ↔ x*y⁻¹∈Δ) ∧
    (∀ a, MeasureTheory.MeasurePreserving (act a) μ μ) ∧
    (∀ a x, act a (p x) = p (x*a)) ∧
    Continuous ν ∧ (∀ δ : Δ, ‖((χ δ).val : ℂ)‖ = ‖(ν δ.val : ℂ)‖) ∧
    (∀ t x, (∃ δ : Δ, ∃ y∈shell t, ∃ j∈J t, x = δ.val*y*j) ∨
      ∃ b : B, ∀ u, rad b u → ∃ δ : Δ, χ δ = 1 ∧ ∃ j∈J t, u*x = δ.val*x*j) ∧
    (∀ b W, (S b W).Nonempty ∧ ∀ a∈S b W, rad b a) ∧
    (∀ (D₀ : Finset C) (L : Finset A) (T : Finset I) (P : Finset B) (E : Finset Δ),
      ∃ (k : Type) (_ : Field k) (σ : C →+* k) (f : Ω → k),
        (∀ a∈D₀, a ≠ 0 → σ a ≠ 0) ∧ f (lab x₀) = 1 ∧
        (∀ δ∈E, ∀ x∈L, f (lab (δ.val*x)) = σ (χ δ).val * f (lab x)) ∧
        (∀ i∈T, ∀ x∈L, (∑ a∈R i, f (lab (x*a))) = σ (c i) * f (lab x)) ∧
        ∀ b∈P, ∀ W : Finset A, W ⊆ L → ∀ x∈W, ∀ y∈L, rad b y →
          (∑ a∈S b W, f (lab (a*y*x))) = 0)

def BranchData {A I B : Type} [Group A] [TopologicalSpace A]
    (rat good : A → Prop) (rad : B → A → Prop) (elliptic : Prop)
    (R : I → Finset A) (eigen : I → ℂ) : Prop :=
  (elliptic → CuspData rat good rad R eigen) ∧
  (¬ elliptic → PointwiseData rat good rad False R eigen)

theorem cuspToData (hc : CuspRecovery) {A I B : Type}
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (rat good : A → Prop) (rad : B → A → Prop)
    (R : I → Finset A) (eigen : I → ℂ)
    (input : CuspData rat good rad R eigen) :
    PointwiseData rat good rad True R eigen := by
  classical
  unfold CuspData at input
  obtain ⟨Ω,Y,count,ty,meas,t2,bor,D,Δ,J,lab,x₀,pt,C,c,reps,S,shell,χ,ν,p,act,μ,compact,
    pos,ec,od,gd,labD,oj,co,cover,rp,ratΔ,qp,eqp,mp,ra,cv,norm,geom,supp,finite⟩ := input
  let _ : Countable Ω := count
  let _ : TopologicalSpace Y := ty
  let _ : MeasurableSpace Y := meas
  let _ : T2Space Y := t2
  let _ : BorelSpace Y := bor
  let _ : MeasureTheory.IsFiniteMeasureOnCompacts μ := compact
  let _ : MeasureTheory.Measure.IsOpenPosMeasure μ := pos
  rw [← show (fun i => (c i : ℂ)) = eigen from funext ec]
  exact pointwiseByCusp hc A I B Ω Y rat good rad D Δ J lab x₀ pt R C c reps S shell χ ν p act μ
    od gd labD oj co cover rp ratΔ qp eqp mp ra cv norm geom supp finite

def BranchInput : Prop := (by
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
    p≠l→0 < n→ (∀ g,g∈G↔eqs g)→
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
    (∀ v,(V v).comap (algebraMap F B)=v.val)→ Uᶜ.Finite→
    ∃ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
    let rat := fun x:A => ∃ y,desc y∧∀ v i j,(x v).val.val i j=inc v (y i j)
    let rad := fun b (x:A) => ∀ v i j,deg b i≤deg b j→
      (x v).val.val i j=(1:M (E v)) i j
    (∀ v g,g∈H v↔eqs g∧g.val∈loc v)∧
    (∀ v,∀ g:H v,g∈K v↔ ∀ i j,g.val.val i j∈O v∧g.val.inv i j∈O v)∧
    let B₁ := {b : X // fix b ∧ ∃ d∈D, pair d.1 b ≠ 0}
    let ok := fun a : A => (∀ v∈U, a v∈K v) ∧ (∀ v ∉ U, a v=1)
    (∀ v, IsOpen (K v : Set (H v))) ∧
    ∃ Λ : Set (Finset A × ℂ),
      BranchData rat ok (fun b : B₁ => rad b.val) elliptic
        (fun i : Λ => i.val.1) (fun i : Λ => i.val.2) ∧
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

theorem pointwiseByBranch (hc : CuspRecovery) (hd : BranchInput) : PointwiseInput := by
  classical
  unfold PointwiseInput
  unfold BranchInput at hd
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L ρ V σ τ E O inc desc loc act C eqs U stable deg pos fix simple
    hpl hn eq gm lm reg op fx equiv pinL pinG coc cont coeff ss elliptic hv fin
  obtain ⟨H,K,hH,hK,hopen,Λ,data,places⟩ :=
    hd p l n r F k ι S w u D h G L ρ V σ τ hpl hn eq gm lm reg op fx equiv pinL pinG
      coc cont coeff ss hv fin
  refine ⟨H,K,hH,hK,hopen,Λ,?_,places⟩
  let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
  let _ : Fact (∀ v, IsOpen (K v : Set (H v))) := ⟨hopen⟩
  let _ : IsTopologicalGroup A := RestrictedProduct.isTopologicalGroup (R := fun i => ↥(H i)) (B := K)
  by_cases he : elliptic
  · rw [propext (iff_true_intro he)]
    exact cuspToData (A:=A) hc _ _ _ _ _ (data.1 he)
  · rw [propext (iff_false_intro he)]
    exact data.2 he
#print axioms pointwiseByBranch
end LiuGlobalTransfer
