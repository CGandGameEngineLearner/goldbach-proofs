import Conjectures.LanglandsBridges.Assembly.FiniteTransfer
import Conjectures.LanglandsBridges.V4HeckeFinitePointwiseDetection
namespace LiuGlobalTransfer
set_option maxHeartbeats 6000000
set_option maxRecDepth 7000
def PointwisePatch : Prop := (by
  classical
  exact
    ∀ (A I B Ω : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
      [Countable Ω] (rat good : A → Prop) (rad : B → A → Prop) (elliptic : Prop)
      (D : Subgroup A) (J : ℕ → Subgroup A) (lab : A → Ω) (x₀ : A)
      (pt : ℕ → Ω → A) (R : I → Finset A) (C : Subring ℂ) (c : I → C)
      (d : ℕ → ℕ) (reps : ℕ → A → Finset A)
      (S : B → Finset A → Finset A) (m : ℕ → Ω → ℕ)
      (b : ∀ t i, Fin (m t i) → A),
    let tr := fun (a : A) (f : A → ℂ) (x : A) => f (x*a)
    let span := fun f => Submodule.span ℂ (Set.range fun a => tr a f)
    let op := fun i f => ∑ a∈R i, tr a f
    let avg := fun {k : Type} [Field k] (f : Ω → k) (t : ℕ) (x g : A) =>
      ∑ a∈reps t g, f (lab (x*a*g))
    IsOpen (D : Set A) → (∀ a, good a → a∈D) →
    (∀ x, ∀ a∈D, lab (x*a) = lab x) →
    (∀ t, IsOpen (J t : Set A) ∧ IsCompact (J t : Set A)) →
    (∀ L : Subgroup A, IsOpen (L : Set A) → ∃ t, J t ≤ L) →
    (∀ t x, ∃ i, (pt t i)⁻¹*x∈J t) →
    (∀ t g, (∀ a∈reps t g, a∈J t) ∧
      ∀ h∈J t, ∃! a : ↥(reps t g), (a.val*g)⁻¹*(h*g)∈D) →
    (elliptic → ∀ p W, (S p W).Nonempty ∧ ∀ a∈S p W, rad p a) →
    (∀ (D₀ : Finset C) (L : Finset A) (T : Finset I)
        (N : Finset ℕ) (P : Finset B) (Y : Finset Ω),
      ∃ (k : Type) (_ : Field k) (σ : C →+* k) (f : Ω → k)
        (z : ∀ t i, Fin (m t i) → k),
        (∀ a∈D₀, a ≠ 0 → σ a ≠ 0) ∧ f (lab x₀) = 1 ∧
        (∀ a∈L, rat a → ∀ x∈L, f (lab (a*x)) = f (lab x)) ∧
        (∀ i∈T, ∀ x∈L, (∑ a∈R i, f (lab (x*a))) = σ (c i) * f (lab x)) ∧
        (∀ t∈N, ∀ x g : Fin (d t + 1) → A,
          (∀ j, x j∈L ∧ g j∈L) →
          (Matrix.of fun i j => avg f t (x i) (g j)).det = 0) ∧
        (elliptic →
          (∀ p∈P, ∀ W : Finset A, W ⊆ L → ∀ x∈W, ∀ y∈L, rad p y →
            (∑ a∈S p W, f (lab (a*y*x))) = 0) ∧
          ∀ t∈N, ∀ i∈Y, ∀ x∈L, ∀ g∈L,
            (∑ j, z t i j * avg f t (x*b t i j) g) =
              avg f t (pt t i) g * f (lab x))) →
    ∃ f : A → ℂ,
      let Z := span f
      let Q := Submodule.span ℂ ({f} : Set (A → ℂ))
      f x₀ = 1 ∧ (∀ a∈D, tr a f = f) ∧ (∀ i, op i f = (c i : ℂ) • f) ∧
      Q ≤ Z ∧ Module.finrank ℂ Q = 1 ∧ FiniteDimensional ℂ Q ∧
      (∀ h∈Z, ∀ a, tr a h∈Z) ∧
      (∀ h∈Z, (∀ a, rat a → ∀ x, h (a*x) = h x) ∧ IsLocallyConstant (fun a => tr a h)) ∧
      (∀ L : Subgroup A, IsOpen (L : Set A) → ∃ V : Submodule ℂ (A → ℂ),
        FiniteDimensional ℂ V ∧ ∀ h∈Z, (∀ a∈L, tr a h=h) → h∈V) ∧
      (∀ t, ∃ V : Submodule ℂ (A → ℂ), FiniteDimensional ℂ V ∧
        Module.finrank ℂ V ≤ d t ∧ ∀ h∈Z, (∀ a∈J t, tr a h=h) → h∈V) ∧
      (∀ h∈Q, ∀ a, good a → tr a h=h) ∧
      (∀ i, ∀ h∈Q, op i h∈Q ∧ ∀ j, op i (op j h) = op j (op i h)) ∧
      (elliptic →
        (∀ h∈Z, h ≠ 0 → span h = Z) ∧
        (∀ Y : Submodule ℂ (A → ℂ), Y ≤ Z → (∀ h∈Y, ∀ a, tr a h∈Y) →
          ∃ V : Submodule ℂ (A → ℂ), (∀ h∈V, ∀ a, tr a h∈V) ∧ Disjoint Y V ∧ Y ⊔ V = Z) ∧
        ∀ h∈Z, ∀ p : B, ∀ x : A, ∃ W : Finset A, W.Nonempty ∧
          (∀ a∈W, rad p a) ∧ ∀ y, rad p y → (∑ a∈W, h (a*y*x)) = 0))

def PointwiseData {A I B : Type} [Group A] [TopologicalSpace A]
    (rat good : A → Prop) (rad : B → A → Prop) (elliptic : Prop)
    (R : I → Finset A) (eigen : I → ℂ) : Prop := by
  classical
  exact
    ∃ (Ω : Type) (_ : Countable Ω)
      (D : Subgroup A) (J : ℕ → Subgroup A) (lab : A → Ω) (x₀ : A)
      (pt : ℕ → Ω → A) (C : Subring ℂ) (c : I → C)
      (d : ℕ → ℕ) (reps : ℕ → A → Finset A)
      (S : B → Finset A → Finset A) (m : ℕ → Ω → ℕ)
      (b : ∀ t i, Fin (m t i) → A),
    (∀ i, (c i : ℂ) = eigen i) ∧
    let avg := fun {k : Type} [Field k] (f : Ω → k) (t : ℕ) (x g : A) =>
      ∑ a∈reps t g, f (lab (x*a*g))
    IsOpen (D : Set A) ∧ (∀ a, good a → a∈D) ∧
    (∀ x, ∀ a∈D, lab (x*a) = lab x) ∧
    (∀ t, IsOpen (J t : Set A) ∧ IsCompact (J t : Set A)) ∧
    (∀ L : Subgroup A, IsOpen (L : Set A) → ∃ t, J t ≤ L) ∧
    (∀ t x, ∃ i, (pt t i)⁻¹*x∈J t) ∧
    (∀ t g, (∀ a∈reps t g, a∈J t) ∧
      ∀ h∈J t, ∃! a : ↥(reps t g), (a.val*g)⁻¹*(h*g)∈D) ∧
    (elliptic → ∀ p W, (S p W).Nonempty ∧ ∀ a∈S p W, rad p a) ∧
    (∀ (D₀ : Finset C) (L : Finset A) (T : Finset I)
        (N : Finset ℕ) (P : Finset B) (Y : Finset Ω),
      ∃ (k : Type) (_ : Field k) (σ : C →+* k) (f : Ω → k)
        (z : ∀ t i, Fin (m t i) → k),
        (∀ a∈D₀, a ≠ 0 → σ a ≠ 0) ∧ f (lab x₀) = 1 ∧
        (∀ a∈L, rat a → ∀ x∈L, f (lab (a*x)) = f (lab x)) ∧
        (∀ i∈T, ∀ x∈L, (∑ a∈R i, f (lab (x*a))) = σ (c i) * f (lab x)) ∧
        (∀ t∈N, ∀ x g : Fin (d t + 1) → A,
          (∀ j, x j∈L ∧ g j∈L) →
          (Matrix.of fun i j => avg f t (x i) (g j)).det = 0) ∧
        (elliptic →
          (∀ p∈P, ∀ W : Finset A, W ⊆ L → ∀ x∈W, ∀ y∈L, rad p y →
            (∑ a∈S p W, f (lab (a*y*x))) = 0) ∧
          ∀ t∈N, ∀ i∈Y, ∀ x∈L, ∀ g∈L,
            (∑ j, z t i j * avg f t (x*b t i j) g) =
              avg f t (pt t i) g * f (lab x)))

def PointwiseInput : Prop := (by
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
      PointwiseData rat ok (fun b : B₁ => rad b.val) elliptic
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

theorem finiteByPointwise (hd : PointwiseInput) : FiniteDetection := by
  classical
  unfold FiniteDetection
  unfold PointwiseInput at hd
  have patch : PointwisePatch := Conjectures.LanglandsBridges.V4HeckeFinitePointwiseDetection
  unfold PointwisePatch at patch
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L ρ V σ τ E O inc desc loc act C eqs U stable deg pos fix simple
    hpl hn eq gm lm reg op fx equiv pinL pinG coc cont coeff ss elliptic hv fin
  obtain ⟨H,K,hH,hK,hopen,Λ,data,places⟩ :=
    hd p l n r F k ι S w u D h G L ρ V σ τ hpl hn eq gm lm reg op fx equiv pinL pinG
      coc cont coeff ss hv fin
  refine ⟨H,K,?_⟩
  intro A rat tr rad
  refine ⟨hH,hK,?_⟩
  intro Y st Op
  let B₁ := {b : X // fix b ∧ ∃ d∈D, pair d.1 b ≠ 0}
  let ok := fun a : A => (∀ v∈U, a v∈K v) ∧ (∀ v ∉ U, a v=1)
  unfold PointwiseData at data
  obtain ⟨Ω,count,D₀,J₀,lab,x₀,pt,C₀,c₀,d,reps,S₀,m,b,ec,od,gd,labD,oj,co,cover,rp,rs,finite⟩ := data
  let _ : Countable Ω := count
  let _ : Fact (∀ v, IsOpen (K v : Set (H v))) := ⟨hopen⟩
  let _ : IsTopologicalGroup A := RestrictedProduct.isTopologicalGroup (R := fun i => ↥(H i)) (B := K)
  obtain ⟨f,unit,_,eig,sub,_,fd,inv,sm,adm,_,fixQ,comm,cusp⟩ :=
    patch A Λ B₁ Ω rat ok (fun b => rad b.val) elliptic D₀ J₀ lab x₀ pt (fun i => i.val.1)
      C₀ c₀ d reps S₀ m b od gd labD oj co cover rp rs finite
  let Z₀ := Submodule.span ℂ (Set.range fun a => tr a f)
  let Q := Submodule.span ℂ ({f} : Set (A → ℂ))
  refine ⟨Z₀,Q,Λ,sub,fd,inv,sm,adm,fun g hg a ha hb => fixQ g hg a ⟨ha,hb⟩,?_,?_,?_,places⟩
  · intro i hi g hg
    exact ⟨(comm ⟨i,hi⟩ g hg).1,fun j hj => (comm ⟨i,hi⟩ g hg).2 ⟨j,hj⟩⟩
  · intro he
    exact ⟨(cusp he).2.1,fun g hg b hb hD => (cusp he).2.2 g hg ⟨b,hb,hD⟩⟩
  · intro m₀ _ a
    refine ⟨f,⊥,Submodule.subset_span (Set.mem_singleton f),bot_le,?_,?_,?_⟩
    · intro g hg x
      have hz : g = 0 := hg
      subst g
      change tr x 0 = 0
      rfl
    · intro hz
      have he : f = 0 := hz
      rw [he] at unit
      exact zero_ne_one unit
    · change (∑ j, (Op (a j).val.1 f - (a j).val.2 • f)) = 0
      apply Finset.sum_eq_zero
      intro j _
      apply sub_eq_zero.mpr
      exact (eig (a j)).trans (congrArg (fun z : ℂ => z • f) (ec (a j)))

theorem uniformByPointwise (hd : PointwiseInput) : UniformReciprocity :=
  uniformFromDetection (finiteByPointwise hd)
#print axioms uniformByPointwise
end LiuGlobalTransfer
