import Conjectures.LanglandsBridges.Assembly.LiuV4.ModelOrbit
namespace LiuGlobalTransfer
set_option maxHeartbeats 50000000
set_option maxRecDepth 9000
open Extension EnvB
theorem allLevels : (by
  classical
  exact
  ∀ (p r:ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP F p],
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  let J:=Fin r
  let X:=J→ ℤ
  let pair:=fun a b:X=>∑ i,a i * b i
  let ev:=fun (t:J→ Bˣ) (x:X)=>∏ i,t i ^ x i
  let I:=fun n:ℕ=>Fin n
  let M:=fun n:ℕ=>Matrix (I n) (I n) B
  let Z:=fun n:ℕ=>Bool × I n × I n
  let T:=fun {n:ℕ} (w:I n→ X) (t:J→ Bˣ) =>
    Matrix.diagonal fun i=>(ev t (w i)).val
  let coord:=fun {n:ℕ} (a b:M n) (i:Z n) =>
    if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
  let pt:=fun {n:ℕ} (x:(M n)ˣ)=>coord x.val x.inv
  let act:=fun {n:ℕ} (s:Equiv.Perm (I n)) (x:M n)=>
    Matrix.of fun i j=>x (s⁻¹ i) (s⁻¹ j)
  ∀ (D:Finset (X × X)) (h:X) (α:Γ →* (X ≃ₗ[ℤ] X)),
  let pos:=D.filter fun d=>0 < pair d.1 h
  let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
  let model:=fun {n:ℕ} (G:Subgroup (M n)ˣ) (w:I n→ X) (σ:Γ →* Equiv.Perm (I n)) =>
    let van:=fun f:MvPolynomial (Z n) B =>
      ∀ g∈G,MvPolynomial.eval (pt g) f=0
    let pin:=fun (a:X) (t:M n)=>t≠0 ∧
      (∀ i j,t i j≠0→ w i - w j=a) ∧
      ∀ f:MvPolynomial (Z n) B,van f →
        (MvPolynomial.eval₂ (Polynomial.C:B →+* Polynomial B)
          (fun i=>Polynomial.C (coord (1:M n) 1 i) +
          (Polynomial.X:Polynomial B) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let root:=fun a:X=>a≠0∧∃ A,pin a A
    (∃ S:Set (MvPolynomial (Z n) ℤ),∀ g,g∈G↔
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (pt g) f=0) ∧
    (∀ f h,van (f*h)→ van f∨van h) ∧
    (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥) ∧
    (∀ a:X,∃ e:I n→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
    (∀ t:J→ Bˣ,∃ g∈G,g.val=T w t) ∧
    (∀ g∈G,(∀ t:J→ Bˣ,Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
    (∀ a b:X,(a,b)∈D↔(root a∧pair a b=2 ∧
      ∃ g∈G,∀ t:J→ Bˣ,g.val * T w t * g.inv =
        T w (fun i=>t i / ev t a ^ b i))) ∧
    (∀ g i,w (σ g i)=α g (w i)) ∧
    (∀ g i,pair (w (σ g i)) h=pair (w i) h) ∧
    (∀ g,∀ x∈G,∃ y∈G,y.val=act (σ g) x.val) ∧
    (∀ d,simple d→∀ t,pin d.1 t→∀ g,α g d.1=d.1→act (σ g) t=t)
  (∀ d∈D,pair d.1 h≠0) →
  ∀ (n m:ℕ) (G:Subgroup (M n)ˣ) (H:Subgroup (M m)ˣ)
    (w:I n→ X) (u:I m→ X) (σ:Γ →* Equiv.Perm (I n)) (τ:Γ →* Equiv.Perm (I m)),
  0 < n → 0 < m → model G w σ → model H u τ →
  ∃ e:G ≃* H,
    (∀ t:J→ Bˣ,∀ x:G,x.val.val=T w t→(e x).val.val=T u t) ∧
    (∀ g,∀ x y:G,y.val.val=act (σ g) x.val.val→
      (e y).val.val=act (τ g) (e x).val.val) ∧

    ∃ (f : Pol (I n) (I m)) (r' : Pol (I m) (I n)),
    (∀ x : G, applyP f x.val = ICv.coord (e x).val) ∧
    (∀ y : H, applyP r' y.val = ICv.coord (e.symm y).val) ∧
    ∀ (S : Set (MvPolynomial (Z n) ℤ)) (T' : Set (MvPolynomial (Z m) ℤ)),
    (∀ x, x ∈ G ↔ ICv.good S x) → (∀ x, x ∈ H ↔ ICv.good T' x) →
    IsOpen (σ.ker : Set Γ) → IsOpen (τ.ker : Set Γ) →
    ∀ d : Γ → G, IsLocallyConstant d →
    SAct G (fun g => (d g).val) σ → Multi G (fun g => (d g).val) σ →
    SAct H (fun g => (e (d g)).val) τ ∧ Multi H (fun g => (e (d g)).val) τ ∧
    (∀ x : G, TMA.fixM (fun g => (d g).val) σ x.val.val ↔
      TMA.fixM (fun g => (e (d g)).val) τ (e x).val.val) ∧

    ∀ (P : Type) (L : P → Type) [∀ v, Field (L v)] [∀ v, TopologicalSpace (L v)]
      [∀ v, T2Space (L v)] [∀ v, IsTopologicalDivisionRing (L v)]
      (ι : ∀ v, B →+* L v) (j : ∀ v, TMA.U (I n) (L v)), (∀ v, ICv.good S (j v)) →
      ∀ A₀ : ∀ v, Subgroup (TMA.U (I n) (L v)),
      (∀ v, Chart (ι v) S (fun g => (d g).val) σ (j v) (A₀ v)) →
    ∃ (k : ∀ v, TMA.U (I m) (L v)) (D' : ∀ v, Subgroup (TMA.U (I m) (L v)))
      (u₀ : ∀ v, A₀ v ≃ₜ* D' v),
      (∀ v, ICv.good T' (k v) ∧ ICv.coord (k v) = applyP f (j v) ∧
        Chart (ι v) T' (fun g => (e (d g)).val) τ (k v) (D' v)) ∧
      (∀ v x, ICv.coord (u₀ v x).val = applyP f x.val) ∧
      (∀ v y, ICv.coord ((u₀ v).symm y).val = applyP r' y.val) ∧
      (∀ v (x : A₀ v) (O : Subring (L v)),
        (∀ i, ICv.coord x.val i ∈ O) ↔ ∀ i, ICv.coord (u₀ v x).val i ∈ O) ∧
      (∀ x : ∀ v, A₀ v, RatChart ι d σ j (fun v => (x v).val) ↔
        RatChart ι (e ∘ d) τ k (fun v => (u₀ v (x v)).val)) ∧
      (∀ v (x : A₀ v) (a b : X) (s : (L v)ˣ),
        ((∀ i j, deg w b i ≤ deg w b j → x.val.val i j = (1 : TMA.M (I n) (L v)) i j) ↔
          ∀ i j, deg u b i ≤ deg u b j → (u₀ v x).val.val i j = (1 : TMA.M (I m) (L v)) i j) ∧
        (upperAt (deg w a) (deg w b) s x.val ↔ upperAt (deg u a) (deg u b) s (u₀ v x).val)) ∧
      ∀ O : ∀ v, ValuationSubring (L v),
      let H₁ := fun v => ↥(A₀ v)
      let H₂ := fun v => ↥(D' v)
      let K' := fun v => TMA.cut (A₀ v) (O v)
      let K := fun v => TMA.cut (D' v) (O v)
    let A := RestrictedProduct H₁ (fun v => (K' v : Set (H₁ v))) Filter.cofinite
    let F := A → ℂ
    let B := Submodule ℂ F
    let loc := fun v (b : H₁ v) => RestrictedProduct.mulSingle K' v b
    let tr := fun (a : A) (f : F) (x : A) => f (x*a)
    let span := fun f => Submodule.span ℂ (Set.range fun a => tr a f)
    let adm := fun (f : F) =>
      ∀ J : Subgroup A, IsOpen (J : Set A) → ∃ Y : B,
        FiniteDimensional ℂ Y ∧ ∀ g∈span f, (∀ j∈J, tr j g=g) → g∈Y
    let source := fun (rat : A → Prop) (f : F) (N : B) =>
      N ≤ span f ∧ f∉N ∧ (∀ g∈N, ∀ a, tr a g∈N) ∧
      (∀ b, rat b → ∀ x, f (b*x)=f x) ∧
      (∀ g∈span f, IsLocallyConstant (fun a => tr a g) ∧ (g∉N → span g ⊔ N=span f)) ∧
      adm f
    let fixed := fun v (J : Subgroup (H₁ v)) (N : B) (y : F) =>
      ∀ b∈J, tr (loc v b) y - y∈N
    let good := fun v (J : Subgroup (H₁ v)) (f : F) (N : B) =>
      ∃ y∈span f, y∉N ∧ fixed v J N y
    let prodFix := fun (U : Set P) (J : ∀ v, Subgroup (H₁ v)) (y : F) (N : B) =>
      ∀ a : A, (∀ v∈U, a v∈J v) → (∀ v∉U, a v=1) → tr a y - y∈N
    let reps := fun v (J : Subgroup (H₁ v)) (b : H₁ v) (R : Finset (H₁ v)) =>
      (∀ a∈R, a∈DoubleCoset.doubleCoset b J J) ∧
      ∀ a : H₁ v, a∈DoubleCoset.doubleCoset b J J → ∃! y : ↥R, y.val⁻¹ * a∈J
    let eig := fun v (J : Subgroup (H₁ v)) (f : F) (N : B) (χ : H₁ v → ℂ) =>
      ∀ b R, reps v J b R → ∀ y∈span f, fixed v J N y →
        (∑ a∈R, tr (loc v a) y) - χ b • y∈N
    let sums := fun v (J : Subgroup (H₁ v)) (f : F) (N : B) (φ : H₁ v → ℂ) =>
      ∀ b : H₁ v, (∃ R, reps v J b R) ∧ ∀ R, reps v J b R →
        ∀ z∈span f, fixed v J N z →
          (∑ y∈R, tr (loc v y) z) - (∑ y∈R, φ y) • z∈N
    let sat := fun v (J : Subgroup (H₁ v)) (f : F) (N : B)
        (X : Type) (upper : H₁ v → X → Prop) (val : X → ℂ) =>
      (∀ x : H₁ v, ∃ b t, upper b t ∧ ∃ a∈J, x=b*a) ∧
      ∃ φ : H₁ v → ℂ, (∀ b t, upper b t → ∀ a∈J, φ (b*a)=val t) ∧ sums v J f N φ
    let A₂ := RestrictedProduct H₂ (fun v => (K v : Set (H₂ v))) Filter.cofinite
    let F₂ := A₂ → ℂ
    let B₂ := Submodule ℂ F₂
    let loc₂ := fun v (b : H₂ v) => RestrictedProduct.mulSingle K v b
    let tr₂ := fun (a : A₂) (f : F₂) (x : A₂) => f (x*a)
    let span₂ := fun f => Submodule.span ℂ (Set.range fun a => tr₂ a f)
    let adm₂ := fun (f : F₂) =>
      ∀ J : Subgroup A₂, IsOpen (J : Set A₂) → ∃ Y : B₂,
        FiniteDimensional ℂ Y ∧ ∀ g∈span₂ f, (∀ j∈J, tr₂ j g=g) → g∈Y
    let source₂ := fun (rat : A₂ → Prop) (f : F₂) (N : B₂) =>
      N ≤ span₂ f ∧ f∉N ∧ (∀ g∈N, ∀ a, tr₂ a g∈N) ∧
      (∀ b, rat b → ∀ x, f (b*x)=f x) ∧
      (∀ g∈span₂ f, IsLocallyConstant (fun a => tr₂ a g) ∧ (g∉N → span₂ g ⊔ N=span₂ f)) ∧
      adm₂ f
    let fixed₂ := fun v (J : Subgroup (H₂ v)) (N : B₂) (y : F₂) =>
      ∀ b∈J, tr₂ (loc₂ v b) y - y∈N
    let good₂ := fun v (J : Subgroup (H₂ v)) (f : F₂) (N : B₂) =>
      ∃ y∈span₂ f, y∉N ∧ fixed₂ v J N y
    let prodFix₂ := fun (U : Set P) (J : ∀ v, Subgroup (H₂ v)) (y : F₂) (N : B₂) =>
      ∀ a : A₂, (∀ v∈U, a v∈J v) → (∀ v∉U, a v=1) → tr₂ a y - y∈N
    let reps₂ := fun v (J : Subgroup (H₂ v)) (b : H₂ v) (R : Finset (H₂ v)) =>
      (∀ a∈R, a∈DoubleCoset.doubleCoset b J J) ∧
      ∀ a : H₂ v, a∈DoubleCoset.doubleCoset b J J → ∃! y : ↥R, y.val⁻¹ * a∈J
    let eig₂ := fun v (J : Subgroup (H₂ v)) (f : F₂) (N : B₂) (χ : H₂ v → ℂ) =>
      ∀ b R, reps₂ v J b R → ∀ y∈span₂ f, fixed₂ v J N y →
        (∑ a∈R, tr₂ (loc₂ v a) y) - χ b • y∈N
    let sums₂ := fun v (J : Subgroup (H₂ v)) (f : F₂) (N : B₂) (φ : H₂ v → ℂ) =>
      ∀ b : H₂ v, (∃ R, reps₂ v J b R) ∧ ∀ R, reps₂ v J b R →
        ∀ z∈span₂ f, fixed₂ v J N z →
          (∑ y∈R, tr₂ (loc₂ v y) z) - (∑ y∈R, φ y) • z∈N
    let sat₂ := fun v (J : Subgroup (H₂ v)) (f : F₂) (N : B₂)
        (X : Type) (upper : H₂ v → X → Prop) (val : X → ℂ) =>
      (∀ x : H₂ v, ∃ b t, upper b t ∧ ∃ a∈J, x=b*a) ∧
      ∃ φ : H₂ v → ℂ, (∀ b t, upper b t → ∀ a∈J, φ (b*a)=val t) ∧ sums₂ v J f N φ
    let rat₁ := fun x : A => RatChart ι d σ j (fun v => (x v).val)
    let rat₂ := fun x : A₂ => RatChart ι (e ∘ d) τ k (fun v => (x v).val)
    let rad₁ := fun (b : X) (x : A) => ∀ v i j, deg w b i ≤ deg w b j →
      (x v).val.val i j = (1 : TMA.M (I n) (L v)) i j
    let rad₂ := fun (b : X) (x : A₂) => ∀ v i j, deg u b i ≤ deg u b j →
      (x v).val.val i j = (1 : TMA.M (I m) (L v)) i j
    ∃ (E : A ≃ₜ* A₂) (D : F ≃ₗ[ℂ] F₂),
      (∀ x : A, RatChart ι d σ j (fun v => (x v).val) ↔
        RatChart ι (e ∘ d) τ k (fun v => (E x v).val)) ∧
      (∀ x : A, ∀ v, E x v=u₀ v (x v)) ∧
      (∀ x : A₂, ∀ v, E.symm x v=(u₀ v).symm (x v)) ∧
      (∀ v b, E (loc v b)=loc₂ v (u₀ v b)) ∧
      (∀ f x, D f x=f (E.symm x)) ∧ (∀ f x, D f (E x)=f x) ∧
      (∀ a f, D (tr a f)=tr₂ (E a) (D f)) ∧
      ∀ (f : F) (N : B),
        let f' := D f
        let N' := N.map D.toLinearMap
        (∀ y, D y∈N' ↔ y∈N) ∧ (span f).map D.toLinearMap=span₂ f' ∧
        (N = ⊥ ↔ N' = ⊥) ∧
        (source rat₁ f N ↔ source₂ rat₂ f' N') ∧
        ({v | good v (K' v) f N} = {v | good₂ v (K v) f' N'}) ∧
        (∀ v, QS (ι v) S (fun g => (d g).val) σ (j v) ↔
          QS (ι v) T' (fun g => (e (d g)).val) τ (k v)) ∧
        (∀ v (J : Subgroup (H₁ v)) (J₂ : Subgroup (H₂ v)), (∀ x, x ∈ J ↔ u₀ v x ∈ J₂) →
          (LevelOrbit (ICv.good S) (A₀ v) (K' v) J ↔ LevelOrbit (ICv.good T') (D' v) (K v) J₂) ∧
          (good v J f N ↔ good₂ v J₂ f' N')) ∧
        (∀ b : X,
          ((∀ x : A, ∃ Y : Finset A, Y.Nonempty ∧ (∀ y∈Y, rad₁ b y) ∧
            ∀ z, rad₁ b z → (∑ y∈Y, f (y*z*x))=0) ↔
          (∀ x : A₂, ∃ Y : Finset A₂, Y.Nonempty ∧ (∀ y∈Y, rad₂ b y) ∧
            ∀ z, rad₂ b z → (∑ y∈Y, f' (y*z*x))=0))) ∧
        (∀ (U : Set P),
          (∀ a : A, (∀ v∈U, a v∈K' v) → (∀ v∉U, a v=1) → tr a f=f) ↔
          (∀ a : A₂, (∀ v∈U, a v∈K v) → (∀ v∉U, a v=1) → tr₂ a f'=f')) ∧
        (adm f ↔ adm₂ f') ∧
        (∀ U y, prodFix U K' y N ↔ prodFix₂ U K (D y) N') ∧
        (∀ U, (∃ y∈span f, y∉N ∧ prodFix U K' y N) ↔
          ∃ z∈span₂ f', z∉N' ∧ prodFix₂ U K z N') ∧
        ∀ v : P,
          (∀ y, fixed v (K' v) N y ↔ fixed₂ v (K v) N' (D y)) ∧
          (good v (K' v) f N ↔ good₂ v (K v) f' N') ∧
          (∀ (s : (L v)ˣ) (val : X → ℂ),
            sat v (K' v) f N X (fun x b => upperAt (deg w h) (deg w b) s x.val) val ↔
            sat₂ v (K v) f' N' X (fun x b => upperAt (deg u h) (deg u b) s x.val) val)) := by
  classical
  intro p r hp F hF cp B Γ J X pair ev I M Z T coord pt act D h α pos simple model
    reg n m G H w u σ τ hn hm gm hm'
  obtain ⟨e,tor,mv,f,r',hf,hr,step⟩ := automorphicModels p r F D h α reg n m G H w u σ τ hn hm gm hm'
  refine ⟨e,tor,mv,f,r',hf,hr,?_⟩
  intro S T' hg hh ho ht d ld sa ma
  obtain ⟨sa',ma',fix,go⟩ := step S T' hg hh ho ht d ld sa ma
  refine ⟨sa',ma',fix,?_⟩
  intro P L fe te t2 td ι j hj A₀ ha


  obtain ⟨k,D',u₀,hk,fw,bw,integ,rat,weights,all⟩ := go P L ι j hj A₀ ha
  refine ⟨k,D',u₀,hk,fw,bw,integ,rat,weights,?_⟩
  intro O H₁ H₂ K' K A F₁ B₁ loc tr span adm source fixed good prodFix reps eig sums sat
    A₂ F₂ B₂ loc₂ tr₂ span₂ adm₂ source₂ fixed₂ good₂ prodFix₂ reps₂ eig₂ sums₂ sat₂ rat₁ rat₂ rad₁ rad₂
  obtain ⟨E,D₁,hrat,he,h1,h2,h3,h4,h5,h6⟩ := all O
  refine ⟨E,D₁,hrat,he,h1,h2,h3,h4,h5,?_⟩
  intro a N a' N'
  obtain ⟨m1,m2,m3,m4,m5,m6,m7,m8,m9,m10⟩ := h6 a N
  refine ⟨m1,m2,m3,m7 rat₁ rat₂ hrat,Set.ext fun v => (m10 v).2.1,?_,?_,?_,m5,m6,m8,m9,?_⟩
  · intro v
    have gs : stable G σ := by
      intro g x hx
      obtain ⟨y,hy,he⟩ := gm.2.2.2.2.2.2.2.2.2.1 g x hx
      exact ⟨y,hy,fun i j => by rw [he];simp [act]⟩
    have hs : stable H τ := by
      intro g x hx
      obtain ⟨y,hy,he⟩ := hm'.2.2.2.2.2.2.2.2.2.1 g x hx
      exact ⟨y,hy,fun i j => by rw [he];simp [act]⟩
    exact modelQS (ι v) p ho ht hg hh e f hf r' hr (permutes_of_stable gs e mv)
      gs hs (hj v) (hk v).1 (ha v) (hk v).2.2 (u₀ v).toMulEquiv (fw v) (bw v)
  · intro v J₁ J₂ hJ
    have cut {i : Type} [Fintype i] [DecidableEq i] (M : Subgroup (TMA.U i (L v))) (x : M) :
        x ∈ TMA.cut M (O v) ↔ ∀ z, ICv.coord x.val z ∈ (O v).toSubring := by
      constructor
      · rintro ⟨h,h'⟩ ⟨s,i,j⟩
        cases s
        · exact h' i j
        · exact h i j
      · intro h
        exact ⟨fun i j => h (true,i,j),fun i j => h (false,i,j)⟩
    have hK (x : H₁ v) : x ∈ K' v ↔ u₀ v x ∈ K v :=
      (cut _ _).trans ((integ v x (O v).toSubring).trans (cut _ _).symm)
    refine ⟨modelOrbit (ι v) hg hh e f hf r' hr (fun x hx => ((ha v x).mp hx).1)
      (fun y hy => (((hk v).2.2 y).mp hy).1) (u₀ v).toMulEquiv (fw v) hK hJ,?_⟩
    unfold good good₂
    conv_rhs => rw [D₁.surjective.exists]
    refine exists_congr fun y => and_congr ?_ (and_congr (not_congr (m1 y).symm) ?_)
    · change (span a).map D₁.toLinearMap = span₂ a' at m2
      rw [← m2,Submodule.mem_map_equiv,D₁.symm_apply_apply]
    unfold fixed fixed₂
    conv_rhs => rw [(u₀ v).surjective.forall]
    refine forall_congr' fun z => imp_congr (hJ _) ?_
    change ∀ v b, E (loc v b) = loc₂ v (u₀ v b) at h2
    change ∀ x y, D₁ (tr x y) = tr₂ (E x) (D₁ y) at h5
    change ∀ y, D₁ y ∈ N' ↔ y ∈ N at m1
    rw [← h2,← h5,← map_sub,m1]
  · intro b
    apply m4 (rad₁ b) (rad₂ b)
    intro x
    unfold rad₁ rad₂
    simp_rw [he]
    exact forall_congr' fun v => (weights v (x v) h b 1).1
  intro v
  obtain ⟨z1,z2,z3,z4,z5,z6⟩ := m10 v
  refine ⟨z1,z2,?_⟩
  intro s val
  let a₁ : H₁ v → X → Prop := fun x b => upperAt (deg w h) (deg w b) s x.val
  let a₂ : H₂ v → X → Prop := fun x b => upperAt (deg u h) (deg u b) s x.val
  have eq : a₁ = a₂ ∘ u₀ v := funext fun x => funext fun b => propext (weights v x h b s).2
  change sat v (K' v) a N X a₁ val ↔ _
  rw [eq]
  exact z6 X a₂ val
#print axioms allLevels
end LiuGlobalTransfer
