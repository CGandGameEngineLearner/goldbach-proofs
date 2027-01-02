import Conjectures.LanglandsBridgesLiu.Assembly.CentralTopology
namespace LiuGlobalTransfer
set_option autoImplicit false
set_option maxHeartbeats 75000000
set_option maxRecDepth 27000
set_option synthInstance.maxHeartbeats 300000
open CentralWeil
def CentralDegree : Prop := (by
  classical
  exact
∀ (p l n r:ℕ) [Fact p.Prime] [Fact l.Prime]
  (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
  [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
  [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι:k ≃+* ℂ),
  let I:=Fin n
  let J:=Fin r
  let X:=J→ ℤ
  let M:=fun R:Type=>Matrix I I R
  let pr:=fun a b:X=>∑ i,a i*b i
  let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i^x i
  let T:=fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ)=>
  Matrix.diagonal fun i=>(ev t (w i)).val
  let Z:=Bool×I×I
  let cd:=fun {R:Type} (a b:M R) (i:Z)=>
  if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
  let pin:=fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R)=>t≠0∧
  (∀ i j,t i j≠0→ m i - m j=a)∧
∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (cd x.val x.inv) f=0)→
  (MvPolynomial.eval₂ (Polynomial.C:R→+* Polynomial R)
  (fun i=>Polynomial.C (cd (1:M R) 1 i) +
  (Polynomial.X:Polynomial R)*Polynomial.C (cd t (-t) i)) f).coeff 1=0
  let md:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
  (w:I→ X) (D:Finset (X×X))=>
  let vn:=fun f:MvPolynomial Z R=>
∀ g∈G,MvPolynomial.eval (cd g.val g.inv) f=0
  let rt:=fun a:X=>a≠0∧∃ A,pin G w a A
  (∀ f h,vn (f*h)→ vn f∨vn h)∧
  (∀ g:(M R)ˣ,(∀ f,vn f→ MvPolynomial.eval (cd g.val g.inv) f=0)→ g∈G)∧
  (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥)∧
  (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i*w i j)∧
  (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t)∧
  (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→∃ t,g.val=T w t)∧
  (∀ a b:X,(a,b)∈D↔rt a∧pr a b=2∧
∃ g∈G,∀ t:(J→ Rˣ),g.val*T w t*g.inv=
  T w (fun i=>t i / ev t a^b i))
  let B:=AlgebraicClosure F
  let Γ:=B ≃ₐ[F] B
  let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
  let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
  let c:=fun x:B=>∃ d:ℕ,0 < d∧x^(p^d)=x
  let gm:={g:Γ | ∀ x,c x→ g x=x}
  let W:={g:Γ | ∃ d:ℕ,(∀ x,c x→ g x=x^(p^d)) ∨
  (∀ x,c x→ (g⁻¹) x=x^(p^d))}
∀ (S:Set (MvPolynomial Z ℤ)) (w u:I→ X) (D:Finset (X×X)) (h:X)
  (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ) (d:Γ→ G)
  (V:P→ ValuationSubring B) (σ τ:Γ→* Equiv.Perm I),
  let E:=fun v:P=>(V v).valuation.Completion
  let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
  let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
  let tw:=fun (a:G) (g:Γ) (x:M B)=>a.val.val*(Matrix.of fun i j=>
  g (x (σ g⁻¹ i) (σ g⁻¹ j)))*a.val.inv
  let sep:=fun x:M B=>∀ i j,IsSeparable F (x i j)
  let ds:=fun (e:Γ→ G) x=>sep x∧∀ g,tw (e g) g x=x
  let lc:=fun e v=>closure {a:M (E v) | ∃ b,ds e b∧∀ i j,a i j=inc v (b i j)}
  let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
  let C:=fun g=>σ g=1
  let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ)=>
∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (cd g.val g.inv) f=0
  let dg:=fun (a:X) i=>pr (w i) a
  let pos:=D.filter fun d=>0 < pr d.1 h
  let fix:=fun a=>∀ g i,dg a (σ g i)=dg a i
  let si:=fun d:X×X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
  p≠l→ 0 < n→ (∀ g,g∈G↔eqs g)→
  md B G w D→ md k L u (D.image Prod.swap)→
  (∀ d∈D,pr d.1 h≠0)→
  IsOpen (σ.ker:Set Γ)→ fix h→
  (∀ g:Γ,(C g↔τ g=1)∧
  (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j)∧
  (∀ x∈L,∃ y∈L,y.val=act g x.val)∧
  (∀ i j,pr (w (σ g i)) (u (τ g j))=pr (w i) (u j))∧
  ((∀ i,w (σ g i)=w i)→ C g))→
  (∀ d,si d→∀ t,pin L u d.2 t→∀ g,
  (∀ i,pr (w (σ g i)) d.2=pr (w i) d.2)→ act g t=t)→
  (∀ d,si d→∀ t,pin G w d.1 t→∀ g,
  (∀ i,pr d.1 (u (τ g i))=pr d.1 (u i))→∀ i j,t (σ g i) (σ g j)=t i j)→
  IsLocallyConstant d→
  (∀ g x,x∈G→ sep x.val→ sep (tw (d g) g x.val))→
  (∀ g h,∀ x∈G,tw (d (g*h)) (g*h) x.val=tw (d g) g (tw (d h) h x.val))→
  (∀ v,(V v).comap (algebraMap F B)=v.val)→
∀ (j:∀ v,(M (E v))ˣ) (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
  let qs:=fun v (a:(M (E v))ˣ)=>eqs a∧∀ x:(M (E v))ˣ,eqs x→
  (a.inv*x.val*a.val∈lc d v↔x.val∈lc (fun _=>1) v)
  (∀ v,eqs (j v)∧((∃ a,qs v a)→ qs v (j v)))→
  (∀ᶠ v in Filter.cofinite,∀ a b,(j v).val a b∈O v∧(j v).inv a b∈O v)→
  (∀ v g,g∈H v↔eqs g∧(j v).inv*g.val*(j v).val∈lc d v)→
  (∀ v,∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v)→
  let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
  let rat:=fun x:A=>∃ y,ds d y∧∀ v,
  (x v).val.val=(j v).val*(Matrix.of fun a b=>inc v (y a b))*(j v).inv
  ∀ U : Set P, Uᶜ.Finite → (∀ v∈U, qs v (j v) ∧ (∀ g∈(V v).inertiaSubgroup F,C g.val)) →
  ∀ z : P → J → kˣ,
  ∀ (ψ : A →* ℂˣ) (shift : P → J → kˣ),
    IsLocallyConstant ψ ∧ (∀ b, rat b → ψ b = 1) ∧
    (∀ a : A, (∀ v, a v ∈ K v) → ψ a = 1) ∧
    (∀ a : A, ∀ m : ℕ, 0 < m → a^m=1 → ψ a=1) ∧
    (∃ m : ℕ, let Λ := Multiplicative (Fin m → ℤ)
              ∃ (δ : A →* Λ) (χ : Λ →* ℂˣ), IsLocallyConstant δ ∧
                (∀ b, rat b → δ b = 1) ∧ (∀ b:A,(∀ v,b v∈K v) → δ b=1) ∧ ψ=χ.comp δ) ∧
    (∀ v:P, qs v (j v) → (∀ g∈(V v).inertiaSubgroup F,C g.val) →
  let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
  let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
  (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
  ∀ t, unif t →
  let upper:=fun (b:H v) (e:X)=>∀ i j,dg h i≤dg h j→
  b.val.val i j=if i=j then t^dg e i else 0
  let norm := fun (z:J → kˣ) (φ:H v → ℂ) =>
    ∀ b e,upper b e → ∀ a∈K v,φ (b*a)=(∏ i,ι (z i).val^e i) *
      (Real.sqrt (q v:ℝ):ℂ)^(-(∑ d∈pos,pr d.1 e))
  ∀ z φ, norm z φ → norm (shift v*z)
    (fun x => (ψ (RestrictedProduct.mulSingle K v x)).val * φ x)) →
  let inertia:=fun v:U=> {g:Γ | ∃ a∈(V v.val).inertiaSubgroup F,a.val=g}
  let fr:=fun v:U=> {g:Γ | ∃ a:(V v.val).decompositionSubgroup F,a.val=g∧
∀ x:V v.val,(V v.val).valuation ((a⁻¹).val x.val - x.val ^ q v.val) < 1}

  ∃ b : Γ → L,
  (∀ g∈W,∀ a∈W,(b (g*a)).val.val=(b g).val.val * act g (b a).val.val) ∧
  (∀ g∈W,∀ a:L,Commute (b g).val.val a.val.val) ∧
  (∀ i j,ContinuousOn (fun g => (b g).val.val i j) gm) ∧
  (∀ v,∀ g∈inertia v,b g=1) ∧
  ∀ v,∀ g∈fr v,∃ a:L,
    T u (z v.val) = a.val.val * ((b g).val.val * T u (shift v.val * z v.val)) * act g a.val.inv)

theorem untwistCentral (degree : CentralDegree) : UntwistWindows := by
  classical
  unfold UntwistWindows
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L d V σ τ E O inc tw sep desc loc act C eqs deg pos fix simple
    hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K qs hj jint hH hK A rat
    U fin good z ψ shift hψ win input
  obtain ⟨b,bc,center,ctb,ib,matchb⟩ := degree p l n r F k ι S w u D h G L d V σ τ
    hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K hj jint hH hK U fin good z ψ shift hψ
  obtain ⟨t₀,trace,tor,cont,itr,windows⟩ := input
  let perm := ETP.per k τ
  have m : ∀ m, ∀ y : Fin m → Γ, (∀ i, y i ∈ W) →
      ∃ A : Fin m → Matrix (Fin n) (Fin n) k,
        ∀ i j, Matrix.trace (A i * A j) = trace (y i * y j) := by
    intro m y hy
    obtain ⟨x,hx,_⟩ := windows m y hy
    refine ⟨fun i => (x i).val.val * perm (y i),?_⟩
    intro i j
    simpa only [perm,ETP.per,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      using hx [i,j] (by simp)
  obtain ⟨B₁,fd,coeff₀⟩ := Trace.finite p l n F k trace cont m

  have hjw := coherentWindows
  unfold TraceCoherence at hjw
  have hr := reconstructBounded
  unfold BoundedReconstruction at hr
  let ram := fun v : U => {g : Γ | ∃ a ∈ (V v.val).inertiaSubgroup F, a.val = g}
  let frob := fun v : U => {g : Γ | ∃ a : (V v.val).decompositionSubgroup F, a.val = g ∧
    ∀ x:V v.val,(V v.val).valuation ((a⁻¹).val x.val - x.val ^ q v.val) < 1}
  obtain ⟨W₀,hw⟩ := AC.weilGroup p F
  have ew : ∀ g : Γ, g ∈ W₀ ↔ g ∈ W := fun g => Set.ext_iff.mp hw g
  have gw : geom ⊆ (W₀ : Set Γ) := by
    intro g hg
    exact (ew g).mpr ⟨0,Or.inl (fun x hx => by simpa using hg x hx)⟩
  have opt : IsOpen (τ.ker : Set Γ) := by
    have e : τ.ker = σ.ker := by ext g; exact (equiv g).1.symm
    rw [e]
    exact op
  have frobW (v:P) (g:(V v).decompositionSubgroup F)
      (hg:∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1) : g.val ∈ W := by
    have hmem (x : B) : g.val x ∈ V v ↔ x ∈ V v := by
      constructor
      · intro hx
        have hh : (g⁻¹).val (g.val x) ∈ V v := (g⁻¹ • (⟨_,hx⟩ : V v)).property
        simpa using hh
      · intro hx
        exact (g • (⟨x,hx⟩ : V v)).property
    obtain ⟨m,_,_,degm⟩ := (DG.cheb (ZMod p) F).2.2 v g.val
      ⟨V v,hv v,hmem,by
        intro x hx
        have hh := hg ⟨_,(hmem x).mpr hx⟩
        change (V v).valuation ((g⁻¹).val (g.val x) - (g.val x)^q v) < 1 at hh
        rw [← neg_sub,Valuation.map_neg] at hh
        simpa [q] using hh⟩
    rw [Nat.card_eq_fintype_card,ZMod.card] at degm
    refine ⟨m,Or.inr ?_⟩
    intro x hx
    have e := congrArg (fun y => g.val.symm y) (degm x hx)
    change g.val.symm x = x ^ (p ^ m)
    simpa using e.symm
  have goodW (v : U) : frob v ⊆ (W₀ : Set Γ) ∧ ram v ⊆ (W₀ : Set Γ) ∧
      ram v ⊆ (τ.ker : Set Γ) := by
    refine ⟨?_,?_,?_⟩
    · rintro _ ⟨a,rfl,h⟩
      exact (ew _).mpr (frobW _ a h)
    · rintro _ ⟨a,ha,rfl⟩
      exact gw (WP.inertiaGeom p F _ ⟨a,ha⟩)
    · rintro _ ⟨a,ha,rfl⟩
      exact (equiv _).1.mp ((good v.val v.property).2 a ha)
  obtain ⟨eigen,cons,mul,reindex,words,sat⟩ :=
    hjw Γ U l n r k L τ W₀ geom ram frob u (fun v => shift v.val * z v.val) t₀ trace B₁ hn
      (by simpa only [Subtype.forall] using lm.1)
      (by simpa only [Subtype.forall] using lm.2.1)
      lm.2.2.1 (by
        intro g x
        obtain ⟨y,hy,h⟩ := (equiv g).2.2.1 x.val x.property
        exact ⟨⟨y,hy⟩,h⟩) opt gw goodW tor fd
      (fun g hg => coeff₀ g ((ew _).mp hg)) (fun g hg => cont g ((ew _).mp hg))
      (fun v g hg a ha => itr v g hg a ((ew _).mp ha))
      (fun m y hy => windows m y (fun i => (ew _).mp (hy i)))
  obtain ⟨ρ,cy,ct,⟨B₂,fd₂,coeff⟩,_,evalE,inert,localJ,ss⟩ :=
    hr Γ U l n r k L τ W₀ geom ram frob u (fun v => shift v.val * z v.val) t₀ trace B₁ hn
      (by simpa only [Subtype.forall] using lm.1)
      (by simpa only [Subtype.forall] using lm.2.1)
      lm.2.2.1 (by
        intro g x
        obtain ⟨y,hy,h⟩ := (equiv g).2.2.1 x.val x.property
        exact ⟨⟨y,hy⟩,h⟩) opt gw goodW tor fd
      (fun g hg => coeff₀ g ((ew _).mp hg)) (fun g hg => cont g ((ew _).mp hg))
      (fun v g hg a ha => itr v g hg a ((ew _).mp ha)) eigen
      cons mul reindex words sat

  let θ := fun g => b g * ρ g
  have cc : CentralWeil.cy τ W₀ θ := correct τ cy
    (fun g hg a ha => bc g ((ew _).mp hg) a ((ew _).mp ha))
    (fun g hg => center g ((ew _).mp hg))
  have ctθ : ∀ i j,ContinuousOn (fun g => (θ g).val.val i j) geom := by
    intro i j
    change ContinuousOn (fun g => ((b g).val.val * (ρ g).val.val) i j) geom
    simp only [Matrix.mul_apply]
    fun_prop
  choose t ht using fun v : U => show ∃ x:L,x.val.val=T u (z v.val) from by
    obtain ⟨x,hx,h⟩ := lm.2.2.2.2.1 (z v.val)
    exact ⟨⟨x,hx⟩,h⟩
  refine ⟨t,fun g => Matrix.trace ((θ g).val.val * perm g),ht,?_,?_,?_⟩
  · exact fun a ha => traceCont τ cc gw opt ctθ a ((ew _).mpr ha)
  · intro v g hg a ha
    exact inertTrace τ cc ((goodW v).2.1 hg) ((goodW v).2.2 hg)
      (by unfold θ; rw [ib v g hg,inert v g hg,mul_one]) a ((ew _).mpr ha)
  intro m y hy
  refine ⟨θ ∘ y,fun w _ => congrArg Matrix.trace (CentralWeil.words τ cc y
      (fun i => (ew _).mpr (hy i)) w),?_⟩
  intro i v hv' f hf
  have test := translate τ (y i) (b (y i)) (center _ (hy i)) f hf
  let F₁ := fun x : Fin 1 → L => f (fun j => b (y i) * x j)
  have e := evalE 1 (fun _ => y i) ⟨by omega,fun _ => (ew _).mpr (hy i)⟩ (by decide) F₁ test
  have h := sat v (y i) hv' F₁ test
  refine e.symm.trans (h.trans ?_)
  obtain ⟨a,ea⟩ := matchb v (y i) hv'
  symm
  apply hf.2 a
  intro j
  change (t v).val.val = a.val.val * ((b (y i)).val.val * (t₀ v).val.val) * _
  rw [ht,tor]
  exact ea
#print axioms untwistCentral
end LiuGlobalTransfer
