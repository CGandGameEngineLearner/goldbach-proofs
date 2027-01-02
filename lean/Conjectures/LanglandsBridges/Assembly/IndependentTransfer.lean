import Conjectures.LanglandsBridges.Assembly.IntegralTransfer
import Conjectures.LanglandsBridges.Assembly.IndependentPackets
namespace LiuGlobalTransfer
set_option maxHeartbeats 7000000
set_option maxRecDepth 7000
theorem parameterFromLocalPackets (hs : LocalPackets) (hi : Interpolation)
    (hr : CompleteReduction) : ParameterAtCharts := by
  classical
  unfold ParameterAtCharts
  unfold Interpolation at hi
  have hc : CompactGluing := Conjectures.LanglandsBridges.V4FiniteFrobeniusCompactGluing
  unfold CompactGluing at hc
  unfold CompleteReduction at hr
  have hpkt := hs
  unfold LocalPackets at hpkt
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L d V σ τ E O inc tw sep desc loc act C eqs deg pos fix simple
    hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K qs hj jint hH hK good top
    A rat tr span f N U sub ne inv left smooth adm
  obtain ⟨fin,z,packets⟩ := hpkt p l n r F k ι S w u D h G L d V σ τ
    hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K hj jint hH hK good top
    f N sub ne inv left smooth adm
  obtain ⟨B₁,Y,D₁,O₁,fd,compact,witness,modulus,finite⟩ :=
    hi p l n r F k ι S w u D h G L d V σ τ
      hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K hj jint hH hK
      f N sub ne inv left smooth adm fin z (fun v hv => (packets v hv).2)
  let ram := fun v : U => {g : Γ | ∃ a ∈ (V v.val).inertiaSubgroup F, a.val = g}
  let frob := fun v : U => {g : Γ | ∃ a : (V v.val).decompositionSubgroup F, a.val = g ∧
    ∀ x:V v.val,(V v.val).valuation ((a⁻¹).val x.val - x.val ^ q v.val) < 1}
  obtain ⟨ρ₀,bounded,cc,cont,coef,_,inert,localJ⟩ :=
    (hc Γ U l n r k B₁ L τ W geom ram frob u (fun v _ => z v.val) Y
      (fun v => D₁ v.val) (fun x _ _ => O₁ x) fd
      (fun g => ⟨compact g,by obtain ⟨a,hb,_⟩ := finite ∅; exact ⟨_,hb g⟩⟩)
      (fun v g _ => witness v.val g)
      (fun x hx _ _ e he => mem_nhdsWithin_of_mem_nhds (modulus x hx e he))
      (by
        intro R
        obtain ⟨ρ,bb,co,cy,md,pl⟩ := finite R
        refine ⟨ρ,bb,fun g hg a ha => cy g hg.1 a ha.1 hg.2 ha.2,
          fun g hg => co g hg.1,
          fun x hx i j e he y hy hy' => md x hx.1 y hy.1 hx.2 hy.2 e he hy' i j,?_,?_⟩
        · rintro v g hg ⟨a,ha,rfl⟩
          exact (pl v.val v.property).1 a ha hg
        · rintro v g hg ⟨a,rfl,ha⟩
          exact (pl v.val v.property).2 a hg ha)).2
  obtain ⟨W₀,hw⟩ := AC.weilGroup p F
  have ew : ∀ g : Γ, g ∈ W₀ ↔ g ∈ W := fun g => Set.ext_iff.mp hw g
  have gw : geom ⊆ (W₀ : Set Γ) := by
    intro g hg
    exact (ew g).mpr ⟨0,Or.inl (fun x hx => by simpa using hg x hx)⟩
  have opt : IsOpen (τ.ker : Set Γ) := by
    have e : τ.ker = σ.ker := by ext g; exact (equiv g).1.symm
    rw [e]
    exact op
  obtain ⟨ρ,cy,ct,⟨B₂,fd₂,coeff⟩,ss,ker,cls⟩ :=
    hr l n k Γ W₀ geom L τ ρ₀ hn gw opt lm.1 lm.2.1 lm.2.2.1
      (fun g => (equiv g).2.2.1)
      (fun g hg a ha => cc g ((ew g).mp hg) a ((ew a).mp ha)) cont
      ⟨B₁,fd,fun g hg => coef g ((ew g).mp hg)⟩
  refine ⟨fin,ρ,?_⟩
  intro stable
  refine ⟨fun g hg a ha => cy g ((ew g).mpr hg) a ((ew a).mpr ha),ct,
    ⟨B₂,fd₂,fun g hg => coeff g ((ew g).mpr hg)⟩,?_,?_,?_⟩
  · intro X sx
    obtain ⟨X',sx',cp⟩ := ss X (fun g hg he => sx g ((ew g).mp hg) ((equiv g).1.mpr he))
    exact ⟨X',fun g hg he => sx' g ((ew g).mpr hg) ((equiv g).1.mp he),cp⟩
  · intro v hv' a ha
    have ha' := WP.inertiaGeom p F (V v) ⟨a,ha⟩
    exact (ker a.val (gw ha') ((equiv a.val).1.mp (hv'.2.1 a ha))).1
      (inert ⟨v,hv'⟩ a.val ⟨a,ha,rfl⟩)
  intro v hv' fr base unif
  obtain ⟨existsFr,existsT,ps⟩ := packets v hv'
  refine ⟨existsFr,existsT,?_⟩
  intro g hg
  have gmemb : g.val ∈ W := by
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
  refine ⟨gmemb,?_⟩
  intro t ht upper
  obtain ⟨iwa,φ,norm,eig⟩ := ps t ht
  obtain ⟨a,b,_,jordan⟩ := localJ ⟨v,hv'⟩ g.val ⟨g,rfl,hg⟩
  exact ⟨iwa,z v,φ,((cls g.val ((ew _).mpr gmemb)).2.2
    (fun i => (ev (z v) (u i)).val)).2.mp ⟨a,b,jordan⟩,norm,eig⟩

theorem chartsFromLocalPackets (hs : LocalPackets) : OrbitCharts := by
  classical
  unfold OrbitCharts
  have hc : ChartChange := Conjectures.LanglandsBridges.V4InnerChartChangeOverCompletions
  unfold ChartChange at hc
  have hpkt := hs
  unfold LocalPackets at hpkt
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L d V σ τ E O inc tw sep desc loc act C eqs deg pos fix simple
    hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K qs hj jint hH hK good top
    A rat tr span f N U sub ne inv left smooth adm fixed orbit eligible allGood
  have fin := (hpkt p l n r F k ι S w u D h G L d V σ τ
    hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K hj jint hH hK good top
    f N sub ne inv left smooth adm).1
  let emb (v:P) : B →+* E v :=
    UniformSpace.Completion.coeRingHom.comp (WithVal.equiv (V v).valuation).symm.toRingHom
  have idOrbit (v:P) : orbit v (K v) := by
    obtain ⟨Q,_,he⟩ := (hc n B (E v) (emb v) S G eq).1
    refine ⟨1,(he 1).mp Q.one_mem,fun x => by simp,fun x => ?_⟩
    simp only [one_mul,inv_one,mul_one]
    exact ⟨fun hx => ⟨x,hx,rfl⟩,by
      rintro ⟨y,hy,ey⟩
      exact (show y=x from Subtype.ext ey) ▸ hy⟩
  have incl : U ⊆ allGood := fun v hv =>
    ⟨⟨hv.1,hv.2.1⟩,K v,idOrbit v,hv.2.2⟩
  refine ⟨incl,fin.subset (Set.compl_subset_compl.mpr incl),?_⟩
  have sel (v:P) : ∃ Q, orbit v Q ∧ (v∈allGood ↔ eligible v ∧ fixed v Q) ∧
      (v∈U ∨ v∉allGood → Q=K v) := by
    by_cases huv : v∈U
    · exact ⟨K v,idOrbit v,⟨fun _ => ⟨⟨huv.1,huv.2.1⟩,huv.2.2⟩, fun _ => incl huv⟩,fun _ => rfl⟩
    by_cases hv : v∈allGood
    · obtain ⟨Q,ho,fixQ⟩ := hv.2
      exact ⟨Q,ho,⟨fun _ => ⟨hv.1,fixQ⟩,fun _ => hv⟩,fun h => (h.elim huv (fun hn => hn hv)).elim⟩
    exact ⟨K v,idOrbit v,⟨fun h => (hv h).elim,fun h => ⟨h.1,K v,idOrbit v,h.2⟩⟩,fun _ => rfl⟩
  choose Q hQ matchQ std using sel
  have locChange (v:P) := (hc n B (E v) (emb v) S G eq).2 (loc d v) (loc (fun _=>1) v)
    (j v) (H v) (K v) (Q v) (hj v).1 (hH v) (hQ v)
  choose a e ch ident eqj qs' mem val mK rat' dc' compact openQ using locChange
  have eventually : ∀ᶠ v in Filter.cofinite, v ∈ U := fin
  refine ⟨Q,a,e,?_⟩
  intro j'
  refine ⟨hQ,matchQ,fun v hv => ⟨std v hv,ident v (std v hv)⟩,
    eventually.mono (fun v hv => (ident v (std v (.inl hv))).2),
    fun v => ⟨eqj v,fun ex => (qs' v).mpr ((hj v).2 ex)⟩,?_,mem,qs',?_,val,mK,?_,rat'⟩
  · filter_upwards [eventually,jint] with v hv h
    simpa only [j',(ident v (std v (.inl hv))).1,one_mul] using h
  · exact good.mono fun v h => ⟨(qs' v).mpr h.1,h.2⟩
  · exact fun v => ⟨(openQ v).mpr (top v).1,(compact v).mpr (top v).2⟩

theorem transferFromLocalPackets (hs : LocalPackets) (hi : Interpolation)
    (hr : CompleteReduction) (hd : FiniteDetection) :
  (by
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
    let pair:=fun a b:X=>∑ i,a i * b i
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
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
    let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
    let c:=fun x:B=>∃ d:ℕ,0 < d∧x ^ (p ^ d)=x
    let geom:={g:Γ | ∀ x,c x→ g x=x}
    let W:={g:Γ | ∃ d:ℕ,(∀ x,c x→ g x=x ^ (p ^ d)) ∨
      (∀ x,c x→ (g⁻¹) x=x ^ (p ^ d))}
    ∀ (S:Set (MvPolynomial Z ℤ)) (w u:I→ X) (D:Finset (X × X)) (h:X)
      (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ) (d:Γ→ G)
      (V:P→ ValuationSubring B) (σ τ:Γ →* Equiv.Perm I),
    let E:=fun v:P=>(V v).valuation.Completion
    let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
    let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
    let tw:=fun (a:G) (g:Γ) (x:M B)=>a.val.val * (Matrix.of fun i j =>
      g (x (σ g⁻¹ i) (σ g⁻¹ j))) * a.val.inv
    let sep:=fun x:M B=>∀ i j,IsSeparable F (x i j)
    let desc:=fun (e:Γ→ G) x=>sep x∧∀ g,tw (e g) g x=x
    let loc:=fun e v=>closure {a:M (E v) | ∃ b,desc e b∧∀ i j,a i j=inc v (b i j)}
    let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
    let C:=fun g=>σ g=1
    let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg:=fun (a:X) i=>pair (w i) a
    let pos:=D.filter fun d=>0 < pair d.1 h
    let fix:=fun a=>∀ g i,deg a (σ g i)=deg a i
    let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    p≠l→ 0 < n→ (∀ g,g∈G↔eqs g) →
    model B G w D→ model k L u (D.image Prod.swap) →
    (∀ d∈D,pair d.1 h≠0) →
    IsOpen (σ.ker:Set Γ)→ fix h →
    (∀ g:Γ,(C g↔τ g=1) ∧
      (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L,∃ y∈L,y.val=act g x.val) ∧
      (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i,w (σ g i)=w i)→ C g)) →
    (∀ d,simple d→ ∀ t,pin L u d.2 t→ ∀ g,
      (∀ i,pair (w (σ g i)) d.2=pair (w i) d.2)→ act g t=t) →
    (∀ d,simple d→ ∀ t,pin G w d.1 t→ ∀ g,
      (∀ i,pair d.1 (u (τ g i))=pair d.1 (u i))→ ∀ i j,t (σ g i) (σ g j)=t i j) →
    IsLocallyConstant d →
    (∀ g x,x∈G→ sep x.val→ sep (tw (d g) g x.val)) →
    (∀ g h,∀ x∈G,tw (d (g*h)) (g*h) x.val=tw (d g) g (tw (d h) h x.val)) →
    (∀ v,(V v).comap (algebraMap F B)=v.val) →
    ∀ (j:∀ v,(M (E v))ˣ) (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let qs:=fun v (a:(M (E v))ˣ)=>eqs a∧∀ x:(M (E v))ˣ,eqs x →
      (a.inv*x.val*a.val∈loc d v↔x.val∈loc (fun _=>1) v)
    (∀ v,eqs (j v)∧((∃ a,qs v a)→ qs v (j v))) →
    (∀ᶠ v in Filter.cofinite,∀ a b,(j v).val a b∈O v∧(j v).inv a b∈O v) →
    (∀ v g,g∈H v↔eqs g∧(j v).inv*g.val*(j v).val∈loc d v) →
    (∀ v,∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v) →
    (∀ᶠ v in Filter.cofinite, qs v (j v) ∧ ∀ g∈(V v).inertiaSubgroup F,C g.val) →
    (∀ v,IsOpen (K v:Set (H v)) ∧ IsCompact (K v:Set (H v))) →
    let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
    let rat:=fun x:A=>∃ y,desc d y∧∀ v,
      (x v).val.val=(j v).val*(Matrix.of fun a b=>inc v (y a b))*(j v).inv
    let tr:=fun (a:A) (f:A→ ℂ) (x:A)=>f (x*a)
    let span:=fun f=>Submodule.span ℂ (Set.range fun a=>tr a f)
    ∀ (f:A→ ℂ) (N:Submodule ℂ (A→ ℂ)),
    let U:={v:P | qs v (j v)∧(∀ g∈(V v).inertiaSubgroup F,C g.val) ∧
      ∃ z∈span f,z∉N∧∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N}
    N ≤ span f→ f∉N→ (∀ g∈N,∀ a,tr a g∈N)→ (∀ b,rat b→ ∀ x,f (b*x)=f x) →
      (∀ g∈span f,IsLocallyConstant (fun a=>tr a g)∧(g∉N→ span g ⊔ N=span f)) →
      (∀ J:Subgroup A,IsOpen (J:Set A)→ ∃ Y:Submodule ℂ (A→ ℂ),
        FiniteDimensional ℂ Y∧∀ g∈span f,(∀ j∈J,tr j g=g)→ g∈Y) →
    let fixed:=fun v (J:Subgroup (H v))=>
      ∃ y∈span f,y∉N∧∀ b∈J,tr (RestrictedProduct.mulSingle K v b) y-y∈N
    let orbit:=fun v (J:Subgroup (H v))=>
      ∃ a:(M (E v))ˣ,eqs a ∧ (∀ x,x∈H v ↔ a*x*a⁻¹∈H v) ∧
      ∀ x:H v,x∈J ↔ a*x.val*a⁻¹∈(K v).map (H v).subtype
    let eligible:=fun v=>qs v (j v)∧∀ g∈(V v).inertiaSubgroup F,C g.val
    let allGood:={v:P | eligible v ∧ ∃ J,orbit v J ∧ fixed v J}
    U ⊆ allGood ∧
    ∃ (Q:∀ v,Subgroup (H v)) (a:∀ v,(M (E v))ˣ) (move:∀ v,H v ≃ₜ* H v),
    (∀ v, orbit v (Q v)) ∧
    (∀ v,v∈allGood ↔ eligible v ∧ fixed v (Q v)) ∧
    (∀ v,v∈U ∨ v∉allGood → Q v=K v ∧ a v=1 ∧ ∀ x,move v x=x) ∧
    (∀ v x,(move v x).val=a v*x.val*(a v)⁻¹) ∧
    (∀ v x,x∈Q v ↔ move v x∈K v) ∧
    (∀ v,IsOpen (Q v:Set (H v)) ∧ IsCompact (Q v:Set (H v))) ∧
    let Source := fun ρ : Γ → L =>
      let stable:=fun Y:Submodule k (I→ k) =>
        ∀ g∈W,C g→ ∀ x∈Y,(ρ g).val.val.mulVec x∈Y
      (∀ g∈W,∀ a∈W,(ρ (g*a)).val.val=(ρ g).val.val * act g (ρ a).val.val) ∧
      (∀ i j,ContinuousOn (fun g=>(ρ g).val.val i j) geom) ∧
      (∃ A:Subalgebra (Padic l) k,FiniteDimensional (Padic l) A ∧
        ∀ g∈W,∀ i j,(ρ g).val.val i j∈A) ∧
      (∀ Y,stable Y→ ∃ Y',stable Y'∧IsCompl Y Y') ∧
      (∀ v∈allGood,∀ g∈(V v).inertiaSubgroup F,ρ g.val=1) ∧
        ∀ v∈allGood,
          let fr:=fun g:(V v).decompositionSubgroup F =>
            ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
          let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
          let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
            (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
          (∃ g,fr g)∧(∃ t,unif t)∧∀ g,fr g→ g.val∈W∧∀ t,unif t →
          let upper:=fun (b:H v) (e:X)=>∀ i j,deg h i ≤ deg h j →
            (move v b).val.val i j=if i=j then t ^ deg e i else 0
          (∀ x:H v,∃ b e,upper b e∧∃ a∈Q v,x=b*a) ∧
          ∃ (z:J→ kˣ) (φ:H v→ ℂ),
            (∃ a b:L,let s:=a.val.val * T u z * act g.val a.val.inv
              (b.val.val-1)^n=0∧b.val.val*s=s*act g.val b.val.val∧(ρ g.val).val.val=b.val.val*s) ∧
            (∀ b e,upper b e →
              ∀ a∈Q v,φ (b*a)=(∏ i,ι (z i).val ^ e i) *
                (Real.sqrt (q v:ℝ):ℂ) ^ (-(∑ d∈pos,pair d.1 e))) ∧
            ∀ b:H v,
              let reps:=fun R:Finset (H v) =>
                (∀ a∈R,a∈DoubleCoset.doubleCoset b (Q v) (Q v)) ∧
                ∀ a:H v,a∈DoubleCoset.doubleCoset b (Q v) (Q v) →
                  ∃! y:↥R,y.val⁻¹ * a∈Q v
              (∃ R,reps R)∧∀ R,reps R →
                ∀ z∈span f,(∀ b∈Q v,tr (RestrictedProduct.mulSingle K v b) z-z∈N) →
                (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) z) - (∑ y∈R,φ y) • z∈N
    allGoodᶜ.Finite ∧ ∃ ρ : Γ → L, Source ρ ∧
    let orig := allGood
    let G := L
    let σ := τ
    let M := Matrix I I k
    let D := Γ →* Equiv.Perm I
    let act := fun (d : D) (g : Γ) (x : M) =>
      Matrix.of fun i j => x (d g⁻¹ i) (d g⁻¹ j)
    let coord := fun (x : Mˣ) (i : Bool × I × I) =>
      if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
    let _closed := fun (H : Subgroup Mˣ) =>
      ∀ x : Mˣ, (∀ f : MvPolynomial (Bool × I × I) k,
        (∀ y ∈ H, MvPolynomial.eval (coord y) f = 0) →
          MvPolynomial.eval (coord x) f = 0) → x ∈ H
    let _action := fun (H : Subgroup Mˣ) (d : D) =>
      IsOpen (d.ker : Set Γ) ∧ ∀ g : Γ, ∀ x ∈ H, ∃ y ∈ H, y.val = act d g x.val
    let ss := fun x : M => ∃ b : Mˣ, ∀ i j, i ≠ j → (b.val * x * b.inv) i j = 0
    let twistSS := fun (d : D) (g : Γ) (x : M) =>
      ∃ m : ℕ, 0 < m ∧ d (g^m) = 1 ∧
        ss (((List.range m).map fun i => act d (g^i) x).prod)
    let cocycle := fun (H : Subgroup Mˣ) (d : D) (r : Γ → H) =>
      ∀ g ∈ W, ∀ h ∈ W, (r (g*h)).val.val = (r g).val.val * act d g (r h).val.val
    let jordan := fun (H : Subgroup Mˣ) (d : D) (g : Γ) (x u s : H) =>
      (u.val.val - 1)^n = 0 ∧ twistSS d g s.val.val ∧
      u.val.val * s.val.val = s.val.val * act d g u.val.val ∧ x = u*s
    ∀ (H : Subgroup Mˣ) (τ : D) (f : G →* H) (a : Γ → H),
    let base := {v : P | ∀ g ∈ (V v).inertiaSubgroup F, τ g.val = 1}
    let origGood := {v ∈ orig ∩ base | ∀ g ∈ (V v).inertiaSubgroup F, a g.val = 1}
    let ψ := fun g => f (ρ g) * a g
    (∀ i j, ∃ b : MvPolynomial (Bool × I × I) k,
      ∀ x : G, (f x).val.val i j = MvPolynomial.eval (coord x.val) b) →
    cocycle H τ a →
    (∀ i j, ContinuousOn (fun g => ι ((a g).val.val i j)) geom) →
    (∀ g ∈ W, twistSS τ g (a g).val.val) →
    (∀ g ∈ W, ∀ x y : G, y.val.val = act σ g x.val.val →
      (f y).val.val * (a g).val.val = (a g).val.val * act τ g (f x).val.val) →
    let matched : Prop :=
      origGoodᶜ.Finite ∧
      (∀ g ∈ W, ∀ u s, jordan G σ g (ρ g) u s →
        jordan H τ g (ψ g) (f u) (f s * a g)) ∧

      (∀ g ∈ W, ∀ (b : G) (z : I → kˣ) (u : G) (c : H) (t : I → kˣ) (v : H),
        let x := b.val.val * Matrix.diagonal (fun i => (z i).val) * act σ g b.val.inv
        let y := c.val.val * Matrix.diagonal (fun i => (t i).val) * act τ g c.val.inv
        (u.val.val - 1)^n = 0 → u.val.val*x = x*act σ g u.val.val →
        (ρ g).val.val = u.val.val*x →
        (v.val.val - 1)^n = 0 → v.val.val*y = y*act τ g v.val.val →
        (ψ g).val.val = v.val.val*y →
        ∃ s : G, s.val.val = x ∧ (f s * a g).val.val = y)
    ∀ r : ℕ,
    let J := Fin r
    let X := J → ℤ
    let M := fun R: Type => Matrix I I R
    let pair := fun a b: X => ∑ i, a i * b i
    let ev := fun {R: Type} [Field R] (t: J → Rˣ) (x: X) => ∏ i, t i ^ x i
    let torus := fun {R: Type} [Field R] (w: I → X) (t: J → Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R: Type} (a b: M R) (i: Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R: Type} [Field R] (H: Subgroup (M R)ˣ) (m: I → X) a (t: M R) => t ≠ 0 ∧
      (∀ i j, t i j ≠ 0 → m i - m j=a) ∧
      ∀ f: MvPolynomial Z R, (∀ x∈H, MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C: R →+* Polynomial R)
          (fun i => Polynomial.C (coord (1: M R) 1 i) +
          (Polynomial.X: Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R: Type) [Field R] (G: Subgroup (M R)ˣ)
        (w: I → X) (D: Finset (X × X)) =>
      let van := fun f: MvPolynomial Z R =>
        ∀ g∈G, MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a: X => a ≠ 0 ∧ ∃ A, pin G w a A
      (∀ f h, van (f*h) → van f ∨ van h) ∧
      (∀ g: (M R)ˣ, (∀ f, van f → MvPolynomial.eval (coord g.val g.inv) f=0) → g∈G) ∧
      (∀ N: Subgroup G, N.Normal → (∀ g∈N, (g.val.val-1)^n=0) → N=⊥) ∧
      (∀ a: X, ∃ e: I → ℤ, ∀ j, a j=∑ i, e i * w i j) ∧
      (∀ t: (J → Rˣ), ∃ g∈G, g.val=torus w t) ∧
      (∀ g∈G, (∀ t: (J → Rˣ), Commute g.val (torus w t)) → ∃ t, g.val=torus w t) ∧
      (∀ a b: X, (a,b)∈D ↔ root a ∧ pair a b=2 ∧
        ∃ g∈G, ∀ t: (J → Rˣ), g.val * torus w t * g.inv =
          torus w (fun i => t i / ev t a ^ b i))
    let q := fun v: P => Nat.card (IsLocalRing.ResidueField v.val)
    let L := H
    ∀ (S: Set (MvPolynomial Z ℤ)) (w u: I → X) (D: Finset (X × X)) (h: X)
      (G: Subgroup (M B)ˣ)
      (σ: Γ →* Equiv.Perm I),
    let ρ := ψ
    let E := fun v: P => (V v).valuation.Completion
    let O := fun v: P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x: B) => (↑(WithVal.toVal (V v).valuation x): E v)
    let desc := fun a: M B => (∀ i j, IsSeparable F (a i j)) ∧ ∀ g: Γ, ∀ i j, a (σ g i) (σ g j)=g (a i j)
    let loc := fun v => closure {a: M (E v) | ∃ b, desc b ∧ ∀ i j, a i j=inc v (b i j)}
    let act := fun (g: Γ) (a: M k) => Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
    let C := fun g => σ g=1
    let eqs := fun {R: Type} [Field R] (g: (M R)ˣ) =>
      ∀ f∈S, MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let U := {v: P | ∀ g∈(V v).inertiaSubgroup F, C g.val ∧ ρ g.val=1}
    let deg := fun (a: X) i => pair (w i) a
    let pos := D.filter fun d => 0 < pair d.1 h
    let fix := fun a => ∀ g i, deg a (σ g i)=deg a i
    let simple := fun d: X × X => d∈pos ∧ ∀ a∈pos, ∀ b∈pos, d.1 ≠ a.1 + b.1
    (∀ g, g∈G ↔ eqs g) →
    model B G w D → model k L u (D.image Prod.swap) →
    (∀ d∈D, pair d.1 h ≠ 0) →
    IsOpen (σ.ker: Set Γ) → fix h →
    (∀ g: Γ, (C g ↔ τ g=1) ∧
      (∀ x∈G, ∃ y∈G, ∀ i j, y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L, ∃ y∈L, y.val=act g x.val) ∧
      (∀ i j, pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i, w (σ g i)=w i) → C g)) →
    (∀ d, simple d → ∀ t, pin L u d.2 t → ∀ g,
      (∀ i, pair (w (σ g i)) d.2=pair (w i) d.2) → act g t=t) →
    (∀ d, simple d → ∀ t, pin G w d.1 t → ∀ g,
      (∀ i, pair d.1 (u (τ g i))=pair d.1 (u i)) → ∀ i j, t (σ g i) (σ g j)=t i j) →
    let elliptic := ∃ R: Finset L, ∀ b: L,
      (∀ g∈W, b.val.val * (ρ g).val.val=(ρ g).val.val * act g b.val.val) →
      ∃ a∈R, b*a⁻¹∈Subgroup.center L ∧ ∀ g, act g (b*a⁻¹).val.val=(b*a⁻¹).val.val
    matched ∧ origGood ⊆ U ∧ Uᶜ.Finite ∧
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
        R.Nonempty ∧ (∀ y∈R, rad b y) ∧ ∀ z, rad b z → (∑ y∈R, f (y*z*x))=0)) ∧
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
          (∃ a b: L, let s := a.val.val * torus u z * act g.val a.val.inv
            (b.val.val-1)^n=0 ∧ b.val.val*s=s*act g.val b.val.val ∧ (ρ g.val).val.val=b.val.val*s) ∧
          (∀ b e, upper b e →
            ∀ a∈K v, φ (b*a)=(∏ i, ι (z i).val ^ e i) *
              (Real.sqrt (q v: ℝ): ℂ) ^ (-(∑ d∈pos, pair d.1 e))) ∧
          ∀ b: H v,
            let reps := fun R: Finset (H v) =>
              (∀ a∈R, a∈DoubleCoset.doubleCoset b (K v) (K v)) ∧
              ∀ a: H v, a∈DoubleCoset.doubleCoset b (K v) (K v) →
                ∃! y: ↥R, y.val⁻¹ * a∈K v
            (∃ R, reps R) ∧ ∀ R, reps R →
              (∑ y∈R, tr (RestrictedProduct.mulSingle K v y) f) - (∑ y∈R, φ y) • f∈N) := by
  classical
  have ht : CoordinateTransport := Conjectures.LanglandsBridges.V4HyperspecialCoordinateTransport
  unfold CoordinateTransport at ht
  have select := chartsFromLocalPackets hs
  unfold OrbitCharts at select
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L d V σ τ E O inc tw sep desc loc act C eqs deg pos fix simple
    hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K qs hj jint hH hK good top
    A rat tr span f N U sub ne inv left smooth adm fixed orbit eligible allGood
  obtain ⟨incl,fin,Q,a,move,horb,hgood,idstd,ae,jprop,jinteg,mem,qseq,cog,val,km,kt,diagonal⟩ :=
    select p l n r F k ι S w u D h G L d V σ τ
      hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K hj jint hH hK good top
      f N sub ne inv left smooth adm
  refine ⟨incl,Q,a,move,horb,hgood,idstd,val,km,kt,?_⟩
  intro Source
  let j' := fun v => a v*j v
  let rat' := fun x:A=>∃ y,desc d y∧∀ v,
    (x v).val.val=(j' v).val*(Matrix.of fun i b=>inc v (y i b))*(j' v).inv
  obtain ⟨α,β,applyα,_,_,_,_,_,transport⟩ :=
    ht P (fun v => ↥(H v)) K Q move ae km
  have rational (x:A) : rat x ↔ rat' (α x) := by
    apply exists_congr
    intro y
    refine and_congr_right fun _ => forall_congr' fun v => ?_
    rw [applyα]
    exact (diagonal v (x v) _).symm
  let f' := β f
  let N' := N.map β.toLinearMap
  obtain ⟨_,_,_,carry,_,_,places⟩ := transport f N
  let single := fun (v:P) (b:H v) => RestrictedProduct.mulSingle K v b
  have sing (dd : DecidableEq P) (v:P) (b:H v) :
      @RestrictedProduct.mulSingle P _ _ _ K dd _ _ v b = single v b := by
    unfold single
    congr 1
    exact Subsingleton.elim _ _
  simp only [sing] at places
  obtain ⟨sub',ne',inv',left',smooth',adm'⟩ :=
    (carry rat rat' rational).mp ⟨sub,ne,inv,left,smooth,adm⟩
  let U' := {v:P | qs v (j' v)∧(∀ g∈(V v).inertiaSubgroup F,C g.val) ∧
    ∃ y∈span f',y∉N'∧∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) y-y∈N'}
  have us : U' = allGood := by
    ext v
    rw [hgood]
    constructor
    · intro h
      exact ⟨⟨(qseq v).mp h.1,h.2.1⟩,(places v).2.1.mpr h.2.2⟩
    · intro h
      exact ⟨(qseq v).mpr h.1.1,h.1.2,(places v).2.1.mp h.2⟩
  obtain ⟨fin',ρ,⟨cy,cont,coeff,ss,inert,localData⟩,target⟩ :=
    transferWithPackets (parameterFromLocalPackets hs hi hr) hd p l n r F k ι S w u D h G L d V σ τ
      hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j' H K jprop jinteg mem hK cog top
      f' N' sub' ne' inv' left' smooth' adm'
  refine ⟨fin,ρ,?_,?_⟩
  · refine ⟨cy,cont,coeff,ss,fun v hv => inert v ((Set.ext_iff.mp us v).mpr hv),?_⟩
    intro v hv fr base unif
    obtain ⟨exg,ext₀,pg⟩ := localData v ((Set.ext_iff.mp us v).mpr hv)
    refine ⟨exg,ext₀,?_⟩
    intro g hg
    refine ⟨(pg g hg).1,?_⟩
    intro t ht upper
    obtain ⟨iwa,z,φ,cls,norm,sums⟩ := (pg g hg).2 t ht
    let upper₀ := fun (b:H v) (e:X)=>∀ i j,deg h i ≤ deg h j →
      b.val.val i j=if i=j then t ^ deg e i else 0
    let value := fun e:X => (∏ i,ι (z i).val ^ e i) *
      (Real.sqrt (q v:ℝ):ℂ) ^ (-(∑ d∈pos,pair d.1 e))
    obtain ⟨iwa',φ',norm',sums'⟩ :=
      ((places v).2.2.2.2.2 X upper₀ value).mpr ⟨iwa,φ,norm,fun b => sums b⟩
    exact ⟨iwa',z,φ',cls,norm',fun b => sums' b⟩
  · rw [← us]
    exact target

theorem transferByIndependence (hm : IntegralConjugacy) (hc : InnerCoordinates) (hs : SatakeIndependence) (hi : Interpolation) (hr : CompleteReduction) (hd : FiniteDetection) :
  (by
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
    let pair:=fun a b:X=>∑ i,a i * b i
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
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
    let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
    let c:=fun x:B=>∃ d:ℕ,0 < d∧x ^ (p ^ d)=x
    let geom:={g:Γ | ∀ x,c x→ g x=x}
    let W:={g:Γ | ∃ d:ℕ,(∀ x,c x→ g x=x ^ (p ^ d)) ∨
      (∀ x,c x→ (g⁻¹) x=x ^ (p ^ d))}
    ∀ (S:Set (MvPolynomial Z ℤ)) (w u:I→ X) (D:Finset (X × X)) (h:X)
      (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ) (d:Γ→ G)
      (V:P→ ValuationSubring B) (σ τ:Γ →* Equiv.Perm I),
    let E:=fun v:P=>(V v).valuation.Completion
    let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
    let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
    let tw:=fun (a:G) (g:Γ) (x:M B)=>a.val.val * (Matrix.of fun i j =>
      g (x (σ g⁻¹ i) (σ g⁻¹ j))) * a.val.inv
    let sep:=fun x:M B=>∀ i j,IsSeparable F (x i j)
    let desc:=fun (e:Γ→ G) x=>sep x∧∀ g,tw (e g) g x=x
    let loc:=fun e v=>closure {a:M (E v) | ∃ b,desc e b∧∀ i j,a i j=inc v (b i j)}
    let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
    let C:=fun g=>σ g=1
    let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg:=fun (a:X) i=>pair (w i) a
    let pos:=D.filter fun d=>0 < pair d.1 h
    let fix:=fun a=>∀ g i,deg a (σ g i)=deg a i
    let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    p≠l→ 0 < n→ (∀ g,g∈G↔eqs g) →
    model B G w D→ model k L u (D.image Prod.swap) →
    (∀ d∈D,pair d.1 h≠0) →
    IsOpen (σ.ker:Set Γ)→ fix h →
    (∀ g:Γ,(C g↔τ g=1) ∧
      (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L,∃ y∈L,y.val=act g x.val) ∧
      (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i,w (σ g i)=w i)→ C g)) →
    (∀ d,simple d→ ∀ t,pin L u d.2 t→ ∀ g,
      (∀ i,pair (w (σ g i)) d.2=pair (w i) d.2)→ act g t=t) →
    (∀ d,simple d→ ∀ t,pin G w d.1 t→ ∀ g,
      (∀ i,pair d.1 (u (τ g i))=pair d.1 (u i))→ ∀ i j,t (σ g i) (σ g j)=t i j) →
    IsLocallyConstant d →
    (∀ g x,x∈G→ sep x.val→ sep (tw (d g) g x.val)) →
    (∀ g h,∀ x∈G,tw (d (g*h)) (g*h) x.val=tw (d g) g (tw (d h) h x.val)) →
    (∀ v,(V v).comap (algebraMap F B)=v.val) →
    ∃ (j:∀ v,(M (E v))ˣ) (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let qs:=fun v (a:(M (E v))ˣ)=>eqs a∧∀ x:(M (E v))ˣ,eqs x →
      (a.inv*x.val*a.val∈loc d v↔x.val∈loc (fun _=>1) v)
    let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
    let rat:=fun x:A=>∃ y,desc d y∧∀ v,
      (x v).val.val=(j v).val*(Matrix.of fun a b=>inc v (y a b))*(j v).inv
    (∀ v,eqs (j v)∧((∃ a,qs v a)→ qs v (j v))) ∧
    (∀ᶠ v in Filter.cofinite,∀ a b,(j v).val a b∈O v∧(j v).inv a b∈O v) ∧
    (∀ v g,g∈H v↔eqs g∧(j v).inv*g.val*(j v).val∈loc d v) ∧
    (∀ v,∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v) ∧
    (∀ᶠ v in Filter.cofinite, qs v (j v) ∧
      ∀ g∈(V v).inertiaSubgroup F,C g.val) ∧
    (∀ v, IsClosed (H v:Set (M (E v))ˣ) ∧
      IsOpen (K v:Set (H v)) ∧ IsCompact (K v:Set (H v))) ∧
    (∀ y∈G,desc d y.val → ∃! x:A,∀ v,
      (x v).val.val=(j v).val*(Matrix.of fun a b=>inc v (y.val a b))*(j v).inv) ∧
    (∃ U:Set A,IsOpen U ∧ 1∈U ∧ ∀ x∈U,rat x → x=1) ∧
    let tr:=fun (a:A) (f:A→ ℂ) (x:A)=>f (x*a)
    let span:=fun f=>Submodule.span ℂ (Set.range fun a=>tr a f)
    ∀ (f:A→ ℂ) (N:Submodule ℂ (A→ ℂ)),
    let U:={v:P | qs v (j v)∧(∀ g∈(V v).inertiaSubgroup F,C g.val) ∧
      ∃ z∈span f,z∉N∧∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N}
    N ≤ span f→ f∉N→ (∀ g∈N,∀ a,tr a g∈N)→ (∀ b,rat b→ ∀ x,f (b*x)=f x) →
      (∀ g∈span f,IsLocallyConstant (fun a=>tr a g)∧(g∉N→ span g ⊔ N=span f)) →
      (∀ J:Subgroup A,IsOpen (J:Set A)→ ∃ Y:Submodule ℂ (A→ ℂ),
        FiniteDimensional ℂ Y∧∀ g∈span f,(∀ j∈J,tr j g=g)→ g∈Y) →
    let fixed:=fun v (J:Subgroup (H v))=>
      ∃ y∈span f,y∉N∧∀ b∈J,tr (RestrictedProduct.mulSingle K v b) y-y∈N
    let orbit:=fun v (J:Subgroup (H v))=>
      ∃ a:(M (E v))ˣ,eqs a ∧ (∀ x,x∈H v ↔ a*x*a⁻¹∈H v) ∧
      ∀ x:H v,x∈J ↔ a*x.val*a⁻¹∈(K v).map (H v).subtype
    let eligible:=fun v=>qs v (j v)∧∀ g∈(V v).inertiaSubgroup F,C g.val
    let presented := fun v (K' : Subgroup (H v)) =>
    let E := E v
    let H := H v
    let Z := fun m : ℕ => Bool × Fin m × Fin m
    let pt := fun {R : Type} [Field R] {m : ℕ} (x : (Matrix (Fin m) (Fin m) R)ˣ) (i : Z m) =>
      if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
    let D := Subfield.closure (closure (Set.range fun x : F => inc v (algebraMap F B x)))
    let O := (O v).comap D.subtype
    let κ := IsLocalRing.ResidueField O
    let k := AlgebraicClosure κ
    let red := (algebraMap κ k).comp (IsLocalRing.residue O)
    ∃ (m : ℕ) (ρ : H →* (Matrix (Fin m) (Fin m) D)ˣ)
      (J : Ideal (MvPolynomial (Z m) O))
      (R : Subgroup (Matrix (Fin m) (Fin m) k)ˣ),
    let fiber := Ideal.map (MvPolynomial.map red) J
    let emb := fun (x : H) (i : Z m) => D.subtype (pt (ρ x) i)
    0 < m ∧
    (∀ i : Z m, ∃ f : MvPolynomial (Z n) E,
      ∀ x : H, emb x i = MvPolynomial.eval (pt x.val) f) ∧
    (∀ i : Z n, ∃ f : MvPolynomial (Z m) E,
      ∀ x : H, pt x.val i = MvPolynomial.eval (emb x) f) ∧
    (∀ f, f ∈ J ↔ ∀ x : H, MvPolynomial.eval₂ O.subtype (pt (ρ x)) f = 0) ∧
    fiber.IsPrime ∧
    (∀ y, y ∈ R ↔ ∀ f ∈ fiber, MvPolynomial.eval (pt y) f = 0) ∧
    (∀ N : Subgroup R, N.Normal → (∀ x ∈ N, (x.val.val - 1)^m = 0) → N = ⊥) ∧
    (∀ x : H, x ∈ K' ↔ ∀ i : Z m, pt (ρ x) i ∈ O)
    let allGood:={v:P | eligible v ∧ ∃ J,(orbit v J ∨ presented v J) ∧ fixed v J}
    (∀ v, eligible v → ∀ J, presented v J → orbit v J) ∧
    (∀ v, eligible v → ∀ J, presented v J → fixed v J → v∈allGood) ∧
    U ⊆ allGood ∧
    ∃ (Q:∀ v,Subgroup (H v)) (a:∀ v,(M (E v))ˣ) (move:∀ v,H v ≃ₜ* H v),
    (∀ v, orbit v (Q v)) ∧
    (∀ v,v∈allGood ↔ eligible v ∧ fixed v (Q v)) ∧
    (∀ v,v∈U ∨ v∉allGood → Q v=K v ∧ a v=1 ∧ ∀ x,move v x=x) ∧
    (∀ v x,(move v x).val=a v*x.val*(a v)⁻¹) ∧
    (∀ v x,x∈Q v ↔ move v x∈K v) ∧
    (∀ v,IsOpen (Q v:Set (H v)) ∧ IsCompact (Q v:Set (H v))) ∧
    let Source := fun ρ : Γ → L =>
      let stable:=fun Y:Submodule k (I→ k) =>
        ∀ g∈W,C g→ ∀ x∈Y,(ρ g).val.val.mulVec x∈Y
      (∀ g∈W,∀ a∈W,(ρ (g*a)).val.val=(ρ g).val.val * act g (ρ a).val.val) ∧
      (∀ i j,ContinuousOn (fun g=>(ρ g).val.val i j) geom) ∧
      (∃ A:Subalgebra (Padic l) k,FiniteDimensional (Padic l) A ∧
        ∀ g∈W,∀ i j,(ρ g).val.val i j∈A) ∧
      (∀ Y,stable Y→ ∃ Y',stable Y'∧IsCompl Y Y') ∧
      (∀ v∈allGood,∀ g∈(V v).inertiaSubgroup F,ρ g.val=1) ∧
        ∀ v∈allGood,
          let fr:=fun g:(V v).decompositionSubgroup F =>
            ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
          let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
          let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
            (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
          (∃ g,fr g)∧(∃ t,unif t)∧∀ g,fr g→ g.val∈W∧∀ t,unif t →
          let upper:=fun (b:H v) (e:X)=>∀ i j,deg h i ≤ deg h j →
            (move v b).val.val i j=if i=j then t ^ deg e i else 0
          (∀ x:H v,∃ b e,upper b e∧∃ a∈Q v,x=b*a) ∧
          ∃ (z:J→ kˣ) (φ:H v→ ℂ),
            (∃ a b:L,let s:=a.val.val * T u z * act g.val a.val.inv
              (b.val.val-1)^n=0∧b.val.val*s=s*act g.val b.val.val∧(ρ g.val).val.val=b.val.val*s) ∧
            (∀ b e,upper b e →
              ∀ a∈Q v,φ (b*a)=(∏ i,ι (z i).val ^ e i) *
                (Real.sqrt (q v:ℝ):ℂ) ^ (-(∑ d∈pos,pair d.1 e))) ∧
            ∀ b:H v,
              let reps:=fun R:Finset (H v) =>
                (∀ a∈R,a∈DoubleCoset.doubleCoset b (Q v) (Q v)) ∧
                ∀ a:H v,a∈DoubleCoset.doubleCoset b (Q v) (Q v) →
                  ∃! y:↥R,y.val⁻¹ * a∈Q v
              (∃ R,reps R)∧∀ R,reps R →
                ∀ z∈span f,(∀ b∈Q v,tr (RestrictedProduct.mulSingle K v b) z-z∈N) →
                (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) z) - (∑ y∈R,φ y) • z∈N
    allGoodᶜ.Finite ∧ ∃ ρ : Γ → L, Source ρ ∧
    let orig := allGood
    let G := L
    let σ := τ
    let M := Matrix I I k
    let D := Γ →* Equiv.Perm I
    let act := fun (d : D) (g : Γ) (x : M) =>
      Matrix.of fun i j => x (d g⁻¹ i) (d g⁻¹ j)
    let coord := fun (x : Mˣ) (i : Bool × I × I) =>
      if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
    let _closed := fun (H : Subgroup Mˣ) =>
      ∀ x : Mˣ, (∀ f : MvPolynomial (Bool × I × I) k,
        (∀ y ∈ H, MvPolynomial.eval (coord y) f = 0) →
          MvPolynomial.eval (coord x) f = 0) → x ∈ H
    let _action := fun (H : Subgroup Mˣ) (d : D) =>
      IsOpen (d.ker : Set Γ) ∧ ∀ g : Γ, ∀ x ∈ H, ∃ y ∈ H, y.val = act d g x.val
    let ss := fun x : M => ∃ b : Mˣ, ∀ i j, i ≠ j → (b.val * x * b.inv) i j = 0
    let twistSS := fun (d : D) (g : Γ) (x : M) =>
      ∃ m : ℕ, 0 < m ∧ d (g^m) = 1 ∧
        ss (((List.range m).map fun i => act d (g^i) x).prod)
    let cocycle := fun (H : Subgroup Mˣ) (d : D) (r : Γ → H) =>
      ∀ g ∈ W, ∀ h ∈ W, (r (g*h)).val.val = (r g).val.val * act d g (r h).val.val
    let jordan := fun (H : Subgroup Mˣ) (d : D) (g : Γ) (x u s : H) =>
      (u.val.val - 1)^n = 0 ∧ twistSS d g s.val.val ∧
      u.val.val * s.val.val = s.val.val * act d g u.val.val ∧ x = u*s
    ∀ (H : Subgroup Mˣ) (τ : D) (f : G →* H) (a : Γ → H),
    let base := {v : P | ∀ g ∈ (V v).inertiaSubgroup F, τ g.val = 1}
    let origGood := {v ∈ orig ∩ base | ∀ g ∈ (V v).inertiaSubgroup F, a g.val = 1}
    let ψ := fun g => f (ρ g) * a g
    (∀ i j, ∃ b : MvPolynomial (Bool × I × I) k,
      ∀ x : G, (f x).val.val i j = MvPolynomial.eval (coord x.val) b) →
    cocycle H τ a →
    (∀ i j, ContinuousOn (fun g => ι ((a g).val.val i j)) geom) →
    (∀ g ∈ W, twistSS τ g (a g).val.val) →
    (∀ g ∈ W, ∀ x y : G, y.val.val = act σ g x.val.val →
      (f y).val.val * (a g).val.val = (a g).val.val * act τ g (f x).val.val) →
    let matched : Prop :=
      origGoodᶜ.Finite ∧
      (∀ g ∈ W, ∀ u s, jordan G σ g (ρ g) u s →
        jordan H τ g (ψ g) (f u) (f s * a g)) ∧

      (∀ g ∈ W, ∀ (b : G) (z : I → kˣ) (u : G) (c : H) (t : I → kˣ) (v : H),
        let x := b.val.val * Matrix.diagonal (fun i => (z i).val) * act σ g b.val.inv
        let y := c.val.val * Matrix.diagonal (fun i => (t i).val) * act τ g c.val.inv
        (u.val.val - 1)^n = 0 → u.val.val*x = x*act σ g u.val.val →
        (ρ g).val.val = u.val.val*x →
        (v.val.val - 1)^n = 0 → v.val.val*y = y*act τ g v.val.val →
        (ψ g).val.val = v.val.val*y →
        ∃ s : G, s.val.val = x ∧ (f s * a g).val.val = y)
    ∀ r : ℕ,
    let J := Fin r
    let X := J → ℤ
    let M := fun R: Type => Matrix I I R
    let pair := fun a b: X => ∑ i, a i * b i
    let ev := fun {R: Type} [Field R] (t: J → Rˣ) (x: X) => ∏ i, t i ^ x i
    let torus := fun {R: Type} [Field R] (w: I → X) (t: J → Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R: Type} (a b: M R) (i: Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R: Type} [Field R] (H: Subgroup (M R)ˣ) (m: I → X) a (t: M R) => t ≠ 0 ∧
      (∀ i j, t i j ≠ 0 → m i - m j=a) ∧
      ∀ f: MvPolynomial Z R, (∀ x∈H, MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C: R →+* Polynomial R)
          (fun i => Polynomial.C (coord (1: M R) 1 i) +
          (Polynomial.X: Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R: Type) [Field R] (G: Subgroup (M R)ˣ)
        (w: I → X) (D: Finset (X × X)) =>
      let van := fun f: MvPolynomial Z R =>
        ∀ g∈G, MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a: X => a ≠ 0 ∧ ∃ A, pin G w a A
      (∀ f h, van (f*h) → van f ∨ van h) ∧
      (∀ g: (M R)ˣ, (∀ f, van f → MvPolynomial.eval (coord g.val g.inv) f=0) → g∈G) ∧
      (∀ N: Subgroup G, N.Normal → (∀ g∈N, (g.val.val-1)^n=0) → N=⊥) ∧
      (∀ a: X, ∃ e: I → ℤ, ∀ j, a j=∑ i, e i * w i j) ∧
      (∀ t: (J → Rˣ), ∃ g∈G, g.val=torus w t) ∧
      (∀ g∈G, (∀ t: (J → Rˣ), Commute g.val (torus w t)) → ∃ t, g.val=torus w t) ∧
      (∀ a b: X, (a,b)∈D ↔ root a ∧ pair a b=2 ∧
        ∃ g∈G, ∀ t: (J → Rˣ), g.val * torus w t * g.inv =
          torus w (fun i => t i / ev t a ^ b i))
    let q := fun v: P => Nat.card (IsLocalRing.ResidueField v.val)
    let L := H
    ∀ (S: Set (MvPolynomial Z ℤ)) (w u: I → X) (D: Finset (X × X)) (h: X)
      (G: Subgroup (M B)ˣ)
      (σ: Γ →* Equiv.Perm I),
    let ρ := ψ
    let E := fun v: P => (V v).valuation.Completion
    let O := fun v: P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x: B) => (↑(WithVal.toVal (V v).valuation x): E v)
    let desc := fun a: M B => (∀ i j, IsSeparable F (a i j)) ∧ ∀ g: Γ, ∀ i j, a (σ g i) (σ g j)=g (a i j)
    let loc := fun v => closure {a: M (E v) | ∃ b, desc b ∧ ∀ i j, a i j=inc v (b i j)}
    let act := fun (g: Γ) (a: M k) => Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
    let C := fun g => σ g=1
    let eqs := fun {R: Type} [Field R] (g: (M R)ˣ) =>
      ∀ f∈S, MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let U := {v: P | ∀ g∈(V v).inertiaSubgroup F, C g.val ∧ ρ g.val=1}
    let deg := fun (a: X) i => pair (w i) a
    let pos := D.filter fun d => 0 < pair d.1 h
    let fix := fun a => ∀ g i, deg a (σ g i)=deg a i
    let simple := fun d: X × X => d∈pos ∧ ∀ a∈pos, ∀ b∈pos, d.1 ≠ a.1 + b.1
    (∀ g, g∈G ↔ eqs g) →
    model B G w D → model k L u (D.image Prod.swap) →
    (∀ d∈D, pair d.1 h ≠ 0) →
    IsOpen (σ.ker: Set Γ) → fix h →
    (∀ g: Γ, (C g ↔ τ g=1) ∧
      (∀ x∈G, ∃ y∈G, ∀ i j, y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L, ∃ y∈L, y.val=act g x.val) ∧
      (∀ i j, pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i, w (σ g i)=w i) → C g)) →
    (∀ d, simple d → ∀ t, pin L u d.2 t → ∀ g,
      (∀ i, pair (w (σ g i)) d.2=pair (w i) d.2) → act g t=t) →
    (∀ d, simple d → ∀ t, pin G w d.1 t → ∀ g,
      (∀ i, pair d.1 (u (τ g i))=pair d.1 (u i)) → ∀ i j, t (σ g i) (σ g j)=t i j) →
    let elliptic := ∃ R: Finset L, ∀ b: L,
      (∀ g∈W, b.val.val * (ρ g).val.val=(ρ g).val.val * act g b.val.val) →
      ∃ a∈R, b*a⁻¹∈Subgroup.center L ∧ ∀ g, act g (b*a⁻¹).val.val=(b*a⁻¹).val.val
    matched ∧ origGood ⊆ U ∧ Uᶜ.Finite ∧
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
        R.Nonempty ∧ (∀ y∈R, rad b y) ∧ ∀ z, rad b z → (∑ y∈R, f (y*z*x))=0)) ∧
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
          (∃ a b: L, let s := a.val.val * torus u z * act g.val a.val.inv
            (b.val.val-1)^n=0 ∧ b.val.val*s=s*act g.val b.val.val ∧ (ρ g.val).val.val=b.val.val*s) ∧
          (∀ b e, upper b e →
            ∀ a∈K v, φ (b*a)=(∏ i, ι (z i).val ^ e i) *
              (Real.sqrt (q v: ℝ): ℂ) ^ (-(∑ d∈pos, pair d.1 e))) ∧
          ∀ b: H v,
            let reps := fun R: Finset (H v) =>
              (∀ a∈R, a∈DoubleCoset.doubleCoset b (K v) (K v)) ∧
              ∀ a: H v, a∈DoubleCoset.doubleCoset b (K v) (K v) →
                ∃! y: ↥R, y.val⁻¹ * a∈K v
            (∃ R, reps R) ∧ ∀ R, reps R →
              (∑ y∈R, tr (RestrictedProduct.mulSingle K v y) f) - (∑ y∈R, φ y) • f∈N) := by
  classical
  unfold InnerCoordinates at hc
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L d V σ τ E O inc tw sep desc loc act C eqs deg pos fix simple
    hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv
  obtain ⟨j,H,K,hj,jint,hH,hK,good,top,rat,disc⟩ :=
    hc p n r F S w u D h G d V σ τ hn eq gm lm.2.2.2.1 reg op fx
      (fun g => ⟨(equiv g).1,(equiv g).2.1,(equiv g).2.2.2⟩) pinG dc ds dg hv
  refine ⟨j,H,K,hj,jint,hH,hK,good,top,rat,disc,?_⟩
  intro tr span f N U sub ne inv left smooth adm fixed orbit eligible presented allGood
  have levels := presentedLevels hm p l n r F k ι S w u D h G L d V σ τ hpl hn eq gm lm
    reg op fx equiv pinL pinG dc ds dg hv j H K hj jint hH hK good (fun v => (top v).2)
    f N sub ne inv left smooth adm
  refine ⟨fun v hv' J hJ => (levels v hv' J hJ).1,
    fun v hv' J hJ hfix => ⟨hv',J,Or.inr hJ,hfix⟩,?_⟩
  have same : allGood = {v:P | eligible v ∧ ∃ J,orbit v J ∧ fixed v J} := by
    ext v
    constructor
    · rintro ⟨hv',J,hJ,hfix⟩
      exact ⟨hv',J,hJ.elim id (fun t => (levels v hv' J t).1),hfix⟩
    · rintro ⟨hv',J,hJ,hfix⟩
      exact ⟨hv',J,Or.inl hJ,hfix⟩
  rw [same]
  exact transferFromLocalPackets (packetsByIndependence hs) hi hr hd p l n r F k ι S w u D h G L d V σ τ hpl hn eq gm lm
    reg op fx equiv pinL pinG dc ds dg hv j H K hj jint hH hK good (fun v => (top v).2)
    f N sub ne inv left smooth adm
#print axioms transferByIndependence
end LiuGlobalTransfer
