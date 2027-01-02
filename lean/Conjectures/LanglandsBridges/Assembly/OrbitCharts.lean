import Conjectures.LanglandsBridges.V4InnerChartChangeOverCompletions
import Conjectures.LanglandsBridges.Assembly.SourcePackets

namespace LiuGlobalTransfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def ChartChange : Prop := (by
  classical
  exact
    ∀ (n:ℕ) (B E:Type) [Field B] [IsAlgClosed B] [Field E]
      [TopologicalSpace E] [T2Space E] [IsTopologicalRing E] (_ι:B →+* E),
    let I:=Fin n
    let M:=fun R:Type=>Matrix I I R
    let Z:=Bool × I × I
    let coord:=fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    ∀ (S:Set (MvPolynomial Z ℤ)) (G:Subgroup (M B)ˣ),
    let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    (∀ g,g∈G↔eqs g) →
    (∃ Q:Subgroup (M E)ˣ, IsClosed (Q:Set (M E)ˣ) ∧ (∀ x,x∈Q↔eqs x)) ∧
    ∀ (D P:Set (M E)) (j:(M E)ˣ) (H:Subgroup (M E)ˣ) (K K':Subgroup H),
    let qs:=fun a:(M E)ˣ=>eqs a∧∀ x:(M E)ˣ,eqs x →
      (a.inv*x.val*a.val∈D↔x.val∈P)
    let change:=fun a:(M E)ˣ=>eqs a ∧
      (∀ x, x∈H ↔ a*x*a⁻¹∈H) ∧
      (∀ x:H, x∈K' ↔ a*x.val*a⁻¹∈K.map H.subtype)
    eqs j → (∀ x,x∈H↔eqs x∧j.inv*x.val*j.val∈D) →
    (∃ a,change a) →
    ∃ (a:(M E)ˣ) (e:H ≃ₜ* H), change a ∧
      (K'=K → a=1 ∧ ∀ x,e x=x) ∧
      eqs (a*j) ∧ (qs (a*j) ↔ qs j) ∧
      (∀ x,x∈H↔eqs x∧(a*j).inv*x.val*(a*j).val∈D) ∧
      (∀ x:H,(e x).val=a*x.val*a⁻¹) ∧
      (∀ x:H,x∈K' ↔ e x∈K) ∧
      (∀ x:H,∀ y:M E,
        (e x).val.val=(a*j).val*y*(a*j).inv ↔ x.val.val=j.val*y*j.inv) ∧
      (∀ x:H,∀ y:H, y∈DoubleCoset.doubleCoset x K' K' ↔
        e y∈DoubleCoset.doubleCoset (e x) K K) ∧
      (IsCompact (K':Set H) ↔ IsCompact (K:Set H)) ∧
      (IsOpen (K':Set H) ↔ IsOpen (K:Set H)))
def OrbitCharts : Prop := (by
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
    U ⊆ allGood ∧ allGoodᶜ.Finite ∧
    ∃ (J:∀ v,Subgroup (H v)) (a:∀ v,(M (E v))ˣ) (e:∀ v,H v ≃ₜ* H v),
    let j' := fun v => a v*j v
    (∀ v, orbit v (J v)) ∧
    (∀ v,v∈allGood ↔ eligible v ∧ fixed v (J v)) ∧
    (∀ v,v∈U ∨ v∉allGood → J v=K v ∧ a v=1 ∧ ∀ x,e v x=x) ∧
    (∀ᶠ v in Filter.cofinite,∀ x,e v x=x) ∧
    (∀ v,eqs (j' v)∧((∃ b,qs v b)→ qs v (j' v))) ∧
    (∀ᶠ v in Filter.cofinite,∀ i b,(j' v).val i b∈O v∧(j' v).inv i b∈O v) ∧
    (∀ v x,x∈H v↔eqs x∧(j' v).inv*x.val*(j' v).val∈loc d v) ∧
    (∀ v,qs v (j' v) ↔ qs v (j v)) ∧
    (∀ᶠ v in Filter.cofinite,qs v (j' v) ∧ ∀ g∈(V v).inertiaSubgroup F,C g.val) ∧
    (∀ v x,(e v x).val=a v*x.val*(a v)⁻¹) ∧
    (∀ v x,x∈J v ↔ e v x∈K v) ∧
    (∀ v,IsOpen (J v:Set (H v)) ∧ IsCompact (J v:Set (H v))) ∧
    (∀ v,∀ x:H v,∀ y:M (E v),
      (e v x).val.val=(j' v).val*y*(j' v).inv ↔ x.val.val=(j v).val*y*(j v).inv))

theorem selectOrbitCharts (hs : SourceSpectrum) : OrbitCharts := by
  classical
  unfold OrbitCharts
  have hc : ChartChange := Conjectures.LanglandsBridges.V4InnerChartChangeOverCompletions
  unfold ChartChange at hc
  have hpkt := packetsAtCharts hs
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

#print axioms selectOrbitCharts
end LiuGlobalTransfer
