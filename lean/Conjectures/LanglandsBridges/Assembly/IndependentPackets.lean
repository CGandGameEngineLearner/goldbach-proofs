import Conjectures.LanglandsBridges.Assembly.SourcePackets
namespace LiuGlobalTransfer
set_option maxHeartbeats 4000000
set_option maxRecDepth 6500

def SatakeIndependence : Prop := (by
  classical
  exact
    ∀ (p n r:ℕ) [Fact p.Prime]
      (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [Field k] [IsAlgClosed k] (ι:k ≃+* ℂ),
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
    ∀ (S:Set (MvPolynomial Z ℤ)) (w u:I→ X) (D:Finset (X × X)) (h:X)
      (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ)
      (V:P→ ValuationSubring B) (σ τ:Γ →* Equiv.Perm I),
    let E:=fun v:P=>(V v).valuation.Completion
    let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
    let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
    let desc:=fun a:M B=>(∀ i j,IsSeparable F (a i j)) ∧
      ∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
    let loc:=fun v=>closure {a:M (E v) | ∃ b,desc b∧∀ i j,a i j=inc v (b i j)}
    let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
    let C:=fun g=>σ g=1
    let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg:=fun (a:X) i=>pair (w i) a
    let pos:=D.filter fun d=>0 < pair d.1 h
    let fix:=fun a=>∀ g i,deg a (σ g i)=deg a i
    let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    0 < n→ (∀ g,g∈G↔eqs g) →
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
    (∀ v,(V v).comap (algebraMap F B)=v.val) →
    ∀ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let good:=fun v:P=>(∀ g∈(V v).inertiaSubgroup F,C g.val) ∧
      (∀ g,g∈H v↔eqs g∧g.val∈loc v) ∧
      (∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v)
    (∀ v,IsOpen (K v:Set (H v)) ∧ IsCompact (K v:Set (H v))) →
    let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
    let tr:=fun (a:A) (f:A→ ℂ) (x:A)=>f (x*a)
    let span:=fun f=>Submodule.span ℂ (Set.range fun a=>tr a f)
    ∀ (f:A→ ℂ) (N:Submodule ℂ (A→ ℂ)),
    let R:=fun (v:P) (a:H v)=>tr (RestrictedProduct.mulSingle K v a)
    N ≤ span f→ f∉N→ (∀ g∈N,∀ a,tr a g∈N)→
      (∀ g∈span f,IsLocallyConstant (fun a=>tr a g)∧(g∉N→ span g ⊔ N=span f)) →
      (∀ J:Subgroup A,IsOpen (J:Set A)→ ∃ Y:Submodule ℂ (A→ ℂ),
        FiniteDimensional ℂ Y∧∀ g∈span f,(∀ j∈J,tr j g=g)→ g∈Y) →
    ∀ v:P,good v→
        let fixed:=fun (Q:Subgroup (H v)) (y:A→ ℂ)=>∀ b∈Q,R v b y-y∈N
        let chart:=fun (Q:Subgroup (H v)) (e:H v ≃ₜ* H v)=>
          (∃ j:(M (E v))ˣ,eqs j ∧ ∀ x:H v,(e x).val=j*x.val*j⁻¹) ∧
          (∀ x:H v,x∈Q ↔ e x∈K v) ∧ (∃ y∈span f,y∉N∧fixed Q y)
        let fr:=fun g:(V v).decompositionSubgroup F =>
          ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
        let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
        let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
          (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
        let reps:=fun (Q:Subgroup (H v)) (b:H v) (S:Finset (H v)) =>
          (∀ a∈S,a∈DoubleCoset.doubleCoset b Q Q) ∧
          ∀ a:H v,a∈DoubleCoset.doubleCoset b Q Q →
            ∃! y:↥S,y.val⁻¹ * a∈Q
        let eig:=fun (Q:Subgroup (H v)) (χ:H v→ ℂ) =>
          ∀ b S,reps Q b S→ ∀ y∈span f,fixed Q y→
            (∑ a∈S,R v a y) - χ b • y∈N
        let sat:=fun (χ:H v→ ℂ) (t:E v) (z:J→ kˣ)=>
          let upper:=fun (b:H v) (e:X)=>∀ i j,deg h i ≤ deg h j →
            b.val.val i j=if i=j then t ^ deg e i else 0
          (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a) ∧
          ∃ φ:H v→ ℂ,
            (∀ b e,upper b e → ∀ a∈K v,φ (b*a)=(∏ i,ι (z i).val ^ e i) *
              (Real.sqrt (q v:ℝ):ℂ) ^ (-(∑ d∈pos,pair d.1 e))) ∧
            ∀ b S,reps (K v) b S→ (∑ y∈S,φ y)=χ b
        (∃ Q e,chart Q e) →
        (∃ g,fr g)∧(∃ t,unif t)∧(∀ b,∃ S,reps (K v) b S)∧
        ∃ χ:H v→ ℂ,
          (∀ Q e,chart Q e→
            (∀ b,∃ S,reps Q b S) ∧
            ∀ ψ:H v→ ℂ,(eig Q ψ ↔ ∀ b,ψ b=χ (e b))) ∧
          ∃ z:J→ kˣ, (∀ t,unif t→ sat χ t z) ∧
          ∀ g,fr g→ ∀ t,unif t→ ∀ w,(sat χ t w ↔
            ∃ a:L,T u w=a.val.val * T u z * act g.val a.val.inv))

theorem packetsByIndependence (hs : SatakeIndependence) : LocalPackets := by
  classical
  unfold LocalPackets
  unfold SatakeIndependence at hs
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L d V σ τ E O inc tw sep desc loc act C eqs deg pos fix simple
    hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K qs hj jint hH hK good top
    A rat tr span f N U sub ne inv left smooth adm
  let desc₀ := fun a:M B => sep a ∧ ∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
  have ed : desc (fun _ => 1) = desc₀ := by
    funext x
    apply propext
    refine and_congr_right fun _ => forall_congr' fun g => ?_
    change (1 : M B) * _ * 1 = x ↔ _
    rw [one_mul,mul_one]
    constructor
    · intro he i j
      have e := congrFun (congrFun he (σ g i)) (σ g j)
      simpa using e.symm
    · intro he
      ext i j
      simpa using (he (σ g⁻¹ i) (σ g⁻¹ j)).symm
  let loc₀ := fun v => closure {a:M (E v) | ∃ b,desc₀ b∧∀ i j,a i j=inc v (b i j)}
  have el : loc (fun _ => 1) = loc₀ := by
    unfold loc
    rw [ed]
  let good₀ := fun v:P => (∀ g∈(V v).inertiaSubgroup F,C g.val) ∧
      (∀ g,g∈H v↔eqs g∧g.val∈loc₀ v) ∧
      (∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v)
  have gl (v : P) (hq : qs v (j v)) (inert : ∀ g∈(V v).inertiaSubgroup F,C g.val) :
      good₀ v := by
    refine ⟨inert,fun g => ?_,hK v⟩
    rw [hH,← el]
    exact and_congr_right (hq.2 g)
  have localData := hs p n r F k ι S w u D h G L V σ τ hn eq gm lm reg op fx equiv
    pinL pinG hv H K top f N sub ne inv smooth adm
  have hfspan : f ∈ span f := by
    apply Submodule.subset_span
    exact ⟨1,by funext x; simp [tr]⟩
  let emb := RestrictedProduct.structureMap (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
  have hemb : Continuous emb := RestrictedProduct.isEmbedding_structureMap.continuous
  have near : {a | tr (emb a) f = f} ∈ nhds (1 : ∀ v, K v) := by
    have hloc := (IsLocallyConstant.iff_eventually_eq _).mp
      ((smooth f hfspan).1.comp_continuous hemb) 1
    have e1 : emb 1 = 1 := rfl
    have e2 : tr 1 f = f := by funext x; simp [tr]
    simpa only [Function.comp_apply,e1,e2,Filter.eventually_iff] using hloc
  simp only [nhds_pi, Filter.mem_pi'] at near
  obtain ⟨B₀,t,ht,hsub⟩ := near
  have tail : ∀ᶠ v in Filter.cofinite, v ∉ B₀ := by
    change {v | ¬ v ∉ B₀}.Finite
    simp
  refine ⟨show ∀ᶠ v in Filter.cofinite, v ∈ U from ?_,?_⟩
  · refine (good.and tail).mono fun v hv' => ⟨hv'.1.1,hv'.1.2,f,hfspan,ne,?_⟩
    intro b hb
    let a := RestrictedProduct.mulSingle K v b
    have ha (i:P) (hi:i ≠ v) : a i = 1 := RestrictedProduct.mulSingle_eq_of_ne K b hi
    have hk' (i:P) : a i ∈ K i := by
      by_cases hi : i = v
      · subst i; simpa [a] using hb
      · rw [ha i hi]; exact (K i).one_mem
    let y : ∀ i, K i := fun i => ⟨a i,hk' i⟩
    have fixed : tr (emb y) f = f := by
      apply hsub
      intro i hi
      rw [show y i = (1 : ∀ i, K i) i from Subtype.ext (ha i (by rintro rfl; exact hv'.2 hi))]
      exact mem_of_mem_nhds (ht i)
    change tr (RestrictedProduct.mulSingle K v b) f = f at fixed
    rw [fixed,sub_self]
    exact N.zero_mem
  suffices step : ∀ v ∈ U, ∃ z:J → kˣ,
            let fr:=fun g:(V v).decompositionSubgroup F =>
          ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
        let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
        let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
          (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
        (∃ g,fr g)∧(∃ t,unif t)∧∀ t,unif t →
        let upper:=fun (b:H v) (e:X)=>∀ i j,deg h i ≤ deg h j →
          b.val.val i j=if i=j then t ^ deg e i else 0
        (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a) ∧
        ∃ φ:H v→ ℂ,
          (∀ b e,upper b e →
            ∀ a∈K v,φ (b*a)=(∏ i,ι (z i).val ^ e i) *
              (Real.sqrt (q v:ℝ):ℂ) ^ (-(∑ d∈pos,pair d.1 e))) ∧
          ∀ b:H v,
            let reps:=fun R:Finset (H v) =>
              (∀ a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v)) ∧
              ∀ a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v) →
                ∃! y:↥R,y.val⁻¹ * a∈K v
            (∃ R,reps R)∧∀ R,reps R →
              ∀ z∈span f,(∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N) →
              (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) z) - (∑ y∈R,φ y) • z∈N by
    choose! z h using step
    exact ⟨z,h⟩
  intro v hv
  have gv := gl v hv.1 hv.2.1
  let e : H v ≃ₜ* H v := ContinuousMulEquiv.refl (H v)
  have chart : (∃ j:(M (E v))ˣ,eqs j ∧ ∀ x:H v,(e x).val=j*x.val*j⁻¹) ∧
      (∀ x:H v,x∈K v ↔ e x∈K v) ∧
      (∃ y∈span f,y∉N∧∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) y-y∈N) :=
    ⟨⟨1,((gv.2.1 1).mp (H v).one_mem).1,fun x => by simp [e]⟩,fun _ => Iff.rfl,hv.2.2⟩
  obtain ⟨fr₀,t₀,reps₀,χ,spec,z,hz,_⟩ := localData v gv ⟨K v,e,chart⟩
  have hχ := ((spec (K v) e chart).2 χ).mpr (fun _ => rfl)
  refine ⟨z,?_⟩
  intro fr base unif
  refine ⟨fr₀,t₀,?_⟩
  intro t ht upper
  obtain ⟨iwa,φ,norm,sums⟩ := hz t ht
  refine ⟨iwa,φ,norm,?_⟩
  intro b rep
  refine ⟨reps₀ b,?_⟩
  intro R hr y hy fy
  rw [sums b R hr]
  exact hχ b R hr y hy fy

#print axioms packetsByIndependence
end LiuGlobalTransfer
