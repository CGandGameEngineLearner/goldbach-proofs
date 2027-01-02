import Conjectures.LanglandsBridges.Assembly.LiuV4.SourceDegreeHecke
import Conjectures.LanglandsBridges.Assembly.LiuV4.SourceLocalSat
import Conjectures.LanglandsBridges.Assembly.LocalPacketsLink
namespace LiuGlobalTransfer
set_option maxHeartbeats 30000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 200000
theorem globalSatTwist : (by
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

  ∀ ψ : A →* ℂˣ, (∀ a : A, (∀ v, a v ∈ K v) → ψ a = 1) →
  (∀ a : A, ∀ m : ℕ, 0 < m → a^m=1 → ψ a=1) →
  ∃ shift : P → J → kˣ, ∀ v:P, qs v (j v) → (∀ g∈(V v).inertiaSubgroup F,C g.val) →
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
    (fun x => (ψ (RestrictedProduct.mulSingle K v x)).val * φ x)) := by
  classical
  intro p l n r hp hl F k hf alg ff nk ak ak' ic ι I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L d V σ τ E O inc tw sep desc loc act C eqs deg pos fix simple
    hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hV j H K qs hj jint hH hK A ψ triv tor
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
  let ok := fun (v:P) (shift:J → kˣ) => qs v (j v) → (∀ g∈(V v).inertiaSubgroup F,C g.val) →
      let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
      let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
      (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
      ∀ t, unif t →
      let upper:=fun (b:H v) (e:X)=>∀ i j,deg h i≤deg h j→
      b.val.val i j=if i=j then t^deg e i else 0
      let norm := fun (z:J → kˣ) (φ:H v → ℂ) =>
        ∀ b e,upper b e → ∀ a∈K v,φ (b*a)=(∏ i,ι (z i).val^e i) *
          (Real.sqrt (q v:ℝ):ℂ)^(-(∑ d∈pos,pair d.1 e))
      ∀ z φ, norm z φ → norm (shift*z)
        (fun x => (ψ (RestrictedProduct.mulSingle K v x)).val * φ x)
  suffices h : ∀ v:P, ∃ a, ok v a from Classical.skolem.mp h
  intro v
  by_cases hv : qs v (j v) ∧ (∀ g∈(V v).inertiaSubgroup F,C g.val)
  · have gv := gl v hv.1 hv.2
    let i := RestrictedProduct.mulSingleMonoidHom K v
    have tn (x : H v) (m : ℕ) (hm : 0 < m) (he : x^m=1) : ψ.comp i x = 1 :=
      tor (i x) m hm (by rw [← map_pow,he,map_one])
    have tk (x : H v) (hx : x∈K v) : ψ.comp i x = 1 := by
      apply triv
      intro u
      change RestrictedProduct.mulSingle K v x u ∈ K u
      by_cases e : u = v
      · subst u
        rwa [RestrictedProduct.mulSingle_eq_same]
      rw [RestrictedProduct.mulSingle_eq_of_ne K x e]
      exact (K u).one_mem
    let : IsDiscreteValuationRing v.val := v.property
    obtain ⟨hres,fr₀⟩ := geometricLift p F v (V v) (hV v)
    haveI : CharP (RatFunc (ZMod p)) p :=
      CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) _) p hp.out.ne_zero
    haveI : CharP F p :=
      CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) _) p hp.out.ne_zero
    obtain ⟨a,ha⟩ := SatLocal.localSat p n r F k ι v.val S w u D h G L (V v) σ τ hn eq gm lm reg op fx equiv
      pinL pinG (hV v) gv.1 (H v) (K v) gv.2.1 gv.2.2 (ψ.comp i) tn tk
    exact ⟨a,fun _ _ => ha⟩
  exact ⟨1,fun h i => (hv ⟨h,i⟩).elim⟩
#print axioms globalSatTwist
end LiuGlobalTransfer
