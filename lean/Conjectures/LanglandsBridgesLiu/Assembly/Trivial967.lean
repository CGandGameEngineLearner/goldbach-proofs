import Conjectures.LanglandsBridgesLiu.Assembly.RhoStable967
import Conjectures.LanglandsBridgesLiu.Assembly.Trivial967Diagonal
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4WeilTraceDegreeUntwisting.GlobalNormCenterBase
import Conjectures.LanglandsBridges.Assembly.MinimalSatake
import Conjectures.LanglandsBridges.V4LocalSphericalCharacterRealization
namespace LiuGlobalTransfer
open TrivialSource
set_option maxHeartbeats 70000000
set_option maxRecDepth 30000
set_option synthInstance.maxHeartbeats 300000
def TrivialParameter : Prop := (by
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
    (∀ x∈span f, ∀ a:A, tr a x - x ∈ N) →
    Uᶜ.Finite∧∃ ρ:Γ→ L,
    let stable:=fun Y:Submodule k (I→ k) =>
      ∀ g∈W,C g→ ∀ x∈Y,(ρ g).val.val.mulVec x∈Y
    (∀ g∈W,∀ a∈W,(ρ (g*a)).val.val=(ρ g).val.val * act g (ρ a).val.val) ∧
    (∀ i j,ContinuousOn (fun g=>(ρ g).val.val i j) geom) ∧
    (∃ A:Subalgebra (Padic l) k,FiniteDimensional (Padic l) A ∧
      ∀ g∈W,∀ i j,(ρ g).val.val i j∈A) ∧
    (∀ Y,stable Y→ ∃ Y',stable Y'∧IsCompl Y Y') ∧
    (∀ v∈U,∀ g∈(V v).inertiaSubgroup F,ρ g.val=1) ∧
      ∀ v∈U,
        let fr:=fun g:(V v).decompositionSubgroup F =>
          ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
        let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
        let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
          (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
        (∃ g,fr g)∧(∃ t,unif t)∧∀ g,fr g→ g.val∈W∧∀ t,unif t →
        let upper:=fun (b:H v) (e:X)=>∀ i j,deg h i ≤ deg h j →
          b.val.val i j=if i=j then t ^ deg e i else 0
        (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a) ∧
        ∃ (z:J→ kˣ) (φ:H v→ ℂ),
          (∃ a b:L,let s:=a.val.val * T u z * act g.val a.val.inv
            (b.val.val-1)^n=0∧b.val.val*s=s*act g.val b.val.val∧(ρ g.val).val.val=b.val.val*s) ∧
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
              (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) z) - (∑ y∈R,φ y) • z∈N)


theorem trivialParameter : TrivialParameter := by
  classical
  have hpkt := packetsByMinimal Conjectures.LanglandsBridges.V4LocalSphericalCharacterRealization
  unfold LocalPackets at hpkt
  unfold TrivialParameter
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L d V σ τ E O inc tw sep desc loc act C eqs deg pos fix simple
    hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K qs hj jint hH hK good top
    A rat tr span f N U sub ne inv left smooth adm htr
  have hd := rhoStable p l n r F k ι S w u D h G L d V σ τ hpl hn eq gm lm reg op fx equiv
  obtain ⟨fin,z,packets⟩ := hpkt p l n r F k ι S w u D h G L d V σ τ
    hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K hj jint hH hK good top
    f N sub ne inv left smooth adm

  obtain ⟨b,m,_,hm,h0,hfrob,hi⟩ := V4WTDU.GlobalNormCenter.weil_degree_data p F
  have hnz : ι.symm (Real.sqrt ((p ^ b : ℕ) : ℝ) : ℂ) ≠ 0 := by
    apply (map_ne_zero_iff ι.symm ι.symm.injective).mpr
    have hpp := hp.out.pos
    exact_mod_cast (show Real.sqrt ((p ^ b : ℕ) : ℝ) ≠ 0 by positivity)
  let c₀ := Units.mk0 _ hnz
  let z₀ := fun g : Γ => fun j : J => (c₀ ^ m g) ^ (∑ d ∈ pos, d.1 j)
  let ht := lm.2.2.2.2.1
  choose s hs he using fun g : Γ => ht (z₀ g)
  let ρ := fun g : Γ => (⟨s g,hs g⟩ : L)
  let e := fun i : I => ∑ d ∈ pos, pair d.1 (u i)
  let lam := fun (g : Γ) i => (((c₀ ^ m g) ^ e i).val : k)
  have diag (g : Γ) : (ρ g).val.val = Matrix.diagonal (lam g) := by
    change (s g).val = _
    rw [he g]
    apply congrArg Matrix.diagonal
    funext i
    exact congrArg Units.val (expand (c₀ ^ m g) pos (u i))
  have one (g : Γ) (hg : g ∈ geom) : (ρ g).val.val = 1 := by
    rw [diag]
    simp [lam,h0 g hg]
  have act1 (g : Γ) : act g 1 = 1 := by
    ext i j
    change (1 : Matrix I I k) (τ g⁻¹ i) (τ g⁻¹ j) = (1 : Matrix I I k) i j
    simp [Matrix.one_apply]
  refine ⟨fin,ρ,?_⟩
  intro stable
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro g hg a ha
    have fixD : act g (ρ a).val.val = (ρ a).val.val := by
      rw [diag]
      ext i j
      by_cases h : i=j
      · subst j
        have hde : e ((τ g).symm i) = e i := by
          have h₁ : e (τ g⁻¹ i) = e i := hd g⁻¹ i
          rw [map_inv] at h₁
          exact h₁
        simp [act,lam,hde]
      · simp [act,h]
    rw [fixD,diag,diag,diag,Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    simp only [lam,hm g hg a ha,zpow_add,mul_zpow,Units.val_mul]
  · intro i j
    exact (continuousOn_const (c := (1 : M k) i j)).congr fun g hg => by rw [one g hg]
  · obtain ⟨B₀,fd,mem⟩ := finitePowers l c₀
    refine ⟨B₀,fd,?_⟩
    intro g _ i j
    rw [diag]
    by_cases h : i=j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      exact mem _ _
    · rw [Matrix.diagonal_apply_ne _ h]
      exact B₀.zero_mem
  · intro Y stY
    apply diagComplete (fun g => g∈W ∧ C g) (fun g => (ρ g).val.val) lam diag Y (by
      intro g hgg
      exact stY g hgg.1 hgg.2) |>.imp
    intro Z hZ
    exact ⟨fun g hg hc => hZ.1 g ⟨hg,hc⟩,hZ.2⟩
  · intro v _ a ha
    apply Subtype.ext
    apply Units.ext
    exact one a.val (hi v (V v) a ha)
  intro v hU fr base unif
  obtain ⟨existsFr,existsT,ps⟩ := packets v hU
  refine ⟨existsFr,existsT,?_⟩
  intro g hg
  obtain ⟨hW,hpos,hq⟩ := hfrob v (V v) (hv v) g hg
  refine ⟨hW,?_⟩
  intro t ht upper
  obtain ⟨iwa,φ,_,eig⟩ := ps t ht
  refine ⟨iwa,z₀ g.val,fun _ => 1,⟨1,1,?_⟩,?_,?_⟩
  · simp [act1,hn.ne',ρ,he]
  · intro _ a _ _ _
    apply normalize ι c₀ (m g.val) (q v) _ pos a
    change q v = (p ^ b) ^ (m g.val).toNat at hq
    rw [hq,← sqrtPower,Units.val_zpow_eq_zpow_val,map_zpow₀]
    have he : (m g.val) = ((m g.val).toNat : ℤ) := (Int.toNat_of_nonneg hpos.le).symm
    conv_lhs => rw [he,zpow_natCast]
    simp [c₀]
  intro x reps
  refine ⟨(eig x).1,?_⟩
  intro R _ y hy _
  exact trivialEigen tr y N (htr y hy) (RestrictedProduct.mulSingle K v) R

#print axioms trivialParameter
end LiuGlobalTransfer
