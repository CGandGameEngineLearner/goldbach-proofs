import Conjectures.LanglandsBridgesLiu.Assembly.Line922
namespace LiuGlobalTransfer
set_option maxHeartbeats 100000000
set_option maxRecDepth 42000
set_option synthInstance.maxHeartbeats 300000

def ActiveStep : Prop := (by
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
∀ (u:I→ X) (V:P→ ValuationSubring B) (τ:Γ→* Equiv.Perm I),
  let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
  let packet:=fun (cp active:Prop) (L:Subgroup (M k)ˣ) (U₀:Set P) (z:P→ J→ kˣ) =>
  ∃ (S:Set (MvPolynomial Z ℤ)) (w:I→ X) (D:Finset (X×X)) (h:X)
    (G:Subgroup (M B)ˣ) (d:Γ→ G) (σ:Γ→* Equiv.Perm I),
  let E:=fun v:P=>(V v).valuation.Completion
  let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
  let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
  let tw:=fun (a:G) (g:Γ) (x:M B)=>a.val.val*(Matrix.of fun i j=>
  g (x (σ g⁻¹ i) (σ g⁻¹ j)))*a.val.inv
  let sep:=fun x:M B=>∀ i j,IsSeparable F (x i j)
  let desc:=fun (e:Γ→ G) x=>sep x∧∀ g,tw (e g) g x=x
  let localSet:=fun e v=>closure {a:M (E v) | ∃ b,desc e b∧∀ i j,a i j=inc v (b i j)}
  let C:=fun g=>σ g=1
  let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ)=>
∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (cd g.val g.inv) f=0
  let dg:=fun (a:X) i=>pr (w i) a
  let pos:=D.filter fun d=>0 < pr d.1 h
  let fix:=fun a=>∀ g i,dg a (σ g i)=dg a i
  let si:=fun d:X×X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
  p≠l∧ 0 < n∧ (∀ g,g∈G↔eqs g)∧
  md B G w D∧ md k L u (D.image Prod.swap)∧
  (∀ d∈D,pr d.1 h≠0)∧
  IsOpen (σ.ker:Set Γ)∧ fix h∧
  (∀ g:Γ,(C g↔τ g=1)∧
  (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j)∧
  (∀ x∈L,∃ y∈L,y.val=act g x.val)∧
  (∀ i j,pr (w (σ g i)) (u (τ g j))=pr (w i) (u j))∧
  ((∀ i,w (σ g i)=w i)→ C g))∧
  (∀ d,si d→∀ t,pin L u d.2 t→∀ g,
  (∀ i,pr (w (σ g i)) d.2=pr (w i) d.2)→ act g t=t)∧
  (∀ d,si d→∀ t,pin G w d.1 t→∀ g,
  (∀ i,pr d.1 (u (τ g i))=pr d.1 (u i))→∀ i j,t (σ g i) (σ g j)=t i j)∧
  IsLocallyConstant d∧
  (∀ g x,x∈G→ sep x.val→ sep (tw (d g) g x.val))∧
  (∀ g h,∀ x∈G,tw (d (g*h)) (g*h) x.val=tw (d g) g (tw (d h) h x.val))∧
  (∀ v,(V v).comap (algebraMap F B)=v.val)∧
∃ (j:∀ v,(M (E v))ˣ) (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
  let qs:=fun v (a:(M (E v))ˣ)=>eqs a∧∀ x:(M (E v))ˣ,eqs x→
  (a.inv*x.val*a.val∈localSet d v↔x.val∈localSet (fun _=>1) v)
  (∀ v,eqs (j v)∧((∃ a,qs v a)→ qs v (j v)))∧
  (∀ᶠ v in Filter.cofinite,∀ a b,(j v).val a b∈O v∧(j v).inv a b∈O v)∧
  (∀ v g,g∈H v↔eqs g∧(j v).inv*g.val*(j v).val∈localSet d v)∧
  (∀ v,∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v)∧
  let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
  let rat:=fun x:A=>∃ y,desc d y∧∀ v,
  (x v).val.val=(j v).val*(Matrix.of fun a b=>inc v (y a b))*(j v).inv
  let tr:=fun (a:A) (f:A→ ℂ) (x:A)=>f (x*a)
  let span:=fun f=>Submodule.span ℂ (Set.range fun a=>tr a f)
∃ (f:A→ ℂ) (N:Submodule ℂ (A→ ℂ)),
  let U:={v:P | qs v (j v)∧(∀ g∈(V v).inertiaSubgroup F,C g.val)∧
∃ z∈span f,z∉N∧∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N}
  N≤ span f∧ f∉N∧ (∀ g∈N,∀ a,tr a g∈N)∧ (∀ b,rat b→∀ x,f (b*x)=f x)∧
  (∀ g∈span f,IsLocallyConstant (fun a=>tr a g)∧(g∉N→ span g ⊔ N=span f))∧
  (∀ J:Subgroup A,IsOpen (J:Set A)→∃ Y:Submodule ℂ (A→ ℂ),
  FiniteDimensional ℂ Y∧∀ g∈span f,(∀ j∈J,tr j g=g)→ g∈Y)∧
  U = U₀ ∧ Uᶜ.Finite ∧ (∀ v∈U,
  let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
  let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
  (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
  (∃ t,unif t)∧∀ t,unif t→
  let upper:=fun (b:H v) (e:X)=>∀ i j,dg h i≤dg h j→
  b.val.val i j=if i=j then t^dg e i else 0
  (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a)∧
∃ φ:H v→ ℂ,
  (∀ b e,upper b e→
∀ a∈K v,φ (b*a)=(∏ i,ι (z v i).val^e i) *
  (Real.sqrt (q v:ℝ):ℂ)^(-(∑ d∈pos,pr d.1 e)))∧
∀ b:H v,
  let reps:=fun R:Finset (H v)=>
  (∀ a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v))∧
∀ a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v)→
∃! y:↥R,y.val⁻¹*a∈K v
  (∃ R,reps R)∧∀ R,reps R→
∀ z∈span f,(∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N)→
  (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) z) - (∑ y∈R,φ y) • z∈N)∧
  let ch:=fun (b:X) (a:G) (t:Fˣ)=>a.val.val *
  (Matrix.diagonal fun i=>(algebraMap F B t.val)^dg b i) * a.val.inv
  let rad:=fun (b:X) (a:G) (x:A)=>∀ v:P,
  let y:=(j v).val * (Matrix.of fun i j=>inc v (a.val.val i j))
  let yi:=(Matrix.of fun i j=>inc v (a.val.inv i j)) * (j v).inv
  ∀ i j,dg b i ≤ dg b j→(yi*(x v).val.val*y) i j=(1:M (E v)) i j
  let cusp:=N=⊥ ∧ ∀ b:X,(∃ e∈D,pr e.1 b ≠ 0)→∀ a:G,
  sep a.val.val→(∀ t:Fˣ,desc d (ch b a t))→∀ x:A,∃ R:Finset A,
  R.Nonempty ∧ (∀ y∈R,rad b a y) ∧ ∀ z:A,rad b a z→(∑ y∈R,f (y*z*x))=0
  (cp→cusp) ∧ (active→D.Nonempty ∧ ¬cusp)
  ∀ L U z,packet False True L U z→
  ∃ L₀ U₀ z₀,(packet True False L₀ U₀ z₀ ∨ (packet False False L₀ U₀ z₀ ∧ L₀ < L)) ∧ L₀ ≤ L ∧ U ⊆ U₀ ∧
  ∀ v∈U,∀ g:(V v).decompositionSubgroup F,
    (∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1) →
    ∃ a:L,T u (z₀ v)=a.val.val * T u (z v) * act g.val a.val.inv)


theorem stepByActive (s : ActiveStep) : SupportStep := by
  classical
  unfold SupportStep
  intro p l n r hp hl F k hf alg ff nk ak ak' ic ι I J X M pr ev T Z cd pin md B Γ P q u V τ act packet
    L U z hpacket
  obtain ⟨S,w,D,h,G,d,σ,hpl,hn,heq,gm,lm,hr,op,fx,eq,pl,pg,ld,ds,dc,hv,
    j,H,K,hj,hi,hh,hk,f,N,ns,fn,nt,ratf,lc,adm,good,hu,hz,cusp⟩ := hpacket
  have done : packet True L U z →
      ∃ L₀ U₀ z₀,(packet True L₀ U₀ z₀ ∨ (packet False L₀ U₀ z₀ ∧ L₀ < L)) ∧ L₀ ≤ L ∧ U ⊆ U₀ ∧
        ∀ v∈U,∀ g:(V v).decompositionSubgroup F,
          (∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1) →
          ∃ a:L,T u (z₀ v)=a.val.val * T u (z v) * act g.val a.val.inv := by
    intro cp
    refine ⟨L,U,z,.inl cp,le_rfl,Set.Subset.rfl,fun v _ g _ => ⟨1,?_⟩⟩
    have e : act g.val (1:M k) = 1 := by
      ext i j
      change (1 : Matrix (Fin n) (Fin n) k) (τ g.val⁻¹ i) (τ g.val⁻¹ j) = (1 : Matrix (Fin n) (Fin n) k) i j
      simp [Matrix.one_apply]
    change _ = (1:M k) * _ * act g.val 1
    rw [e,one_mul,mul_one]
  by_cases hd : D.Nonempty
  · by_cases cp : packet True L U z
    · exact done cp
    obtain ⟨L₀,U₀,z₀,out,sub,gu,tw⟩ := s p l n r F k ι u V τ L U z
      ⟨S,w,D,h,G,d,σ,hpl,hn,heq,gm,lm,hr,op,fx,eq,pl,pg,ld,ds,dc,hv,
        j,H,K,hj,hi,hh,hk,f,N,ns,fn,nt,ratf,lc,adm,good,hu,hz,cusp,fun _ => ⟨hd,
        fun ok => cp ⟨S,w,D,h,G,d,σ,hpl,hn,heq,gm,lm,hr,op,fx,eq,pl,pg,ld,ds,dc,hv,
          j,H,K,hj,hi,hh,hk,f,N,ns,fn,nt,ratf,lc,adm,good,hu,hz,fun _ => ok⟩⟩⟩
    refine ⟨L₀,U₀,z₀,?_,sub,gu,tw⟩
    rcases out with cp' | ⟨smaller,lt⟩
    · left
      obtain ⟨S₀,w₀,D₀,h₀,G₀,d₀,σ₀,pl₀,hn₀,heq₀,gm₀,lm₀,hr₀,op₀,fx₀,eq₀,pL₀,pG₀,ld₀,ds₀,dc₀,hv₀,j₀,H₀,K₀,hj₀,hi₀,hh₀,hk₀,f₀,N₀,ns₀,fn₀,nt₀,rt₀,lc₀,adm₀,good₀,hu₀,hz₀,cusp₀,_⟩ := cp'
      exact ⟨S₀,w₀,D₀,h₀,G₀,d₀,σ₀,pl₀,hn₀,heq₀,gm₀,lm₀,hr₀,op₀,fx₀,eq₀,pL₀,pG₀,ld₀,ds₀,dc₀,hv₀,j₀,H₀,K₀,hj₀,hi₀,hh₀,hk₀,f₀,N₀,ns₀,fn₀,nt₀,rt₀,lc₀,adm₀,good₀,hu₀,hz₀,cusp₀⟩
    · refine .inr ⟨?_,lt⟩
      obtain ⟨S₀,w₀,D₀,h₀,G₀,d₀,σ₀,pl₀,hn₀,heq₀,gm₀,lm₀,hr₀,op₀,fx₀,eq₀,pL₀,pG₀,ld₀,ds₀,dc₀,hv₀,j₀,H₀,K₀,hj₀,hi₀,hh₀,hk₀,f₀,N₀,ns₀,fn₀,nt₀,rt₀,lc₀,adm₀,good₀,hu₀,hz₀,cusp₀,_⟩ := smaller
      exact ⟨S₀,w₀,D₀,h₀,G₀,d₀,σ₀,pl₀,hn₀,heq₀,gm₀,lm₀,hr₀,op₀,fx₀,eq₀,pL₀,pG₀,ld₀,ds₀,dc₀,hv₀,j₀,H₀,K₀,hj₀,hi₀,hh₀,hk₀,f₀,N₀,ns₀,fn₀,nt₀,rt₀,lc₀,adm₀,good₀,hu₀,hz₀,cusp₀⟩
  apply done
  have empty : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hd
  let E:=fun v:P=>(V v).valuation.Completion
  let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
  let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
  let tw:=fun (a:G) (g:Γ) (x:M B)=>a.val.val*(Matrix.of fun i j=>
    g (x (σ g⁻¹ i) (σ g⁻¹ j)))*a.val.inv
  let sep:=fun x:M B=>∀ i j,IsSeparable F (x i j)
  let desc:=fun (e:Γ→ G) x=>sep x∧∀ g,tw (e g) g x=x
  let localSet:=fun e v=>closure {a:M (E v) | ∃ b,desc e b∧∀ i j,a i j=inc v (b i j)}
  let C:=fun g=>σ g=1
  let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ)=>
    ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (cd g.val g.inv) f=0
  let qs:=fun v (a:(M (E v))ˣ)=>eqs a∧∀ x:(M (E v))ˣ,eqs x→
    (a.inv*x.val*a.val∈localSet d v↔x.val∈localSet (fun _=>1) v)
  let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
  let rat:=fun x:A=>∃ y,desc d y∧∀ v,
    (x v).val.val=(j v).val*(Matrix.of fun a b=>inc v (y a b))*(j v).inv
  let tr:=fun (a:A) (f:A→ ℂ) (x:A)=>f (x*a)
  let span:=fun f=>Submodule.span ℂ (Set.range fun a=>tr a f)
  have : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  have modG : TcV.Model G w := by
    have h0 : md B G w ∅ := by rw [← empty]; exact gm
    exact h0
  have eqG : ∀ g,g ∈ G ↔ TcV.Eqs S g := heq
  have comm (v : P) (x y : H v) : x*y = y*x := by
    have : CharP (E v) p := CharP.of_ringHom_of_ne_zero (TMA.coeV (V v)) p hp.out.ne_zero
    have diag (a : H v) : ∃ t : Fin r → (E v)ˣ, a.val.val = TcV.T w t :=
      (TcV.transfer modG eqG a.val (ringChar.eq (E v) p)).mp ((hh v a.val).mp a.property).1
    obtain ⟨b,hb⟩ := diag x
    obtain ⟨a,ha⟩ := diag y
    apply Subtype.ext
    apply Units.ext
    change x.val.val * y.val.val = y.val.val * x.val.val
    rw [hb,ha]
    unfold TcV.T
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    exact funext fun i => mul_comm _ _
  have commA (x y : A) : x*y = y*x :=
    RestrictedProduct.ext _ _ fun v => comm v (x v) (y v)

  have auto : Form.Automorphic rat f N := ⟨ns,fn,nt,ratf,lc,adm⟩
  obtain ⟨φ,autoφ,fixφ,sumφ⟩ := Form.abelianLift auto commA
  obtain ⟨leφ,neφ,invφ,rtφ,smφ,admφ⟩ := autoφ
  let goodSet := fun (b : A → ℂ) (Q : Submodule ℂ (A → ℂ)) =>
    {v:P | qs v (j v)∧(∀ g∈(V v).inertiaSubgroup F,C g.val)∧
      ∃ z∈span b,z∉Q∧∀ a∈K v,tr (RestrictedProduct.mulSingle K v a) z-z∈Q}
  have same : goodSet φ ⊥ = goodSet f N := by
    ext v
    exact and_congr_right' (and_congr_right' (fixφ (H v) (RestrictedProduct.mulSingle K v) (fun a => a ∈ K v)).symm)
  refine ⟨S,w,D,h,G,d,σ,hpl,hn,heq,gm,lm,hr,op,fx,eq,pl,pg,ld,ds,dc,hv,
    j,H,K,hj,hi,hh,hk,φ,⊥,leφ,neφ,invφ,rtφ,smφ,admφ,same.trans good,?_,?_,?_⟩
  · change (goodSet φ ⊥)ᶜ.Finite
    rw [same]
    exact hu
  · intro v hv'
    have hvf : v ∈ goodSet f N := same ▸ hv'
    obtain ⟨g,hg,ng,fixed⟩ := hvf.2.2
    refine ⟨(hz v hvf).1,?_⟩
    intro t ht
    obtain ⟨iwa,ψ,values,hecke⟩ := (hz v hvf).2 t ht
    refine ⟨iwa,ψ,values,fun b => ⟨(hecke b).1,?_⟩⟩
    intro R hR y hy _
    exact sumφ (H v) R (RestrictedProduct.mulSingle K v) (∑ x∈R,ψ x) g hg ng
      ((hecke b).2 R hR g hg fixed) y hy
  · refine fun _ => ⟨rfl,?_⟩
    rintro b ⟨e,he,_⟩
    exact (hd ⟨e,he⟩).elim
#print axioms stepByActive
end LiuGlobalTransfer
