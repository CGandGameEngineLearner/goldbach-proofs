import Conjectures.LanglandsBridges.Assembly.LiuV4.BigPairs
import Conjectures.LanglandsBridges.Assembly.LiuV4.SourceTwistAuto
namespace LiuGlobalTransfer
open Form
set_option maxHeartbeats 120000000
set_option maxRecDepth 28000
set_option synthInstance.maxHeartbeats 300000
def EllipticShift : Prop := (by
  classical
  exact
  ∀ (p l n r:ℕ) [Fact p.Prime] [Fact l.Prime]
  (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
  [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
  [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι:k ≃+* ℂ),
  let I:= Fin n
  let J:= Fin r
  let X:= J → ℤ
  let M:= fun R:Type => Matrix I I R
  let pair:= fun a b:X => ∑ i,a i * b i
  let ev:= fun {R:Type} [Field R] (t:J → Rˣ) (x:X) => ∏ i,t i ^ x i
  let T:= fun {R:Type} [Field R] (w:I → X) (t:J → Rˣ) =>
  Matrix.diagonal fun i => (ev t (w i)).val
  let Z:= Bool × I × I
  let coord:= fun {R:Type} (a b:M R) (i:Z) =>
  if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
  let pin:= fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I → X) a (t:M R) => t ≠ 0∧
  (∀ i j,t i j ≠ 0 → m i - m j=a)∧
  ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
  (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
  (fun i => Polynomial.C (coord (1:M R) 1 i) +
  (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
  let model:= fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
  (w:I → X) (D:Finset (X × X)) =>
  let van:= fun f:MvPolynomial Z R =>
  ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
  let root:= fun a:X => a ≠ 0∧∃ A,pin G w a A
  (∀ f h,van (f*h) → van f ∨ van h)∧
  (∀ g:(M R)ˣ,(∀ f,van f → MvPolynomial.eval (coord g.val g.inv) f=0) → g∈G)∧
  (∀ N:Subgroup G,N.Normal → (∀ g∈N,(g.val.val-1)^n=0) → N=⊥)∧
  (∀ a:X,∃ e:I → ℤ,∀ j,a j=∑ i,e i * w i j)∧
  (∀ t:(J → Rˣ),∃ g∈G,g.val=T w t)∧
  (∀ g∈G,(∀ t:(J → Rˣ),Commute g.val (T w t)) → ∃ t,g.val=T w t)∧
  (∀ a b:X,(a,b)∈D ↔ (root a∧pair a b=2∧
  ∃ g∈G,∀ t:(J → Rˣ),g.val * T w t * g.inv =
  T w (fun i => t i / ev t a ^ b i)))
  let B:= AlgebraicClosure F
  let Γ:= B ≃ₐ[F] B
  let P:= {v:ValuationSubring F // IsDiscreteValuationRing v}
  let q:= fun v:P => Nat.card (IsLocalRing.ResidueField v.val)
  let c:= fun x:B => ∃ d:ℕ,0 < d∧x ^ (p ^ d)=x
  let geom:= {g:Γ | ∀ x,c x → g x=x}
  let W:= {g:Γ | ∃ d:ℕ,(∀ x,c x → g x=x ^ (p ^ d)) ∨
  (∀ x,c x → (g⁻¹) x=x ^ (p ^ d))}
  ∀ (S:Set (MvPolynomial Z ℤ)) (w u:I → X) (D:Finset (X × X)) (h:X)
  (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ)
  (V:P → ValuationSubring B) (σ τ:Γ →* Equiv.Perm I),
  let E:= fun v:P => (V v).valuation.Completion
  let O:= fun v:P => (Valued.v (R:= E v)).valuationSubring
  let inc:= fun v (x:B) => (↑(WithVal.toVal (V v).valuation x):E v)
  let desc:= fun a:M B => (∀ i j,IsSeparable F (a i j))∧∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
  let loc:= fun v => closure {a:M (E v) | ∃ b,desc b∧∀ i j,a i j=inc v (b i j)}
  let act:= fun (g:Γ) (a:M k) => Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
  let C:= fun g => σ g=1
  let eqs:= fun {R:Type} [Field R] (g:(M R)ˣ) =>
  ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
  let deg:= fun (a:X) i => pair (w i) a
  let pos:= D.filter fun d => 0 < pair d.1 h
  let fix:= fun a => ∀ g i,deg a (σ g i)=deg a i
  let simple:= fun d:X × X => d∈pos∧∀ a∈pos,∀ b∈pos,d.1 ≠ a.1 + b.1
  D ≠ ∅ → p ≠ l → 0 < n → (∀ g,g∈G ↔ eqs g) →
  model B G w D → model k L u (D.image Prod.swap) →
  (∀ d∈D,pair d.1 h ≠ 0) →
  IsOpen (σ.ker:Set Γ) → fix h →
  (∀ g:Γ,(C g ↔ τ g=1)∧
  (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j)∧
  (∀ x∈L,∃ y∈L,y.val=act g x.val)∧
  (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j))∧
  ((∀ i,w (σ g i)=w i) → C g)) →
  (∀ d,simple d → ∀ t,pin L u d.2 t → ∀ g,
  (∀ i,pair (w (σ g i)) d.2=pair (w i) d.2) → act g t=t) →
  (∀ d,simple d → ∀ t,pin G w d.1 t → ∀ g,
  (∀ i,pair d.1 (u (τ g i))=pair d.1 (u i)) → ∀ i j,t (σ g i) (σ g j)=t i j) →
  ∀ (b c:X) (G₀:Subgroup (M B)ˣ) (L₀:Subgroup (M k)ˣ),
  let wt:=fun i=>pair b (u i)
  let D₀:=D.filter fun d=>pair b d.2=0
  let cut:=fun v (x:(M (E v))ˣ)=> (eqs x∧x.val∈loc v)∧
  ∀ i j,deg c i ≠ deg c j → x.val i j=0
  fix c → (∀ g i,wt (τ g i)=wt i) →
  (∀ d∈pos,0 ≤ pair d.1 c∧0 ≤ pair b d.2) →
  (∀ d∈D,pair d.1 c=0 ↔ pair b d.2=0) →
  (∀ x,x∈G₀ ↔ (x∈G∧(∀ i j,deg c i ≠ deg c j → x.val i j=0))) →
  (∀ x,x∈L₀ ↔ (x∈L∧(∀ i j,wt i ≠ wt j → x.val i j=0))) →
  model B G₀ w D₀ → model k L₀ u (D₀.image Prod.swap) →
  ∀ ρ:Γ→L₀,
  let U:= {v:P | ∀ g∈(V v).inertiaSubgroup F,C g.val∧ρ g.val=1}
  let stable:= fun Y:Submodule k (I → k) =>
  ∀ g∈W,C g → ∀ x∈Y,(ρ g).val.val.mulVec x∈Y
  (∀ g∈W,∀ a∈W,(ρ (g*a)).val.val=(ρ g).val.val * act g (ρ a).val.val) →
  (∀ i j,ContinuousOn (fun g => (ρ g).val.val i j) geom) →
  let elliptic:= ∃ R:Finset L₀,∀ b:L₀,
  (∀ g∈W,b.val.val * (ρ g).val.val=(ρ g).val.val * act g b.val.val) →
  ∃ a∈R,b*a⁻¹∈Subgroup.center L₀∧∀ g,act g (b*a⁻¹).val.val=(b*a⁻¹).val.val
  (∀ v,(V v).comap (algebraMap F B)=v.val) → Uᶜ.Finite →
  (∀ Y,stable Y→∃ Y',stable Y'∧IsCompl Y Y') → elliptic →
  ∃ (η:Γ→L₀) (z:Γ→J→kˣ),
  let Uη:= {v:P | ∀ g∈(V v).inertiaSubgroup F,C g.val∧η g.val=1}
  let stableη:= fun Y:Submodule k (I → k) =>
  ∀ g∈W,C g → ∀ x∈Y,(η g).val.val.mulVec x∈Y
  (∀ g∈W,∀ a∈W,(η (g*a)).val.val=(η g).val.val * act g (η a).val.val) ∧
  (∀ i j,ContinuousOn (fun g => (η g).val.val i j) geom) ∧
  let ellipticη:= ∃ R:Finset L₀,∀ b:L₀,
  (∀ g∈W,b.val.val * (η g).val.val=(η g).val.val * act g b.val.val) →
  ∃ a∈R,b*a⁻¹∈Subgroup.center L₀∧∀ g,act g (b*a⁻¹).val.val=(b*a⁻¹).val.val
  Uη=U ∧ (∀ Y,stableη Y→∃ Y',stableη Y'∧IsCompl Y Y') ∧ ellipticη ∧
  (∃ R:Finset L₀,∀ g∈W,C g → ∃ a∈R,η g*a⁻¹∈commutator L₀) ∧
  (∀ g∈W,(ρ g).val.val=T u (z g)*(η g).val.val ∧
    ∀ a:L₀,T u (z g)*a.val.val=a.val.val*T u (z g)) ∧
  ∀ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
  let A:= RestrictedProduct (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
  let rat:= fun x:A => ∃ y,desc y∧∀ v i j,(x v).val.val i j=inc v (y i j)
  let rad:= fun b (x:A) => ∀ v i j,deg b i ≤ deg b j →
    (x v).val.val i j=(1:M (E v)) i j
  (∀ v g,g∈H v ↔ cut v g) →
  (∀ v,∀ g:H v,g∈K v ↔ ∀ i j,g.val.val i j∈O v∧g.val.inv i j∈O v) →
  ∃ ψ:A→*ℂˣ, IsLocallyConstant ψ ∧ (∀ x,rat x→ψ x=1) ∧
    (∀ x:A,(∀ v,x v∈K v)→ψ x=1) ∧ (∀ b x,rad b x→ψ x=1) ∧
    ∀ v∈U,
    let fr:= fun g:(V v).decompositionSubgroup F =>
      ∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1
    let base:= closure (Set.range fun x:F => inc v (algebraMap F B x))
    let unif:= fun t:E v => t∈base∧t ≠ 0∧(∀ x∈base,
      (x∈O v∧(x=0 ∨ x⁻¹ ∉ O v)) ↔ ∃ y∈base,y∈O v∧x=t*y)
    ∀ g,fr g→∀ t,unif t→∀ (a:H v) (e:X),
    (∀ i j,deg h i ≤ deg h j → a.val.val i j=if i=j then t ^ deg e i else 0) →
    (ψ (RestrictedProduct.mulSingle K v a)).val=∏ i,ι (z g.val i).val ^ e i)
section
variable {A H : Type} [Group A] [Group H]
theorem twistGenerator (ψ : A →* ℂˣ) (i : H →* A) (K : Subgroup H) (f : A → ℂ)
    (triv : ∀ a ∈ K, ψ (i a) = 1)
    (b : H) (R : Finset H) (hr : ∀ y ∈ R, y ∈ DoubleCoset.doubleCoset b K K)
    (φ : H → ℂ)
    (eq : (∑ y∈R, rightReg A (i y) f) = (∑ y∈R, φ y) • f) :
    (∑ y∈R, rightReg A (i y) (twistLinear ψ f)) =
      (∑ y∈R, (ψ (i y)).val * φ y) • twistLinear ψ f := by
  have value (y) (hy : y ∈ R) : ψ (i y) = ψ (i b) := by
    obtain ⟨u,hu,v,hv,rfl⟩ := hr y hy
    obtain ⟨x,hx,z,hz,rfl⟩ := hu
    obtain rfl : z = b := hz
    simp only [map_mul,triv x hx,triv v hv,one_mul,mul_one]
  simp_rw [twistShift]
  rw [Finset.sum_congr rfl (fun y hy => congrArg (fun t : ℂˣ => t.val • twistLinear ψ
    (rightReg A (i y) f)) (value y hy)), ← Finset.smul_sum,← map_sum,eq,map_smul,smul_smul]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun y hy => by rw [value y hy])
end

theorem ellipticByShift (fin : FiniteEll) (shift : EllipticShift) : EllipticTask := by
  classical
  intro p l n r hp hl F k hF hRat hFun hk hPad hAlg hak ι
    I J X M pair ev T Z coord pin model B Γ P q const geom W
    S w u D h G L V σ τ E O inc desc loc act C eqs deg pos fix simple
    hD hpl hn heq hG hL hr ho hh hd hpL hpG b c G₀ L₀ wt D₀ cut ib jb ab zb eb fb mb tb
    ρ U stable hco hcon elliptic hv hu hs he
  obtain ⟨η,z,co,ct,same,ss,ell,finite,move,character⟩ :=
    shift p l n r F k ι S w u D h G L V σ τ hD hpl hn heq hG hL hr ho hh hd hpL hpG
      b c G₀ L₀ ib jb ab zb eb fb mb tb ρ hco hcon hv hu hs he
  let Uη := {v : P | ∀ g ∈ (V v).inertiaSubgroup F, C g.val ∧ η g.val=1}
  change Uη = U at same
  have hu' : Uηᶜ.Finite := by rw [same]; exact hu
  obtain ⟨H,K,hH,hK,f,N,le,nz,inv,left,level,sm,adm,cusp,spec⟩ :=
    fin p l n r F k ι S w u D h G L V σ τ hD hpl hn heq hG hL hr ho hh hd hpL hpG
      b c G₀ L₀ ib jb ab zb eb fb mb tb η co ct hv hu' ss ell finite
  obtain ⟨rfl,van⟩ := cusp ell
  let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
  let rat := fun x:A => ∃ y,desc y∧∀ v i j,(x v).val.val i j=inc v (y i j)
  obtain ⟨ψ,lc,pr,ok,rad,localχ⟩ := character H K hH hK
  have auto : Automorphic rat f ⊥ := ⟨le,nz,inv,left,sm,adm⟩
  obtain ⟨le',nz',inv',left',sm',adm'⟩ := twistAuto ψ lc pr auto
  refine ⟨H,K,hH,hK,twistLinear ψ f,⊥,le',nz',inv',left',?_,sm',adm',?_,?_⟩
  · intro a ha hb
    have hψ : ψ a = 1 := by
      apply ok
      intro v
      by_cases e : v ∈ U
      · exact ha v e
      rw [hb v e]
      exact (K v).one_mem
    apply (twistFixed ψ a hψ f).mpr
    apply level a
    · intro v e
      exact ha v (same ▸ (show v ∈ Uη from e))
    · intro v e
      exact hb v (fun hv => e (show v ∈ Uη from same.symm ▸ hv))
  · refine fun _ => ⟨rfl,?_⟩
    intro d hd ne x
    obtain ⟨R,nr,mr,zr⟩ := van d hd ne x
    exact ⟨R,nr,mr,fun y hy => twistAverage ψ f R y x (fun a ha => rad d a (mr a ha)) (zr y hy)⟩
  intro v hv' fr base unif
  obtain ⟨gf,uf,all⟩ := spec v (show v ∈ Uη from same.symm ▸ hv')
  refine ⟨gf,uf,?_⟩
  intro g hg
  obtain ⟨gw,each⟩ := all g hg
  refine ⟨gw,?_⟩
  intro t ht upper
  obtain ⟨iw,y,φ,⟨a,d,unip,comm,mul⟩,norm,eigen⟩ := each t ht
  let i := RestrictedProduct.mulSingleMonoidHom K v
  have triv (a : H v) (ha : a ∈ K v) : ψ (i a) = 1 := by
    apply ok
    intro v'
    change RestrictedProduct.mulSingle K v a v' ∈ K v'
    by_cases h : v' = v
    · subst v'
      rwa [RestrictedProduct.mulSingle_eq_same]
    rw [RestrictedProduct.mulSingle_eq_of_ne K a h]
    exact (K v').one_mem
  let z₀ := z g.val
  refine ⟨iw,z₀*y,fun a => (ψ (i a)).val * φ a,?_,?_,?_⟩
  · obtain ⟨mv,central⟩ := move g.val gw
    let s := a.val.val * T u y * act g.val a.val.inv
    change d.val.val * s = s * act g.val d.val.val at comm
    change (η g.val).val.val = d.val.val * s at mul
    have tm : T u (z₀*y) = T u z₀ * T u y := by
      simp only [T,ev,Matrix.diagonal_mul_diagonal,Pi.mul_apply,mul_zpow,Finset.prod_mul_distrib,Units.val_mul]
    have se : a.val.val * T u (z₀*y) * act g.val a.val.inv = T u z₀ * s := by
      rw [tm,←mul_assoc,←central a]
      simp only [s,mul_assoc]
      rfl
    refine ⟨a,d,unip,?_,?_⟩
    · rw [se,←mul_assoc,←central d,mul_assoc,comm]
      simp only [s,mul_assoc]
      rfl
    · rw [mv,mul,se,←mul_assoc,central d,mul_assoc]
  · intro x e hx y' hy'
    dsimp only
    rw [map_mul i,map_mul ψ,triv y' hy',mul_one,norm x e hx y' hy']
    have val : (ψ (i x)).val = ∏ j,ι (z₀ j).val ^ e j := localχ v hv' g hg t ht x e hx
    rw [val]
    simp only [Pi.mul_apply,Units.val_mul,map_mul,mul_zpow,Finset.prod_mul_distrib,mul_assoc]
    rfl
  · intro x reps
    obtain ⟨ex,evx⟩ := eigen x
    exact ⟨ex,fun R hR => twistGenerator ψ i (K v) f triv x R hR.1 φ (evx R hR)⟩
#print axioms ellipticByShift
end LiuGlobalTransfer
