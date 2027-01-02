import Conjectures.LanglandsBridges.Assembly.LiuV4.RatTransfer
namespace LiuGlobalTransfer
set_option maxHeartbeats 24000000
set_option maxRecDepth 9000
open Extension EnvB
theorem adelicModels : (by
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

    ∀ (P : Type) (E : P → Type) [∀ v, Field (E v)] [∀ v, TopologicalSpace (E v)]
      [∀ v, T2Space (E v)] [∀ v, IsTopologicalDivisionRing (E v)]
      (ι : ∀ v, B →+* E v) (j : ∀ v, TMA.U (I n) (E v)), (∀ v, ICv.good S (j v)) →
      ∀ A : ∀ v, Subgroup (TMA.U (I n) (E v)),
      (∀ v, Chart (ι v) S (fun g => (d g).val) σ (j v) (A v)) →
    ∃ (k : ∀ v, TMA.U (I m) (E v)) (D' : ∀ v, Subgroup (TMA.U (I m) (E v)))
      (w : ∀ v, A v ≃ₜ* D' v),
      (∀ v, ICv.good T' (k v) ∧ ICv.coord (k v) = applyP f (j v) ∧
        Chart (ι v) T' (fun g => (e (d g)).val) τ (k v) (D' v)) ∧
      (∀ v x, ICv.coord (w v x).val = applyP f x.val) ∧
      (∀ v y, ICv.coord ((w v).symm y).val = applyP r' y.val) ∧
      (∀ v (x : A v) (O : Subring (E v)),
        (∀ i, ICv.coord x.val i ∈ O) ↔ ∀ i, ICv.coord (w v x).val i ∈ O) ∧
      (∀ x : ∀ v, A v, RatChart ι d σ j (fun v => (x v).val) ↔
        RatChart ι (e ∘ d) τ k (fun v => (w v (x v)).val))) := by
  classical
  intro p r hp F hF cp B Γ J X pair ev I M Z T coord pt act D h α pos simple model
    reg n m G H w u σ τ hn hm gm hm'
  obtain ⟨e,tor,mv,f,r',hf,hr,step⟩ := localModels p r F D h α reg n m G H w u σ τ hn hm gm hm'
  refine ⟨e,tor,mv,f,r',hf,hr,?_⟩
  intro S T' hg hh ho ht d ld sa ma
  obtain ⟨sa',ma',fix,go⟩ := step S T' hg hh ho ht d ld sa ma
  refine ⟨sa',ma',fix,?_⟩
  intro P E fe te t2 td ι j hj A ha
  choose k D' hk using fun v => go (E v) (ι v) (j v) (hj v) (A v) (ha v)
  choose a hA using fun v => (hk v).2.2.2
  let z : ∀ v, A v ≃ₜ* D' v := fun v =>
    { toMulEquiv := a v, continuous_toFun := (hA v).1, continuous_invFun := (hA v).2.1 }
  refine ⟨k,D',z,fun v => ⟨(hk v).1,(hk v).2.1,(hk v).2.2.1⟩,
    fun v => (hA v).2.2.1,fun v => (hA v).2.2.2.1,fun v => (hA v).2.2.2.2.1,?_⟩
  exact ratTransfer ι hg hh e d fix j k hj (fun v => (hk v).1) A D'
    (fun v x hx => (((ha v) x).mp hx).1)
    (fun v x hx => (((hk v).2.2.1 x).mp hx).1)
    a (fun v => (hA v).2.2.2.2.2)
    (fun v => ratMem (ι v) hg d (j v) (hj v) (A v) (ha v))
#print axioms adelicModels
end LiuGlobalTransfer
