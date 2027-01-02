import Conjectures.LanglandsBridges.Assembly.LiuV4.TransferAction
namespace LiuGlobalTransfer
set_option maxHeartbeats 24000000
set_option maxRecDepth 9000
open Extension EnvB
theorem localModels : (by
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
    ∀ (E : Type) [Field E] [TopologicalSpace E] [T2Space E] [IsTopologicalDivisionRing E]
      (ι : B →+* E) (j : TMA.U (I n) E), ICv.good S j →
      ∀ A, Chart ι S (fun g => (d g).val) σ j A →
    ∃ (k : TMA.U (I m) E) (D' : Subgroup (TMA.U (I m) E)), ICv.good T' k ∧ ICv.coord k = applyP f j ∧
      Chart ι T' (fun g => (e (d g)).val) τ k D' ∧
      ∃ u : A ≃* D', Continuous u ∧ Continuous u.symm ∧
      (∀ x, ICv.coord (u x).val = applyP f x.val) ∧
      (∀ y, ICv.coord (u.symm y).val = applyP r' y.val) ∧
      (∀ (x : A) (O : Subring E), (∀ i, ICv.coord x.val i ∈ O) ↔ ∀ i, ICv.coord (u x).val i ∈ O) ∧
      (∀ (x : A) (v : G), x.val = j * ICv.mp ι v.val * j⁻¹ →
        (u x).val = k * ICv.mp ι (e v).val * k⁻¹)) := by
  classical
  intro p r hp F hF cp B Γ J X pair ev I M Z T coord pt act D h α pos simple model
    reg n m G H w u σ τ hn hm gm hm'
  obtain ⟨e,tor,mv,fw,bw,integ,compat⟩ := twistedModels p r B Γ D h α reg n m G H w u σ τ hn hm gm hm'
  choose f hf using fw
  choose r' hr using bw
  have hf' (x : G) : applyP f x.val = ICv.coord (e x).val := funext fun i => (hf i x).symm
  have hr' (y : H) : applyP r' y.val = ICv.coord (e.symm y).val := funext fun i => (hr i y).symm
  refine ⟨e,tor,mv,f,r',hf',hr',?_⟩
  intro S T' hg hh ho ht d ld sa ma
  have gs : stable G σ := by
    intro g x hx
    obtain ⟨y,hy,he⟩ := gm.2.2.2.2.2.2.2.2.2.1 g x hx
    exact ⟨y,hy,fun i j => by rw [he];simp [act]⟩
  have hs : stable H τ := by
    intro g x hx
    obtain ⟨y,hy,he⟩ := hm'.2.2.2.2.2.2.2.2.2.1 g x hx
    exact ⟨y,hy,fun i j => by rw [he];simp [act]⟩
  have ae (g : Γ) (x y : G) : y.val.val = tw (fun k => (d k).val) σ g x.val.val ↔
      (e y).val.val = tw (fun k => (e (d k)).val) τ g (e x).val.val := by
    rw [twistRel,twistRel]
    exact compat g g.toRingEquiv (d g) x y
  have se (x : G) : sep F x.val.val ↔ sep F (e x).val.val :=
    (Twisted.sepCoordinates (F := F) x.val).trans
      ((integ x (separableClosure F B).toSubalgebra.toSubring).trans
        (Twisted.sepCoordinates (F := F) (e x).val).symm)
  obtain ⟨sa',ma'⟩ := transferAction hg gs e d ae se sa ma
  refine ⟨sa',ma',fun x => and_congr (se x) (forall_congr' fun g => eq_comm.trans ((ae g x x).trans eq_comm)),?_⟩
  obtain ⟨b,hb⟩ := getFrame p ho hg gs (d := fun g => (d g).val) (ld.comp Subtype.val)
    (fun g => (d g).property) sa ma
  obtain ⟨c,hc⟩ := getFrame p ht hh hs (d := fun g => (e (d g)).val) (ld.comp (fun z => (e z).val))
    (fun g => (e (d g)).property) sa' ma'
  intro E fe te t2 td ι j hj A ha
  exact chartTransfer ι p ho ht hg hh e f hf' r' hr' (permutes_of_stable gs e mv)
    d hb hc j hj A ha
#print axioms localModels
end LiuGlobalTransfer
