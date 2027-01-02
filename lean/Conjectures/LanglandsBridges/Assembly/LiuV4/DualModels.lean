import Conjectures.LanglandsBridges.Assembly.LiuV4.DualParameter
namespace LiuGlobalTransfer
open LiuGlobalTransfer.Dual
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
theorem dualModels : (by
  classical
  exact
  ∀ (r:ℕ) (B:Type) [Field B] [IsAlgClosed B] [CharZero B] [TopologicalSpace B] [IsTopologicalDivisionRing B]
    (Γ:Type) [Group Γ] [TopologicalSpace Γ],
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
    (∀ g:(M n)ˣ,(∀ f,van f→ MvPolynomial.eval (pt g) f=0)→ g∈G) ∧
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

    Poly e ∧ Poly e.symm ∧
    ∀ (ρ : Γ → G) (W : Set Γ),
    (Cocy W σ ρ ↔ Cocy W τ (e ∘ ρ)) ∧
    (Ell W σ ρ ↔ Ell W τ (e ∘ ρ)) ∧
    (∀ (g : Γ) (z : J → Bˣ), Sat σ g (ρ g) (T w z) ↔ Sat τ g (e (ρ g)) (T u z)) ∧
    (∀ (P : Type) (Inertia : P → Set Γ),
      {v | ∀ g ∈ Inertia v, ρ g = 1} = {v | ∀ g ∈ Inertia v, e (ρ g) = 1}) ∧
    ((∀ g, σ g = 1 ↔ τ g = 1) →
      (∀ g x y z, Jord σ g x y z ↔ Jord τ g (e x) (e y) (e z)) ∧
      (∀ (K : Type) [Field K] [Algebra K B] [Algebra.IsAlgebraic K B]
          (ι : B ≃+* ℂ) (geom : Set Γ), (∃ A : Subgroup Γ, (A : Set Γ) = W) →
        (Param K W geom σ ρ ↔ Param K W geom τ (e ∘ ρ))))) := by
  classical
  intro r B fld alg cz top td Γ grp tg J X pair ev I M Z T coord pt act D h α pos simple model reg
    n m G H w u σ τ hn hm hg hh
  obtain ⟨e,tor,mv,fw,bw⟩ := dualIso r B Γ D h α reg n m G H w u σ τ hn hm hg hh
  have a : Stable G σ := hg.2.2.2.2.2.2.2.2.2.1
  have b : Stable H τ := hh.2.2.2.2.2.2.2.2.2.1
  have ht : Equivariance σ τ e := mv
  refine ⟨e,tor,mv,fw,bw,?_⟩
  intro ρ W
  refine ⟨cocycle W a b e ht ρ,elliptic W a b e ht ρ,?_,?_,?_⟩
  · intro g z
    obtain ⟨x,hx,he⟩ := hg.2.2.2.2.1 z
    let t : G := ⟨x,hx⟩
    have ht₁ : (e t).val.val = T u z := tor z t he
    rw [← ht₁,← he]
    exact satake a b e ht fw bw g (ρ g) t
  · intro P Inertia
    ext v
    simp
  intro hk
  constructor
  · intro g x y z
    refine ⟨jordanMap a b e fw ht hk g x y z,fun h => ?_⟩
    simpa only [e.symm_apply_apply] using
      jordanMap b a e.symm bw (ht.symm a b) (fun g => (hk g).symm) g (e x) (e y) (e z) h
  · rintro K _ _ _ ι geom ⟨A,rfl⟩
    exact params K ι A geom a b e ht fw bw hk ρ
#print axioms dualModels
end LiuGlobalTransfer
