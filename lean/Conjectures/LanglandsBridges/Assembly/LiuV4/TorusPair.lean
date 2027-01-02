import Conjectures.LanglandsBridges.Assembly.LiuV4.TorusChevalley
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions
namespace LiuGlobalTransfer
set_option maxHeartbeats 45000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 200000
def TorusRaw : Prop := (by
  classical
  exact
    ∀ (r p:ℕ) [Fact p.Prime] (B k:Type) [Field B] [IsAlgClosed B] [CharP B p]
      [Field k] [IsAlgClosed k] [CharZero k],
    let J:=Fin r
    let X:=J→ ℤ
    let pair:=fun a b:X=>∑ i,a i * b i
    ∀ (D:Finset (X × X)),
    (∀ d∈D,pair d.1 d.2=2) →
    (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) →
    (∀ d∈D,∀ e∈D,
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D) →
    (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) →
    D = ∅ → ∃ n m:ℕ,
    let M:=fun (R:Type) (s:ℕ)=>Matrix (Fin s) (Fin s) R
    let Z:=fun s:ℕ=>Bool × Fin s × Fin s
    let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
    let T:=fun {R:Type} [Field R] {s:ℕ} (w:Fin s→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i=>(ev t (w i)).val
    let coord:=fun {R:Type} {s:ℕ} (a b:M R s) (i:Z s) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin:=fun {R:Type} [Field R] {s:ℕ} (H:Subgroup (M R s)ˣ) (m:Fin s→ X) a (t:M R s)=>t≠0 ∧
      (∀ i j,t i j≠0→ m i - m j=a) ∧
      ∀ f:MvPolynomial (Z s) R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
          (fun i=>Polynomial.C (coord (1:M R s) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model:=fun {R:Type} [Field R] {s:ℕ} (G:Subgroup (M R s)ˣ)
        (w:Fin s→ X) (D:Finset (X × X)) =>
      let van:=fun f:MvPolynomial (Z s) R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root:=fun a:X=>a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f∨van h) ∧
      (∀ g:(M R s)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G) ∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^s=0)→ N=⊥) ∧
      (∀ a:X,∃ e:Fin s→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔(root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i)))
    ∃ (S:Set (MvPolynomial (Z n) ℤ)) (w:Fin n→ X) (u:Fin m→ X)
      (G:Subgroup (M B n)ˣ) (L:Subgroup (M k m)ˣ),
    let eqs:=fun (g:(M B n)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (coord g.val g.inv) f=0
    0 < n ∧ 0 < m ∧ (∀ g,g∈G↔eqs g) ∧ model G w D ∧ model L u (D.image Prod.swap))

theorem torusRaw : TorusRaw := by
  classical
  unfold TorusRaw
  intro r p hp B k hb hba hbp hk hka hkz J X pair D two unique refl reduced nil
  have pair_comm (x y : X) : pair x y = pair y x := by
    unfold pair
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have swap_two : ∀ d ∈ D.image Prod.swap, pair d.1 d.2 = 2 := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
    exact (pair_comm x.2 x.1).trans (two x hx)
  have swap_unique : ∀ d ∈ D.image Prod.swap, ∀ e ∈ D.image Prod.swap,
      (d.1 = e.1 ∨ d.2 = e.2) → d = e := by
    intro d hd e he h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp he
    exact congrArg Prod.swap (unique x hx y hy h.symm)
  have swap_refl : ∀ d ∈ D.image Prod.swap, ∀ e ∈ D.image Prod.swap,
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2) ∈ D.image Prod.swap := by
    intro d hd e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp he
    refine Finset.mem_image.mpr ⟨_,refl x hx y hy,?_⟩
    simp only [Prod.swap, pair_comm y.2 x.1, pair_comm x.2 y.1]
  have swap_reduced : ∀ d ∈ D.image Prod.swap, ∀ e ∈ D.image Prod.swap,
      e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2 := by
    intro d hd e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp he
    exact (reduced x hx y hy).symm
  obtain ⟨n,w,G,hn,gm,eq⟩ := torusChevalley r B D two unique refl reduced nil
  obtain ⟨m,u,L,hm,lm,_⟩ := torusChevalley r k (D.image Prod.swap) swap_two swap_unique swap_refl swap_reduced (by simp [nil])
  obtain ⟨S,hS⟩ := eq (by rw [ringChar.eq B p]; exact hp.out.ne_zero)
  exact ⟨n,m,S,w,u,G,L,hn,hm,hS,gm,lm⟩
def TorusPaired : Prop := (by
  classical
  exact
    ∀ (r p:ℕ) [Fact p.Prime] (B k:Type) [Field B] [IsAlgClosed B] [CharP B p]
      [Field k] [IsAlgClosed k] [CharZero k] (Γ:Type) [Group Γ] [TopologicalSpace Γ],
    let J:=Fin r
    let X:=J→ ℤ
    let pair:=fun a b:X=>∑ i,a i * b i
    ∀ (D:Finset (X × X)) (h:X) (α β:Γ →* (X ≃ₗ[ℤ] X)),
    (∀ d∈D,pair d.1 d.2=2) →
    (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) →
    (∀ d∈D,∀ e∈D,
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D) →
    (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) →
    (∀ d∈D,pair d.1 h≠0) →
    (∀ g:Γ,∀ x y:X,pair (α g x) (β g y)=pair x y) →
    (∀ g:Γ,∀ d∈D,(α g d.1,β g d.2)∈D) →
    (∀ g:Γ,β g h=h) →
    Set.Finite (Set.range α) → IsOpen (α.ker:Set Γ) →
    D = ∅ → ∃ n:ℕ,
    let I:=Fin n
    let M:=fun R:Type=>Matrix I I R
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
    ∃ (S:Set (MvPolynomial Z ℤ)) (w u:I→ X)
      (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ) (σ τ:Γ →* Equiv.Perm I),
    let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
    let C:=fun g=>σ g=1
    let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg:=fun (a:X) i=>pair (w i) a
    let pos:=D.filter fun d=>0 < pair d.1 h
    let fix:=fun a=>∀ g i,deg a (σ g i)=deg a i
    let simple:=fun d:X × X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
    0 < n ∧ (∀ g,g∈G↔eqs g) ∧
    model B G w D ∧ model k L u (D.image Prod.swap) ∧
    (∀ g i,w (σ g i)=α g (w i) ∧ u (τ g i)=β g (u i)) ∧
    (∀ g:Γ,C g ↔ α g=1) ∧
    IsOpen (σ.ker:Set Γ) ∧ fix h ∧
    (∀ g:Γ,(C g↔τ g=1) ∧
      (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L,∃ y∈L,y.val=act g x.val) ∧
      (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i,w (σ g i)=w i)→ C g)) ∧
    (∀ d,simple d→ ∀ t,pin L u d.2 t→ ∀ g,
      (∀ i,pair (w (σ g i)) d.2=pair (w i) d.2)→ act g t=t) ∧
    (∀ d,simple d→ ∀ t,pin G w d.1 t→ ∀ g,
      (∀ i,pair d.1 (u (τ g i))=pair d.1 (u i))→ ∀ i j,t (σ g i) (σ g j)=t i j))
theorem torusPaired : TorusPaired := by
  classical
  unfold TorusPaired
  intro r p hp B k hb ab cp hk ak cz Γ gg tg J X pair D h α β two unique refl reduced reg dual stable fixed finite op nil
  have pins : PinnedDual := Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions
  obtain ⟨n,m,S,w,u,G,L,hn,hm,eq,gm,lm⟩ := torusRaw r p B k D two unique refl reduced nil
  let pos := D.filter fun d => 0 < pair d.1 h
  let base := pos.filter fun d => ∀ x ∈ pos, ∀ y ∈ pos, d.1 ≠ x.1 + y.1
  have co (g : Γ) (x : X) : pair (α g x) h = pair x h := by
    have e := dual g x h
    rw [fixed g] at e
    exact e
  have iffD (g : Γ) (x y : X) : (α g x,β g y) ∈ D ↔ (x,y) ∈ D := by
    refine ⟨fun he => ?_,fun he => stable g (x,y) he⟩
    have hh := stable g⁻¹ _ he
    simpa using hh
  have both (g : Γ) (x y : X) :
      ((α g x,β g y) ∈ D ↔ (x,y) ∈ D) ∧ ((α g x,β g y) ∈ pos ↔ (x,y) ∈ pos) := by
    exact ⟨iffD g x y, by simp only [pos, Finset.mem_filter, iffD, co]⟩
  have fa : Finite ↥(α.range) := finite
  unfold PinnedDual at pins
  obtain ⟨fb,ker,_,_,left,right⟩ := pins Γ r D h α β fa reg dual both
  obtain ⟨⟨pG,hpG,prime⟩,go⟩ := left B n G w hn gm
  obtain ⟨⟨pL,hpL,_⟩,lo⟩ := right k m L u hm lm
  obtain ⟨a,⟨torG,F,polyG,_⟩,_,finG,kG,dG,intG⟩ := go pG hpG
  obtain ⟨b,⟨torL,Q,polyL,_⟩,_,finL,kL,dL,_⟩ := lo pL hpL
  have opG : IsOpen (a.ker : Set Γ) := by
    rw [show (a.ker : Set Γ) = α.ker from Set.ext kG]
    exact op
  have opL : IsOpen (b.ker : Set Γ) := by
    rw [show (b.ker : Set Γ) = α.ker from Set.ext fun g => (kL g).trans (ker g).symm]
    exact op
  let N := Nat.card ↥(a.range) * n + Nat.card ↥(b.range) * m + 1
  obtain ⟨H,W,e,σ,modelG,opened,kerG,wtG,faith,eqG,integ,pinG⟩ :=
    LiuLocal.orbitPinning B Γ r n G w D a α F hn finG gm polyG torG opG
      (fun g => (kG g).mpr) (base.image Prod.fst : Finset X)
      (fun x hx t ht g hg => Matrix.ext fun i j => (dG F polyG g x hx i j).2 t ht hg)
      N (by unfold N; omega)
  obtain ⟨H',U,e',τ,modelL,_,kerL,wtL,_,eqL,_,pinL⟩ :=
    LiuLocal.orbitPinning k Γ r m L u (D.image Prod.swap) b β Q hm finL lm polyL torL opL
      (fun g => (kL g).mpr) (base.image Prod.snd : Finset X)
      (fun x hx t ht g hg => Matrix.ext fun i j => (dL Q polyL g x hx i j).2 t ht hg)
      N (by unfold N; omega)
  have nc : ringChar B ≠ 0 := by rw [ringChar.eq B p]; exact hp.out.ne_zero
  obtain ⟨pol,hpol⟩ := intG nc ⟨S,eq⟩ (prime nc ⟨S,eq⟩)
  obtain ⟨S',defH⟩ := integ ⟨S,eq⟩ (fun g i => ⟨pol g i, fun x => (hpol g x i).symm⟩)
  have keys (g : Γ) : σ g = 1 ↔ α g = 1 := (kerG g).trans (kG g)
  refine ⟨N,S',W,U,H,H',σ,τ,?_⟩
  intro act C eqs deg pos' fix' simple
  refine ⟨by unfold N;omega,defH,modelG,modelL,
    fun g i => ⟨wtG g i,wtL g i⟩,keys,opened,?_,?_,?_,?_⟩
  · intro g i
    change pair (W (σ g i)) h = pair (W i) h
    rw [wtG,co]
  · intro g
    refine ⟨((keys g).trans (ker g)).trans ((kerL g).trans (kL g)).symm,?_,?_,?_,faith g⟩
    · intro x hx
      obtain ⟨y,hy⟩ := e.surjective ⟨x,hx⟩
      exact ⟨(e (a g y)).val,(e (a g y)).property,fun i j => (eqG g y i j).trans (by rw [hy])⟩
    · intro x hx
      obtain ⟨y,hy⟩ := e'.surjective ⟨x,hx⟩
      refine ⟨(e' (b g y)).val,(e' (b g y)).property,?_⟩
      ext i j
      have ee := eqL g y (τ g⁻¹ i) (τ g⁻¹ j)
      rw [hy] at ee
      simpa [act,Matrix.of_apply] using ee
    · intro i j
      rw [wtG,wtL]
      exact dual g _ _
  · intro d hd t ht g hg
    have mem : d ∈ base := by
      simp only [base,Finset.mem_filter]
      exact hd
    have fix : β g d.2 = d.2 := by
      apply weightsSeparate W modelG.2.2.2.1
      intro i
      obtain ⟨j,rfl⟩ := (σ g).surjective i
      exact (show pair (W (σ g j)) (β g d.2) = pair (W j) d.2 by rw [wtG,dual]).trans (hg j).symm
    have ff : β g⁻¹ d.2 = d.2 := by simpa using (congrArg (β g⁻¹) fix).symm
    exact Matrix.ext (pinL d.2 (Finset.mem_image.mpr ⟨d,mem,rfl⟩) t ht g⁻¹ ff)
  · intro d hd t ht g hg
    have mem : d ∈ base := by
      simp only [base,Finset.mem_filter]
      exact hd
    apply pinG d.1 (Finset.mem_image.mpr ⟨d,mem,rfl⟩) t ht g
    apply weightsSeparateLeft U modelL.2.2.2.1
    intro i
    obtain ⟨j,rfl⟩ := (τ g).surjective i
    exact (show pair (α g d.1) (U (τ g j)) = pair d.1 (U j) by rw [wtL,dual]).trans (hg j).symm

#print axioms torusRaw
#print axioms torusPaired
end LiuGlobalTransfer
