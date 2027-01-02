import Conjectures.LanglandsBridges.Assembly.RootDatumTransfer
import Conjectures.LanglandsBridges.Assembly.OrbitPinning



namespace LiuGlobalTransfer

theorem weightsSeparate {n r : ℕ} (w : Fin n → Fin r → ℤ)
    (gen : ∀ x : Fin r → ℤ, ∃ e : Fin n → ℤ, ∀ j, x j = ∑ i, e i * w i j)
    (a b : Fin r → ℤ)
    (h : ∀ i, (∑ j, w i j * a j) = ∑ j, w i j * b j) : a = b := by
  have pair (x : Fin r → ℤ) : (∑ j, x j * a j) = ∑ j, x j * b j := by
    obtain ⟨e, he⟩ := gen x
    have eval (y : Fin r → ℤ) :
        (∑ j, x j * y j) = ∑ i, e i * (∑ j, w i j * y j) := by
      simp only [he, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [eval a, eval b]
    simp only [h]
  funext k
  simpa using pair (fun j => if j = k then 1 else 0)

theorem weightsSeparateLeft {n r : ℕ} (w : Fin n → Fin r → ℤ)
    (gen : ∀ x : Fin r → ℤ, ∃ e : Fin n → ℤ, ∀ j, x j = ∑ i, e i * w i j)
    (a b : Fin r → ℤ)
    (h : ∀ i, (∑ j, a j * w i j) = ∑ j, b j * w i j) : a = b := by
  apply weightsSeparate w gen a b
  intro i
  simpa only [mul_comm] using h i

#print axioms weightsSeparate
#print axioms weightsSeparateLeft

end LiuGlobalTransfer


namespace LiuGlobalTransfer
set_option maxHeartbeats 22000000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 140000

set_option maxHeartbeats 22000000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 140000
def RawPair : Prop := (by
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
    ∃ n m:ℕ,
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

def Chevalley : Prop := (by
  classical
  exact
    ∀ (r:ℕ) (B:Type) [Field B] [IsAlgClosed B],
    let J:=Fin r
    let X:=J→ ℤ
    let pair:=fun a b:X=>∑ i,a i * b i
    ∀ (D:Finset (X × X)),
    (∀ d∈D,pair d.1 d.2=2) →
    (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) →
    (∀ d∈D,∀ e∈D,
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D) →
    (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) →
    ∃ n:ℕ,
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
    ∃ (w:Fin n→ X) (G:Subgroup (M B n)ˣ),
    0 < n ∧ model G w D ∧
    (ringChar B ≠ 0 → ∃ S:Set (MvPolynomial (Z n) ℤ), ∀ g:(M B n)ˣ,
      (g∈G ↔ ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (coord g.val g.inv) f=0)))

theorem rawOfChevalley (hc : Chevalley) : RawPair := by
  classical
  unfold Chevalley at hc
  unfold RawPair
  intro r p hp B k hb hba hbp hk hka hkz J X pair D two unique refl reduced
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
  obtain ⟨n,w,G,hn,gm,eq⟩ := hc r B D two unique refl reduced
  obtain ⟨m,u,L,hm,lm,_⟩ := hc r k (D.image Prod.swap) swap_two swap_unique swap_refl swap_reduced
  obtain ⟨S,hS⟩ := eq (by rw [ringChar.eq B p]; exact hp.out.ne_zero)
  exact ⟨n,m,S,w,u,G,L,hn,hm,hS,gm,lm⟩
#print axioms rawOfChevalley

def PinnedDual : Prop := (by
  classical
  exact
    ∀ (Γ : Type) [Group Γ] (r : ℕ),
    let J := Fin r
    let X := J → ℤ
    let pair := fun a b : X => ∑ i, a i * b i
    ∀ (D : Finset (X × X)) (h : X) (d c : Γ →* (X ≃ₗ[ℤ] X)),
    let pos := D.filter fun u => 0 < pair u.1 h
    let base := pos.filter fun u => ∀ x ∈ pos, ∀ y ∈ pos, u.1 ≠ x.1 + y.1
    let realize := fun (R : Finset (X × X)) (Δ : Finset X) (a : Γ →* (X ≃ₗ[ℤ] X)) =>
      ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ),
      let M := fun m : ℕ => Matrix (Fin m) (Fin m) k
      let Z := fun m : ℕ => Bool × Fin m × Fin m
      let ev := fun (t : J → kˣ) (x : X) => ∏ i, t i ^ x i
      let T := fun {m : ℕ} (w : Fin m → X) (t : J → kˣ) =>
        Matrix.diagonal fun i => (ev t (w i)).val
      let coord := fun {m : ℕ} (a b : M m) (i : Z m) =>
        if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
      let pt := fun {m : ℕ} (x : (M m)ˣ) => coord x.val x.inv
      let diff := fun {m : ℕ} (f : MvPolynomial (Z m) k) (t : M m) =>
        (MvPolynomial.eval₂ (Polynomial.C : k →+* Polynomial k)
          (fun i => Polynomial.C (coord (1 : M m) 1 i) +
            (Polynomial.X : Polynomial k) * Polynomial.C (coord t (-t) i)) f).coeff 1
      let pin := fun {m : ℕ} (H : Subgroup (M m)ˣ) (w : Fin m → X) a (t : M m) =>
        t ≠ 0 ∧ (∀ i j, t i j ≠ 0 → w i - w j = a) ∧
        ∀ f, (∀ x ∈ H, MvPolynomial.eval (pt x) f = 0) → diff f t = 0
      let integral := fun {m : ℕ} (H : Subgroup (M m)ˣ) =>
        ∃ S : Set (MvPolynomial (Z m) ℤ), ∀ x : (M m)ˣ, (x ∈ H ↔
          ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom k) (pt x) f = 0)
      let model := fun {m : ℕ} (G : Subgroup (M m)ˣ) (w : Fin m → X) (D : Finset (X × X)) =>
        let van := fun f : MvPolynomial (Z m) k => ∀ g ∈ G, MvPolynomial.eval (pt g) f = 0
        let root := fun a : X => a ≠ 0 ∧ ∃ A, pin G w a A
        (∀ f h, van (f*h) → van f ∨ van h) ∧
        (∀ g : (M m)ˣ, (∀ f, van f → MvPolynomial.eval (pt g) f = 0) → g ∈ G) ∧
        (∀ N : Subgroup G, N.Normal → (∀ g ∈ N, (g.val.val-1)^m = 0) → N = ⊥) ∧
        (∀ a : X, ∃ e : Fin m → ℤ, ∀ j, a j = ∑ i, e i * w i j) ∧
        (∀ t, ∃ g ∈ G, g.val = T w t) ∧
        (∀ g ∈ G, (∀ t, Commute g.val (T w t)) → ∃ t, g.val = T w t) ∧
        (∀ a b : X, (a,b) ∈ D ↔ root a ∧ pair a b = 2 ∧
          ∃ g ∈ G, ∀ t, g.val * T w t * g.inv =
            T w (fun i => t i / ev t a ^ b i))
      ∀ (G : Subgroup (M n)ˣ) (w : Fin n → X),
      let frame := fun p : X → M n => ∀ x ∈ Δ, pin G w x (p x)
      let overPrime := fun p : X → M n =>
        ∀ x ∈ Δ, ∀ i j, ∃ b : ℤ, (b : k) = p x i j
      let poly := fun (α : Γ →* MulAut G) (F : Γ → Z n → MvPolynomial (Z n) k) =>
        ∀ g (x : G) j, MvPolynomial.eval (pt x.val) (F g j) = pt (α g x).val j
      let liftPin := fun (p : X → M n) (α : Γ →* MulAut G) =>
        (∀ g (x : G) t, x.val.val = T w t →
          (α g x).val.val = T (fun i => a g⁻¹ (w i)) t) ∧
        ∃ F, poly α F ∧ ∀ g, ∀ x ∈ Δ, ∀ i j,
          diff (F g (true,i,j)) (p x) = p (a g x) i j
      0 < n → model G w R →
      (∃ p, frame p ∧ (ringChar k ≠ 0 → integral G → overPrime p)) ∧
      ∀ p, frame p → ∃ α : Γ →* MulAut G,
        liftPin p α ∧ (∀ β, liftPin p β → β = α) ∧
        Finite ↥(α.range) ∧ (∀ g, α g = 1 ↔ a g = 1) ∧
        (∀ F, poly α F → ∀ g, ∀ x ∈ Δ, ∀ i j,
          diff (F g (true,i,j)) (p x) = p (a g x) i j ∧
          ∀ t, pin G w x t → a g x = x → diff (F g (true,i,j)) t = t i j) ∧
        (ringChar k ≠ 0 → integral G → overPrime p →
          ∃ Q : Γ → Z n → MvPolynomial (Z n) ℤ, ∀ g (x : G) j,
            MvPolynomial.eval₂ (Int.castRingHom k) (pt x.val) (Q g j) = pt (α g x).val j)
    Finite ↥(d.range) →
    (∀ x ∈ D, pair x.1 h ≠ 0) →
    (∀ g x y, pair (d g x) (c g y) = pair x y) →
    (∀ g x y, ((d g x,c g y) ∈ D ↔ (x,y) ∈ D) ∧
      ((d g x,c g y) ∈ pos ↔ (x,y) ∈ pos)) →
    Finite ↥(c.range) ∧ (∀ g, d g = 1 ↔ c g = 1) ∧
    (∀ g x y, (d g x,c g y) ∈ base ↔ (x,y) ∈ base) ∧
    (∃ h₀ : X, (∀ g, c g h₀ = h₀) ∧
      (∀ u ∈ D, pair u.1 h₀ ≠ 0 ∧ (0 < pair u.1 h₀ ↔ u ∈ pos)) ∧
      ∀ (m : ℕ) (w v : Fin m → X) (σ τ : Γ →* Equiv.Perm (Fin m)),
        (∀ g i, w (σ g i) = d g (w i)) → (∀ g i, v (τ g i) = c g (v i)) →
        (∀ g i, pair (w (σ g i)) h₀ = pair (w i) h₀) ∧
        (∀ g i j, pair (w (σ g i)) (v (τ g j)) = pair (w i) (v j))) ∧
    realize D (base.image Prod.fst) d ∧
    realize (D.image Prod.swap) (base.image Prod.snd) c)
theorem pairedOfRaw (raw : RawPair) (pins : PinnedDual) : PairedRealization := by
  classical
  unfold PairedRealization
  intro r p hp B k hb ab cp hk ak cz Γ gg tg J X pair D h α β two unique refl reduced reg dual stable fixed finite op
  unfold RawPair at raw
  obtain ⟨n,m,S,w,u,G,L,hn,hm,eq,gm,lm⟩ := raw r p B k D two unique refl reduced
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
#print axioms pairedOfRaw
end LiuGlobalTransfer
