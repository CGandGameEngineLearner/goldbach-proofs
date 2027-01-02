import Conjectures.LanglandsBridges.Assembly.PinAssembly
import Conjectures.LanglandsBridges.V4SplitModelScalarExtension
namespace LiuGlobalTransfer
set_option maxHeartbeats 85000000
set_option maxRecDepth 26000
set_option synthInstance.maxHeartbeats 200000
def PrimeTask : Prop := (by
  classical
  exact
    ∀ (r:ℕ) (B:Type) [Field B] [IsAlgClosed B],
    (∀ x:B, IsIntegral (⊥ : Subfield B) x) →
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
    ∃ (w:Fin n→ X) (G:Subgroup (M B n)ˣ) (S:Finset (MvPolynomial (Z n) ℤ)),
    0 < n ∧ model G w D ∧ ∀ g:(M B n)ˣ,
      (g∈G ↔ ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (coord g.val g.inv) f=0))
def ExtendTask : Prop := (by
  classical
  exact
    ∀ (r:ℕ) (B:Type) [Field B] [IsAlgClosed B],
    let J:=Fin r
    let X:=J→ ℤ
    let pair:=fun a b:X=>∑ i,a i * b i
    ∀ (D:Finset (X × X)),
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
    ∀ (n:ℕ) (w:Fin n → X) (G:Subgroup (M B n)ˣ) (S:Finset (MvPolynomial (Z n) B)),
    let cut:=fun {K:Type} [Field K] (f:B →+* K) (g:(M K n)ˣ)=>
      ∀ h∈S,MvPolynomial.eval₂ f (coord g.val g.inv) h=0
    0 < n → model G w D → (∀ g, g∈G ↔ cut (RingHom.id B) g) →
    ∀ (K:Type) [Field K] [IsAlgClosed K] (f:B →+* K),
    ∃ H:Subgroup (M K n)ˣ, model H w D ∧ (∀ g, g∈H ↔ cut f g))

theorem extendDone : ExtendTask := Conjectures.LanglandsBridges.V4SplitModelScalarExtension

theorem primeIntegral (B : Type) [Field B] [IsAlgClosed B] :
    ∀ x : algebraicClosure (⊥ : Subfield B) B,
    IsIntegral (⊥ : Subfield (algebraicClosure (⊥ : Subfield B) B)) x := by
  let R := (⊥ : Subfield B)
  let A := algebraicClosure R B
  let i : A →+* B := A.val.toRingHom
  have h (x : R) : algebraMap R A x ∈ (⊥ : Subfield A) := by
    have hx : x.val ∈ (⊥ : Subfield A).map i := by
      rw [Subfield.map_bot]
      exact x.property
    obtain ⟨y,hy,he⟩ := hx
    exact (show y = algebraMap R A x from i.injective he) ▸ hy
  let φ := (algebraMap R A).codRestrict (⊥ : Subfield A) h
  intro x
  exact IsIntegral.map_of_comp_eq φ (RingHom.id A) (by ext; rfl)
    (Algebra.IsIntegral.isIntegral (R := R) x)

theorem chevalleyByPrime (a : PrimeTask) : Chevalley := by
  classical
  unfold Chevalley
  intro r B hb ha J X pair D two unique refl reduced
  let A := algebraicClosure (⊥ : Subfield B) B
  let i : A →+* B := A.val.toRingHom
  let _ : IsAlgClosed A := (inferInstance : IsAlgClosure (⊥ : Subfield B) A).1
  obtain ⟨n,w,G,S,hn,hm,hG⟩ := a r A (primeIntegral B) D two unique refl reduced
  let T := S.image (MvPolynomial.map (Int.castRingHom A))
  have ex := extendDone r A D n w G T hn hm
  have hi : i.comp (Int.castRingHom A) = Int.castRingHom B := by ext x; simp
  specialize ex (by
    intro g
    rw [hG]
    simp only [T, Finset.forall_mem_image, MvPolynomial.eval₂_map, RingHom.id_comp]) B i
  obtain ⟨H,hH,eq⟩ := ex
  refine ⟨n,w,H,hn,hH,fun _ => ⟨↑S,?_⟩⟩
  intro g
  rw [eq]
  simp only [T, Finset.forall_mem_image, MvPolynomial.eval₂_map, hi, Finset.mem_coe]
#print axioms extendDone
#print axioms chevalleyByPrime
end LiuGlobalTransfer
