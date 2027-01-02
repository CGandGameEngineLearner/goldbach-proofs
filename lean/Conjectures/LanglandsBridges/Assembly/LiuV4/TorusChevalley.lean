import Conjectures.LanglandsBridges.Assembly.LiuV4.PrimeTorusRealization
namespace LiuGlobalTransfer
open Parabolic.Hull
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 22000
def ChevalleyCase (cond : ∀ r, Finset ((Fin r → ℤ) × (Fin r → ℤ)) → Prop) : Prop := (by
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
    cond r D → ∃ n:ℕ,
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


theorem torusChevalley : ChevalleyCase (fun _ D => D = ∅) := by
  classical
  unfold ChevalleyCase
  intro r B hb ha J X pair D two unique refl reduced nil
  let A := algebraicClosure (⊥ : Subfield B) B
  let i : A →+* B := A.val.toRingHom
  let _ : IsAlgClosed A := (inferInstance : IsAlgClosure (⊥ : Subfield B) A).1
  obtain ⟨n,w,S₀,G,hn,all,eq,model⟩ := torusCurves r A (primeIntegral B) D two unique refl reduced nil
  have eg : G = close (Prime.generated S₀) := Subgroup.ext eq
  have irr : Irr (G : Set (U n A)) := by
    rw [eg]
    exact close_irr _ (Prime.generatedIrr S₀ all)
  have cl : Closed G := by rw [eg]; exact closed _
  have stable (p : ℕ) [Fact p.Prime] [CharP A p] : ∀ x ∈ G, ∃ y ∈ G,
      ∀ j,ICv.coord y j = ICv.coord x j ^ p := by
    rw [eg]
    intro x hx
    refine ⟨_,Prime.stableClosure S₀ all (frobeniusEquiv A p) x hx,?_⟩
    rintro ⟨b,i,j⟩
    cases b <;> rfl
  let v := fun g : (Matrix (Fin n) (Fin n) A)ˣ => fun j : Bool × Fin n × Fin n => if j.1 then g.val j.2.1 j.2.2 else g.inv j.2.1 j.2.2
  have cut : ∀ x, (∀ f, (∀ y ∈ G, MvPolynomial.eval (v y) f = 0) →
      MvPolynomial.eval (v x) f = 0) → x ∈ G := fun x hx => cl hx
  by_cases h : ringChar B = 0
  · obtain ⟨S,hs⟩ := Prime.fieldCut v (G : Set _) cut
    obtain ⟨H,hH,_⟩ := extendDone r A D n w G S hn ⟨irr,cut,model⟩ hs B i
    exact ⟨n,w,H,hn,hH,fun ne => (ne h).elim⟩
  let _ : CharP A (ringChar B) := i.charP i.injective _
  have nz : ringChar A ≠ 0 := by rw [ringChar.eq A (ringChar B)]; exact h
  let _ : CharP A (ringChar A) := ringChar.charP A
  let _ : NeZero (ringChar A) := ⟨nz⟩
  let _ : Fact (ringChar A).Prime := CharP.char_is_prime_of_pos A (ringChar A)
  obtain ⟨S,hG⟩ := Prime.frobeniusCut (ringChar A) v (G : Set _) cut (stable (ringChar A))
  let T := S.image (MvPolynomial.map (Int.castRingHom A))
  have ex := extendDone r A D n w G T hn ⟨irr,cut,model⟩
  have hi : i.comp (Int.castRingHom A) = Int.castRingHom B := by ext x; simp
  specialize ex (by
    intro g
    change g ∈ (G : Set _) ↔ _
    rw [hG]
    simp only [T, Finset.forall_mem_image, MvPolynomial.eval₂_map, RingHom.id_comp]
    exact Iff.rfl) B i
  obtain ⟨H,hH,eq⟩ := ex
  refine ⟨n,w,H,hn,hH,fun _ => ⟨↑S,?_⟩⟩
  intro g
  rw [eq]
  simp only [T, Finset.forall_mem_image, MvPolynomial.eval₂_map, hi, Finset.mem_coe]

theorem chevalleyNonempty (h : ChevalleyCase (fun _ D => D.Nonempty)) : Chevalley := by
  classical
  unfold Chevalley
  intro r B hb ha J X pair D two unique refl reduced
  rcases D.eq_empty_or_nonempty with nil|ne
  · exact torusChevalley r B D two unique refl reduced nil
  · exact h r B D two unique refl reduced ne
#print axioms torusChevalley
#print axioms chevalleyNonempty
end LiuGlobalTransfer
