import Conjectures.LanglandsBridges.Assembly.LiuV4.PrimeTorusCurves
import Conjectures.LanglandsBridges.Assembly.LiuV4.PrimeCurveAdapter
namespace LiuGlobalTransfer
open Prime.Torus Parabolic.Hull
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
def CurveCase (cond : ∀ r, Finset ((Fin r → ℤ) × (Fin r → ℤ)) → Prop) : Prop := (by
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
    cond r D →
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
      let root:=fun a:X=>a≠0∧∃ A,pin G w a A
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^s=0)→ N=⊥) ∧
      (∀ a:X,∃ e:Fin s→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔(root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i)))
    ∃ (w:Fin n→ X) (S:Set (Bˣ → (M B n)ˣ)),
    let pt:=fun x:(M B n)ˣ=>coord x.val x.inv
    let L:=Submonoid.closure {x:(M B n)ˣ | ∃ a∈S,x∈Set.range a ∨ x⁻¹∈Set.range a}
    ∃ G:Subgroup (M B n)ˣ,
    0 < n ∧ (∀ a∈S,a 1=1 ∧ ∀ i:Z n,∃ (d:ℕ) (f:Polynomial ℤ),∀ t:Bˣ,
      t.val ^ d * pt (a t) i=f.eval₂ (Int.castRingHom B) t.val) ∧
    (∀ x,x∈G ↔ (∀ f:MvPolynomial (Z n) B,(∀ y∈L,MvPolynomial.eval (pt y) f=0) →
      MvPolynomial.eval (pt x) f=0)) ∧ model G w D)

theorem torusCurves : CurveCase (fun _ D => D = ∅) := by
  classical
  unfold CurveCase
  intro r B hb ha alg J X pair D two unique reflD red nil
  subst D
  refine ⟨r+1,weight,Set.range line,embed.range,Nat.succ_pos _,?_,?_,?_⟩
  · rintro _ ⟨k,rfl⟩
    exact axis k
  · intro x
    exact (show x ∈ embed.range ↔ x ∈ close (Prime.generated (Set.range line)) by
      rw [closedGenerated])
  · refine ⟨fun N _ h => noUnipotent N h,spans,?_,?_,?_⟩
    · intro t
      exact ⟨embed t,⟨t,rfl⟩,Prime.Torus.val t⟩
    · rintro _ ⟨t,rfl⟩ _
      exact ⟨t,Prime.Torus.val t⟩
    · intro a b
      constructor
      · simp
      · rintro ⟨⟨na,u,nu,wu,du⟩,_⟩
        exfalso
        apply nu
        ext i j
        by_cases h : i = j
        · subst j
          by_contra e
          have e' : u i i ≠ 0 := e
          exact na (by simpa using (wu i i e').symm)
        · have z := du (MvPolynomial.X (true,i,j)) (by
            rintro _ ⟨t,rfl⟩
            rw [MvPolynomial.eval_X]
            exact off t i j h)
          rw [MvPolynomial.eval₂_X,Polynomial.coeff_add,Polynomial.coeff_C,
            Polynomial.coeff_X_mul] at z
          simpa using z

theorem curvesByRooted (h : CurveCase (fun _ D => D.Nonempty)) : IntegralCurveTask := by
  classical
  unfold IntegralCurveTask
  intro r B hb ha alg J X pair D two unique reflD red
  rcases D.eq_empty_or_nonempty with nil|ne
  · exact torusCurves r B alg D two unique reflD red nil
  · exact h r B alg D two unique reflD red ne
theorem chevalleyByRooted (h : CurveCase (fun _ D => D.Nonempty)) : Chevalley :=
  chevalleyByCurves (curvesByRooted h)
#print axioms torusCurves
#print axioms curvesByRooted
#print axioms chevalleyByRooted
end LiuGlobalTransfer
