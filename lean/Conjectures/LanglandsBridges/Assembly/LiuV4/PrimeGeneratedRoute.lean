import Conjectures.LanglandsBridges.Assembly.LiuV4.PrimeCurveStable
import Conjectures.LanglandsBridges.Assembly.LiuV4.CommunityPairs
namespace LiuGlobalTransfer
open Parabolic.Hull
set_option maxHeartbeats 30000000
set_option maxRecDepth 20000
def GeneratedModelTask : Prop := (by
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
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^s=0)→ N=⊥) ∧
      (∀ a:X,∃ e:Fin s→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔(root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i)))
    ∃ (w:Fin n→ X) (S:Set (Bˣ → (M B n)ˣ)),
    0 < n ∧ (∀ a ∈ S, Prime.Path a) ∧ model (close (Prime.generated S)) w D)

theorem stableByGenerators (task : GeneratedModelTask) : StableModelTask := by
  classical
  unfold StableModelTask
  intro r B hb ha alg J X pair D two unique reflD red
  obtain ⟨n,w,S,hn,all,model⟩ := task r B alg D two unique reflD red
  let L := Prime.generated S
  refine ⟨n,w,close L,hn,⟨close_irr L (Prime.generatedIrr S all),
    fun x hx => closed L hx,model⟩,?_⟩
  intro ne x hx
  let _ : NeZero (ringChar B) := ⟨ne⟩
  let _ : Fact (ringChar B).Prime := CharP.char_is_prime_of_pos B (ringChar B)
  let e := frobeniusEquiv B (ringChar B)
  refine ⟨_,Prime.stableClosure S all e x hx,?_⟩
  intro j
  cases j with
  | mk b i => cases b <;> rfl
theorem chevalleyByGenerators (t : GeneratedModelTask) : Chevalley :=
  chevalleyByStable (stableByGenerators t)
theorem transferByGenerators (t : GeneratedModelTask) (i : Current1) (s : TraceOnly)
    (r : RootedTask) : FullTransferV4 :=
  fullTransferV4 (chevalleyByGenerators t) i s r
theorem reciprocityByGenerators (t : GeneratedModelTask) (r : RootedTask) :
    RadicalReciprocityV4 := radicalReciprocityV4 (chevalleyByGenerators t) r
#print axioms stableByGenerators
#print axioms chevalleyByGenerators
#print axioms transferByGenerators
#print axioms reciprocityByGenerators
end LiuGlobalTransfer
