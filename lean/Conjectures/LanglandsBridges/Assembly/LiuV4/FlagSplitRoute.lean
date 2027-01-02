import Conjectures.LanglandsBridges.Assembly.LiuV4.FlagGeometricRoute
import Conjectures.LanglandsBridges.Assembly.LiuV4.FlagIdealTransport
namespace LiuGlobalTransfer
open ICv Parabolic Parabolic.Hull
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000
def SplitFlagTask : Prop := (by
  classical
  exact
    ∀ (F:Type) [Field F],
    let B:=AlgebraicClosure F
    ∀ r:ℕ,
    let J:=Fin r
    let X:=J→ ℤ
    let pair:=fun a b:X=>∑ i,a i * b i
    ∀ (D:Finset (X × X)),
    (∀ d∈D,pair d.1 d.2=2) →
    (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) →
    (∀ d∈D,∀ e∈D,
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D) →
    (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) →
    let M:=fun (R:Type) (s:ℕ)=>Matrix (Fin s) (Fin s) R
    let Z:=fun s:ℕ=>Bool × Fin s × Fin s
    let coord:=fun {R:Type} {s:ℕ} (a b:M R s) (i:Z s) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pt:=fun {s:ℕ} (x:(M B s)ˣ)=>coord x.val x.inv
    let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
    let T:=fun {R:Type} [Field R] {s:ℕ} (w:Fin s→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i=>(ev t (w i)).val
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
    ∀ h:X,(∀ d∈D,pair d.1 h≠0) →
    ∀ (n:ℕ) (w:Fin n→X) (G:Subgroup (M B n)ˣ),
    0 < n → model G w D →
    (∃ S:Set (MvPolynomial (Z n) ℤ),∀ x,x∈G↔
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (pt x) f=0) →
    let deg:=fun i=>pair (w i) h
    let flag:=fun (c:G) (x:M B n)=>∀ i j,deg i < deg j → (c.val.inv*x*c.val) i j=0
    ∀ Q:Subgroup (M B n)ˣ,Q ≤ G →
    ((MaxSolv G Q ∧ Defined F Q) ↔
    (∃ c:G,(∀ i j,IsSeparable F (c.val.val i j)) ∧
      (∀ x:G,x.val∈Q ↔ flag c x.val.val))))

theorem geometricBySplit (split : SplitFlagTask) : GeometricFlagTask := by
  classical
  unfold GeometricFlagTask
  intro p m hp F hf alg ff B Γ M Z coord pt H van closed prime reductive overF
    r J X pair D two unique reflD reduced ev T pin model h α β reg dual stable fixed fo pos simple
    n w G σ hn gm eq wt ker equiv pins poly e d tw ef ei dc twist ds dg deg flag zeroes candidate P le

  letI : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  have dh : Defined F H := ((matrixDescent (F:=F) H closed).mp overF).1
  have dg' : Defined F G := by
    obtain ⟨S,eqS⟩ := eq
    exact primeEquations (F:=F) p (S:=S) eqS
  obtain ⟨Q,t⟩ := linkedImage e le
  have equivQ := t.classification (F:=F) ef ei (fun x hx => closed x hx)
    (fun x hx => gm.2.1 x hx) dh dg'
  have iso := split F r D two unique reflD reduced h reg n w G hn gm eq Q t.right
  constructor
  · rintro ⟨cp,mx,sep⟩
    obtain ⟨c,hc,fl⟩ := iso.mp (equivQ.mp ⟨⟨cp,mx⟩,sep⟩)
    exact ⟨c,hc,fun x => (t.iff x).trans (fl (e x))⟩
  · rintro ⟨c,hc,fl⟩
    have back : ∀ y:G,y.val∈Q ↔ flag c y.val.val := by
      intro y
      obtain ⟨x,rfl⟩ := e.surjective y
      exact (t.iff x).symm.trans (fl x)
    obtain ⟨⟨cp,mx⟩,sep⟩ := equivQ.mpr (iso.mpr ⟨c,hc,back⟩)
    exact ⟨cp,mx,sep⟩

theorem intrinsicBySplit (split : SplitFlagTask) : IntrinsicFlagTask :=
  intrinsicByGeometry (geometricBySplit split)
#print axioms geometricBySplit
#print axioms intrinsicBySplit
end LiuGlobalTransfer
