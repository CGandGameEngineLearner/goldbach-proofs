import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspHaarAverage
import Conjectures.LanglandsBridges.V4AdelicLevelRadicalAverages
namespace LiuGlobalTransfer.Parabolic
set_option maxHeartbeats 28000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 250000
theorem compactPeriods : (by
  classical
  exact
    ∀ (p n r : ℕ) [Fact p.Prime] (F : Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let I := Fin n
    let J := Fin r
    let X := J→ ℤ
    let M := fun R:Type => Matrix I I R
    let pair := fun a b:X => ∑ i,a i * b i
    let ev := fun {R:Type} [Field R] (t:J→ Rˣ) (x:X) => ∏ i,t i ^ x i
    let T := fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i => (ev t (w i)).val
    let Z := Bool × I × I
    let coord := fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin := fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R) => t≠0∧
      (∀ i j,t i j≠0→ m i - m j=a)∧
      ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0)→
        (MvPolynomial.eval₂ (Polynomial.C:R →+*  Polynomial R)
          (fun i => Polynomial.C (coord (1:M R) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model := fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
        (w:I→ X) (D:Finset (X × X)) =>
      let van := fun f:MvPolynomial Z R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root := fun a:X => a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f ∨ van h)∧
      (∀ g:(M R)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G)∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥)∧
      (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i * w i j)∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t)∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t)∧
      (∀ a b:X,(a,b)∈D↔root a∧pair a b=2∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv=
          T w (fun i => t i / ev t a ^ b i))
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v:ValuationSubring F // IsDiscreteValuationRing v}
    ∀ (S : Set (MvPolynomial Z ℤ)) (w : I → X) (D : Finset (X × X))
      (G : Subgroup (M B)ˣ) (V : P → ValuationSubring B) (σ : Γ →* Equiv.Perm I),
    let E := fun v:P => (V v).valuation.Completion
    let O := fun v:P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x:B) => (↑(WithVal.toVal (V v).valuation x):E v)
    let desc := fun a:M B => (∀ i j,IsSeparable F (a i j))∧∀ g:Γ,∀ i j,a (σ g i) (σ g j)=g (a i j)
    let loc := fun v => closure {a:M (E v) | ∃ b,desc b∧∀ i j,a i j=inc v (b i j)}
    let eqs := fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    let deg := fun (a : X) i => pair (w i) a
    let fix := fun a => ∀ g i, deg a (σ g i) = deg a i
    0 < n → (∀ g, g ∈ G ↔ eqs g) → model B G w D →
    IsOpen (σ.ker : Set Γ) →
    (∀ g : Γ, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j) →
    (∀ v, (V v).comap (algebraMap F B) = v.val) →
    ∀ (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v:Set (H v))) Filter.cofinite
    let rat := fun x:A => ∃ y,desc y∧∀ v i j,(x v).val.val i j=inc v (y i j)
    let rad := fun b (x:A) => ∀ v i j,deg b i≤deg b j→
      (x v).val.val i j=(1:M (E v)) i j
    (∀ v g,g∈H v↔eqs g∧g.val∈loc v)→
    (∀ v,∀ g:H v,g∈K v↔ ∀ i j,g.val.val i j∈O v∧g.val.inv i j∈O v)→
    ∀ b,fix b → (∃ d∈D,pair d.1 b ≠ 0) →
    ∃ (_ : IsTopologicalGroup A) (C : Subgroup A) (hc : IsCompact (C : Set A)),
      (∀ c ∈ C,rad b c) ∧
      (∀ y,rad b y → ∃ δ,rat δ ∧ rad b δ ∧ ∃ a ∈ C,y=δ*a) ∧
      ∀ (f : A → ℂ) (N : Submodule ℂ (A → ℂ)), Form.Automorphic rat f N →
        Vanishes f (rad b) → ∀ g ∈ Form.cyclic f, PeriodZero C hc g) := by
  classical
  intro p n r hp F hf alg ff I J X M pair ev T Z coord pin model B Γ P S w D G V σ
    E O inc desc loc eqs deg fix hn eq gm op stab hv H K A rat rad hH hK b hb hd
  obtain ⟨top,J₀,pt,C,_,_,_,_,_,hC,_⟩ :=
    Conjectures.LanglandsBridges.V4AdelicLevelRadicalAverages p n r F S w D G V σ
      hn eq gm op stab hv H K hH hK
  let : Fact (∀ v, IsOpen (K v : Set (H v))) := ⟨fun v => (top v).1⟩
  let : IsTopologicalGroup A := inferInstance
  obtain ⟨hc,sub,cover⟩ := hC ⟨b,hb,hd⟩
  refine ⟨inferInstance,_,hc,sub,cover,?_⟩
  intro f N aut van
  have avg := radicalAverage V H K p 1 (deg b)
  simp only [map_one,Units.val_one,mul_one] at avg
  change CommonAverage (fun x:A => ∀ v, Radical (deg b) ((1 : M (E v)) * (x v).val.val)) at avg
  simp only [one_mul] at avg
  exact vectorPeriod aut avg van _ hc sub (fun y hy => by
    obtain ⟨d,rd,_,c,mc,he⟩ := cover y hy
    exact ⟨d,rd,c,mc,he⟩)
#print axioms compactPeriods
end LiuGlobalTransfer.Parabolic
