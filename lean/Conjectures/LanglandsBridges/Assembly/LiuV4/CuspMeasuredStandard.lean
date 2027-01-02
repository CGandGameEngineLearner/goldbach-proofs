import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspRationalDiscrete
import Conjectures.LanglandsBridges.V4AdelicLevelRadicalAverages
namespace LiuGlobalTransfer.Parabolic
set_option maxHeartbeats 28000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 250000
open MeasureTheory
theorem measuredStandard : (by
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
    ∃ (U : Subgroup A) (D₀ : Subgroup U),
      (∀ a, a ∈ U ↔ rad b a) ∧ (∀ d : U, d ∈ D₀ ↔ rat d.val) ∧
      DiscreteTopology D₀ ∧ Group.IsNilpotent U ∧
      ∀ (f : A → ℂ) (N : Submodule ℂ (A → ℂ)), Form.Automorphic rat f N →
      Vanishes f (rad b) →
      let : MeasurableSpace (U ⧸ D₀) := borel _
      ∃ ν : Measure (U ⧸ D₀), IsProbabilityMeasure ν ∧
        (∀ (u : U) (r : U ⧸ D₀ → U ⧸ D₀), (∀ z, r (leftPoint U D₀ z) = leftPoint U D₀ (z*u)) →
          ν.map r = ν) ∧
        ∀ g ∈ Form.cyclic f, ∀ x : A,
          ∃ φ : U ⧸ D₀ → ℂ, IsLocallyConstant φ ∧
            (∀ z, φ (leftPoint U D₀ z) = g (z.val*x)) ∧ (∫ y, φ y ∂ν)=0) := by
  classical
  intro p n r hp F hf alg ff I J X M pair ev T Z coord pin model B Γ P S w D G V σ
    E O inc desc loc eqs deg fix hn eq gm op stab hv H K A rat rad hH hK b hb hd
  change ResearchSupport.Defs.Ramanujan.Place F → ValuationSubring (TMA.B F) at V
  change ∀ v : ResearchSupport.Defs.Ramanujan.Place F, Subgroup (TMA.U (Fin n) (TMA.E (V v))) at H
  have ek : K = RadA.Kloc V H := by
    funext v
    ext a
    rw [hK]
    exact ⟨fun h => ⟨fun i j => (h i j).1,fun i j => (h i j).2⟩,
      fun h i j => ⟨h.1 i j,h.2 i j⟩⟩
  subst K
  obtain ⟨top,J₀,pt,C,_,_,_,_,_,hC,_⟩ :=
    Conjectures.LanglandsBridges.V4AdelicLevelRadicalAverages p n r F S w D G V σ
      hn eq gm op stab hv H (RadA.Kloc V H) hH hK
  have ho := fun v => (top v).1
  let : Fact (∀ v, IsOpen (RadA.Kloc V H v : Set (H v))) := ⟨ho⟩
  let A := TMA.A V H
  let topo : IsTopologicalGroup A := inferInstance
  let sc : SecondCountableTopology A := RadA.ctA (ZMod p) V hv H ho
  obtain ⟨hc,sub,cover⟩ := hC ⟨b,hb,hd⟩
  obtain ⟨U,hu,nilp,_⟩ := radicalGroup V H (RadA.Kloc V H) p 1 (deg b)
  simp only [map_one,Units.val_one,mul_one] at hu
  change ∀ x:A, x ∈ U ↔ ∀ v, Radical (deg b) ((1 : M (E v)) * (x v).val.val) at hu
  simp only [one_mul] at hu
  change ∀ x:A, x ∈ U ↔ rad b x at hu
  let D₀ := (RadA.ratSG V H σ).comap U.subtype
  have hd₀ (d : U) : d ∈ D₀ ↔ rat d.val := RadA.ratIff V H σ d.val
  let disc : DiscreteTopology D₀ := ratDiscrete p V hv H σ ho U
  refine ⟨U,D₀,hu,hd₀,disc,nilp,?_⟩
  intro f N aut van
  have avg := radicalAverage V H (RadA.Kloc V H) p 1 (deg b)
  simp only [map_one,Units.val_one,mul_one] at avg
  change CommonAverage (fun x:A => ∀ v, Radical (deg b) ((1 : M (E v)) * (x v).val.val)) at avg
  simp only [one_mul] at avg
  have e : (fun a => a ∈ U) = rad b := funext fun a => propext (hu a)
  let haus : T2Space A := inferInstance
  refine @quotientCover A _ _ topo U D₀ periodDone haus sc nilp disc _ hc (fun a ha => (hu a).mpr (sub a ha)) ?_
    rat f N aut (fun d h => (hd₀ d).mp h) (by rw [e]; exact avg) (by rw [e]; exact van)
  intro x
  obtain ⟨d,h,rd,c,mc,ex⟩ := cover x.val ((hu x.val).mp x.property)
  exact ⟨⟨d,(hu d).mpr rd⟩,(hd₀ _).mpr h,c,mc,ex⟩
#print axioms measuredStandard
end LiuGlobalTransfer.Parabolic
