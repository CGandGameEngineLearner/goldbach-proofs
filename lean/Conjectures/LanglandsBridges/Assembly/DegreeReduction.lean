import Conjectures.LanglandsBridges.Assembly.LegacyVolume
import Conjectures.LanglandsBridges.Assembly.LegacyUntwist
import Conjectures.LanglandsBridges.Assembly.ShellReduction
namespace LiuGlobalTransfer
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000
section
-- From V1Assembly.discreteCentral in Assembly/DiscreteCentral.lean at 69af7915ea12.
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem discreteByDegree (Γ Ξ : Subgroup G) [DiscreteTopology Γ]
    {Λ : Type} [Group Λ] [TopologicalSpace Λ] [DiscreteTopology Λ]
    (deg : G →* Λ) (hd : Continuous deg) (hr : Γ ≤ deg.ker)
    (hc : Ξ ≤ Subgroup.center G)
    (hi : ∀ z ∈ Ξ, deg z = 1 → z = 1) :
    DiscreteTopology ↥(Γ ⊔ Ξ) := by
  have : Ξ.Normal := by
    constructor
    intro z hz g
    rw [(Subgroup.mem_center_iff.mp (hc hz) g),mul_inv_cancel_right]
    exact hz
  obtain ⟨V,hV,h⟩ := isOpen_induced_iff.mp (isOpen_discrete ({1} : Set Γ))
  apply discreteTopology_of_isOpen_singleton_one
  apply isOpen_induced_iff.mpr
  refine ⟨V ∩ deg ⁻¹' {1},hV.inter ((isOpen_discrete _).preimage hd),?_⟩
  ext x
  constructor
  · rintro ⟨hv,hx⟩
    change deg x.val = 1 at hx
    obtain ⟨a,ha,z,hz,he⟩ := Subgroup.mem_sup_of_normal_right.mp x.property
    have e : deg a = 1 := hr ha
    have dz := congrArg deg he
    rw [map_mul,e,one_mul,hx] at dz
    have ez := hi z hz dz
    rw [ez,mul_one] at he
    have mem : x.val ∈ Γ := by exact he ▸ ha
    have hh : (⟨x.val,mem⟩ : Γ) ∈ Subtype.val ⁻¹' V := hv
    rw [h,Set.mem_singleton_iff] at hh
    exact Subtype.ext (congrArg (fun y : Γ => y.val) hh)
  · rintro (rfl : x = 1)
    exact ⟨show (1 : Γ) ∈ Subtype.val ⁻¹' V by rw [h];simp, map_one deg⟩
end
def DegreeReduction : Prop := (by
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
    let B₁ := {b : X // fix b ∧ ∃ d∈D, pair d.1 b ≠ 0}
    let N := fun (b : B₁) (x : A) => rad b.val x
    (∃ h : X, fix h ∧ ∀ d∈D, pair d.1 h ≠ 0) →
    (∀ v, IsOpen (K v : Set (H v)) ∧ IsCompact (K v : Set (H v))) →
    ∀ Q : Subgroup A, (∀ x, x∈Q ↔ rat x) → DiscreteTopology Q →
    LegacyHaar A ∧ ∃ (Λ : Type) (_ : CommGroup Λ) (_ : IsMulTorsionFree Λ)
      (_ : TopologicalSpace Λ) (_ : DiscreteTopology Λ) (d : A →* Λ) (Ξ : Subgroup A),
      let Δ := Q ⊔ Ξ
      let B₂ := B₁ × ↥Q
      let U := fun (b : B₂) (x : A) => N b.1 (b.2.val*x*b.2.val⁻¹)
      Ξ ≤ Subgroup.center A ∧ Continuous d ∧ Q ≤ d.ker ∧ Set.InjOn d (Ξ : Set A) ∧
        ∀ L : Subgroup A, IsOpen (L : Set A) →
          ∃ shell : Finset A, ∀ x : A,
            (∃ δ : Δ, ∃ y∈shell, ∃ j∈L, x=δ.val*y*j) ∨
            ∃ b : B₂, ∀ u, U b u →
              ∃ δ : Δ, δ.val∈Q ∧ U b δ.val ∧ ∃ j∈L, u*x=δ.val*x*j)

theorem finishShells {A B₁ : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [SecondCountableTopology A] [LocallyCompactSpace A] [T2Space A]
    (rat : A → Prop) (N : B₁ → A → Prop)
    (Q : Subgroup A) (hq : ∀ x, x ∈ Q ↔ rat x) [DiscreteTopology Q]
    (hd : ∀ Q : Subgroup A, (∀ x, x∈Q ↔ rat x) → DiscreteTopology Q →
    LegacyHaar A ∧ ∃ (Λ : Type) (_ : CommGroup Λ) (_ : IsMulTorsionFree Λ)
      (_ : TopologicalSpace Λ) (_ : DiscreteTopology Λ) (d : A →* Λ) (Ξ : Subgroup A),
      let Δ := Q ⊔ Ξ
      let B₂ := B₁ × ↥Q
      let U := fun (b : B₂) (x : A) => N b.1 (b.2.val*x*b.2.val⁻¹)
      Ξ ≤ Subgroup.center A ∧ Continuous d ∧ Q ≤ d.ker ∧ Set.InjOn d (Ξ : Set A) ∧
        ∀ L : Subgroup A, IsOpen (L : Set A) →
          ∃ shell : Finset A, ∀ x : A,
            (∃ δ : Δ, ∃ y∈shell, ∃ j∈L, x=δ.val*y*j) ∨
            ∃ b : B₂, ∀ u, U b u →
              ∃ δ : Δ, δ.val∈Q ∧ U b δ.val ∧ ∃ j∈L, u*x=δ.val*x*j) :
∃ (Q Δ : Subgroup A),
      let B₂ := B₁ × ↥Q
      let U := fun (b : B₂) (x : A) => N b.1 (b.2.val*x*b.2.val⁻¹)
      (∀ x, x∈Q ↔ rat x) ∧ Q ≤ Δ ∧
      (∀ a∈Δ, ∃ g, rat g ∧ g⁻¹*a∈Subgroup.center A) ∧
        (∀ χ : Δ →* ℂˣ, (∀ δ : Δ, δ.val∈Q → χ δ=1) →
          ∃ ν : A →* ℂˣ, Continuous ν ∧ ∀ δ : Δ, ‖(χ δ : ℂ)‖ = ‖(ν δ.val : ℂ)‖) ∧
        (∃ (Y : Type) (ty : TopologicalSpace Y) (meas : MeasurableSpace Y),
          letI := ty
          letI := meas
          ∃ (_ : T2Space Y) (_ : BorelSpace Y) (π : A → Y)
            (act : A → Y → Y) (μ : MeasureTheory.Measure Y),
            MeasureTheory.IsFiniteMeasureOnCompacts μ ∧ MeasureTheory.Measure.IsOpenPosMeasure μ ∧
            Topology.IsQuotientMap π ∧ (∀ x y, π x = π y ↔ x*y⁻¹∈Δ) ∧
            (∀ a, MeasureTheory.MeasurePreserving (act a) μ μ) ∧
            ∀ a x, act a (π x) = π (x*a)) ∧
        ∀ L : Subgroup A, IsOpen (L : Set A) →
          ∃ shell : Finset A, ∀ x : A,
            (∃ δ : Δ, ∃ y∈shell, ∃ j∈L, x=δ.val*y*j) ∨
            ∃ b : B₂, ∀ u, U b u →
              ∃ δ : Δ, δ.val∈Q ∧ U b δ.val ∧ ∃ j∈L, u*x=δ.val*x*j := by
  classical
  obtain ⟨haar,Λ,lc,lt,ls,ld,d,Ξ,center,cn,ker,inj,shell⟩ := hd Q hq inferInstance
  letI : Ξ.Normal := Subgroup.normal_of_le_center center
  letI : DiscreteTopology ↥(Q ⊔ Ξ) :=
    discreteByDegree Q Ξ d cn ker center (fun z hz e => inj hz Ξ.one_mem (e.trans (map_one d).symm))
  refine ⟨Q,Q ⊔ Ξ,hq,le_sup_left,?_,modulusByDegrees Q Ξ center d cn ker inj,
    legacyVolume _ haar,shell⟩
  intro x hx'
  obtain ⟨q,hq',z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx'
  exact ⟨q,(hq q).mp hq',by rw [inv_mul_cancel_left];exact center hz⟩

open RadA in
theorem shellsByDegrees (hd : DegreeReduction) : CuspShells := by
  classical
  unfold DegreeReduction at hd
  unfold CuspShells
  intro p n r hp F hf alg ff I J X M pair ev T Z coord pin model B Γ P S w D G V σ E O inc desc loc
    eqs deg fix hn hg hm ho perm hv H K A rat rad hl hk
  change ResearchSupport.Defs.Ramanujan.Place F → ValuationSubring (TMA.B F) at V
  change ∀ v : ResearchSupport.Defs.Ramanujan.Place F, Subgroup (TMA.U (Fin n) (TMA.E (V v))) at H
  have ek : K = Kloc V H := by
    funext v
    ext x
    rw [hk]
    exact ⟨fun h => ⟨fun i j => (h i j).1,fun i j => (h i j).2⟩,
      fun h i j => ⟨h.1 i j,h.2 i j⟩⟩
  subst K
  intro B₁ N reg oc
  have h1 := fun v => (oc v).1
  have h2 := fun v => (oc v).2
  letI : Fact (∀ v, IsOpen (Kloc V H v : Set (H v))) := ⟨h1⟩
  letI : IsTopologicalGroup (TMA.A V H) := inferInstance
  letI : SecondCountableTopology (TMA.A V H) := ctA (ZMod p) V hv H h1
  letI : LocallyCompactSpace (TMA.A V H) :=
    (boxCp V H h2).locallyCompactSpace_of_mem_nhds_of_group
      ((boxOp V H h1).mem_nhds (boxSG V H).one_mem)
  let Q := ratSG V H σ
  have hq : ∀ x, x ∈ Q ↔ rat x := ratIff V H σ
  have hj : ∀ᶠ v in Filter.cofinite, TMA.intPair (O v) (1 : (M (E v))ˣ) :=
    Filter.Eventually.of_forall fun v => ⟨TMA.rone _,TMA.rone _⟩
  obtain ⟨W,hw,hmw,hx⟩ :=
    TMA.disc (fun _ => 1) σ (ZMod p) V hv (fun _ => 1) hj H h1
  letI discQ : DiscreteTopology Q := by
    apply discreteTopology_of_isOpen_singleton_one
    apply isOpen_induced_iff.mpr
    refine ⟨W,hw,?_⟩
    ext x
    constructor
    · intro mem
      obtain ⟨y,hy,he⟩ := x.property
      exact Subtype.ext (hx x.val mem ⟨y,hy,fun v => by
        rw [he];simp [TMA.iso]⟩)
    · rintro (rfl : x=1)
      exact hmw
  exact finishShells (A:=TMA.A V H) rat N Q hq
    (hd p n r F S w D G V σ hn hg hm ho perm hv H _ hl hk reg oc)
#print axioms finishShells
#print axioms shellsByDegrees
end LiuGlobalTransfer
