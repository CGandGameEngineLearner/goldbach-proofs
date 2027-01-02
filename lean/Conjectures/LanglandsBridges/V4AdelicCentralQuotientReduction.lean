import Mathlib
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction
import Conjectures.LanglandsBridges.V2LatticeUntwistCusp
import Conjectures.LanglandsBridges.BridgeV2DiscreteQuotientVolume
open Central100
open LocalGeo100
open ResearchSupport.Defs.Ramanujan Filter Topology LocalGeo100.RadA
namespace CQR
noncomputable section

variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    {Λ : Type} [CommGroup Λ] [IsMulTorsionFree Λ] [TopologicalSpace Λ] [DiscreteTopology Λ]

lemma discr (Q : Subgroup A) (h : ∃ W : Set A, IsOpen W ∧ 1 ∈ W ∧
    ∀ x ∈ W, x ∈ Q → x = 1) : DiscreteTopology Q := by
  obtain ⟨W,ho,h1,hW⟩ := h
  apply discreteTopology_of_isOpen_singleton_one
  have e : ({1} : Set Q) = Subtype.val ⁻¹' W := by
    ext x
    constructor
    · rintro (rfl : x = 1)
      exact h1
    · intro hx
      exact Subtype.ext (hW _ hx x.property)
  rw [e]
  exact ho.preimage continuous_subtype_val

lemma alone (Q : Subgroup A) [DiscreteTopology Q] :
    ∃ W : Set A, IsOpen W ∧ 1 ∈ W ∧ ∀ x ∈ W, x ∈ Q → x = 1 := by
  have h : IsOpen ({1} : Set Q) := isOpen_discrete _
  obtain ⟨W,ho,e⟩ := isOpen_induced_iff.mp h
  refine ⟨W,ho,?_,?_⟩
  · change (1 : Q) ∈ Subtype.val ⁻¹' W
    rw [e]
    exact Set.mem_singleton _
  · intro x hx hq
    have a : (⟨x,hq⟩ : Q) ∈ Subtype.val ⁻¹' W := hx
    rw [e] at a
    exact congrArg Subtype.val (show (⟨x,hq⟩ : Q) = 1 from a)

lemma addon (d : A →* Λ) (Q Z : Subgroup A) [DiscreteTopology Q]
    (hZ : Z ≤ Subgroup.center A) (hd : Continuous d) (hq : Q ≤ d.ker)
    (hi : Set.InjOn d (Z : Set A)) : DiscreteTopology ↥(Q ⊔ Z) := by
  classical
  letI : Z.Normal := Subgroup.normal_of_le_center hZ
  obtain ⟨W,ho,h1,hW⟩ := alone Q
  apply discr
  refine ⟨W ∩ d ⁻¹' {1}, ho.inter ((isOpen_discrete _).preimage hd),
    ⟨h1,show d 1 = 1 from map_one _⟩,?_⟩
  intro x hx hx'
  obtain ⟨y,hy,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx'
  have a : d (y*z) = 1 := hx.2
  rw [map_mul,show d y = 1 from hq hy,one_mul] at a
  have e : z = 1 := hi hz Z.one_mem (a.trans (map_one _).symm)
  exact hW _ hx.1 (by simpa [e] using hy)

lemma extend (d : A →* Λ) (Q Z : Subgroup A)
    (hZ : Z ≤ Subgroup.center A) (hd : Continuous d) (hq : Q ≤ d.ker)
    (hi : Set.InjOn d (Z : Set A)) (χ : ↥(Q ⊔ Z) →* ℂˣ)
    (hχ : ∀ δ : ↥(Q ⊔ Z), δ.val ∈ Q → χ δ = 1) :
    ∃ ν : A →* ℂˣ, Continuous ν ∧ ∀ δ : ↥(Q ⊔ Z), ‖(χ δ : ℂ)‖ = ‖(ν δ.val : ℂ)‖ := by
  classical
  letI : Z.Normal := Subgroup.normal_of_le_center hZ
  let ω := χ.comp (Subgroup.inclusion (show Z ≤ Q ⊔ Z from le_sup_right))
  obtain ⟨η,he,_⟩ := Conjectures.LanglandsBridges.V2LatticeUntwistCusp A Λ Empty d Z ω
    (fun _ => ⊥) (fun _ => 0) (fun _ i => Fin.elim0 i)
    (fun _ _ => 0) hd hi (fun _ => bot_le)
  refine ⟨η.comp d, (continuous_of_discreteTopology (f := η)).comp hd,?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨y,hy,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
  let u : ↥(Q ⊔ Z) := ⟨y, (show Q ≤ Q ⊔ Z from le_sup_left) hy⟩
  let v : ↥(Q ⊔ Z) := ⟨z, (show Z ≤ Q ⊔ Z from le_sup_right) hz⟩
  change ‖(χ (u*v) : ℂ)‖ = ‖(η (d (y*z)) : ℂ)‖
  rw [map_mul χ,hχ u hy,one_mul,map_mul d,show d y = 1 from hq hy,one_mul,
    show η (d z) = χ v from he ⟨z,hz⟩]

lemma volume [LocallyCompactSpace A] [T2Space A] [SecondCountableTopology A]
    (D : Subgroup A) [DiscreteTopology D] (haar :
      letI : MeasurableSpace A := borel A
      ∃ m : MeasureTheory.Measure A, m.IsHaarMeasure ∧ m.IsMulRightInvariant) :
    ∃ (Y : Type) (ty : TopologicalSpace Y) (meas : MeasurableSpace Y),
      letI := ty
      letI := meas
      ∃ (_ : T2Space Y) (_ : BorelSpace Y) (π : A → Y)
        (act : A → Y → Y) (μ : MeasureTheory.Measure Y),
          MeasureTheory.IsFiniteMeasureOnCompacts μ ∧ MeasureTheory.Measure.IsOpenPosMeasure μ ∧
          Topology.IsQuotientMap π ∧ (∀ x y, π x = π y ↔ x*y⁻¹∈D) ∧
          (∀ a, MeasureTheory.MeasurePreserving (act a) μ μ) ∧
          ∀ a x, act a (π x) = π (x*a) := by
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  obtain ⟨m,hm,rm⟩ := haar
  letI : m.IsHaarMeasure := hm
  letI : m.IsMulRightInvariant := rm
  letI : MeasurableSpace (A ⧸ D) := borel _
  obtain ⟨hp,hf,ha,μ,mc,mp,ma,_⟩ :=
    Conjectures.LanglandsBridges.BridgeV2DiscreteQuotientVolume A D m
  exact ⟨A ⧸ D,inferInstance,borel _,inferInstance,⟨rfl⟩,fun a => (↑(a⁻¹) : A ⧸ D),
    fun g y => g⁻¹ • y,μ,mc,mp,hp,hf,ma,ha⟩

lemma parts (Q Z : Subgroup A) (hZ : Z ≤ Subgroup.center A)
    (rat : A → Prop) (hr : ∀ x, x ∈ Q ↔ rat x) :
    ∀ a ∈ Q ⊔ Z, ∃ g, rat g ∧ g⁻¹*a ∈ Subgroup.center A := by
  letI : Z.Normal := Subgroup.normal_of_le_center hZ
  intro a ha
  obtain ⟨y,hy,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp ha
  exact ⟨y,(hr _).mp hy,by rw [inv_mul_cancel_left]; exact hZ hz⟩

end
end CQR
open CQR
set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4AdelicCentralQuotientReduction : (by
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
              ∃ δ : Δ, δ.val∈Q ∧ U b δ.val ∧ ∃ j∈L, u*x=δ.val*x*j) := by
  classical
  intro p n r _ F _ _ _ I J X M pair ev T Z coord pin model B Γ P S w D G V σ E O inc desc loc
    eqs deg fix hn hg hm ho hp hv H K A rat rad hl hk
  change Place F → ValuationSubring (TMA.B F) at V
  change ∀ v : Place F, Subgroup (TMA.U (Fin n) (TMA.E (V v))) at H
  have ek : K = Kloc V H := by
    funext v
    ext x
    rw [hk]
    exact ⟨fun h => ⟨fun i j => (h i j).1,fun i j => (h i j).2⟩,
      fun h i j => ⟨h.1 i j,h.2 i j⟩⟩
  subst K
  intro B₁ N reg hcut
  have h1 := fun v => (hcut v).1
  have h2 := fun v => (hcut v).2
  letI : Fact (∀ v, IsOpen (Kloc V H v : Set (H v))) := ⟨h1⟩
  letI : IsTopologicalGroup (TMA.A V H) := inferInstance
  letI : Countable (Place F) := V4LRU.LocalAlgebra.countable_places p F
  letI : Countable F := V4LRU.LocalAlgebra.countable_functionField p F
  letI : Countable B := Set.countable_univ_iff.mp ((Algebraic.countable F B).mono
    fun a _ => Algebra.IsAlgebraic.isAlgebraic a)
  letI : ∀ v, SecondCountableTopology (TMA.E (V v)) := fun v => completeSC (V v)
  letI : ∀ v, SecondCountableTopology (H v) := fun v => unitSC (H v)
  letI : SecondCountableTopology (TMA.A V H) :=
    (V4LRU.LocalAlgebra.top_props_A (H := fun v => ↥(H v)) (Kloc V H) hcut).2.2
  letI : LocallyCompactSpace (TMA.A V H) :=
    (boxCp V H h2).locallyCompactSpace_of_mem_nhds_of_group
      ((boxOp V H h1).mem_nhds (boxSG V H).one_mem)
  let Q := ratSG V H σ
  have hQ (x : A) : x ∈ Q ↔ rat x := ratIff V H σ x
  have dq : DiscreteTopology Q := by
    have id₀ (v : Place F) : TMA.intPair (O v) (1 : (M (E v))ˣ) := by
      constructor <;> intro i j <;> change (1 : M (E v)) i j ∈ O v <;>
        rw [Matrix.one_apply] <;> split <;> simp
    obtain ⟨W,hw,hm',hx⟩ := TMA.disc (fun _ => 1) σ (ZMod p) V hv
      (fun _ => 1) (Filter.Eventually.of_forall id₀) H h1
    refine discr Q ⟨W,hw,hm',?_⟩
    rintro x h ⟨y,hy,ey⟩
    apply hx _ h
    exact ⟨y,hy,fun v => by rw [ey]; simp [TMA.iso]⟩
  letI : DiscreteTopology Q := dq
  obtain ⟨haar,Λ,mc,tf,tp,dt,d,Ξ,cent,hd,hker,hi,shell⟩ :=
    Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction p n r F S w D G V σ hn hg hm ho hp hv H (Kloc V H)
      hl hk reg hcut Q hQ dq
  letI : DiscreteTopology ↥(Q ⊔ Ξ) := addon d Q Ξ cent hd hker hi
  exact ⟨Q,Q ⊔ Ξ,hQ,le_sup_left,CQR.parts Q Ξ cent rat hQ,CQR.extend d Q Ξ cent hd hker hi,
    CQR.volume (Q ⊔ Ξ) haar,shell⟩
