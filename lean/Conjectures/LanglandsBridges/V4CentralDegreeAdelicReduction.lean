import Mathlib
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.Cover
import Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction.RadicalBounds
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice
namespace CompactReduction100
noncomputable section
open Filter Topology
theorem finiteOutside {I X B : Type} [Finite I] (R : Set X)
    (weight : X → I → ℤ) (dir : B → I → ℤ)
    (sep : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ∃ b, ∀ i, dir b i = weight y i - weight x i)
    (ok : X → Prop)
    (large : ∀ b, ∃ m : ℕ, ∀ x ∈ R, (∀ i j, dir b j < dir b i →
      (m : ℤ) ≤ weight x i - weight x j) → ok x) : {x ∈ R | ¬ok x}.Finite := by
  classical
  let face (b : B) : Set (I × I) := {a | dir b a.2 < dir b a.1}
  choose k hk using large
  let l (s : Set.range face) := k s.property.choose
  obtain ⟨m,hm⟩ := (Set.finite_range l).bddAbove
  by_contra h
  let f := Set.Infinite.natEmbedding _ h
  let dist (n : ℕ) (a : I × I) := (weight (f n).val a.1 - weight (f n).val a.2).toNat
  let code := fun n a => (dist n a, m - dist n a)
  obtain ⟨n,t,hnt,hle⟩ := wellQuasiOrdered_le code
  obtain ⟨b,hb⟩ := sep _ (f n).property.1 _ (f t).property.1
    (fun e => hnt.ne (f.injective (Subtype.ext e)))
  let s : Set.range face := ⟨face b,b,rfl⟩
  let b' := s.property.choose
  have e : face b' = face b := s.property.choose_spec
  have bd : k b' ≤ m := hm (Set.mem_range_self s)
  apply (f t).property.2
  apply hk b' _ (f t).property.1
  intro i j ij
  have hg : (i,j) ∈ face b := e ▸ (show (i,j) ∈ face b' from ij)
  change dir b j < dir b i at hg
  rw [hb,hb] at hg
  have h1 : m - dist n (i,j) ≤ m - dist t (i,j) := (hle (i,j)).2
  have h2 : dist n (j,i) ≤ dist t (j,i) := (hle (j,i)).1
  dsimp only [dist] at h1 h2
  omega
theorem compactSieve {I X B A : Type} [Finite I] [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] (R : Set X)
    (weight : X → I → ℤ) (dir : B → I → ℤ)
    (sep : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ∃ b, ∀ i, dir b i = weight y i - weight x i)
    (step : X → A → Prop)
    (unique : ∀ x t u, step x t → step x u → t = u)
    (C : Set A) (hC : IsCompact C)
    (Q L : Subgroup A) (N : B → A → Prop)
    (cover : ∀ x : A, ∃ q ∈ Q, ∃ z : Subgroup.center A, ∃ a ∈ R, ∃ t : A,
            step a t ∧ ∃ y ∈ C, x = q*z.val*t*y)
    (large : ∀ b, ∃ m : ℕ, ∀ a ∈ R, (∀ i j, dir b j < dir b i →
      (m : ℤ) ≤ weight a i - weight a j) → ∀ t, step a t →
        ∀ y ∈ C, ∀ u, N b u → ∃ δ ∈ Q, N b δ ∧ ∃ j ∈ L, u*(t*y) = δ*(t*y)*j) :
    let U := fun (b : B × ↥Q) (x : A) => N b.1 (b.2.val*x*b.2.val⁻¹)
    ∃ K : Set A, IsCompact K ∧ ∀ x : A,
      (∃ q∈Q, ∃ z : Subgroup.center A, ∃ y∈K, x=q*z.val*y) ∨
      ∃ b : B × ↥Q, ∀ u, U b u → ∃ δ∈Q, U b δ ∧ ∃ j∈L, u*x=δ*x*j := by
  classical
  intro U
  let ok (a : X) := ∃ b, ∀ t, step a t → ∀ y ∈ C, ∀ u, N b u →
    ∃ δ ∈ Q, N b δ ∧ ∃ j ∈ L, u*(t*y) = δ*(t*y)*j
  have fin := finiteOutside R weight dir sep ok (fun b => by
    obtain ⟨m,hm⟩ := large b
    exact ⟨m,fun a har ha => ⟨b,hm a har ha⟩⟩)
  have rep (a : X) : ∃ t, ∀ z, step a z → z = t := by
    by_cases h : ∃ t, step a t
    · exact ⟨h.choose,fun z hz => unique a z _ hz h.choose_spec⟩
    · exact ⟨1,fun z hz => (h ⟨z,hz⟩).elim⟩
  choose T hT using rep
  refine ⟨⋃ a ∈ {x ∈ R | ¬ok x}, (fun y => T a*y) '' C,
    fin.isCompact_biUnion (fun a _ => hC.image (continuous_const.mul continuous_id)),?_⟩
  intro x
  obtain ⟨q,hq,z,a,ha,t,ht,y,hy,rfl⟩ := cover x
  by_cases good : ok a
  · obtain ⟨b,hb⟩ := good
    refine Or.inr ⟨(b,⟨q⁻¹,Q.inv_mem hq⟩),fun u hu => ?_⟩
    change N b (q⁻¹*u*(q⁻¹)⁻¹) at hu
    rw [inv_inv] at hu
    obtain ⟨δ,hδ,hn,j,hj,he⟩ := hb t ht y hy _ hu
    refine ⟨q*δ*q⁻¹,Q.mul_mem (Q.mul_mem hq hδ) (Q.inv_mem hq),?_,j,hj,?_⟩
    · change N b (q⁻¹*(q*δ*q⁻¹)*(q⁻¹)⁻¹)
      rwa [show q⁻¹*(q*δ*q⁻¹)*(q⁻¹)⁻¹ = δ by group]
    · have cz := Subgroup.mem_center_iff.mp z.property
      rw [cz q, mul_assoc z.val, mul_assoc z.val, ←mul_assoc u z.val,cz u,mul_assoc z.val,
        ←mul_assoc (q*δ*q⁻¹) z.val,cz (q*δ*q⁻¹)]
      calc
        _ = z.val * (q*((q⁻¹*u*q)*(t*y))) := by group
        _ = _ := by rw [he];group
  · refine Or.inl ⟨q,hq,z,t*y,Set.mem_biUnion ⟨ha,good⟩ ⟨y,hy,?_⟩,by group⟩
    rw [hT a t ht]
end
end CompactReduction100
open CompactReduction100

set_option maxHeartbeats 8200000 in
private theorem compactRec100 : (by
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
    let B₂ := B₁ × ↥Q
    let U := fun (b : B₂) (x : A) => N b.1 (b.2.val*x*b.2.val⁻¹)
    ∀ L : Subgroup A, IsOpen (L : Set A) →
      ∃ C : Set A, IsCompact C ∧ ∀ x : A,
        (∃ q∈Q, ∃ a : Subgroup.center A, ∃ y∈C, x=q*a.val*y) ∨
        ∃ b : B₂, ∀ u, U b u →
          ∃ δ∈Q, U b δ ∧ ∃ j∈L, u*x=δ*x*j) := by
  have cv := OnePlace100.siegel
  have ct := LocalGeo100.contractRadical100
  classical
  intro p n r hp F iF iA iFF I J X M pair ev T Z coord pin model B Γ P S w D G V σ E O inc desc loc
    eqs deg fix hn hG hm ho hg hv H K A rat rad hH hK B₁ N hfix hc Q hQ hdisc B₂ U L hL
  letI : Fact (∀ v, IsOpen (K v : Set (H v))) := ⟨fun v => (hc v).1⟩
  letI : IsTopologicalGroup A := inferInstance
  obtain ⟨v₀,s,hs,R,hR,hinj,C,hC,cover⟩ :=
    cv p n r F S w D G V σ hn hG hm ho hg hv H K hH hK hfix hc Q hQ hdisc
  have contract := ct p n r F S w D G V σ hn hG hm ho hg hv H K hH hK hfix hc Q hQ hdisc
    v₀ s hs L hL C hC
  let step := fun (a : X) (t : A) => (∀ v, v ≠ v₀ → t v = 1) ∧
    (t v₀).val.val = Matrix.diagonal (fun i : I =>
      inc v₀ (algebraMap F B (↑(s ^ (-(deg a i))) : F)))
  refine compactSieve R deg (fun b : B₁ => deg b.val) ?_ step ?_ C hC Q L N cover ?_
  · intro x hx y hy ne
    have sub (d : X) : pair d (y-x) = pair d y - pair d x := by
      simp only [pair,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    have fixsub : fix (y-x) := by
      intro g i
      change pair (w (σ g i)) (y-x) = pair (w i) (y-x)
      rw [sub,sub]
      exact congrArg₂ (· - ·) (hR y hy g i) (hR x hx g i)
    have nd : ∃ d ∈ D, pair d.1 (y-x) ≠ 0 := by
      by_contra! bad
      apply ne
      apply hinj hx hy
      funext d
      exact (sub_eq_zero.mp ((sub d.val.1).symm.trans (bad _ d.property))).symm
    exact ⟨⟨y-x,fixsub,nd⟩,fun i => sub (w i)⟩
  · intro a t u ht hu
    apply RestrictedProduct.ext
    intro v
    by_cases e : v = v₀
    · subst v
      exact Subtype.ext (Units.ext (ht.2.trans hu.2.symm))
    · exact (ht.1 v e).trans (hu.1 v e).symm
  · intro b
    obtain ⟨m,hm'⟩ := contract b
    exact ⟨m,fun a har => hm' a (hR a har)⟩

namespace Central100
noncomputable section
theorem completeSC {B : Type} [Field B] [Countable B] (V : ValuationSubring B) :
    SecondCountableTopology V.valuation.Completion := by
  letI : Countable V.ValueGroup := V.valuation_surjective.countable
  letI : Countable (WithVal V.valuation) := (WithVal.equiv V.valuation).injective.countable
  let E := V.valuation.Completion
  letI : TopologicalSpace.SeparableSpace E :=
    ⟨⟨_, Set.countable_range _, UniformSpace.Completion.denseRange_coe⟩⟩
  letI : Countable (Valued.v (R := E)).ValueGroup₀ :=
    MonoidWithZeroHom.ValueGroup₀.embedding_injective.countable
  letI : Countable (Valued.v (R := E)).ValueGroup₀ˣ := Units.val_injective.countable
  letI := (Valued.hasBasis_uniformity E _).isCountablyGenerated
  exact UniformSpace.secondCountable_of_separable E

theorem unitSC {n : ℕ} {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    [SecondCountableTopology E] (H : Subgroup (Matrix (Fin n) (Fin n) E)ˣ) :
    SecondCountableTopology H := by
  letI : SecondCountableTopology (Matrix (Fin n) (Fin n) E) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → E))
  letI : SecondCountableTopology (Matrix (Fin n) (Fin n) E)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  letI : SecondCountableTopology (Matrix (Fin n) (Fin n) E)ˣ :=
    Units.isClosedEmbedding_embedProduct.isEmbedding.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
section
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
lemma relMass (μ : Measure G) [μ.IsMulLeftInvariant]
    (K L : Subgroup G) (oK : IsOpen (K : Set G)) (cK : IsCompact (K : Set G))
    (oL : IsOpen (L : Set G)) : (L.relIndex K : ℝ≥0∞) * μ (↑K ∩ ↑L) = μ ↑K := by
  let H := L.subgroupOf K
  have hO : IsOpen (H : Set K) := oL.preimage continuous_subtype_val
  letI : CompactSpace K := isCompact_iff_compactSpace.mp cK
  letI : DiscreteTopology (K ⧸ H) := QuotientGroup.discreteTopology hO
  letI : Finite (K ⧸ H) := finite_of_compact_of_discrete
  letI : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let e : K → G := Subtype.val
  have em : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe oK.measurableSet
  let ν := μ.comap e
  haveI : ν.IsMulLeftInvariant := by
    apply (forall_measure_preimage_mul_iff ν).mp
    intro g U _
    unfold ν
    rw [em.comap_apply,em.comap_apply,←measure_preimage_mul μ g.val (e '' U)]
    congr 1
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨g*y,hy,rfl⟩
    · rintro ⟨y,hy,hz⟩
      refine ⟨g⁻¹ * y,show g*(g⁻¹*y) ∈ U by simpa using hy,?_⟩
      change g.val⁻¹ * e y = z
      rw [hz,inv_mul_cancel_left]
  have h := MeasureTheory.Subgroup.index_mul_measure H hO.measurableSet ν
  unfold ν at h
  have he : e '' (H : Set K) = (↑K ∩ ↑L : Set G) := by
    ext x
    exact ⟨by rintro ⟨a,ha,rfl⟩;exact ⟨a.property,ha⟩,fun hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩⟩
  have hu : e '' Set.univ = (K : Set G) := by simp [e]
  rw [em.comap_apply,em.comap_apply,he,hu] at h
  exact h
def twist (K : Subgroup G) (g : G) := K.map (MulAut.conj g).toMonoidHom

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma twistIff (K : Subgroup G) (g z : G) : z ∈ twist K g ↔ g⁻¹ * z * g ∈ K := by
  change z ∈ K.map (↑(MulAut.conj g)) ↔ _
  rw [Subgroup.map_equiv_eq_comap_symm,Subgroup.mem_comap]
  exact Iff.rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma swapIndex (K : Subgroup G) (g : G) :
    K.relIndex (twist K g) = (twist K g⁻¹).relIndex K := by
  have h := Subgroup.relIndex_comap K (MulAut.conj g).toMonoidHom K
  have e : K.comap (MulAut.conj g).toMonoidHom = twist K g⁻¹ := by
    ext z
    rw [twistIff,inv_inv]
    rfl
  rw [e] at h
  exact h.symm

variable [LocallyCompactSpace G]
lemma modOne (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegular]
    (K : Subgroup G) (oK : IsOpen (K : Set G)) (cK : IsCompact (K : Set G))
    (g : G) (h : (twist K g).relIndex K = (twist K g⁻¹).relIndex K) :
    modularCharacter g = 1 := by
  have cg : Continuous fun x => g*x*g⁻¹ :=
    (continuous_const.mul continuous_id).mul continuous_const
  have cL : IsCompact (twist K g : Set G) := cK.image cg
  have e : (twist K g : Set G) = (fun z => g⁻¹*z*g) ⁻¹' (K:Set G) :=
    Set.ext (twistIff K g)
  have oL : IsOpen (twist K g : Set G) := by
    rw [e]
    exact oK.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have eq : μ (K:Set G) = μ (twist K g:Set G) := by
    rw [←relMass μ K (twist K g) oK cK oL,←relMass μ (twist K g) K oL cL oK,
      swapIndex,h,Set.inter_comm]
  have em := congrArg (fun ν : Measure G => ν (K:Set G)) (map_right_mul_eq_modularCharacterFun_smul μ g)
  change (μ.map (· * g)) (K:Set G) = (modularCharacterFun g • μ) (K:Set G) at em
  rw [Measure.map_apply (measurable_id'.mul_const _) oK.measurableSet,Measure.smul_apply,
    ENNReal.smul_def,smul_eq_mul] at em
  have ep : μ ((fun z => z*g) ⁻¹' (K:Set G)) = μ (twist K g:Set G) := by
    rw [e];exact (measure_preimage_mul μ g⁻¹ ((fun z => z*g) ⁻¹' (K:Set G))).symm
  rw [ep,←eq] at em
  apply ENNReal.coe_inj.mp
  apply (ENNReal.mul_left_inj (oK.measure_pos μ ⟨1,K.one_mem⟩).ne' cK.measure_ne_top).mp
  rw [ENNReal.coe_one,one_mul]
  exact em.symm
end
section
open RestrictedProduct
variable {P : Type} {H : P → Type} [∀ i, Group (H i)] (K : ∀ i, Subgroup (H i))
abbrev AP := RestrictedProduct H (fun i => (K i : Set (H i))) cofinite
def box : Subgroup (AP K) where
  carrier := {x | ∀ i, x i ∈ K i}
  one_mem' i := (K i).one_mem
  mul_mem' ha hb i := (K i).mul_mem (ha i) (hb i)
  inv_mem' ha i := (K i).inv_mem (ha i)
lemma single_box [DecidableEq P] (i : P) (y : H i) (hy : y ∈ K i) :
    mulSingle K i y ∈ box K := by
  intro j
  by_cases h : j = i
  · subst j
    rwa [mulSingle_eq_same]
  · rw [mulSingle_eq_of_ne _ _ h]
    exact (K j).one_mem

lemma boxIndex (i : P) (g : AP K) (hg : ∀ j, j ≠ i → g j = 1) :
    (twist (box K) g).relIndex (box K) = (twist (K i) (g i)).relIndex (K i) := by
  classical
  let e : AP K →* H i := evalMonoidHom H i
  have eg : (box K).map e = K i := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx i
    · intro hy
      exact ⟨_,single_box K i y hy,mulSingle_eq_same K i y⟩
  have t : (twist (box K) g).subgroupOf (box K) =
      ((twist (K i) (g i)).comap e).subgroupOf (box K) := by
    ext x
    change x.val ∈ twist (box K) g ↔ x.val i ∈ twist (K i) (g i)
    rw [twistIff,twistIff]
    refine ⟨fun h => h i,fun h j => ?_⟩
    by_cases hj : j = i
    · subst j
      exact h
    change (g j)⁻¹ * x.val j * g j ∈ K j
    rw [hg j hj,inv_one,one_mul,mul_one]
    exact x.property j
  change ((twist (box K) g).subgroupOf (box K)).index = _
  rw [t]
  exact (Subgroup.relIndex_comap _ e _).trans (by rw [eg])

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma twistInside (D : Subgroup G) (g : G) (h : g ∈ D) : twist D g = D := by
  ext z
  rw [twistIff,D.mul_mem_cancel_right h,D.mul_mem_cancel_left (D.inv_mem h)]

lemma assemble {Y : Type} [Monoid Y] (f : AP K →* Y)
    (h : ∀ g ∈ box K, f g = 1)
    (hj : ∀ i, ∀ g : AP K, (∀ j, j ≠ i → g j = 1) → f g = 1) (x : AP K) : f x = 1 := by
  classical
  have hfin : {i | x i ∉ K i}.Finite := x.property
  suffices ∀ s : Finset P, ∀ a : AP K, (∀ j, j ∉ s → a j ∈ K j) → f a = 1 from
    this hfin.toFinset x (fun j hj => by simpa using hj)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun a ha => h a (fun j => ha j (by simp))
  | @insert i s hi ih =>
    intro a ha
    let b := mulSingle K i (a i)
    have hb : ∀ j, j ≠ i → b j = 1 := fun _ h => mulSingle_eq_of_ne _ _ h
    have hz : f (a*b⁻¹) = 1 := by
      apply ih
      intro j hjs
      change a j * (b j)⁻¹ ∈ K j
      by_cases he : j = i
      · subst j
        rw [show b i = a i from mulSingle_eq_same _ _ _,mul_inv_cancel]
        exact (K i).one_mem
      rw [hb j he,inv_one,mul_one]
      exact ha j (by simp [he,hjs])
    rw [←inv_mul_cancel_right a b,map_mul,hz,hj i b hb,one_mul]
variable [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
    [Fact (∀ i, IsOpen (K i : Set (H i)))] [SecondCountableTopology (AP K)]
theorem biHaar (hK : ∀ i, IsCompact (K i : Set (H i)))
    (localIndex : ∀ i g, (twist (K i) g).relIndex (K i) = (twist (K i) g⁻¹).relIndex (K i)) :
    letI : MeasurableSpace (AP K) := borel (AP K)
    ∃ μ : Measure (AP K), μ.IsHaarMeasure ∧ μ.IsMulRightInvariant := by
  letI : MeasurableSpace (AP K) := borel (AP K)
  haveI : BorelSpace (AP K) := ⟨rfl⟩
  have oK : IsOpen (box K : Set (AP K)) := isOpen_forall_mem Fact.out
  have cK : IsCompact (box K : Set (AP K)) := by
    letI : ∀ i, CompactSpace ↥(K i : Set (H i)) := fun i => isCompact_iff_compactSpace.mp (hK i)
    let f := structureMap H (fun i => (K i : Set (H i))) cofinite
    have e : (box K : Set (AP K)) = Set.range f :=
      (range_structureMap H (fun i => (K i : Set (H i)))).symm
    rw [e]
    exact isCompact_range (show Continuous f from isEmbedding_structureMap.continuous)
  haveI : LocallyCompactSpace (AP K) :=
    cK.locallyCompactSpace_of_mem_nhds_of_group (oK.mem_nhds (box K).one_mem)
  let μ : Measure (AP K) := haar
  have hi : ∀ x : AP K, modularCharacter x = 1 := by
    apply assemble K modularCharacter
    · intro x hx
      apply modOne μ _ oK cK
      rw [twistInside _ _ hx,twistInside _ _ ((box K).inv_mem hx)]
    · intro i g hg
      apply modOne μ _ oK cK
      rw [boxIndex K i g hg,boxIndex K i g⁻¹ (fun j e => by
        change (g j)⁻¹ = 1
        rw [hg j e,inv_one])]
      exact localIndex i (g i)
  refine ⟨μ,inferInstance,⟨fun g => ?_⟩⟩
  rw [map_right_mul_eq_modularCharacterFun_smul,show modularCharacterFun g = 1 from hi g,one_smul]
end
lemma shell (C : Set G) (hC : IsCompact C) (L : Subgroup G) (oL : IsOpen (L:Set G)) :
    ∃ s : Finset G, ∀ x ∈ C, ∃ y ∈ s, ∃ j ∈ L, x = y*j := by
  classical
  let O := fun y : G => {x | y⁻¹*x ∈ L}
  have ho : ∀ y, IsOpen (O y) := fun y => oL.preimage (continuous_const.mul continuous_id)
  have inc : C ⊆ ⋃ y, O y := fun x _ =>
    Set.mem_iUnion.mpr ⟨x,by show x⁻¹*x ∈ L;rw [inv_mul_cancel];exact L.one_mem⟩
  obtain ⟨s,hs⟩ := hC.elim_finite_subcover O ho inc
  refine ⟨s,fun x hx => ?_⟩
  obtain ⟨y,hy,hy'⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact ⟨y,hy,_,hy',(mul_inv_cancel_left y x).symm⟩

theorem tighten {Λ B : Type} [CommGroup Λ] (Q : Subgroup G) (N : B → G → Prop)
    (z : Λ →* Subgroup.center G) (T : Set (Subgroup.center G)) (hc : IsCompact T)
    (decomp : ∀ a : Subgroup.center G, ∃ b c : Subgroup.center G, ∃ t : Λ,
       b.val ∈ Q ∧ c ∈ T ∧ a = b*c*z t)
    (L : Subgroup G) (oL : IsOpen (L : Set G))
    (cover : ∃ C : Set G, IsCompact C ∧ ∀ x : G,
      (∃ q ∈ Q, ∃ a : Subgroup.center G, ∃ y ∈ C, x = q*a.val*y) ∨
        ∃ b, ∀ u, N b u → ∃ δ ∈ Q, N b δ ∧ ∃ j ∈ L, u*x = δ*x*j) :
    let Δ := Q ⊔ ((Subgroup.center G).subtype.comp z).range
    ∃ s : Finset G, ∀ x : G,
      (∃ δ : Δ, ∃ y ∈ s, ∃ j ∈ L, x = δ.val*y*j) ∨
        ∃ b, ∀ u, N b u → ∃ δ : Δ, δ.val ∈ Q ∧ N b δ.val ∧ ∃ j ∈ L, u*x = δ.val*x*j := by
  intro Δ
  obtain ⟨C,hC,hx⟩ := cover
  obtain ⟨s,hs⟩ := shell (Subtype.val '' T * C) ((hc.image continuous_subtype_val).mul hC) L oL
  have qd : Q ≤ Δ := le_sup_left
  have zd (t : Λ) : (z t).val ∈ Δ :=
    (show ((Subgroup.center G).subtype.comp z).range ≤ Δ from le_sup_right) ⟨t,rfl⟩
  refine ⟨s,fun x => ?_⟩
  rcases hx x with ⟨q,hq,a,y,hy,rfl⟩ | ⟨b,hb⟩
  · obtain ⟨bb,c,t,hb,ct,rfl⟩ := decomp a
    obtain ⟨w,hw,j,hj,he⟩ := hs (c.val*y) ⟨c.val,⟨c,ct,rfl⟩,y,hy,rfl⟩
    refine Or.inl ⟨⟨q*bb.val*(z t).val,Δ.mul_mem (qd (Q.mul_mem hq hb)) (zd t)⟩,w,hw,j,hj,?_⟩
    change q*(bb.val*c.val*(z t).val)*y = q*bb.val*(z t).val*w*j
    rw [mul_assoc bb.val,Subgroup.mem_center_iff.mp (z t).property c.val]
    simp only [mul_assoc,he]
  · refine Or.inr ⟨b,fun u hu => ?_⟩
    obtain ⟨δ,hδ,h⟩ := hb u hu
    exact ⟨⟨δ,qd hδ⟩,hδ,h⟩
end
end Central100
open Central100
set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4CentralDegreeAdelicReduction : (by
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
    (letI : MeasurableSpace A := borel A
     ∃ m : MeasureTheory.Measure A, m.IsHaarMeasure ∧ m.IsMulRightInvariant) ∧ ∃ (Λ : Type) (_ : CommGroup Λ) (_ : IsMulTorsionFree Λ)
      (_ : TopologicalSpace Λ) (_ : DiscreteTopology Λ) (d : A →* Λ) (Ξ : Subgroup A),
      let Δ := Q ⊔ Ξ
      let B₂ := B₁ × ↥Q
      let U := fun (b : B₂) (x : A) => N b.1 (b.2.val*x*b.2.val⁻¹)
      Ξ ≤ Subgroup.center A ∧ Continuous d ∧ Q ≤ d.ker ∧ Set.InjOn d (Ξ : Set A) ∧
        ∀ L : Subgroup A, IsOpen (L : Set A) →
          ∃ shell : Finset A, ∀ x : A,
            (∃ δ : Δ, ∃ y∈shell, ∃ j∈L, x=δ.val*y*j) ∨
            ∃ b : B₂, ∀ u, U b u →
              ∃ δ : Δ, δ.val∈Q ∧ U b δ.val ∧ ∃ j∈L, u*x=δ.val*x*j) := by
  have cm := compactRec100
  have un := Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity
  have ce := Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice
  classical
  intro p n r hp F iF iA iFF I J X M pair ev T Z coord pin model B Γ P S w D G V σ E O inc desc loc
    eqs deg fix hn hG hm ho hg hv H K A rat rad hH hK B₁ N hfix hc Q hQ hdisc
  letI : Fact (∀ v, IsOpen (K v : Set (H v))) := ⟨fun v => (hc v).1⟩
  letI : IsTopologicalGroup A := inferInstance
  have cover := cm p n r F S w D G V σ hn hG hm ho hg hv H K hH hK hfix hc Q hQ hdisc
  have uniform := un p n r F S w D G V σ hn hG hm ho hg hv H K hH hK hfix hc
  constructor
  · letI : Countable P := V4LRU.LocalAlgebra.countable_places p F
    letI : Countable F := V4LRU.LocalAlgebra.countable_functionField p F
    letI : Countable B := Set.countable_univ_iff.mp ((Algebraic.countable F B).mono
      fun a _ => Algebra.IsAlgebraic.isAlgebraic a)
    letI : ∀ v, SecondCountableTopology (E v) := fun v => completeSC (V v)
    letI : ∀ v, SecondCountableTopology (H v) := fun v => unitSC (H v)
    letI : SecondCountableTopology A :=
      (V4LRU.LocalAlgebra.top_props_A (H := fun v => ↥(H v)) K hc).2.2
    exact biHaar (H:=fun v => ↥(H v)) K (fun v => (hc v).2) uniform
  let tw := fun (g:Γ) (x:M B) => Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))
  have i1 : (1 : G).val.val = 1 := rfl
  have i2 : (1 : G).val.inv = 1 := rfl
  have he : ∀ y : M B, desc y ↔ ((∀ i j,IsSeparable F (y i j)) ∧ ∀ g : Γ,
      (1:G).val.val * tw g y * (1:G).val.inv = y) := by
    intro y
    simp only [i1,i2,one_mul,mul_one]
    refine and_congr_right (fun _ => ⟨fun h g => ?_,fun h g i j => ?_⟩)
    · ext i j
      simpa [tw] using (h g (σ g⁻¹ i) (σ g⁻¹ j)).symm
    · simpa [tw] using (congrArg (fun z => z (σ g i) (σ g j)) (h g)).symm
  have reg := ce p n r F S w D G (fun _ => 1) V σ hn hG hm ho hg
    (IsLocallyConstant.const 1)
  have sep : ∀ g : Γ, ∀ x ∈ G, (∀ i j,IsSeparable F (x.val i j)) →
      ∀ i j,IsSeparable F (((1:G).val.val*tw g x.val*(1:G).val.inv) i j) := by
    intro g x hx hs i j
    simp only [i1,i2,mul_one,one_mul,tw,Matrix.of_apply]
    exact (hs _ _).map g.toAlgHom g.injective
  have coc : ∀ g h : Γ, ∀ x ∈ G, (1:G).val.val*tw (g*h) x.val*(1:G).val.inv =
      (1:G).val.val*tw g ((1:G).val.val*tw h x.val*(1:G).val.inv)*(1:G).val.inv := by
    intro g h x _
    ext i j
    simp [tw,i1,i2]
    rfl
  have pre := reg sep coc hv (fun v => (1 : (M (E v))ˣ)) H K
  have a1 : ∀ v, eqs (1 : (M (E v))ˣ) :=
    fun v => ((hH v 1).mp (H v).one_mem).1
  have a2 : ∀ᶠ v in Filter.cofinite, ∀ i j,
      (1 : (M (E v))ˣ).val i j ∈ O v ∧ (1 : (M (E v))ˣ).inv i j ∈ O v :=
    Filter.Eventually.of_forall fun v => (hK v 1).mp (K v).one_mem
  have a3 : ∀ v g,g ∈ H v ↔ eqs g ∧ (1 : (M (E v))ˣ).inv*g.val*(1 : (M (E v))ˣ).val ∈
      closure {x : M (E v) | ∃ y : M B,
        ((∀ i j, IsSeparable F (y i j)) ∧ ∀ g : Γ,
          (1:G).val.val * tw g y * (1:G).val.inv = y) ∧ ∀ i j,x i j = inc v (y i j)} := by
    intro v g
    simp only [hH,loc,←he,show (1 : (M (E v))ˣ).inv = 1 from rfl,Units.val_one,one_mul,mul_one]
  obtain ⟨m,d,z,T₀,hd,hq,_,hinj,hc₀,_,hf⟩ := pre a1 a2 a3 hK
  let Λ := Multiplicative (Fin m → ℤ)
  let u : Λ →* A := (Subgroup.center A).subtype.comp z
  let Ξ := u.range
  have heq (x : A) : x ∈ Q ↔ ∃ y : M B,
      ((∀ i j, IsSeparable F (y i j)) ∧ ∀ g : Γ,
        (1:G).val.val * tw g y * (1:G).val.inv = y) ∧
      ∀ v, (x v).val.val = (1 : (M (E v))ˣ).val *
        (Matrix.of fun a b => inc v (y a b)) * (1 : (M (E v))ˣ).inv := by
    rw [hQ]
    apply exists_congr
    intro y
    rw [he]
    simp only [show ∀ v, (1 : (M (E v))ˣ).inv = 1 from fun _ => rfl,Units.val_one,
      one_mul,mul_one]
    refine and_congr_right (fun _ => ⟨fun h v => Matrix.ext (h v),fun h v i j => ?_⟩)
    rw [h v];rfl
  refine ⟨Λ,inferInstance,inferInstance,inferInstance,inferInstance,d,Ξ,?_,hd.continuous,?_,?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact (z t).property
  · exact fun x hx => hq _ ((heq x).mp hx)
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ e
    exact congrArg u (hinj e)
  · intro L hL
    apply tighten Q (fun b : B₁ × ↥Q => fun x => N b.1 (b.2.val*x*b.2.val⁻¹)) z T₀ hc₀ _ L hL (cover L hL)
    intro a
    obtain ⟨b,c,t,hb,hc',ha⟩ := hf a
    exact ⟨b,c,t,(heq _).mpr hb,hc',ha⟩
