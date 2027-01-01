import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Group.Units

open Filter Topology
namespace CenterIdele

private theorem dense_units {F J : Type} [Field F] [Finite J]
    {L : J → Type} [∀ j, Field (L j)] [∀ j, TopologicalSpace (L j)]
    [∀ j, T1Space (L j)] [∀ j, ContinuousInv₀ (L j)]
    (f : ∀ j, F →+* L j) (hd : DenseRange fun x => fun j => f j x) :
    DenseRange fun x : Fˣ => fun j => Units.map (f j).toMonoidHom x := by
  classical
  let forget : (∀ j, (L j)ˣ) → ∀ j, L j := Pi.map fun j => Units.val
  have hop : IsOpenMap forget := by
    apply IsOpenMap.piMap
    · intro j
      have hz : IsOpen {z : L j | z ≠ 0} := isClosed_singleton.isOpen_compl
      exact hz.isOpenMap_subtype_val.comp (unitsHomeomorphNeZero (G₀ := L j)).isOpenMap
    · rw [Filter.cofinite_eq_bot]
      exact Filter.eventually_bot
  apply dense_iff_inter_open.mpr
  intro W hW hn
  obtain ⟨x,y,hy,he⟩ := hd.exists_mem_open (hop W hW) (hn.image forget)
  refine ⟨y, hy, ?_⟩
  rcases isEmpty_or_nonempty J with hJ | hj
  · exact ⟨1, funext fun i => isEmptyElim i⟩
  let j := Classical.choice hj
  have hx : x ≠ 0 := by
    intro h
    have hval : (y j : L j) = f j x := congrFun he j
    exact (y j).ne_zero (hval.trans (by rw [h, map_zero]))
  exact ⟨Units.mk0 x hx, funext fun i => Units.ext (congrFun he.symm i)⟩

private theorem weak_units {F J : Type} [Field F] [Finite J]
    (v : J → AbsoluteValue F ℝ) (h : ∀ i, (v i).IsNontrivial)
    (hv : Pairwise fun i j => ¬(v i).IsEquiv (v j)) :
    DenseRange fun x : Fˣ => fun i => Units.map
      ((algebraMap (WithAbs (v i)) (UniformSpace.Completion (WithAbs (v i)))).comp
        (WithAbs.equiv (v i)).symm.toRingHom).toMonoidHom x := by
  apply dense_units
  let co : ∀ i, WithAbs (v i) → UniformSpace.Completion (WithAbs (v i)) :=
    fun _ x => x
  have hc : Continuous (Pi.map co) :=
    continuous_pi fun i => (UniformSpace.Completion.continuous_coe _).comp (continuous_apply i)
  have hd : DenseRange (Pi.map co) :=
    DenseRange.piMap fun i => UniformSpace.Completion.denseRange_coe
  exact hd.comp (AbsoluteValue.denseRange_algebraMap_pi h hv) hc

end CenterIdele
open RestrictedProduct
namespace CenterIdele
private theorem all_mem {I P : Type} {G : I → Type} [∀ i, CommGroup (G i)]
    [∀ i, TopologicalSpace (G i)] (K : ∀ i, Subgroup (G i))
    (U : Set I) (hu : Uᶜ.Finite)
    (H : Subgroup (RestrictedProduct G (fun i => (K i : Set (G i))) cofinite))
    (hc : IsClosed {x | x ∈ H})
    (hs : ∀ i ∈ U, ∀ y : G i, (open scoped Classical in RestrictedProduct.mulSingle K i y ∈ H))
    (f : P → RestrictedProduct G (fun i => (K i : Set (G i))) cofinite)
    (hf : ∀ p, f p ∈ H)
    (hd : DenseRange fun p => fun i : ↥(Uᶜ) => f p i.val) :
    ∀ x, x ∈ H := by
  classical
  let B := fun i => (K i : Set (G i))
  let A := RestrictedProduct G B cofinite
  have ker : ∀ x : A, (∀ i ∉ U, x i = 1) → x ∈ H := by
    intro x hx
    let T := {i | x i ∈ K i}
    have ht : cofinite ≤ 𝓟 T := le_principal_iff.mpr x.2
    let y : RestrictedProduct G B (𝓟 T) := ⟨x.1, by exact Filter.eventually_principal.mpr fun _ hi => hi⟩
    let a : Finset I → RestrictedProduct G B (𝓟 T) := fun s =>
      ⟨fun i => if i ∈ s then x i else 1, Filter.eventually_principal.mpr (by
        intro i hi
        change (if i ∈ s then x i else 1) ∈ K i
        split
        · exact hi
        · exact (K i).one_mem)⟩
    have hlim : Tendsto a atTop (𝓝 y) := by
      apply isEmbedding_coe_of_principal.isInducing.tendsto_nhds_iff.mpr
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [Filter.eventually_finset_mem_atTop i] with s hi
      change (if i ∈ s then x i else 1) = x i
      rw [ite_eq_left hi]
    apply hc.mem_of_tendsto ((continuous_inclusion ht).continuousAt.tendsto.comp hlim)
    refine Eventually.of_forall fun s => ?_
    change inclusion G B ht (a s) ∈ H
    induction s using Finset.induction_on with
    | empty =>
      rw [show inclusion G B ht (a ∅) = 1 by
        apply RestrictedProduct.ext
        intro i
        change (if i ∈ (∅ : Finset I) then x i else 1) = 1
        simp]
      exact H.one_mem
    | @insert i s hi ih =>
      have hm : mulSingle K i (x i) ∈ H := by
        by_cases h : i ∈ U
        · exact hs i h _
        rw [hx i h, mulSingle_one]
        exact H.one_mem
      have eq : inclusion G B ht (a (insert i s)) =
          mulSingle K i (x i) * inclusion G B ht (a s) := by
        apply RestrictedProduct.ext
        intro j
        change (if j ∈ insert i s then x j else 1) =
          mulSingle K i (x i) j * (if j ∈ s then x j else 1)
        by_cases he : j = i
        · subst j
          simp [hi]
        · rw [mulSingle_eq_of_ne K _ he]
          simp [he]
      rw [eq]
      exact H.mul_mem hm ih
  intro x
  let T := U ∩ {i | x i ∈ K i}
  have ht : cofinite ≤ 𝓟 T := le_principal_iff.mpr (inter_mem (mem_cofinite.mpr hu) x.2)
  let a : (∀ i : ↥(Uᶜ), G i.val) → RestrictedProduct G B (𝓟 T) := fun z =>
    ⟨fun i => if h : i ∈ U then x i else z ⟨i, h⟩, Filter.eventually_principal.mpr (by
      intro i hi
      change (if h : i ∈ U then x i else z ⟨i,h⟩) ∈ K i
      rw [dite_eq_left hi.1]
      exact hi.2)⟩
  have ha : Continuous a := by
    apply continuous_rng_of_principal.mpr
    apply continuous_pi
    intro i
    change Continuous (fun z : ∀ j : ↥(Uᶜ), G j.val => if h : i ∈ U then x i else z ⟨i,h⟩)
    by_cases hi : i ∈ U
    · simp only [dite_eq_left hi]
      exact continuous_const
    · simp only [dite_eq_right hi]
      exact continuous_apply _
  let g := inclusion G B ht ∘ a
  have all : ∀ z, g z ∈ H := by
    intro z
    refine hd.induction_on (p := fun w => g w ∈ H) z
      (hc.preimage ((continuous_inclusion ht).comp ha)) ?_
    intro p
    let w := fun i : ↥(Uᶜ) => f p i.val
    have hh : g w / f p ∈ H := by
      apply ker
      intro i hi
      change (if h : i ∈ U then x i else w ⟨i,h⟩) / f p i = 1
      rw [dite_eq_right hi]
      exact div_self' (f p i)
    simpa only [div_mul_cancel] using H.mul_mem hh (hf p)
  let z := fun i : ↥(Uᶜ) => x i.val
  have e : g z = x := by
    apply RestrictedProduct.ext
    intro i
    change (if h : i ∈ U then x i else z ⟨i,h⟩) = x i
    split <;> rfl
  rw [← e]
  exact all z
end CenterIdele


theorem Conjectures.LanglandsBridges.V3LeviInducedCenterIdeleDensity : (by
  classical
  exact
    ∀ (F I : Type) [Field F] (v : I → AbsoluteValue F ℝ) (U : Set I),
    let E := fun i => UniformSpace.Completion (WithAbs (v i))
    let G := fun i => (E i)ˣ
    let emb := fun i => Units.map ((algebraMap (WithAbs (v i)) (E i)).comp
      (WithAbs.equiv (v i)).symm.toRingHom).toMonoidHom
    ∀ (K : ∀ i, Subgroup (G i)) (π : ∀ i, G i),
    let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
    ∀ (j : Fˣ →* A),
    (∀ i, (v i).IsNontrivial) → (Pairwise fun i l => ¬(v i).IsEquiv (v l)) →
    (Uᶜ).Finite → (∀ i, IsOpen (K i : Set (G i))) →
    (∀ x i, j x i = emb i x) →
    (∀ i ∈ U, ∀ x : G i, ∃ m : ℤ, x * (π i ^ m)⁻¹ ∈ K i) →
    let S := Set.range j ∪ {a : A | ∃ i ∈ U, ∃ x : G i,
      (x ∈ K i ∨ x = π i) ∧ a = RestrictedProduct.mulSingle K i x}
    Dense (Subgroup.closure S : Set A) ∧
    ∀ (B : Type) [Group B] [TopologicalSpace B] [T2Space B] (χ : A →* B),
      Continuous χ → (∀ x, χ (j x) = 1) →
      (∀ i ∈ U, χ (RestrictedProduct.mulSingle K i (π i)) = 1 ∧
        ∀ x ∈ K i, χ (RestrictedProduct.mulSingle K i x) = 1) → χ = 1) := by
  classical
  intro F I _ v U E G emb K π A j htr hpair hu hop hj hπ S
  let op : Fact (∀ i, IsOpen (K i : Set (G i))) := ⟨hop⟩
  let htop : IsTopologicalGroup A := RestrictedProduct.isTopologicalGroup G (B := K) (hBopen := op)
  let H : Subgroup A := Subgroup.closure S
  have hjH (p : Fˣ) : j p ∈ H :=
    Subgroup.subset_closure (show j p ∈ S from Or.inl ⟨p,rfl⟩)
  have hs (i : I) (hi : i ∈ U) (y : G i) : mulSingle K i y ∈ H := by
    obtain ⟨m,hm⟩ := hπ i hi y
    have hp : mulSingle K i (π i) ∈ H :=
      Subgroup.subset_closure (show mulSingle K i (π i) ∈ S from
        Or.inr ⟨i, hi, π i, Or.inr rfl, rfl⟩)
    have hh : mulSingle K i (y * (π i ^ m)⁻¹) ∈ H :=
      Subgroup.subset_closure (show mulSingle K i (y * (π i ^ m)⁻¹) ∈ S from
        Or.inr ⟨i, hi, _, Or.inl hm, rfl⟩)
    have hmul := H.mul_mem hh (H.zpow_mem hp m)
    rw [← mulSingle_zpow, ← mulSingle_mul, inv_mul_cancel_right] at hmul
    exact hmul
  have hd : DenseRange fun p => fun i : ↥(Uᶜ) => j p i.val := by
    let _ := hu.fintype
    simp only [hj]
    exact CenterIdele.weak_units (fun i : ↥(Uᶜ) => v i.val) (fun i => htr i.val)
      (fun _ _ ne => hpair (fun e => ne (Subtype.ext e)))
  have dense : Dense (H : Set A) := by
    exact CenterIdele.all_mem K U hu H.topologicalClosure H.isClosed_topologicalClosure
      (fun i hi y => subset_closure (show mulSingle K i y ∈ (H : Set A) from hs i hi y))
      j (fun p => subset_closure (show j p ∈ (H : Set A) from hjH p)) hd
  refine ⟨dense, ?_⟩
  intro B _ _ _ χ hχ hjχ hχs
  have hker : H ≤ χ.ker := by
    apply (Subgroup.closure_le _).mpr
    rintro a (⟨p, rfl⟩ | ⟨i, hi, x, hx, rfl⟩)
    · exact hjχ p
    · rcases hx with hx | rfl
      · exact (hχs i hi).2 x hx
      · exact (hχs i hi).1
  have hclosed : IsClosed {x : A | χ x = 1} := isClosed_eq hχ continuous_const
  exact MonoidHom.ext fun x => (closure_minimal (show (H : Set A) ⊆ {x : A | χ x = 1}
    from fun _ hx => hker hx) hclosed) (dense x)
