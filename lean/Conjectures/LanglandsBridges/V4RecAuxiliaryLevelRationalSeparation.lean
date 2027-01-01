import Mathlib

namespace Aux4
open Filter
variable {I : Type} {G : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]

theorem boxSub (K L : ∀ i, Subgroup (G i)) (U : Set I) (hu : (Uᶜ).Finite)
    (hk : ∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i)))
    (hl : ∀ i, L i ≤ K i ∧ IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i)))
    (hg : ∀ i ∈ U, L i = K i) :
    ∃ B : Subgroup (RestrictedProduct G (fun i => (K i : Set (G i))) cofinite),
      (∀ a, a ∈ B ↔ ∀ i, a i ∈ L i) ∧ IsOpen (B : Set (RestrictedProduct G (fun i => (K i : Set (G i))) cofinite)) ∧ IsCompact (B : Set (RestrictedProduct G (fun i => (K i : Set (G i))) cofinite)) := by
  classical
  let A := RestrictedProduct G (fun i => (K i : Set (G i))) cofinite
  let B : Subgroup A := {
    carrier := {a | ∀ i, a i ∈ L i}
    one_mem' := fun i => (L i).one_mem
    mul_mem' := fun ha hb i => (L i).mul_mem (ha i) (hb i)
    inv_mem' := fun ha i => (L i).inv_mem (ha i) }
  let D : Set A := {a | ∀ i, a i ∈ K i}
  have ho : ∀ i, IsOpen (K i : Set (G i)) := fun i => (hk i).1
  have hop : IsOpen D := RestrictedProduct.isOpen_forall_mem ho
  have hcmp : IsCompact D := by
    let φ : (∀ i, K i) → A := RestrictedProduct.structureMap G (fun i => (K i : Set (G i))) cofinite
    have hφ : Continuous φ := (RestrictedProduct.isOpenEmbedding_structureMap ho).continuous
    have inst (i : I) : CompactSpace (K i) := isCompact_iff_compactSpace.mp (hk i).2
    have he : D = Set.range φ := (RestrictedProduct.range_structureMap G (fun i => (K i : Set (G i)))).symm
    rw [he]
    exact isCompact_range hφ
  refine ⟨B,fun _ => Iff.rfl,?_,?_⟩
  · let V (i : I) : Set A := {a | a i ∈ L i}
    have he : (B : Set A) = D ∩ ⋂ i ∈ Uᶜ, V i := by
      ext a
      simp only [Set.mem_inter_iff,Set.mem_iInter]
      constructor
      · intro h
        exact ⟨fun i => (hl i).1 (h i),fun i _ => h i⟩
      · rintro ⟨h,h'⟩ i
        by_cases hi : i ∈ U
        · rw [hg i hi];exact h i
        · exact h' i hi
    rw [he]
    exact hop.inter (hu.isOpen_biInter fun i _ =>
      (hl i).2.1.preimage (show Continuous (fun a : A => a i) from RestrictedProduct.continuous_eval i))
  · apply hcmp.of_isClosed_subset
    · change IsClosed {a : A | ∀ i, a i ∈ L i}
      rw [Set.setOf_forall]
      exact isClosed_iInter fun i => (hl i).2.2.isClosed.preimage
        (show Continuous (fun a : A => a i) from RestrictedProduct.continuous_eval i)
    · intro a ha i;exact (hl i).1 (ha i)
end Aux4

namespace Aux4

theorem separate {A Q T : Type} [Group A] [TopologicalSpace A] [CommGroup Q]
    [TopologicalSpace Q] [T2Space Q] [CommGroup T] [TopologicalSpace T] [T2Space T]
    (p : A →* Q) (e : Q →* T) (R L : Subgroup A) (hp : Continuous p)
    (hc : IsCompact (L : Set A)) (hcl : IsClosed (R.map p : Set Q))
    (hd : DiscreteTopology ↥(R.map p)) (hsep : ∀ q ∈ R.map p, e q = 1 → q = 1)
    (ht : ∀ O : Set T, IsOpen O → 1 ∈ O → ∃ N : Subgroup T,
      IsOpen (N : Set T) ∧ (N : Set T) ⊆ O) :
    ∃ N : Subgroup T, IsOpen (N : Set T) ∧
      ∀ a ∈ L, p a ∈ R.map p → e (p a) ∈ N → p a = 1 := by
  let S := (Subtype.val : ↥(R.map p) → Q) ⁻¹' (p '' (L : Set A))
  have hS : IsCompact S := hcl.isClosedEmbedding_subtypeVal.isCompact_preimage (hc.image hp)
  let bad := (fun q : ↥(R.map p) => e q.val) '' S \ {1}
  have hf : bad.Finite := (hS.finite_of_discrete.image (fun q : ↥(R.map p) => e q.val)).sdiff
  have h1 : (1 : T) ∈ badᶜ := fun h => h.2 (Set.mem_singleton _)
  obtain ⟨N, hN, hsub⟩ := ht badᶜ hf.isClosed.isOpen_compl h1
  refine ⟨N, hN, ?_⟩
  intro a ha hpa he
  apply hsep _ hpa
  by_contra h
  exact hsub he ⟨⟨⟨p a, hpa⟩, ⟨a, ha, rfl⟩, rfl⟩, h⟩

theorem finiteReps {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    (C : Set X) (hC : IsCompact C) (B : Set X) (hB : IsOpen B) (h1 : 1 ∈ B) :
    ∃ S : Finset X, ∀ x ∈ C, ∃ y ∈ S, ∃ j ∈ B, x = y*j := by
  let U (y : X) := (fun x : X => y⁻¹ * x) ⁻¹' B
  have hu (y : X) : IsOpen (U y) := hB.preimage (continuous_const.mul continuous_id)
  have hcover : C ⊆ ⋃ y, U y := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩
    change x⁻¹ * x ∈ B
    rwa [inv_mul_cancel]
  obtain ⟨S, hs⟩ := hC.elim_finite_subcover U hu hcover
  refine ⟨S, ?_⟩
  intro x hx
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hs hx)
  obtain ⟨hys, hyx⟩ := Set.mem_iUnion.mp hy
  exact ⟨y, hys, y⁻¹ * x, hyx, (mul_inv_cancel_left y x).symm⟩

end Aux4

namespace Aux4

open scoped Classical in
theorem levels (I : Type) (G T : I → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
    [∀ i, CommGroup (T i)] [∀ i, TopologicalSpace (T i)]
    [∀ i, IsTopologicalGroup (T i)] [∀ i, T2Space (T i)]
    (K : ∀ i, Subgroup (G i)) (b : ∀ i, G i →* T i) (U : Set I) (v : I) :
    let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
    let loc := fun (i : I) (g : G i) => RestrictedProduct.mulSingle K i g
    ∀ (Q : Type) [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
      (p : A →* Q) (e : ∀ i, Q →* T i) (R : Subgroup A) (f : ↥(p.ker) → ℂ),
    let box := fun (L : ∀ i, Subgroup (G i)) (a : A) => ∀ i, a i ∈ L i
    let fixes := fun j : ↥(p.ker) => ∀ x, f (x*j) = f x
    (Uᶜ).Finite →
    (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →
    (∀ i ∉ U, ∀ O : Set (G i), IsOpen O → 1 ∈ O →
      ∃ L : Subgroup (G i), IsOpen (L : Set (G i)) ∧ (L : Set (G i)) ⊆ O) →
    (∀ q : Q, (∀ i, e i q = 1) → q = 1) →
    (∀ a i, e i (p a) = b i (a i)) →
    (∃ O : Set ↥(p.ker), IsOpen O ∧ 1 ∈ O ∧ ∀ j ∈ O, fixes j) →
    (∀ i ∈ U, ∀ g ∈ K i, ∀ j : ↥(p.ker), j.val = loc i g → fixes j) →
    ∃ L : ∀ i, Subgroup (G i),
      (∀ i, L i ≤ K i ∧ IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i))) ∧
      (∀ i ∈ U, L i = K i) ∧ ∀ j : ↥(p.ker), box L j.val → fixes j := by
  classical
  intro A loc Q _ _ _ _ p e R f box fixes _ hK hsmall hinj he hfix hgood
  obtain ⟨O, hO, h1, hOgood⟩ := hfix
  obtain ⟨D, hD, heq⟩ :=
    (isOpen_induced_iff (f := fun a : ↥p.ker => (a.val : A))).mp hO
  rw [← heq] at h1 hOgood
  let φ : (∀ i, ↥(K i)) → A :=
    RestrictedProduct.structureMap G (fun i => (K i : Set (G i))) Filter.cofinite
  have hφ : Continuous φ := RestrictedProduct.isEmbedding_structureMap.continuous
  obtain ⟨s, W, hW, hsub⟩ :=
    isOpen_pi_iff.mp (hD.preimage hφ) 1 (show (1 : ∀ i, ↥(K i)) ∈ φ ⁻¹' D from h1)
  have hchoose : ∀ i, ∃ L : Subgroup (G i),
      L ≤ K i ∧ IsOpen (L : Set (G i)) ∧ (i ∈ U → L = K i) ∧
        (i ∈ s → i ∉ U → ∀ a : ↥(K i), a.val ∈ L → a ∈ W i) := by
    intro i
    by_cases hu : i ∈ U
    · exact ⟨K i, le_rfl, (hK i).1, fun _ => rfl, fun _ h => (h hu).elim⟩
    by_cases hi : i ∈ s
    · obtain ⟨V, hV, hv⟩ :=
        (isOpen_induced_iff (f := fun a : ↥(K i) => (a.val : G i))).mp (hW i hi).1
      have hv1 := (hW i hi).2
      rw [← hv] at hv1
      obtain ⟨L, hL, hLV⟩ := hsmall i hu ((K i : Set (G i)) ∩ V)
        ((hK i).1.inter hV) ⟨(K i).one_mem, hv1⟩
      refine ⟨L, fun _ ha => (hLV ha).1, hL, fun h => (hu h).elim, ?_⟩
      intro _ _ a ha
      rw [← hv]
      exact (hLV ha).2
    · exact ⟨K i, le_rfl, (hK i).1, fun _ => rfl, fun h => (hi h).elim⟩
  choose L hL using hchoose
  refine ⟨L, fun i => ⟨(hL i).1, (hL i).2.1, (hK i).2.of_isClosed_subset
    ((L i).isClosed_of_isOpen (hL i).2.1) (hL i).1⟩, fun i => (hL i).2.2.1, ?_⟩
  have peel : ∀ t : Finset I, ∀ j : ↥p.ker, box L j.val →
      (∀ i ∈ s, i ∈ U → i ∉ t → j.val i = 1) → fixes j := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro j hj hz
      apply hOgood
      let a : ∀ i, ↥(K i) := fun i => ⟨j.val i, (hL i).1 (hj i)⟩
      have ha : a ∈ Set.pi (s : Set I) W := by
        intro i hi
        by_cases hu : i ∈ U
        · have hai : a i = 1 := Subtype.ext (hz i hi hu (Finset.notMem_empty i))
          rw [hai]
          exact (hW i hi).2
        · exact (hL i).2.2.2 hi hu (a i) (hj i)
      exact hsub ha
    | @insert i t _ ih =>
      intro j hj hz
      by_cases hu : i ∈ U
      · have hk : loc i (j.val i) ∈ p.ker := by
          apply MonoidHom.mem_ker.mpr
          apply hinj
          intro l
          rw [he]
          change b l (RestrictedProduct.mulSingle K i (j.val i) l) = 1
          by_cases hl : l = i
          · subst l
            rw [RestrictedProduct.mulSingle_eq_same, ← he, MonoidHom.mem_ker.mp j.property, map_one]
          · rw [RestrictedProduct.mulSingle_eq_of_ne K _ hl, map_one]
        let k : ↥p.ker := ⟨loc i (j.val i), hk⟩
        have hfk : fixes k := hgood i hu _ ((hL i).1 (hj i)) k rfl
        have eqi : (j * k⁻¹).val i = 1 := by
          change j.val i * (RestrictedProduct.mulSingle K i (j.val i) i)⁻¹ = 1
          rw [RestrictedProduct.mulSingle_eq_same, mul_inv_cancel]
        have eqo (l : I) (hl : l ≠ i) : (j * k⁻¹).val l = j.val l := by
          change j.val l * (RestrictedProduct.mulSingle K i (j.val i) l)⁻¹ = j.val l
          rw [RestrictedProduct.mulSingle_eq_of_ne K _ hl, inv_one, mul_one]
        have hfj : fixes (j * k⁻¹) := by
          apply ih
          · intro l
            by_cases hl : l = i
            · subst l
              rw [eqi]
              exact (L i).one_mem
            · rw [eqo l hl]
              exact hj l
          · intro l hl hlu hlt
            by_cases hi : l = i
            · subst l
              exact eqi
            rw [eqo l hi]
            exact hz l hl hlu (by simp [hi, hlt])
        intro x
        simpa only [mul_assoc, inv_mul_cancel, mul_one] using
          (hfk (x * (j * k⁻¹))).trans (hfj x)
      · apply ih j hj
        intro l hl hlu hlt
        have hi : l ≠ i := by rintro rfl; exact hu hlu
        exact hz l hl hlu (by simp [hi, hlt])
  exact fun j hj => peel s j hj fun _ hi _ h => (h hi).elim

end Aux4

set_option maxHeartbeats 1500000 in
theorem Conjectures.LanglandsBridges.V4RecAuxiliaryLevelRationalSeparation : (by
  classical
  exact
    ∀ (I : Type) (G T : I → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)]
      [∀ i, CommGroup (T i)] [∀ i, TopologicalSpace (T i)]
      [∀ i, IsTopologicalGroup (T i)] [∀ i, T2Space (T i)]
      (K : ∀ i, Subgroup (G i)) (b : ∀ i, G i →* T i) (U : Set I) (v : I),
    let A := RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
    let loc := fun (i : I) (g : G i) => RestrictedProduct.mulSingle K i g
    ∀ (Q : Type) [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
      (p : A →* Q) (e : ∀ i, Q →* T i) (R : Subgroup A) (f : ↥(p.ker) → ℂ),
    let box := fun (L : ∀ i, Subgroup (G i)) (a : A) => ∀ i, a i ∈ L i
    let fixes := fun j : ↥(p.ker) => ∀ x, f (x*j) = f x
    (Uᶜ).Finite →
    (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →
    (∀ i ∉ U, ∀ O : Set (G i), IsOpen O → 1 ∈ O →
      ∃ L : Subgroup (G i), IsOpen (L : Set (G i)) ∧ (L : Set (G i)) ⊆ O) →
    (∀ O : Set (T v), IsOpen O → 1 ∈ O →
      ∃ L : Subgroup (T v), IsOpen (L : Set (T v)) ∧ (L : Set (T v)) ⊆ O) →
    Continuous p → Continuous (b v) →
    (∀ q : Q, (∀ i, e i q = 1) → q = 1) →
    (∀ a i, e i (p a) = b i (a i)) →
    IsClosed (R.map p : Set Q) → DiscreteTopology ↥(R.map p) →
    (∀ q ∈ R.map p, e v q = 1 → q = 1) →
    (∃ O : Set ↥(p.ker), IsOpen O ∧ 1 ∈ O ∧ ∀ j ∈ O, fixes j) →
    (∀ i ∈ U, ∀ g ∈ K i, ∀ j : ↥(p.ker), j.val = loc i g → fixes j) →
    (∃ C : Set ↥(p.ker), IsCompact C ∧ ∀ x, f x ≠ 0 →
      ∃ r : ↥(p.ker), r.val ∈ R ∧ ∃ y ∈ C, x = r*y) →
    ∃ (L J : ∀ i, Subgroup (G i)) (N : Subgroup (T v)) (B : Subgroup A),
      IsOpen (N : Set (T v)) ∧
      (∀ i, L i ≤ K i ∧ IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i))) ∧
      (∀ i ∈ U, L i = K i) ∧
      J v = L v ⊓ N.comap (b v) ∧ (∀ i, i ≠ v → J i = L i) ∧
      (∀ i, IsOpen (J i : Set (G i)) ∧ IsCompact (J i : Set (G i))) ∧
      (∀ a, a ∈ B ↔ box J a) ∧ IsOpen (B : Set A) ∧ IsCompact (B : Set A) ∧
      R.map p ⊓ B.map p = ⊥ ∧
      (∀ j : ↥(p.ker), j.val ∈ B ↔ box L j.val) ∧
      (∀ j : ↥(p.ker), (∀ i ∈ U, j.val i ∈ K i) → (∀ i ∉ U, j.val i = 1) → j.val ∈ B) ∧
      (∀ j : ↥(p.ker), j.val ∈ B → fixes j) ∧
      ∃ S : Finset ↥(p.ker), ∀ x, f x ≠ 0 → ∃ y ∈ S, ∃ r j : ↥(p.ker),
        r.val ∈ R ∧ j.val ∈ B ∧ x = r*y*j) := by
  classical
  intro I G T _ _ _ _ _ _ _ _ K b U v A loc Q _ _ _ _ p e R f box fixes hu hk hsmall ht hp hb
    hinj he hclosed hd hsep hO hloc hsupp
  have ho : Fact (∀ i, IsOpen (K i : Set (G i))) := ⟨fun i => (hk i).1⟩
  have : IsTopologicalGroup A := inferInstanceAs (IsTopologicalGroup
    (RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite))
  obtain ⟨L,hl,hg,hf⟩ := Aux4.levels I G T K b U v Q p e R f hu hk hsmall hinj he hO hloc
  obtain ⟨D,hD,_,hc⟩ := Aux4.boxSub K L U hu hk hl hg
  obtain ⟨N,hn,hsep'⟩ := Aux4.separate p (e v) R D hp hc hclosed hd hsep ht
  let J : ∀ i, Subgroup (G i) := Function.update L v (L v ⊓ N.comap (b v))
  have hv : J v = L v ⊓ N.comap (b v) := Function.update_self ..
  have hj (i : I) (hi : i ≠ v) : J i = L i := Function.update_of_ne hi _ _
  have hle (i : I) : J i ≤ L i := by
    by_cases hi : i = v
    · subst i;rw [hv]; exact inf_le_left
    · rw [hj _ hi]
  have hJ (i : I) : J i ≤ K i ∧ IsOpen (J i : Set (G i)) ∧ IsCompact (J i : Set (G i)) := by
    by_cases hi : i = v
    · subst i
      refine ⟨(hle v).trans (hl v).1,?_,?_⟩
      · rw [hv];exact (hl v).2.1.inter (hn.preimage hb)
      · rw [hv];exact (hl v).2.2.inter_right ((N.isClosed_of_isOpen hn).preimage hb)
    · rw [hj _ hi];exact hl i
  have hu' : ((U \ {v})ᶜ).Finite := by
    apply (hu.insert v).subset
    intro i hi
    by_cases h : i = v
    · exact Or.inl h
    · exact Or.inr (fun h' => hi ⟨h',h⟩)
  obtain ⟨B,hB,hop,hcp⟩ := Aux4.boxSub K J (U \ {v}) hu' hk hJ
    (fun i hi => (hj i hi.2).trans (hg i hi.1))
  have heq (j : ↥(p.ker)) : j.val ∈ B ↔ box L j.val := by
    rw [hB]
    refine ⟨fun h i => hle i (h i),?_⟩
    intro h i
    by_cases hi : i = v
    · subst i;rw [hv]
      refine ⟨h v,?_⟩
      change b v (j.val v) ∈ N
      rw [← he, show p j.val = 1 from j.property, map_one]
      exact N.one_mem
    · rw [hj i hi];exact h i
  refine ⟨L,J,N,B,hn,hl,hg,hv,hj,fun i => (hJ i).2,hB,hop,hcp,?_,heq,?_,
    fun j h => hf j ((heq j).mp h),?_⟩
  · apply bot_unique
    rintro q ⟨hr,a,ha,rfl⟩
    apply Subgroup.mem_bot.mpr
    apply hsep' a ((hD a).mpr fun i => hle i ((hB a).mp ha i)) hr
    rw [he]
    have hm := (hB a).mp ha v
    rw [hv] at hm
    exact hm.2
  · intro j hu₁ hu₂
    apply (heq j).mpr
    intro i
    by_cases hi : i ∈ U
    · rw [hg i hi]; exact hu₁ i hi
    · rw [hu₂ i hi]; exact (L i).one_mem
  · obtain ⟨C,hC,hcov⟩ := hsupp
    obtain ⟨S,hS⟩ := Aux4.finiteReps C hC {j : ↥(p.ker) | j.val ∈ B}
      (hop.preimage continuous_subtype_val) B.one_mem
    refine ⟨S,?_⟩
    intro x hx
    obtain ⟨r,hr,z,hz,rfl⟩ := hcov x hx
    obtain ⟨y,hy,j,hj',rfl⟩ := hS z hz
    exact ⟨y,hy,r,j,hr,hj',(mul_assoc _ _ _).symm⟩
