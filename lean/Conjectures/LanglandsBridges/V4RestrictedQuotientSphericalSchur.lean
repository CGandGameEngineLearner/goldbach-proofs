import Mathlib
import Conjectures.LanglandsBridges.AssemblyCyclicSphericalAction


namespace RestrictedSchur

theorem admLift (A U V : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ A U) (π : Representation ℂ A V)
    (q : U →ₗ[ℂ] V) (sur : Function.Surjective q)
    (inter : ∀ a x, q (ρ a x) = π a (q x))
    (lc : ∀ x, IsLocallyConstant fun a => ρ a x)
    (adm : ∀ J : Subgroup A, IsOpen (J : Set A) → ∃ Y : Submodule ℂ U,
      FiniteDimensional ℂ Y ∧ ∀ x, (∀ j∈J, ρ j x=x) → x∈Y)
    (J : Subgroup A) (ho : IsOpen (J : Set A)) (hc : IsCompact (J : Set A)) :
    ∃ Y : Submodule ℂ V, FiniteDimensional ℂ Y ∧ ∀ x, (∀ j∈J, π j x=x) → x∈Y := by
  classical
  obtain ⟨Y, hY, hm⟩ := adm J ho
  refine ⟨Y.map q, by infer_instance, ?_⟩
  intro x hx
  obtain ⟨u, rfl⟩ := sur x
  let : CompactSpace J := isCompact_iff_compactSpace.mp hc
  let f := fun k : J => ρ k.val u
  have hf : IsLocallyConstant f := (lc u).comp_continuous continuous_subtype_val
  let B := hf.range_finite.toFinset
  have hb : ∀ z, z ∈ B ↔ ∃ k : J, f k = z := fun z => Set.Finite.mem_toFinset _
  have hrep : ∀ g h z, ρ (g*h) z = ρ g (ρ h z) := by
    intro g h z
    rw [map_mul]
    rfl
  have hB : B.Nonempty := ⟨f 1, (hb _).mpr ⟨1,rfl⟩⟩
  have hn : (B.card : ℂ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  refine ⟨(B.card : ℂ)⁻¹ • ∑ z ∈ B, z, hm _ ?_, ?_⟩
  · intro j hj
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_bijective (ρ j) (Representation.apply_bijective ρ j) ?_ (fun _ _ => rfl)
    intro z
    rw [hb,hb]
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨⟨j,hj⟩ * k, hrep j k.val u⟩
    · rintro ⟨k,hk⟩
      refine ⟨⟨j,hj⟩⁻¹ * k, ?_⟩
      change ρ (j⁻¹*k.val) u = z
      rw [hrep, show ρ k.val u = ρ j z from hk, ← hrep, inv_mul_cancel, map_one]
      rfl
  · rw [map_smul, map_sum]
    have he : ∑ z ∈ B, q z = ∑ _z ∈ B, q u := by
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨k,rfl⟩ := (hb z).mp hz
      exact (inter _ _).trans (hx _ k.property)
    rw [he, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hn]

theorem level (P : Type) [DecidableEq P] (H : P → Type) [∀ i, Group (H i)]
    [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
    (K : ∀ i, Subgroup (H i)) (v : P) (hk : ∀ i, IsOpen (K i : Set (H i)) ∧ IsCompact (K i : Set (H i))) :
    let A := RestrictedProduct H (fun i => (K i : Set (H i))) Filter.cofinite
    let ι : H v →* A := RestrictedProduct.mulSingleMonoidHom K v
    Continuous (fun k : K v => ι k.val) ∧
    (∀ g : A, ∃ (h : H v) (c : A), g = ι h * c ∧ ∀ k, Commute c (ι k)) ∧
    ∃ B : Subgroup A, IsOpen (B : Set A) ∧ IsCompact (B : Set A) ∧
    ∀ g ∈ B, ∃ h ∈ K v, ∃ c : A, g = ι h * c ∧ ∀ k, Commute c (ι k) := by
  intro A ι
  let D := fun i => (K i : Set (H i))
  let : ∀ i, CompactSpace (D i) := fun i => isCompact_iff_compactSpace.mp (hk i).2
  have ho := RestrictedProduct.isOpenEmbedding_structureMap (A := D) fun i => (hk i).1
  have ha : ∀ g : A, ∃ c : A, g = ι (g v) * c ∧ ∀ k, Commute c (ι k) := by
    intro g
    refine ⟨(ι (g v))⁻¹ * g, (mul_inv_cancel_left _ _).symm, ?_⟩
    intro k
    change _ * _ = _ * _
    ext i
    change ((ι (g v) i)⁻¹ * g i) * (ι k i) = (ι k i) * ((ι (g v) i)⁻¹ * g i)
    by_cases h : i = v
    · subst i
      have he : ∀ t : H v, ι t v = t := fun t => RestrictedProduct.mulSingle_eq_same K v t
      rw [he,he,inv_mul_cancel,one_mul,mul_one]
    · simp [ι, RestrictedProduct.mulSingleMonoidHom, RestrictedProduct.mulSingle_eq_of_ne K _ h]
  have hi : ∀ k : K v, ∀ i, (ι k.val) i ∈ D i := by
    intro k i
    change RestrictedProduct.mulSingle K v k.val i ∈ K i
    by_cases h : i = v
    · subst i
      rw [RestrictedProduct.mulSingle_eq_same]
      exact k.property
    · rw [RestrictedProduct.mulSingle_eq_of_ne K _ h]
      exact (K i).one_mem
  refine ⟨?_, fun g => ⟨g v, ha g⟩, ?_⟩
  · let f := fun (k : K v) i => (⟨(ι k.val) i, hi k i⟩ : D i)
    have hf : Continuous f := by
      apply continuous_pi
      intro i
      apply Continuous.subtype_mk
      change Continuous fun k : K v => RestrictedProduct.mulSingle K v k.val i
      by_cases h : i = v
      · subst i
        simp only [RestrictedProduct.mulSingle_eq_same]
        exact continuous_subtype_val
      · simp only [RestrictedProduct.mulSingle_eq_of_ne K _ h]
        exact continuous_const
    exact ho.continuous.comp hf
  · let B : Subgroup A :=
      { carrier := {g | ∀ i, g i ∈ D i}
        mul_mem' := fun ha hb i => (K i).mul_mem (ha i) (hb i)
        one_mem' := fun i => (K i).one_mem
        inv_mem' := fun ha i => (K i).inv_mem (ha i) }
    have hb : (B : Set A) = Set.range (RestrictedProduct.structureMap H D Filter.cofinite) :=
      (RestrictedProduct.range_structureMap H D).symm
    exact ⟨B, hb.symm ▸ ho.isOpen_range, hb.symm ▸ isCompact_range ho.continuous,
      fun g hg => ⟨g v, hg v, ha g⟩⟩
end RestrictedSchur


theorem levelFixed (A H V : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group H] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ A V)
    (ι : H →* A) (K : Subgroup H) (y : V)
    (lc : IsLocallyConstant fun a => π a y)
    (hy : ∀ a ∈ K, π (ι a) y = y) (B : Subgroup A)
    (ho : IsOpen (B : Set A)) (hc : IsCompact (B : Set A))
    (hf : ∀ g ∈ B, ∃ h ∈ K, ∃ c : A, g = ι h * c ∧ ∀ k, Commute c (ι k)) :
    ∃ J : Subgroup A, IsOpen (J : Set A) ∧ IsCompact (J : Set A) ∧
    ∀ z ∈ Submodule.span ℂ (Set.range fun a => π (ι a) y), (∀ a∈K, π (ι a) z=z) →
      ∀ j ∈ J, π j z = z := by
  have hm : ∀ g h z, π (g*h) z = π g (π h z) := by
    intro g h z
    rw [map_mul]; rfl
  let S : Subgroup A :=
    { carrier := {g | π g y = y}
      one_mem' := by change π 1 y = y; rw [map_one]; rfl
      mul_mem' := by
        intro g h hg hh
        change π g y = y at hg
        change π h y = y at hh
        change π (g*h) y = y
        rw [hm,hh,hg]
      inv_mem' := by
        intro g hg
        change π g y = y at hg
        change π g⁻¹ y = y
        calc π g⁻¹ y = π g⁻¹ (π g y) := by rw [hg]
          _ = y := by rw [← hm, inv_mul_cancel, map_one]; rfl }
  have hs : IsOpen (S : Set A) := lc.isOpen_fiber y
  refine ⟨B ⊓ S, ho.inter hs, hc.inter_right (S.isClosed_of_isOpen hs), ?_⟩
  intro z hz hfix j hj
  obtain ⟨a,ha,c,rfl,cc⟩ := hf j hj.1
  have hcy : π (ι a*c) y = y := hj.2
  rw [hm] at hcy
  have hcy' : π c y = y := (Representation.apply_bijective π (ι a)).injective (hcy.trans (hy a ha).symm)
  have hcz : π c z = z := by
    clear hfix
    induction hz using Submodule.span_induction with
    | mem z h =>
      obtain ⟨b,rfl⟩ := h
      rw [← hm, (cc b).eq, hm, hcy']
    | zero => rw [map_zero]
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul r x _ hx => rw [map_smul, hx]
  rw [hm,hcz,hfix _ ha]


private lemma commonEigenSubspace {H E : Type*} [AddCommGroup E] [Module ℂ E]
    (T : H → Module.End ℂ E) (W : Submodule ℂ E) [FiniteDimensional ℂ W]
    (hne : ∃ y ∈ W, y ≠ (0 : E))
    (hstab : ∀ a, ∀ z ∈ W, T a z ∈ W)
    (hcomm : ∀ a b, ∀ z ∈ W, T a (T b z) = T b (T a z)) :
    ∃ z ∈ W, z ≠ (0 : E) ∧ ∃ χ : H → ℂ, ∀ a, T a z = χ a • z := by
  classical
  let good := fun U : Submodule ℂ E =>
    U ≤ W ∧ (∃ z ∈ U, z ≠ (0 : E)) ∧ ∀ a, ∀ z ∈ U, T a z ∈ U
  have ex : ∃ n : ℕ, ∃ U : Submodule ℂ E, good U ∧ Module.finrank ℂ U = n :=
    ⟨_, W, ⟨le_rfl, hne, hstab⟩, rfl⟩
  obtain ⟨U, ⟨hUW, ⟨z, hz, hzn⟩, hU⟩, hdim⟩ := Nat.find_spec ex
  let : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le hUW
  let : Nontrivial U := ⟨⟨⟨z, hz⟩, 0, fun h => hzn (congrArg Subtype.val h)⟩⟩
  refine ⟨z, hUW hz, hzn, ?_⟩
  suffices e : ∀ a, ∃ μ : ℂ, T a z = μ • z by
    choose χ hχ using e
    exact ⟨χ, hχ⟩
  intro a
  let R : Module.End ℂ U := (T a).restrict (hU a)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue R
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  let V := U ⊓ (T a).eigenspace μ
  have hVU : V ≤ U := inf_le_left
  have hV : good V := by
    refine ⟨hVU.trans hUW, ⟨x.val, ⟨x.property, ?_⟩, ?_⟩, ?_⟩
    · apply Module.End.mem_eigenspace_iff.mpr
      exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx.1)
    · exact fun e => hx.2 (Subtype.ext e)
    · intro b v hv
      refine ⟨hU b v hv.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
      rw [hcomm a b v (hUW hv.1), Module.End.mem_eigenspace_iff.mp hv.2, map_smul]
  have heq : V = U := by
    by_contra h
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hVU h)
    rw [hdim] at hlt
    exact (not_le_of_gt hlt) (Nat.find_min' ex ⟨V, hV, rfl⟩)
  have hzV : z ∈ V := heq.symm ▸ hz
  exact ⟨μ, Module.End.mem_eigenspace_iff.mp hzV.2⟩

theorem commonEigen (H V : Type) [Group H] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ H V) (K : Subgroup H) (S : H → Finset H) (y : V)
    (Y : Submodule ℂ V) (hf : FiniteDimensional ℂ Y)
    (hy : y ≠ 0) (hyK : ∀ a∈K, π a y=y)
    (hfin : ∀ z ∈ Submodule.span ℂ (Set.range fun a => π a y), (∀ a∈K, π a z=z) → z ∈ Y)
    (hcomm : ∀ z, (∀ a∈K, π a z=z) → ∀ a b,
      (∀ k∈K, π k (∑ i ∈ S a, π i z) = ∑ i ∈ S a, π i z) ∧
      (∑ i ∈ S a, π i (∑ j ∈ S b, π j z)) = ∑ j ∈ S b, π j (∑ i ∈ S a, π i z)) :
    ∃ x : V, x ≠ 0 ∧ (∀ a∈K, π a x=x) ∧ ∃ χ : H → ℂ,
      ∀ a, (∑ i ∈ S a, π i x) = χ a • x := by
  classical
  let U := Submodule.span ℂ (Set.range fun a => π a y)
  let F : Submodule ℂ V := {
    toAddSubmonoid := ⟨⟨{z : V | ∀ a ∈ K, π a z = z}, by
      intro z w hz hw a ha
      rw [map_add, hz a ha, hw a ha]⟩, fun _ _ => map_zero _⟩
    smul_mem' := by
      intro c z hz a ha
      rw [map_smul, hz a ha] }
  let W := U ⊓ F
  have hWY : W ≤ Y := fun z hz => hfin z hz.1 hz.2
  let : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hWY
  have hyW : y ∈ W := by
    refine ⟨Submodule.subset_span ?_, hyK⟩
    exact ⟨1, by simp⟩
  have hU : ∀ a, U ≤ U.comap (π a) := by
    intro a
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, rfl⟩
    exact Submodule.subset_span ⟨a*b, by change π (a*b) y = π a (π b y); rw [map_mul]; rfl⟩
  let T : H → Module.End ℂ V := fun a => ∑ i ∈ S a, π i
  have hT : ∀ a z, T a z = ∑ i ∈ S a, π i z := by
    intro a z
    simp only [T, LinearMap.sum_apply]
  have hstab : ∀ a, ∀ z ∈ W, T a z ∈ W := by
    intro a z hz
    rw [hT]
    refine ⟨U.sum_mem ?_, (hcomm z hz.2 a a).1⟩
    exact fun i _ => hU i hz.1
  have hTcomm : ∀ a b, ∀ z ∈ W, T a (T b z) = T b (T a z) := by
    intro a b z hz
    simp only [hT]
    exact (hcomm z hz.2 a b).2
  obtain ⟨x, hxW, hx, χ, hχ⟩ := commonEigenSubspace T W ⟨y, hyW, hy⟩ hstab hTcomm
  exact ⟨x, hx, hxW.2, χ, fun a => (hT a x).symm.trans (hχ a)⟩


private theorem sphericalFunctional {H V : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ H V) (K : Subgroup H) (x : V)
    (hK : IsCompact (K : Set H))
    (hlc : ∀ z, IsLocallyConstant fun k : K => π k.val z)
    (hx : x ≠ 0) (hxK : ∀ a∈K, π a x=x) :
    ∃ l : V →ₗ[ℂ] ℂ, l x = 1 ∧ ∀ a∈K, ∀ z, l (π a z) = l z := by
  classical
  obtain ⟨u, hu⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let μ : MeasureTheory.Measure K := MeasureTheory.Measure.haar
  let f : V → K → ℂ := fun z k => u (π ((k⁻¹ : K) : H) z)
  have hf (z : V) : MeasureTheory.Integrable (f z) μ := by
    have h : IsLocallyConstant (f z) := ((hlc z).comp u).comp_continuous continuous_inv
    exact h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let l : V →ₗ[ℂ] ℂ :=
    { toFun := fun z => ∫ k, f z k ∂μ
      map_add' := by
        intro z w
        have hadd : f (z+w) = fun k => f z k + f w k := by
          funext k
          simp only [f, map_add]
        rw [hadd, MeasureTheory.integral_add (hf z) (hf w)]
      map_smul' := by
        intro r z
        have hsmul : f (r • z) = fun k => r * f z k := by
          funext k
          simp only [f, map_smul, smul_eq_mul]
        rw [hsmul, MeasureTheory.integral_const_mul]
        rfl }
  have hne : l x ≠ 0 := by
    have hc : f x = fun _ => 1 := by
      funext k
      change u (π _ x) = 1
      rw [hxK _ (k⁻¹).property, hu]
    change (∫ k, f x k ∂μ) ≠ 0
    rw [hc, MeasureTheory.integral_const]
    exact smul_ne_zero MeasureTheory.measureReal_univ_ne_zero one_ne_zero
  refine ⟨(l x)⁻¹ • l, inv_mul_cancel₀ hne, ?_⟩
  intro a ha z
  have hinv : f (π a z) = fun k => f z ((⟨a, ha⟩ : K)⁻¹ * k) := by
    funext k
    have hmul (g h : H) : π (g*h) z = π g (π h z) := by rw [map_mul]; rfl
    simp only [f, mul_inv_rev, inv_inv, Subgroup.coe_mul, ← hmul]
  have he : l (π a z) = l z := by
    change (∫ k, f (π a z) k ∂μ) = ∫ k, f z k ∂μ
    rw [hinv, MeasureTheory.integral_mul_left_eq_self]
  simp only [LinearMap.smul_apply, he]

theorem sphericalVals (H V : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ H V) (K : Subgroup H) (S : H → Finset H)
    (x : V) (χ : H → ℂ)
    (hK : IsCompact (K : Set H)) (hlc : ∀ z, IsLocallyConstant fun k : K => π k.val z)
    (hx : x ≠ 0) (hxK : ∀ a∈K, π a x=x)
    (he : ∀ b, (∑ a∈S b, π a x) = χ b • x) :
    let reps := fun (b : H) (T : Finset H) =>
      (∀ a∈T, a∈DoubleCoset.doubleCoset b K K) ∧
      ∀ a : H, a∈DoubleCoset.doubleCoset b K K →
        ∃! y : ↥T, y.val⁻¹ * a∈K
    (∀ b, reps b (S b)) →
    ∃ d : H → ℕ,
      (∀ b T, reps b T → d b = T.card) ∧
      χ 1 = 1 ∧
      (∀ b, ∀ a∈K, ∀ c∈K, χ (a*b*c) = χ b) ∧
      (∀ a b U T, reps a U → reps b T →
        (∑ u∈U, ∑ y∈T, χ (u*y) / (d (u*y) : ℂ)) = χ a * χ b) ∧
      ∀ b T, reps b T → (∑ a∈T, π a x) = χ b • x := by
  classical
  intro reps hS
  have hsame (b : H) (T U : Finset H) (ht : reps b T) (hu : reps b U) :
      T.card = U.card ∧ (∑ a∈T, π a x) = ∑ a∈U, π a x := by
    have hrel (a : T) := hu.2 a (ht.1 a a.property)
    have hrel' (a : U) := ht.2 a (hu.1 a a.property)
    let g : T → U := fun a => (hrel a).exists.choose
    let h : U → T := fun a => (hrel' a).exists.choose
    have hg (a : T) : (g a).val⁻¹ * a.val ∈ K := (hrel a).exists.choose_spec
    have hh (a : U) : (h a).val⁻¹ * a.val ∈ K := (hrel' a).exists.choose_spec
    let e : T ≃ U :=
      { toFun := g
        invFun := h
        left_inv := fun a => (hrel' (g a)).unique (hh (g a)) (by simpa using K.inv_mem (hg a))
        right_inv := fun a => (hrel (h a)).unique (hg (h a)) (by simpa using K.inv_mem (hh a)) }
    refine ⟨by simpa using Fintype.card_congr e, ?_⟩
    rw [← Finset.sum_attach T, ← Finset.sum_attach U]
    refine Fintype.sum_equiv e _ _ ?_
    intro a
    have heq : π (g a).val (π ((g a).val⁻¹ * a.val) x) = π a.val x := by
      change (π (g a).val * π ((g a).val⁻¹ * a.val)) x = _
      rw [← map_mul, mul_inv_cancel_left]
    rw [hxK _ (hg a)] at heq
    exact heq.symm
  let d := fun b => (S b).card
  have hval (b : H) (T : Finset H) (ht : reps b T) :
      (∑ a∈T, π a x) = χ b • x :=
    (hsame b T (S b) ht (hS b)).2.trans (he b)
  obtain ⟨l, hlx, hinv⟩ := sphericalFunctional π K x hK hlc hx hxK
  have hmul (a b : H) (z : V) : π (a*b) z = π a (π b z) := by rw [map_mul]; rfl
  have hnorm (a : ℂ) : l (a • x) = a := by rw [map_smul, hlx, smul_eq_mul, mul_one]
  have hcoeff (b : H) : χ b / (d b : ℂ) = l (π b x) := by
    obtain ⟨z, _⟩ := ((hS b).2 b (DoubleCoset.mem_doubleCoset_self K K b)).exists
    have hp : 0 < d b := Finset.card_pos.mpr ⟨z.val, z.property⟩
    have hd : (d b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    apply (div_eq_iff hd).mpr
    calc
      χ b = l (∑ a∈S b, π a x) := by rw [he, hnorm]
      _ = ∑ _a∈S b, l (π b x) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro a ha
        obtain ⟨k, hk, t, ht, rfl⟩ := DoubleCoset.mem_doubleCoset.mp ((hS b).1 a ha)
        rw [hmul, hxK t ht, hmul, hinv k hk]
      _ = l (π b x) * (d b : ℂ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine ⟨d, fun b T ht => (hsame b (S b) T (hS b) ht).1, ?_, ?_, ?_, hval⟩
  · have h1 : reps 1 {1} := by
      constructor
      · intro a ha
        rw [Finset.mem_singleton.mp ha]
        exact DoubleCoset.mem_doubleCoset_self K K 1
      · intro a ha
        obtain ⟨k, hk, t, ht, rfl⟩ := DoubleCoset.mem_doubleCoset.mp ha
        refine ⟨⟨1, Finset.mem_singleton_self _⟩, ?_, ?_⟩
        · simpa using K.mul_mem hk ht
        · intro z _
          exact Subtype.ext (Finset.mem_singleton.mp z.property)
    have h := congrArg l (hval 1 {1} h1)
    rw [hnorm, Finset.sum_singleton, map_one] at h
    exact h.symm.trans hlx
  · intro b a ha c hc
    have hm : a*b*c ∈ DoubleCoset.doubleCoset b K K :=
      DoubleCoset.mem_doubleCoset.mpr ⟨a, ha, c, hc, rfl⟩
    have ht : reps (a*b*c) (S b) := by
      unfold reps
      rw [DoubleCoset.doubleCoset_eq_of_mem hm]
      exact hS b
    have h := congrArg l (hval (a*b*c) (S b) ht)
    rw [he, hnorm, hnorm] at h
    exact h.symm
  · intro a b U T hu ht
    simp_rw [hcoeff, hmul, ← map_sum, hval b T ht, map_smul, ← Finset.smul_sum,
      hval a U hu, smul_smul, hnorm]
    exact mul_comm _ _



theorem cyclicAll (A H V : Type) [Group A] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [AddCommGroup V] [Module ℂ V]
    (ι : H →* A) (π : Representation ℂ A V) (K : Subgroup H) (x : V)
    (hK : IsCompact (K : Set H))
    (hlc : ∀ z, IsLocallyConstant fun k : K => π (ι k.val) z)
    (hx : ∀ a∈K, π (ι a) x=x)
    (hcyc : Submodule.span ℂ (Set.range fun g => π g x) = ⊤)
    (hfac : ∀ g : A, ∃ (h : H) (c : A), g = ι h * c ∧ ∀ k, Commute c (ι k))
    (χ : H → ℂ) :
    let reps := fun (b : H) (S : Finset H) =>
      (∀ a∈S, a∈DoubleCoset.doubleCoset b K K) ∧
      ∀ a : H, a∈DoubleCoset.doubleCoset b K K →
        ∃! y : ↥S, y.val⁻¹ * a∈K
    (∀ b, ∃ S, reps b S) →
    (∀ b T, reps b T → (∑ a∈T, π (ι a) x) = χ b • x) →
    ∀ b T, reps b T → ∀ y, (∀ a∈K, π (ι a) y=y) → (∑ a∈T, π (ι a) y) = χ b • y := by
  classical
  intro reps hex hχ
  let p := fun (T : Finset H) (i : Fin T.card) => (T.equivFin.symm i).val
  have hsum (T : Finset H) (y : V) :
      ∑ i, π (ι (p T i)) y = ∑ a∈T, π (ι a) y := by
    calc
      _ = ∑ a : T, π (ι a.val) y := Fintype.sum_equiv T.equivFin.symm _ _ (fun _ => rfl)
      _ = _ := Finset.sum_attach T (fun a => π (ι a) y)
  have hcos : ∀ h : H, ∃ (n : ℕ) (q : Fin n → H) (a : ℂ),
      ((∀ z, z ∈ DoubleCoset.doubleCoset h K K ↔ ∃ j, (q j)⁻¹ * z ∈ K) ∧
      (∀ j k, (q j)⁻¹ * q k ∈ K → j = k)) ∧ ∑ i, π (ι (q i)) x = a • x := by
    intro h
    obtain ⟨T, hT⟩ := hex h
    have hm : ∀ i, p T i ∈ DoubleCoset.doubleCoset h K K :=
      fun i => hT.1 _ (T.equivFin.symm i).property
    refine ⟨T.card, p T, χ h, ⟨?_, ?_⟩, (hsum T x).trans (hχ h T hT)⟩
    · intro z
      constructor
      · intro hz
        obtain ⟨a, ha, _⟩ := hT.2 z hz
        exact ⟨T.equivFin a, by simpa [p] using ha⟩
      · rintro ⟨j, hj⟩
        obtain ⟨a, ha, b, hb, he⟩ := DoubleCoset.mem_doubleCoset.mp (hm j)
        refine DoubleCoset.mem_doubleCoset.mpr ⟨a, ha, b * ((p T j)⁻¹ * z), K.mul_mem hb hj, ?_⟩
        rw [← mul_assoc, ← he, mul_inv_cancel_left]
    · intro j k hj
      apply T.equivFin.symm.injective
      apply (hT.2 _ (hm k)).unique hj
      exact show (p T k)⁻¹ * p T k ∈ K by rw [inv_mul_cancel]; exact K.one_mem
  intro b T hT y hy
  rw [← hsum T y]
  exact Conjectures.LanglandsBridges.AssemblyCyclicSphericalAction A H V ι π K x hK hlc hx
    hcyc hfac hcos T.card (p T) (χ b) ((hsum T x).trans (hχ b T hT)) y hy


theorem Conjectures.LanglandsBridges.V4RestrictedQuotientSphericalSchur : (by
  classical
  exact
    ∀ (P : Type) [DecidableEq P] (H : P → Type) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
      [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
      (K : ∀ i, Subgroup (H i)) (v : P),
    (∀ i, IsOpen (K i : Set (H i)) ∧ IsCompact (K i : Set (H i))) →
    let A := RestrictedProduct H (fun i => (K i : Set (H i))) Filter.cofinite
    let tr := fun (a : A) (f : A → ℂ) (x : A) => f (x*a)
    let span := fun f => Submodule.span ℂ (Set.range fun a => tr a f)
    ∀ (f : A → ℂ) (N : Submodule ℂ (A → ℂ)),
    let R := fun (i : P) (a : H i) => tr (RestrictedProduct.mulSingle K i a)
    let fixed := fun (i : P) (y : A → ℂ) => ∀ b∈K i, R i b y - y ∈ N
    let reps := fun (b : H v) (S : Finset (H v)) =>
      (∀ a∈S, a∈DoubleCoset.doubleCoset b (K v) (K v)) ∧
      ∀ a : H v, a∈DoubleCoset.doubleCoset b (K v) (K v) →
        ∃! y : ↥S, y.val⁻¹ * a∈K v
    N ≤ span f → f∉N → (∀ g∈N, ∀ a, tr a g∈N) →
    (∀ g∈span f, IsLocallyConstant (fun a => tr a g) ∧
      (g∉N → span g ⊔ N = span f)) →
    (∀ J : Subgroup A, IsOpen (J : Set A) → ∃ Y : Submodule ℂ (A → ℂ),
      FiniteDimensional ℂ Y ∧ ∀ g∈span f, (∀ j∈J, tr j g=g) → g∈Y) →
    (∃ y∈span f, y∉N ∧ fixed v y) →
    (∀ b : H v, ∃ S, reps b S) →
    (∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (π : Representation ℂ (H v) Y),
      let inv := fun y : Y => ∀ a∈K v, π a y=y
      let op := fun (S : Finset (H v)) (y : Y) => ∑ a∈S, π a y
      ∀ y, inv y → ∀ a b S T, reps a S → reps b T →
        inv (op S y) ∧ op S (op T y) = op T (op S y)) →
    ∃ (d : H v → ℕ) (χ : H v → ℂ),
      (∀ b S, reps b S → d b = S.card) ∧
      χ 1 = 1 ∧
      (∀ b, ∀ a∈K v, ∀ c∈K v, χ (a*b*c) = χ b) ∧
      (∀ a b S T, reps a S → reps b T →
        (∑ x∈S, ∑ y∈T, χ (x*y) / (d (x*y) : ℂ)) = χ a * χ b) ∧
      ∀ b S, reps b S → ∀ y∈span f, fixed v y →
        (∑ a∈S, R v a y) - χ b • y∈N) := by
  classical
  intro P _ H _ _ _ _ K v hk A tr span f N R fixed reps hN _ hn hsp hadm hne hrep hcomm
  let : Fact (∀ i, IsOpen (K i : Set (H i))) := ⟨fun i => (hk i).1⟩
  let U := span f
  let ι : H v →* A := RestrictedProduct.mulSingleMonoidHom K v
  let σ : Representation ℂ A (A → ℂ) :=
    { toFun := fun a =>
        { toFun := tr a
          map_add' := by intro _ _; rfl
          map_smul' := by intro _ _; rfl }
      map_one' := by
        ext g x
        change g (x*1) = g x
        rw [mul_one]
      map_mul' := by
        intro a b
        ext g x
        change g (x*(a*b)) = g ((x*a)*b)
        rw [mul_assoc] }
  have stable : ∀ a, U ≤ U.comap (σ a) := by
    intro a
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    change σ a (tr b f) ∈ U
    have he : σ a (tr b f) = tr (a*b) f := by
      funext x
      change f ((x*a)*b) = f (x*(a*b))
      rw [mul_assoc]
    rw [he]
    exact Submodule.subset_span ⟨a*b,rfl⟩
  let ρ := σ.subrepresentation U stable
  let W := N.comap U.subtype
  have hw : ∀ a, W ≤ W.comap (ρ a) := fun a g hg => hn g.val hg a
  let V := ↥U ⧸ W
  let π : Representation ℂ A V := ρ.quotient W hw
  let q : U →ₗ[ℂ] V := W.mkQ
  have inter : ∀ a u, q (ρ a u) = π a (q u) := fun _ _ => rfl
  have zero : ∀ u : U, q u = 0 ↔ u.val ∈ N := fun _ => Submodule.Quotient.mk_eq_zero W
  have lc : ∀ u : U, IsLocallyConstant fun a => ρ a u := by
    intro u
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro z
    have he : {a | ρ a u = z} = {a | tr a u.val = z.val} := by
      ext a
      exact Subtype.ext_iff
    change IsOpen {a | ρ a u = z}
    rw [he]
    exact (hsp _ u.property).1.isOpen_fiber _
  have lcV : ∀ z : V, IsLocallyConstant fun a => π a z := by
    intro z
    obtain ⟨u,rfl⟩ := W.mkQ_surjective z
    exact (lc u).comp q
  have adm : ∀ J : Subgroup A, IsOpen (J : Set A) → ∃ Y : Submodule ℂ U,
      FiniteDimensional ℂ Y ∧ ∀ x, (∀ j∈J, ρ j x=x) → x∈Y := by
    intro J ho
    obtain ⟨Y,hY,hy⟩ := hadm J ho
    let Z := Y.comap U.subtype
    let e : Z →ₗ[ℂ] Y := (U.subtype.comp Z.subtype).codRestrict Y (fun z => z.property)
    have ei : Function.Injective e := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : Y => t.val) h))
    exact ⟨Z, Module.Finite.of_injective e ei, fun u hu =>
      hy u.val u.property fun j hj => congrArg Subtype.val (hu j hj)⟩
  have cyclic : ∀ z : V, z ≠ 0 → Submodule.span ℂ (Set.range fun a => π a z) = ⊤ := by
    intro z hz
    obtain ⟨u,hu⟩ := W.mkQ_surjective z
    change q u = z at hu
    subst z
    have hnot : u.val ∉ N := fun h => hz ((zero u).mpr h)
    have hu' := (hsp u.val u.property).2 hnot
    let L := Submodule.span ℂ (Set.range fun a => π a (q u))
    let Z := (L.comap q).map U.subtype
    have hle : span u.val ⊔ N ≤ Z := by
      refine sup_le (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨a,rfl⟩
        exact ⟨ρ a u, Submodule.subset_span ⟨a,rfl⟩, rfl⟩
      · intro g hg
        refine ⟨⟨g,hN hg⟩,?_,rfl⟩
        change q (⟨g,hN hg⟩ : U) ∈ L
        rw [(zero _).mpr hg]
        exact L.zero_mem
    rw [hu'] at hle
    apply top_unique
    intro t _
    obtain ⟨b,rfl⟩ := W.mkQ_surjective t
    obtain ⟨c,hc,he⟩ := hle b.property
    have hcb : c = b := Subtype.ext he
    subst c
    exact hc
  have fixq : ∀ u : U, fixed v u.val → ∀ a∈K v, π (ι a) (q u) = q u := by
    intro u hu a ha
    rw [← inter, ← sub_eq_zero, ← map_sub, zero]
    exact hu a ha
  obtain ⟨hi,hfac,B,hbo,hbc,hbf⟩ := RestrictedSchur.level P H K v hk
  obtain ⟨g,hg,hgn,hgf⟩ := hne
  let y : V := q ⟨g,hg⟩
  have yn : y ≠ 0 := fun he => hgn ((zero _).mp he)
  have yf := fixq ⟨g,hg⟩ hgf
  obtain ⟨J,hjo,hjc,hj⟩ := levelFixed A (H v) V π ι (K v) y (lcV y) yf B hbo hbc hbf
  obtain ⟨Y,hY,hYm⟩ := RestrictedSchur.admLift A U V ρ π q W.mkQ_surjective inter lc adm J hjo hjc
  choose S hS using hrep
  let τ : Representation ℂ (H v) V := π.comp ι
  obtain ⟨x,hx,xf,χ,he⟩ := commonEigen (H v) V τ (K v) S y Y hY yn yf
    (fun z hz hzf => hYm z (hj z hz hzf))
    (fun z hz a b => hcomm V τ z hz a b _ _ (hS a) (hS b))
  have hlc : ∀ z, IsLocallyConstant fun k : K v => π (ι k.val) z :=
    fun z => (lcV z).comp_continuous hi
  obtain ⟨d,hd,h1,hinv,hprod,hχ⟩ := sphericalVals (H v) V τ (K v) S x χ
    (hk v).2 hlc hx xf he hS
  refine ⟨d,χ,hd,h1,hinv,hprod,?_⟩
  intro b T ht r hr hrfix
  let u : U := ⟨r,hr⟩
  have h := cyclicAll A (H v) V ι π (K v) x (hk v).2 hlc xf (cyclic x hx)
    hfac χ (fun a => ⟨S a,hS a⟩) hχ b T ht (q u) (fixq u hrfix)
  let w : U := (∑ a ∈ T, ρ (ι a) u) - χ b • u
  have hwq : q w = 0 := by
    unfold w
    rw [map_sub, map_sum, map_smul, sub_eq_zero]
    simp_rw [inter]
    exact h
  have heq : w.val = (∑ a ∈ T, R v a r) - χ b • r := by
    change U.subtype ((∑ a ∈ T, ρ (ι a) u) - χ b • u) = _
    rw [map_sub, map_sum, map_smul]
    rfl
  rw [← heq]
  exact (zero w).mp hwq
