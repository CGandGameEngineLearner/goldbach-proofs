import Mathlib

/- Distinct collapsed fibres impose independent matching equations on
sufficiently high powers of any point-separating system of sections. -/

open Module
namespace SectionDefect

variable {K X : Type*} [Field K] {S : Submodule K (X → K)}

/-- No topology, ambient variety or preferred coordinates are needed. -/
structure Separating (S : Submodule K (X → K)) : Prop where
  unit : 1 ∈ S
  sep : ∀ x y : X, x ≠ y → ∃ h ∈ S, h x ≠ h y

theorem padding (hS : Separating S) {j k : ℕ} (le : j ≤ k) : S ^ j ≤ S ^ k := by
  intro x hx
  have h := Submodule.mul_mem_mul hx (Submodule.pow_mem_pow S hS.unit (k-j))
  rwa [one_pow, mul_one, ← pow_add, Nat.add_sub_of_le le] at h

theorem separator (hS : Separating S) (x : X) (U : Finset X) (hx : x ∉ U) :
    ∃ h ∈ S ^ U.card, h x = 1 ∧ ∀ u ∈ U, h u = 0 := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨1, ?_, rfl, by simp⟩
    simpa using Submodule.pow_mem_pow S hS.unit 0
  | @insert y U hy ih =>
    obtain ⟨hne, hU⟩ : x ≠ y ∧ x ∉ U := by simpa using hx
    obtain ⟨p, hp, px, pU⟩ := ih hU
    obtain ⟨q, hq, hxy⟩ := hS.sep x y hne
    let r := (q x - q y)⁻¹ • (q - q y • (1 : X → K))
    have hr : r ∈ S := S.smul_mem _ (S.sub_mem hq (S.smul_mem _ hS.unit))
    refine ⟨p * r, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hy, pow_succ]
      exact Submodule.mul_mem_mul hp hr
    · simp [px, r, inv_mul_cancel₀ (sub_ne_zero.mpr hxy)]
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · simp [r]
      · simp [pU u hu]

variable {I : Type*}

def difference (S : Submodule K (X → K)) (a b : I → X) (k : ℕ) :
    ↥(S^k) →ₗ[K] (I → K) where
  toFun h i := h.val (a i) - h.val (b i)
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp [mul_sub]

theorem independent [Fintype I] (hS : Separating S) (a b : I → X)
    (ha : Function.Injective a) (hab : ∀ i j, a i ≠ b j) {k : ℕ}
    (hk : 2 * Fintype.card I ≤ k + 1) :
    Function.Surjective (difference S a b k) := by
  classical
  let U := Finset.univ.image a ∪ Finset.univ.image b
  have card : U.card ≤ 2 * Fintype.card I := by
    rw [two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have mem (i) : a i ∈ U := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have basis (i : I) : ∃ p ∈ S^k, (∀ j, p (a j) = if i = j then 1 else 0) ∧
      ∀ j, p (b j) = 0 := by
    obtain ⟨p, hp, h, e⟩ := separator hS (a i) (U.erase (a i)) (Finset.notMem_erase _ _)
    have d : (U.erase (a i)).card ≤ k := by
      rw [Finset.card_erase_of_mem (mem i)]
      omega
    refine ⟨p, padding hS d hp, ?_, fun j => e _ ?_⟩
    · intro j
      split
      · subst j; exact h
      · rename_i hij
        exact e _ (Finset.mem_erase.mpr ⟨ha.ne (Ne.symm hij), mem j⟩)
    · exact Finset.mem_erase.mpr ⟨(hab i j).symm, Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  choose p hp left right using basis
  intro v
  refine ⟨⟨∑ i, v i • p i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hp i)⟩, ?_⟩
  ext j
  change (∑ i, v i • p i) (a j) - (∑ i, v i • p i) (b j) = v j
  simp [Finset.sum_apply, left, right]

/-- A subspace of the sections in one degree, with a specified rank gap.
Its elements are constant on fibres. The converse is not assumed. -/
structure FibreData {Y : Type*} (S : Submodule K (X → K)) (f : X → Y)
    (P : Submodule K (X → K)) (k d : ℕ) : Prop extends Separating S where
  finite : FiniteDimensional K ↥(S ^ k)
  sub : P ≤ S ^ k
  rank : finrank K P + d = finrank K ↥(S ^ k)
  factors : ∀ h ∈ P, ∀ a b, f a = f b → h a = h b

variable {Y : Type*} {P : Submodule K (X → K)} {f : X → Y} {k d : ℕ}

theorem FibreData.defect [Fintype I] (H : FibreData S f P k d) (a b : I → X)
    (ha : Function.Injective a) (hab : ∀ i j, a i ≠ b j) (he : ∀ i, f (a i) = f (b i))
    (big : 2 * Fintype.card I ≤ k + 1) :
    Fintype.card I ≤ d ∧
    (Fintype.card I = d ↔ ∀ h ∈ S ^ k, (∀ i, h (a i) = h (b i)) → h ∈ P) := by
  let D := difference S a b k
  let V := P.comap (S^k).subtype
  let _ := H.finite
  have ker (h : ↥(S^k)) : h ∈ D.ker ↔ ∀ i, h.val (a i) = h.val (b i) := by
    change (fun i => h.val (a i) - h.val (b i)) = 0 ↔ _
    simp only [funext_iff, Pi.zero_apply, sub_eq_zero]
  have le : V ≤ D.ker := by
    intro h hv
    exact (ker h).mpr fun i => H.factors h.val hv _ _ (he i)
  have rank : finrank K V + d = finrank K ↥(S^k) :=
    (congrArg (· + d) (Submodule.comapSubtypeEquivOfLe (H.sub)).finrank_eq).trans
      (H.rank)
  have nullity := D.finrank_range_add_finrank_ker
  have onto : Function.Surjective D := independent H.toSeparating a b ha hab big
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, finrank_pi] at nullity
  have bound := Submodule.finrank_mono le
  refine ⟨by omega, ?_, ?_⟩
  · intro same h hh eq
    have e := Submodule.eq_of_le_of_finrank_le le (by omega)
    have mem : (⟨h,hh⟩ : ↥(S^k)) ∈ V := by
      rw [e]
      exact (ker _).mpr eq
    exact mem
  · intro descent
    have rev : D.ker ≤ V := fun h hh => descent h.val h.property ((ker _).mp hh)
    have back := Submodule.finrank_mono rev
    omega

def Collapsed (f : X → Y) (W : Set Y) : Prop :=
  ∀ w ∈ W, ∃ a b : X, a ≠ b ∧ f a = w ∧ f b = w

variable {W : Set Y}

theorem FibreData.count_finite (H : FibreData S f P k d) (lift : Collapsed f W)
    (fin : W.Finite) (big : 2 * W.ncard ≤ k + 1) :
    W.ncard ≤ d ∧
    (W.ncard = d ↔ ∀ h ∈ S ^ k,
      (∀ w ∈ W, ∃ a b : X, a ≠ b ∧ f a = w ∧ f b = w ∧ h a = h b) → h ∈ P) := by
  classical
  let _ := fin.fintype
  have size := Set.fintypeCard_eq_ncard W
  rw [← size] at big ⊢
  have test (a b : W → X) (ne : ∀ i, a i ≠ b i)
      (ha : ∀ i, f (a i) = i.val) (hb : ∀ i, f (b i) = i.val) :=
    H.defect a b
      (fun i j h => Subtype.ext ((ha i).symm.trans ((congrArg f h).trans (ha j))))
      (fun i j h => ne i (by
        have e : i = j := Subtype.ext ((ha i).symm.trans ((congrArg f h).trans (hb j)))
        exact h.trans (congrArg b e.symm)))
      (fun i => (ha i).trans (hb i).symm) big
  choose a b ne ha hb using fun i : W => lift i i.property
  refine ⟨(test a b ne ha hb).1, ?_, ?_⟩
  · intro eq h hh hyp
    choose u v nu hu hv same using fun i : W => hyp i i.property
    exact (test u v nu hu hv).2.mp eq h hh same
  · intro des
    refine (test a b ne ha hb).2.mpr fun h hh same => des h hh ?_
    intro w hw
    exact ⟨_,_,ne ⟨w,hw⟩,ha ⟨w,hw⟩,hb ⟨w,hw⟩,same ⟨w,hw⟩⟩

theorem FibreData.bound (H : FibreData S f P k d) (lift : Collapsed f W) (big : 2*d+1 ≤ k) :
    W.Finite ∧ W.ncard ≤ d := by
  have exclude {T : Set Y} (ht : T ⊆ W) (fin : T.Finite) (size : T.ncard = d+1) : False := by
    have := (H.count_finite (fun w hw => lift w (ht hw)) fin (by omega)).1
    omega
  constructor
  · by_contra h
    obtain ⟨_, ht, ft, size⟩ := Set.Infinite.exists_subset_ncard_eq h (d+1)
    exact exclude ht ft size
  · by_contra! h
    obtain ⟨_, ht, ft, size⟩ := Set.exists_subset_ncard_eq (show d+1 ≤ W.ncard from h)
    exact exclude ht ft size


/-- In the extremal case even a third lift at an already counted value
would supply an additional independent condition. -/
theorem FibreData.rigid (H : FibreData S f P k d) (lift : Collapsed f W)
    (big : 2*d+1 ≤ k) (fin : W.Finite) (eq : W.ncard = d) :
    ∀ x y : X, x ≠ y → f x = f y →
      f x ∈ W ∧ ∀ z : X, f z = f x → z = x ∨ z = y := by
  classical
  let _ := fin.fintype
  choose a b ne ha hb using fun i : W => lift i i.property
  let T := Finset.univ.image a ∪ Finset.univ.image b
  have size : T.card ≤ 2*d := by
    rw [← eq, ← Set.fintypeCard_eq_ncard W, two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have covers (x y : X) (hne : x ≠ y) (same : f x = f y) :
      ∃ i : W, f x = i.val ∧ (x = a i ∨ x = b i) := by
    have : x ∈ T := by
      by_contra hx
      have miss : x ∉ insert y T := by simp [hne, hx]
      obtain ⟨h, hh, one, zero⟩ := separator H.toSeparating x _ miss
      have deg := (Finset.card_insert_le y T).trans ((Nat.add_le_add_right size 1).trans big)
      have desc := (H.count_finite lift fin (by omega)).2.mp eq h (padding H.toSeparating deg hh)
      have mem : h ∈ P := by
        apply desc
        intro w hw
        let i : W := ⟨w,hw⟩
        refine ⟨_,_,ne i,ha i,hb i,?_⟩
        rw [zero (a i), zero (b i)]
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      exact one_ne_zero (one.symm.trans ((H.factors h mem x y same).trans
        (zero y (Finset.mem_insert_self _ _))))
    rcases Finset.mem_union.mp this with hx | hx
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i, ha i, Or.inl rfl⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i, hb i, Or.inr rfl⟩
  intro x y nxy same
  obtain ⟨i, hi, hx⟩ := covers x y nxy same
  have other (z) (hz : f z = f x) (nz : z ≠ x) : z = a i ∨ z = b i := by
    obtain ⟨j, hj, e⟩ := covers z x nz hz
    rwa [show j = i from Subtype.ext (hj.symm.trans (hz.trans hi))] at e
  refine ⟨hi.symm ▸ i.property, ?_⟩
  intro z hz
  by_cases e : z = x
  · exact Or.inl e
  have hy := other y same.symm nxy.symm
  have zz := other z hz e
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases zz with zz | zz <;> grind

end SectionDefect

theorem Conjectures.CenterManuscripts.ModelFibreDefect : (by
  classical
  exact ∀ (K X Y : Type) [Field K] (f : X → Y) (S P : Submodule K (X → K))
    (k d : ℕ) (W : Set Y),
  2 * d + 1 ≤ k →
  1 ∈ S →
  (∀ x y : X, x ≠ y → ∃ h ∈ S, h x ≠ h y) →
  FiniteDimensional K ↥(S ^ k) →
  P ≤ S ^ k →
  Module.finrank K P + d = Module.finrank K ↥(S ^ k) →
  (∀ h ∈ P, ∀ a b, f a = f b → h a = h b) →
  (∀ w ∈ W, ∃ a b : X, a ≠ b ∧ f a = w ∧ f b = w) →
  W.Finite ∧ W.ncard ≤ d ∧
    (W.ncard = d ↔ (∀ h ∈ S ^ k,
      (∀ w ∈ W, ∃ a b : X, a ≠ b ∧ f a = w ∧ f b = w ∧ h a = h b) → h ∈ P)) ∧
    (W.ncard = d → ∀ x y : X, x ≠ y → f x = f y →
      f x ∈ W ∧ ∀ z : X, f z = f x → z = x ∨ z = y)) := by
  intro K X Y _ f S P k d W big unit sep fin sub rank factors lift
  have H : SectionDefect.FibreData S f P k d := ⟨⟨unit,sep⟩,fin,sub,rank,factors⟩
  obtain ⟨fw, le⟩ := H.bound lift big
  exact ⟨fw, le, (H.count_finite lift fw (by omega)).2, H.rigid lift big fw⟩
