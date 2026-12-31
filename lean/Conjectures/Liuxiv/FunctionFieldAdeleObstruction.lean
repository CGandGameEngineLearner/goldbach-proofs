import Conjectures.Liuxiv.FunctionFieldAdeleCocompact

/-!
# The finite obstruction to simultaneous approximation

Liuxiv 2612.0205v2, pp. 7, 9, 12–14. Work on a split additive root
group. An invariant function of fixed box level factors through a finite
quotient, whose size measures precisely the failure of approximation.
-/

noncomputable section
namespace Liuxiv.FunctionFieldAdeleObstruction
open FunctionFieldAdeleCocompact FunctionFieldIdeleDegree FunctionFieldRiemannRochBounds
open FunctionFieldRiemannInequality PrincipalAdeleDiscreteness

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  (h : IsGlobalFunctionField k F)
  (D E : GlobalFunctionFieldPlace k F →₀ ℤ) (v : GlobalFunctionFieldPlace k F)

def boxGroup : AddSubgroup (FunctionFieldAdeleRing k F) :=
  AddSubgroup.ofSub (box h D)
    ⟨0, (all_boxes_iff h 0).mpr rfl D⟩ fun x hx y hy => by
      rw [← sub_eq_add_neg]
      exact sub_mem_box h D hx hy

theorem mem_boxGroup (x : FunctionFieldAdeleRing k F) : x ∈ boxGroup h D ↔ x ∈ box h D :=
  Iff.rfl

theorem boxGroup_mono (hle : D ≤ E) : boxGroup h D ≤ boxGroup h E := box_mono h D E hle

def leadHom : boxGroup h D →+ v.localResidueField :=
  AddMonoidHom.mk' (fun x => lead h D v x.val x.property) (by
    intro x y
    have hs (a b : boxGroup h D) :
        lead h D v (a - b).val (a - b).property =
          lead h D v a.val a.property - lead h D v b.val b.property :=
      lead_sub h D v a.property b.property
    have he := hs (x + y) y
    rw [show x + y - y = x by abel] at he
    exact (eq_sub_iff_add_eq.mp he).symm)

theorem leadHom_apply (x : boxGroup h D) : leadHom h D v x = lead h D v x.val x.property :=
  rfl

theorem leadHom_surjective : Function.Surjective (leadHom h D v) := by
  intro r
  obtain ⟨x, hx, he⟩ := lead_surjective h D v r
  exact ⟨⟨x, hx⟩, he⟩

theorem leadHom_ker :
    (leadHom h D v).ker =
      (boxGroup h (D - Finsupp.single v 1)).addSubgroupOf (boxGroup h D) := by
  ext x
  exact lead_zero_iff h D v x.val x.property

theorem residue_index :
    (boxGroup h (D - Finsupp.single v 1)).relIndex (boxGroup h D) = Nat.card k ^ v.degree := by
  change ((boxGroup h (D - Finsupp.single v 1)).addSubgroupOf (boxGroup h D)).index = _
  rw [← leadHom_ker, AddSubgroup.index_eq_card, ← v.localResidueField_card h]
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ (leadHom_surjective h D v)).toEquiv

theorem sections_card :
    Nat.card (principalAdeles h ⊓ boxGroup h D : AddSubgroup (FunctionFieldAdeleRing k F)) =
      Nat.card k ^ ell h D := by
  let j : space h D → (principalAdeles h ⊓ boxGroup h D : AddSubgroup (FunctionFieldAdeleRing k F)) :=
    fun x => ⟨diagonalEmbedding h x.val, ⟨x.val, rfl⟩, (diagonal_mem_box h D _).mpr x.property⟩
  have hj : Function.Bijective j := by
    refine ⟨fun _ _ he => Subtype.ext (diagonalEmbedding_injective h (congrArg Subtype.val he)), ?_⟩
    rintro ⟨x, ⟨y, rfl⟩, hy⟩
    exact ⟨⟨y, (diagonal_mem_box h D _).mp hy⟩, rfl⟩
  have : Finite k := h.1
  have := space_finiteDimensional h D
  rw [← Nat.card_congr (Equiv.ofBijective j hj)]
  exact Module.natCard_eq_pow_finrank (K := k)


omit [Algebra (RatFunc k) F] in
private theorem degree_diff_nonneg (hle : D ≤ E) : 0 ≤ weighted (E - D) := by
  rw [weighted_apply]
  exact Finset.sum_nonneg fun w _ => mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr hle w)

omit [Algebra (RatFunc k) F] in
private theorem below (hlt : D < E) :
    ∃ w : GlobalFunctionFieldPlace k F, D ≤ E - Finsupp.single w 1 := by
  have hn : ¬ ∀ w, E w ≤ D w := fun h => hlt.not_ge h
  obtain ⟨w, hw⟩ := not_forall.mp hn
  refine ⟨w, fun z => ?_⟩
  rw [Finsupp.sub_apply]
  by_cases he : w = z
  · subst z
    rw [Finsupp.single_eq_same]
    omega
  rw [Finsupp.single_eq_of_ne (Ne.symm he), sub_zero]
  exact hlt.le z

theorem box_index (hle : D ≤ E) :
    (boxGroup h D).relIndex (boxGroup h E) = Nat.card k ^ (weighted (E - D)).toNat := by
  generalize hn : (weighted (E - D)).toNat = n
  induction n using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    rcases hle.eq_or_lt with he | he
    · subst E
      rw [sub_self, map_zero] at hn
      rw [← hn, Int.toNat_zero, pow_zero, AddSubgroup.relIndex_self]
    obtain ⟨w, hw⟩ := below D E he
    let B := E - Finsupp.single w (1 : ℤ)
    have hb : B ≤ E := sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one)
    have heq : (weighted (B - D)).toNat + w.degree = n := by
      have hs := degree_diff_nonneg D B hw
      unfold B at hs ⊢
      rw [map_sub, map_sub, weighted_single, mul_one] at hs ⊢
      rw [map_sub] at hn
      omega
    have hs : (weighted (B - D)).toNat < n := by
      have := degree_pos w h
      omega
    rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ (boxGroup_mono h D B hw)
        (boxGroup_mono h B E hb), ih _ hs _ hw rfl, residue_index, ← pow_add, heq]

section Projection
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (U V : AddSubgroup A)

theorem projected_index (hu : U ≤ V) :
    U.relIndex (f.ker ⊓ V) * (U.map f).relIndex (V.map f) = U.relIndex V := by
  rw [← AddSubgroup.relIndex_comap, AddSubgroup.comap_map_eq]
  have e := AddSubgroup.relIndex_inf_mul_relIndex U (U ⊔ f.ker) V
  rw [sup_inf_assoc_of_le f.ker hu, AddSubgroup.relIndex_sup_left,
    inf_eq_left.mpr (show U ≤ U ⊔ f.ker from le_sup_left)] at e
  exact e
end Projection

def imageGroup : AddSubgroup (FunctionFieldAdeleRing k F ⧸ principalAdeles h) :=
  (boxGroup h D).map (QuotientAddGroup.mk' (principalAdeles h))

theorem coe_imageGroup :
    (imageGroup h D : Set (FunctionFieldAdeleRing k F ⧸ principalAdeles h)) =
      QuotientAddGroup.mk (s := principalAdeles h) '' box h D :=
  rfl

theorem imageGroup_top_iff : imageGroup h D = ⊤ ↔ covers h D := by
  rw [← quotient_image_iff, ← coe_imageGroup]
  exact SetLike.ext'_iff

theorem imageGroup_mono (hle : D ≤ E) : imageGroup h D ≤ imageGroup h E :=
  AddSubgroup.map_mono (boxGroup_mono h D E hle)

theorem index_balance (hle : D ≤ E) :
    Nat.card k ^ ell h E * (imageGroup h D).relIndex (imageGroup h E) =
      Nat.card k ^ ell h D * Nat.card k ^ (weighted (E - D)).toNat := by
  have he := projected_index (QuotientAddGroup.mk' (principalAdeles h))
    _ _ (boxGroup_mono h D E hle)
  rw [QuotientAddGroup.ker_mk'] at he
  have hx := AddSubgroup.relIndex_mul_card (boxGroup h D) (principalAdeles h ⊓ boxGroup h E)
  rw [inf_left_comm, inf_eq_left.mpr (boxGroup_mono h D E hle), sections_card, sections_card] at hx
  rw [← hx, mul_comm _ (Nat.card k ^ ell h D), mul_assoc, ← box_index h D E hle, ← he]
  rfl

theorem image_index (hle : D ≤ E) :
    (imageGroup h D).relIndex (imageGroup h E) =
      Nat.card k ^ (defect h E - defect h D).toNat := by
  have : Finite k := h.1
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.card_pos (α := k)) (ell h E))
  rw [index_balance h D E hle, ← pow_add, ← pow_add]
  congr 1
  have hx := defect_mono h D E hle
  have hy := degree_diff_nonneg D E hle
  unfold defect at hx ⊢
  rw [map_sub] at hy ⊢
  omega

theorem obstruction_index :
    (imageGroup h D).index = Nat.card k ^ (riemannConstant h - defect h D).toNat := by
  obtain ⟨A, _, ha⟩ := exists_maximizer h
  have hd : defect h (D ⊔ A) = riemannConstant h :=
    le_antisymm (defect_le h _) (ha ▸ defect_mono h _ _ le_sup_right)
  have hi := image_index h D (D ⊔ A) le_sup_left
  rwa [(imageGroup_top_iff h _).mpr (covers_of_defect_eq h _ hd),
    AddSubgroup.relIndex_top_right, hd] at hi

/-- The finite quotient which still distinguishes adele classes at level D. -/
abbrev Obstruction :=
  (FunctionFieldAdeleRing k F ⧸ principalAdeles h) ⧸ imageGroup h D

def obstruction : FunctionFieldAdeleRing k F →+ Obstruction h D :=
  (QuotientAddGroup.mk' (imageGroup h D)).comp (QuotientAddGroup.mk' (principalAdeles h))

theorem obstruction_surjective : Function.Surjective (obstruction h D) :=
  (QuotientAddGroup.mk'_surjective _).comp (QuotientAddGroup.mk'_surjective _)

theorem obstruction_eq_zero (x : FunctionFieldAdeleRing k F) :
    obstruction h D x = 0 ↔ ∃ y : F, x - diagonalEmbedding h y ∈ box h D := by
  change QuotientAddGroup.mk (s := imageGroup h D) (QuotientAddGroup.mk x) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  change QuotientAddGroup.mk (s := principalAdeles h) x ∈
    (imageGroup h D : Set (FunctionFieldAdeleRing k F ⧸ principalAdeles h)) ↔ _
  rw [coe_imageGroup]
  constructor
  · rintro ⟨z, hz, he⟩
    obtain ⟨y, hy⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he.symm
    change diagonalEmbedding h y = x - z at hy
    exact ⟨y, by rwa [hy, sub_sub_cancel]⟩
  rintro ⟨y, hy⟩
  refine ⟨_, hy, Eq.symm (QuotientAddGroup.eq_iff_sub_mem.mpr ?_)⟩
  rw [sub_sub_cancel]
  exact ⟨y, rfl⟩

theorem obstruction_eq (x y : FunctionFieldAdeleRing k F) :
    obstruction h D x = obstruction h D y ↔
      ∃ z : F, x - y - diagonalEmbedding h z ∈ box h D := by
  rw [← sub_eq_zero, ← map_sub (obstruction h D) x y, obstruction_eq_zero]

theorem card_obstruction :
    Nat.card (Obstruction h D) = Nat.card k ^ (riemannConstant h - defect h D).toNat :=
  obstruction_index h D

theorem finite_obstruction : Finite (Obstruction h D) := by
  have : Finite k := h.1
  exact Nat.finite_of_card_ne_zero (by rw [card_obstruction]; exact (pow_pos Nat.card_pos _).ne')

theorem integral_obstruction :
    Nat.card (Obstruction h 0) = Nat.card k ^ (riemannConstant h).toNat := by
  rw [card_obstruction, defect_zero, sub_zero]

theorem trivial_iff :
    Nat.card (Obstruction h D) = 1 ↔ covers h D :=
  AddSubgroup.index_eq_one.trans (imageGroup_top_iff h D)

theorem image_open :
    IsOpen (imageGroup h D : Set (FunctionFieldAdeleRing k F ⧸ principalAdeles h)) := by
  rw [coe_imageGroup]
  exact QuotientAddGroup.isOpenMap_coe _ (isOpen_box h D)

theorem image_compact :
    IsCompact (imageGroup h D : Set (FunctionFieldAdeleRing k F ⧸ principalAdeles h)) := by
  rw [coe_imageGroup]
  exact (isCompact_box h D).image QuotientAddGroup.continuous_mk

theorem obstruction_box {x : FunctionFieldAdeleRing k F} (hx : x ∈ box h D) :
    obstruction h D x = 0 :=
  (obstruction_eq_zero h D x).mpr ⟨0, by rwa [map_zero, sub_zero]⟩

theorem obstruction_principal (y : F) :
    obstruction h D (diagonalEmbedding h y) = 0 :=
  (obstruction_eq_zero h D _).mpr ⟨y, by
    rw [sub_self]
    exact (all_boxes_iff h 0).mpr rfl D⟩

variable (R : Type*) [Field R]

def fixedFunctions : Submodule R (FunctionFieldAdeleRing k F → R) :=
  LinearMap.range (LinearMap.funLeft R R (obstruction h D))

theorem mem_fixedFunctions (f : FunctionFieldAdeleRing k F → R) :
    f ∈ fixedFunctions h D R ↔
      (∀ x, ∀ y ∈ box h D, f (x + y) = f x) ∧
      (∀ x, ∀ z : F, f (x + diagonalEmbedding h z) = f x) := by
  constructor
  · rintro ⟨g, rfl⟩
    constructor
    · intro x y hy
      change g (obstruction h D (x + y)) = g (obstruction h D x)
      rw [map_add, obstruction_box h D hy]
      exact congrArg g (add_zero (obstruction h D x))
    · intro x z
      change g (obstruction h D (x + diagonalEmbedding h z)) = g (obstruction h D x)
      rw [map_add, obstruction_principal]
      exact congrArg g (add_zero (obstruction h D x))
  rintro ⟨hb, hp⟩
  choose s hs using obstruction_surjective h D
  refine ⟨f ∘ s, ?_⟩
  ext x
  change f (s (obstruction h D x)) = f x
  obtain ⟨z, hz⟩ := (obstruction_eq h D _ _).mp (hs (obstruction h D x))
  have he := hb (x + diagonalEmbedding h z) _ hz
  rw [hp, show x + diagonalEmbedding h z +
    (s (obstruction h D x) - x - diagonalEmbedding h z) = s (obstruction h D x) by abel] at he
  exact he

theorem dimension :
    FiniteDimensional R (fixedFunctions h D R) ∧
      Module.finrank R (fixedFunctions h D R) =
        Nat.card k ^ (riemannConstant h - defect h D).toNat := by
  have := finite_obstruction h D
  let := Fintype.ofFinite (Obstruction h D)
  refine ⟨Module.Finite.range _, ?_⟩
  rw [fixedFunctions, LinearMap.finrank_range_of_inj
    (LinearMap.funLeft_injective_of_surjective R R _ (obstruction_surjective h D)),
    Module.finrank_pi, ← Nat.card_eq_fintype_card, card_obstruction]

theorem integral_dimension :
    Module.finrank R (fixedFunctions h 0 R) = Nat.card k ^ (riemannConstant h).toNat := by
  rw [(dimension h 0 R).2, defect_zero, sub_zero]

theorem dimension_one_iff :
    Module.finrank R (fixedFunctions h D R) = 1 ↔ covers h D := by
  rw [(dimension h D R).2, ← card_obstruction h D, trivial_iff]

end Liuxiv.FunctionFieldAdeleObstruction
end
