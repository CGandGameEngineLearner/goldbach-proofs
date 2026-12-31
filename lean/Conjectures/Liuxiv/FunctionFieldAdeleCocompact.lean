import Conjectures.Liuxiv.FunctionFieldRiemannInequality

/-!
# The additive adelic quotient and approximation away from one place

Liu v2, Set-up 2.1(1),(7),(8), pp. 7, 9 and the constant term on pp. 12–14.
A box covers the additive quotient exactly at maximal section defect.
The omitted place may have any residue degree.
-/

noncomputable section
namespace Liuxiv.FunctionFieldAdeleCocompact

open FunctionFieldIdeleTopology FunctionFieldIdeleDivisor FunctionFieldIdeleDegree
open FunctionFieldRiemannRochBounds FunctionFieldRiemannInequality PrincipalAdeleDiscreteness

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
variable (h : IsGlobalFunctionField k F)

def box (D : GlobalFunctionFieldPlace k F →₀ ℤ) : Set (FunctionFieldAdeleRing k F) :=
  {x | ∀ w, (lift h D).val w * x w ∈ w.localIntegers}

def covers (D : GlobalFunctionFieldPlace k F →₀ ℤ) : Prop :=
  ∀ x : FunctionFieldAdeleRing k F, ∃ y : F, x - diagonalEmbedding h y ∈ box h D

variable (D E : GlobalFunctionFieldPlace k F →₀ ℤ) (v : GlobalFunctionFieldPlace k F)

theorem mem_box_iff (x : FunctionFieldAdeleRing k F) :
    x ∈ box h D ↔ (lift h D).val * x ∈ Set.range (integralAdelesHom k F) := by
  rw [mem_range_integralAdelesHom]
  rfl

theorem diagonal_mem_box (y : F) :
    diagonalEmbedding h y ∈ box h D ↔ y ∈ space h D :=
  (mem_boundedSpace h _ y).symm

theorem isOpen_box : IsOpen (box h D) := by
  have he : box h D = (fun x => (lift h D).val * x) ⁻¹' Set.range (integralAdelesHom k F) :=
    Set.ext (mem_box_iff h D)
  rw [he]
  exact (isOpen_range_integralAdelesHom k F).preimage (continuous_const.mul continuous_id)

theorem isCompact_box : IsCompact (box h D) := by
  have he : box h D =
      (fun x => (lift h D).inv * x) '' Set.range (integralAdelesHom k F) := by
    ext x
    rw [mem_box_iff]
    constructor
    · intro hx
      refine ⟨_, hx, ?_⟩
      change (lift h D).inv * ((lift h D).val * x) = x
      rw [← mul_assoc, Units.inv_val, one_mul]
    · rintro ⟨y, hy, rfl⟩
      rw [← mul_assoc, Units.val_inv, one_mul]
      exact hy
  rw [he]
  exact (isCompact_range_integralAdelesHom h).image (continuous_const.mul continuous_id)

theorem sub_mem_box {x y : FunctionFieldAdeleRing k F}
    (hx : x ∈ box h D) (hy : y ∈ box h D) : x - y ∈ box h D := by
  intro w
  change (lift h D).val w * (x w - y w) ∈ w.localIntegers
  rw [mul_sub]
  exact w.localIntegers.sub_mem (hx w) (hy w)

theorem local_bound_iff (u : v.localFieldˣ) :
    (lift h D).val v * u.val ∈ v.localIntegers ↔ 0 ≤ D v + ordAt h v u := by
  have he := ordAt_nonneg_iff h v (ideleGroupEquiv k F (lift h D) v * u)
  rw [ordAt_mul, ← divisor_apply, divisor_lift] at he
  exact he.symm

theorem local_mono (hle : D v ≤ E v) {z : v.localField}
    (hx : (lift h D).val v * z ∈ v.localIntegers) :
    (lift h E).val v * z ∈ v.localIntegers := by
  by_cases hz : z = 0
  · rw [hz, mul_zero]
    exact v.localIntegers.zero_mem
  let u := Units.mk0 z hz
  exact (local_bound_iff h E v u).mpr
    (((local_bound_iff h D v u).mp hx).trans (add_le_add hle le_rfl))

theorem box_mono (hle : D ≤ E) : box h D ⊆ box h E :=
  fun _ hx w => local_mono h D E w (hle w) (hx w)

theorem exists_box (x : FunctionFieldAdeleRing k F) :
    ∃ E : GlobalFunctionFieldPlace k F →₀ ℤ, x ∈ box h E := by
  classical
  let f := fun w : GlobalFunctionFieldPlace k F =>
    if hz : x w = 0 then 0 else max 0 (-ordAt h w (Units.mk0 (x w) hz))
  have hfin : (Function.support f).Finite := by
    apply (Filter.eventually_cofinite.mp x.2).subset
    intro w hw hi
    apply hw
    unfold f
    split
    · rfl
    · next hz =>
      exact max_eq_left (neg_nonpos.mpr ((ordAt_nonneg_iff h w (Units.mk0 (x w) hz)).mpr hi))
  let B := Finsupp.ofSupportFinite f hfin
  refine ⟨B, ?_⟩
  intro w
  by_cases hz : x w = 0
  · rw [hz, mul_zero]
    exact w.localIntegers.zero_mem
  apply (local_bound_iff h B w (Units.mk0 (x w) hz)).mpr
  change 0 ≤ f w + _
  unfold f
  rw [dite_eq_right hz]
  omega

/-- The first allowed coefficient of an adele in its local uniformizer. -/
def lead (x : FunctionFieldAdeleRing k F) (hx : x ∈ box h D) : v.localResidueField :=
  IsLocalRing.residue v.localIntegers ⟨(lift h D).val v * x v, hx v⟩

theorem lead_diagonal (y : space h D) :
    lead h D v (diagonalEmbedding h y.val) ((diagonal_mem_box h D _).mpr y.property) =
      evaluation h D v y := rfl

theorem lead_surjective (r : v.localResidueField) :
    ∃ (x : FunctionFieldAdeleRing k F) (hx : x ∈ box h D), lead h D v x hx = r := by
  classical
  obtain ⟨u, hu⟩ := IsLocalRing.residue_surjective (R := v.localIntegers) r
  let z : ∀ w : GlobalFunctionFieldPlace k F, w.localIntegers :=
    Function.update (fun _ => 0) v u
  let a := integralAdelesHom k F z
  let x := (lift h D).inv * a
  have hx : (lift h D).val * x = a := by
    unfold x
    rw [← mul_assoc, Units.val_inv, one_mul]
  have hb : x ∈ box h D := (mem_box_iff h D x).mpr ⟨z, hx.symm⟩
  refine ⟨x, hb, ?_⟩
  rw [lead, ← hu]
  apply congrArg (IsLocalRing.residue v.localIntegers)
  apply Subtype.ext
  change ((lift h D).val * x) v = u.val
  rw [hx]
  change (z v).val = u.val
  rw [show z v = u from Function.update_self _ _ _]

theorem lead_sub {x y : FunctionFieldAdeleRing k F}
    (hx : x ∈ box h D) (hy : y ∈ box h D) :
    lead h D v (x - y) (sub_mem_box h D hx hy) = lead h D v x hx - lead h D v y hy := by
  unfold lead
  rw [← RingHom.map_sub (IsLocalRing.residue v.localIntegers)]
  apply congrArg (IsLocalRing.residue v.localIntegers)
  apply Subtype.ext
  change (lift h D).val v * (x v - y v) = (lift h D).val v * x v - (lift h D).val v * y v
  rw [mul_sub]

theorem lead_zero_iff (x : FunctionFieldAdeleRing k F) (hx : x ∈ box h D) :
    lead h D v x hx = 0 ↔ x ∈ box h (D - Finsupp.single v 1) := by
  classical
  have hs : x ∈ box h (D - Finsupp.single v 1) ↔
      (lift h (D - Finsupp.single v 1)).val v * x v ∈ v.localIntegers := by
    refine ⟨fun he => he v, ?_⟩
    intro hv w
    by_cases hw : w = v
    · subst w
      exact hv
    · exact local_mono h D _ w (by rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hw, sub_zero])
        (hx w)
  rw [hs, lead, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one]
  change valuationAt v ((lift h D).val v * x v) < 1 ↔ _
  by_cases hz : x v = 0
  · rw [hz, mul_zero, mul_zero, map_zero]
    exact iff_of_true zero_lt_one v.localIntegers.zero_mem
  let u := Units.mk0 (x v) hz
  have hp := ordAt_pos_iff h v (ideleGroupEquiv k F (lift h D) v * u)
  rw [ordAt_mul, ← divisor_apply, divisor_lift] at hp
  refine hp.symm.trans (Iff.trans ?_ (local_bound_iff h (D - Finsupp.single v 1) v u).symm)
  rw [Finsupp.sub_apply, Finsupp.single_eq_same]
  omega

theorem lead_eq_evaluation_iff (x : FunctionFieldAdeleRing k F)
    (hx : x ∈ box h D) (y : space h D) :
    lead h D v x hx = evaluation h D v y ↔
      x - diagonalEmbedding h y.val ∈ box h (D - Finsupp.single v 1) := by
  have hy := (diagonal_mem_box h D _).mpr y.property
  rw [← lead_zero_iff h D v _ (sub_mem_box h D hx hy),
    lead_sub h D v hx hy, sub_eq_zero, lead_diagonal]

/-- Matching one additional principal part costs precisely one residue field. -/
theorem defect_step_iff :
    defect h (D + Finsupp.single v 1) = defect h D ↔
      ∀ x ∈ box h (D + Finsupp.single v 1), ∃ y : F, x - diagonalEmbedding h y ∈ box h D := by
  let B := D + Finsupp.single v (1 : ℤ)
  have hb : B - Finsupp.single v 1 = D := add_sub_cancel_right _ _
  have he : defect h B = defect h D ↔ Function.Surjective (evaluation h B v) := by
    rw [← ell_sub_single_max_iff, hb]
    unfold B defect
    rw [map_add, weighted_single, mul_one]
    omega
  rw [show D + Finsupp.single v 1 = B from rfl, he]
  constructor
  · intro hs x hx
    obtain ⟨y, hy⟩ := hs (lead h B v x hx)
    have hy' := (lead_eq_evaluation_iff h B v x hx y).mp hy.symm
    rw [hb] at hy'
    exact ⟨y.val, hy'⟩
  · intro hs r
    obtain ⟨x, hx, hr⟩ := lead_surjective h B v r
    obtain ⟨y, hy⟩ := hs x hx
    have hle : D ≤ B := le_add_of_nonneg_right (Finsupp.single_nonneg.mpr zero_le_one)
    have hmem : diagonalEmbedding h y ∈ box h B := by
      have hh := sub_mem_box h B hx (box_mono h D B hle hy)
      rwa [sub_sub_cancel] at hh
    let z : space h B := ⟨y, (diagonal_mem_box h B y).mp hmem⟩
    refine ⟨z, Eq.trans ?_ hr⟩
    apply Eq.symm
    apply (lead_eq_evaluation_iff h B v x hx z).mpr
    rw [hb]
    exact hy

omit [Algebra (RatFunc k) F] in
private theorem ascend (P : (GlobalFunctionFieldPlace k F →₀ ℤ) → Prop) (hD : P D)
    (step : ∀ (B : GlobalFunctionFieldPlace k F →₀ ℤ) (w : GlobalFunctionFieldPlace k F),
      D ≤ B → P B → P (B + Finsupp.single w 1)) (hle : D ≤ E) : P E := by
  classical
  have addnat (A : GlobalFunctionFieldPlace k F →₀ ℤ) (w : GlobalFunctionFieldPlace k F)
      (ha : D ≤ A) (hp : P A) (n : ℕ) : P (A + Finsupp.single w (n : ℤ)) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [Nat.cast_succ, Finsupp.single_add, ← add_assoc]
      exact step _ _ (ha.trans (le_add_of_nonneg_right
        (Finsupp.single_nonneg.mpr (Int.natCast_nonneg _)))) ih
  have aux (B : GlobalFunctionFieldPlace k F →₀ ℤ) (hb : 0 ≤ B) : P (D + B) := by
    induction B using Finsupp.induction₂ with
    | zero => simpa
    | add_single w b B hw _ ih =>
      have h0 : B w = 0 := Finsupp.notMem_support_iff.mp hw
      have hb' : 0 ≤ b := by
        have ht := hb w
        rwa [Finsupp.add_apply, Finsupp.single_eq_same, h0, Finsupp.zero_apply, zero_add] at ht
      have hB : 0 ≤ B := by
        intro z
        by_cases hz : z = w
        · subst z
          rw [Finsupp.zero_apply, h0]
        · have ht := hb z
          rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hz, add_zero] at ht
      have hi := addnat (D + B) w (le_add_of_nonneg_right hB) (ih hB) b.toNat
      rwa [Int.toNat_of_nonneg hb', add_assoc] at hi
  simpa only [add_sub_cancel] using aux (E - D) (sub_nonneg.mpr hle)

/-- Exact finite-level criterion. No degree threshold or effectiveness of D is needed. -/
theorem defect_eq_iff (hle : D ≤ E) :
    defect h E = defect h D ↔
      ∀ x ∈ box h E, ∃ y : F, x - diagonalEmbedding h y ∈ box h D := by
  constructor
  · intro he
    apply ascend D E (fun B => B ≤ E →
      ∀ x ∈ box h B, ∃ y : F, x - diagonalEmbedding h y ∈ box h D) ?_ ?_ hle le_rfl
    · intro _ x hx
      exact ⟨0, by rw [map_zero, sub_zero]; exact hx⟩
    · intro B w hdb ih hbe x hx
      have hbs : B ≤ B + Finsupp.single w 1 :=
        le_add_of_nonneg_right (Finsupp.single_nonneg.mpr zero_le_one)
      have hd := le_antisymm
        ((defect_mono h _ E hbe).trans (he.le.trans (defect_mono h D B hdb)))
        (defect_mono h _ _ hbs)
      obtain ⟨y, hy⟩ := (defect_step_iff h B w).mp hd x hx
      obtain ⟨z, hz⟩ := ih (hbs.trans hbe) _ hy
      refine ⟨y + z, ?_⟩
      rwa [map_add, sub_add_eq_sub_sub]
  · intro hc
    apply ascend D E (fun B => B ≤ E → defect h B = defect h D) ?_ ?_ hle le_rfl
    · exact fun _ => rfl
    · intro B w hdb ih hbe
      have hbs : B ≤ B + Finsupp.single w 1 :=
        le_add_of_nonneg_right (Finsupp.single_nonneg.mpr zero_le_one)
      refine Eq.trans ((defect_step_iff h B w).mpr ?_) (ih (hbs.trans hbe))
      intro x hx
      obtain ⟨y, hy⟩ := hc x (box_mono h _ _ hbe hx)
      exact ⟨y, box_mono h _ _ hdb hy⟩

theorem covers_of_defect_eq (hd : defect h D = riemannConstant h) : covers h D := by
  intro x
  obtain ⟨A, hx⟩ := exists_box h x
  have he : defect h (D ⊔ A) = defect h D :=
    le_antisymm ((defect_le h _).trans hd.ge) (defect_mono h _ _ le_sup_left)
  exact (defect_eq_iff h D (D ⊔ A) le_sup_left).mp he x
    (box_mono h _ _ le_sup_right hx)

theorem covers_iff : covers h D ↔ defect h D = riemannConstant h := by
  refine ⟨fun hc => ?_, covers_of_defect_eq h D⟩
  obtain ⟨A, _, ha⟩ := exists_maximizer h
  have he : defect h (D ⊔ A) = defect h D :=
    (defect_eq_iff h D (D ⊔ A) le_sup_left).mpr (fun x _ => hc x)
  exact le_antisymm (defect_le h D)
    (ha.ge.trans ((defect_mono h _ _ le_sup_right).trans he.le))

theorem quotient_image_iff :
    QuotientAddGroup.mk (s := principalAdeles h) '' box h D = Set.univ ↔ covers h D := by
  rw [Set.eq_univ_iff_forall]
  constructor
  · intro hq x
    obtain ⟨z, hz, he⟩ := hq (QuotientAddGroup.mk (s := principalAdeles h) x)
    obtain ⟨y, hy⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he.symm
    change diagonalEmbedding h y = x - z at hy
    exact ⟨y, by rwa [hy, sub_sub_cancel]⟩
  · intro hc a
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨y, hy⟩ := hc x
    refine ⟨_, hy, Eq.symm (QuotientAddGroup.eq_iff_sub_mem.mpr ?_)⟩
    rw [sub_sub_cancel]
    exact ⟨y, rfl⟩

theorem compact_adele_quotient :
    CompactSpace (FunctionFieldAdeleRing k F ⧸ principalAdeles h) := by
  obtain ⟨D, _, hd⟩ := exists_maximizer h
  apply isCompact_univ_iff.mp
  rw [← (quotient_image_iff h D).mpr (covers_of_defect_eq h D hd)]
  exact (isCompact_box h D).image QuotientAddGroup.continuous_mk

theorem strong_approximation (x : FunctionFieldAdeleRing k F) :
    ∃ y : F, ∀ w : GlobalFunctionFieldPlace k F, w ≠ v →
      (lift h D).val w * (x w - algebraMap F w.localField y) ∈ w.localIntegers := by
  obtain ⟨A, _, ha⟩ := exists_maximizer h
  let n := (weighted A + riemannConstant h - weighted D).toNat
  let B := D + Finsupp.single v (n : ℤ)
  have ht : weighted A + riemannConstant h ≤ weighted B := by
    have hn : weighted A + riemannConstant h - weighted D ≤ (n : ℤ) := Int.self_le_toNat _
    have hv := Nat.le_mul_of_pos_left n (degree_pos v h)
    have hi := Int.ofNat_le.mpr hv
    rw [Nat.cast_mul] at hi
    unfold B
    rw [map_add, weighted_single]
    omega
  have hb : defect h B = riemannConstant h := by
    unfold defect
    rw [stable_dimension h A B ha ht]
    omega
  obtain ⟨y, hy⟩ := covers_of_defect_eq h B hb x
  refine ⟨y, fun w hw => local_mono h B D w ?_ (hy w)⟩
  unfold B
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hw, add_zero]

open scoped Topology RestrictedProduct

theorem all_boxes_iff (x : FunctionFieldAdeleRing k F) :
    (∀ B : GlobalFunctionFieldPlace k F →₀ ℤ, x ∈ box h B) ↔ x = 0 := by
  classical
  constructor
  · intro hx
    apply RestrictedProduct.ext
    intro w
    change x w = 0
    by_contra hw
    let u := Units.mk0 (x w) hw
    let B := Finsupp.single w (-ordAt h w u - 1)
    have he := (local_bound_iff h B w u).mp (hx B w)
    unfold B at he
    rw [Finsupp.single_eq_same] at he
    omega
  · rintro rfl B w
    change (lift h B).val w * 0 ∈ w.localIntegers
    rw [mul_zero]
    exact w.localIntegers.zero_mem

/-- Compactness and separation, without a chosen local system of radii. -/
theorem box_nhds_iff (U : Set (FunctionFieldAdeleRing k F)) :
    U ∈ 𝓝 0 ↔ ∃ B : GlobalFunctionFieldPlace k F →₀ ℤ, B ≤ 0 ∧ box h B ⊆ U := by
  constructor
  · intro hu
    obtain ⟨O, ho, hopen, h0⟩ := mem_nhds_iff.mp hu
    have hc := (isCompact_box h 0).diff hopen
    have hs : Disjoint (box h 0 \ O) (⋂ B, box h B) := by
      rw [Set.disjoint_left]
      intro x hx hb
      exact hx.2 ((all_boxes_iff h x).mp (Set.mem_iInter.mp hb) ▸ h0)
    have hd : Directed (· ⊇ ·) (box h) :=
      fun B C => ⟨B ⊓ C, box_mono h _ _ inf_le_left, box_mono h _ _ inf_le_right⟩
    obtain ⟨B, hb⟩ := hc.elim_directed_family_closed (box h)
      (fun C => (isCompact_box h C).isClosed) hs hd
    refine ⟨B ⊓ 0, inf_le_right, fun x hx => ho ?_⟩
    by_contra hn
    exact Set.disjoint_left.mp hb ⟨box_mono h _ _ inf_le_right hx, hn⟩
      (box_mono h _ _ inf_le_left hx)
  · rintro ⟨B, _, hb⟩
    exact Filter.mem_of_superset
      ((isOpen_box h B).mem_nhds ((all_boxes_iff h 0).mpr rfl B)) hb

/-- The element supported at the chosen place. -/
def atPlace (z : v.localField) : FunctionFieldAdeleRing k F := by
  classical
  exact RestrictedProduct.single (fun w : GlobalFunctionFieldPlace k F => w.localIntegers) v z

omit [Algebra (RatFunc k) F] in
theorem atPlace_same (z : v.localField) : atPlace v z v = z := by
  classical
  exact RestrictedProduct.single_eq_same _ _ _

omit [Algebra (RatFunc k) F] in
theorem atPlace_of_ne (z : v.localField) {w : GlobalFunctionFieldPlace k F} (hw : w ≠ v) :
    atPlace v z w = 0 := by
  classical
  exact RestrictedProduct.single_eq_of_ne _ _ hw

/-- Strong approximation at all places except v in the full adele topology. -/
theorem dense_principal_add_local :
    DenseRange (fun t : F × v.localField => diagonalEmbedding h t.1 + atPlace v t.2) := by
  intro x
  rw [mem_closure_iff]
  intro O ho hx
  have h0 : (fun z => x - z) ⁻¹' O ∈ 𝓝 (0 : FunctionFieldAdeleRing k F) := by
    refine (ho.preimage (continuous_const.sub continuous_id)).mem_nhds ?_
    change x - 0 ∈ O
    rwa [sub_zero]
  obtain ⟨B, _, hb⟩ := (box_nhds_iff h _).mp h0
  obtain ⟨y, hy⟩ := strong_approximation h B v x
  let b := x v - algebraMap F v.localField y
  let z := diagonalEmbedding h y + atPlace v b
  have hdiff : x - z ∈ box h B := by
    intro w
    change (lift h B).val w * (x w -
      (algebraMap F w.localField y + atPlace v b w)) ∈ w.localIntegers
    by_cases hw : w = v
    · subst w
      rw [atPlace_same]
      unfold b
      rw [add_sub_cancel, sub_self, mul_zero]
      exact v.localIntegers.zero_mem
    · rw [atPlace_of_ne v b hw, add_zero]
      exact hy w hw
  have ho' : x - (x - z) ∈ O := hb hdiff
  rw [sub_sub_cancel] at ho'
  exact ⟨z, ho', (y, b), rfl⟩

/-- The image of just one local field is dense in the compact quotient. -/
theorem dense_local_quotient :
    DenseRange (fun z : v.localField =>
      QuotientAddGroup.mk (s := principalAdeles h) (atPlace v z)) := by
  let q := QuotientAddGroup.mk (s := principalAdeles h)
  have hq : DenseRange q := QuotientAddGroup.mk_surjective.denseRange
  have hd := hq.comp (dense_principal_add_local h v) QuotientAddGroup.continuous_mk
  intro x
  refine closure_mono ?_ (hd x)
  rintro _ ⟨⟨y, z⟩, rfl⟩
  refine ⟨z, ?_⟩
  change q _ = q (diagonalEmbedding h y + atPlace v z)
  exact Eq.symm (QuotientAddGroup.eq_iff_sub_mem.mpr (by
    rw [add_sub_cancel_right]
    exact ⟨y, rfl⟩))

section
omit [Algebra (RatFunc k) F]

/-- The restricted product over every place other than v. -/
abbrev AwayAdeleRing :=
  Πʳ w : {w : GlobalFunctionFieldPlace k F // w ≠ v}, [w.val.localField, w.val.localIntegers]

def restrictAway : FunctionFieldAdeleRing k F →+* AwayAdeleRing v where
  toFun x := ⟨fun w => x w.val, Subtype.val_injective.tendsto_cofinite.eventually x.2⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem restrictAway_apply (x : FunctionFieldAdeleRing k F)
    (w : {w : GlobalFunctionFieldPlace k F // w ≠ v}) : restrictAway v x w = x w.val := rfl

theorem restrictAway_continuous : Continuous (restrictAway v) := by
  exact RestrictedProduct.mapAlong_continuous
    (fun w : GlobalFunctionFieldPlace k F => w.localField)
    (fun w : {w : GlobalFunctionFieldPlace k F // w ≠ v} => w.val.localField)
    (A₁ := fun w => (w.localIntegers : Set w.localField))
    (A₂ := fun w => (w.val.localIntegers : Set w.val.localField))
    Subtype.val Subtype.val_injective.tendsto_cofinite (fun _ => id)
    (Filter.Eventually.of_forall fun _ _ hw => hw) (fun _ => continuous_id)

theorem restrictAway_surjective : Function.Surjective (restrictAway v) := by
  classical
  intro x
  let z : ∀ w : GlobalFunctionFieldPlace k F, w.localField :=
    fun w => if hw : w ≠ v then x ⟨w, hw⟩ else 0
  have hz : ∀ᶠ w in Filter.cofinite, z w ∈ w.localIntegers := by
    apply Filter.eventually_cofinite.mpr
    apply (((Filter.eventually_cofinite.mp x.2).image Subtype.val).insert v).subset
    intro w hw
    by_cases he : w = v
    · subst w
      exact Set.mem_insert v _
    · apply Set.mem_insert_of_mem
      refine ⟨⟨w, he⟩, ?_, rfl⟩
      change x ⟨w, he⟩ ∉ w.localIntegers
      change z w ∉ w.localIntegers at hw
      simpa only [z, dite_eq_left he] using hw
  refine ⟨⟨z, hz⟩, ?_⟩
  apply RestrictedProduct.ext
  intro w
  change z w.val = x w
  simp only [z, dite_eq_left w.property]

theorem restrictAway_atPlace (z : v.localField) : restrictAway v (atPlace v z) = 0 :=
  RestrictedProduct.ext _ _ fun w => atPlace_of_ne v z w.property

end

/-- Density in the restricted product topology, without a residue-degree assumption at v. -/
theorem dense_away :
    DenseRange (fun y : F => restrictAway v (diagonalEmbedding h y)) := by
  have hd := (restrictAway_surjective v).denseRange.comp (dense_principal_add_local h v)
    (restrictAway_continuous v)
  intro x
  refine closure_mono ?_ (hd x)
  rintro _ ⟨⟨y, z⟩, rfl⟩
  refine ⟨y, ?_⟩
  change _ = restrictAway v (diagonalEmbedding h y + atPlace v z)
  rw [map_add, restrictAway_atPlace, add_zero]
end Liuxiv.FunctionFieldAdeleCocompact
end
