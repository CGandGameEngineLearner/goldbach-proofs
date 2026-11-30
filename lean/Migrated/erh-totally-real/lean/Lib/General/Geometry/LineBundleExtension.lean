import Lib.General.Geometry.RationalUnits

/-!
# Extension of line bundles to a scheme with factorial local rings

Let `X` be an integral, quasi-compact, locally Noetherian scheme whose local rings are factorial,
and let `j : Y ⟶ X` be a pre-immersion with integral source whose image is stable under
generalisation (for example the generic fibre of `X` over a Dedekind scheme, or an open
subscheme). Then every line bundle on `Y` is the pull-back of a line bundle on `X`.

## Main results

* `New.LineBundle.exists_picClass_pull_eq`: the extension, for line bundles given by transition
  functions on points.
* `New.Pic.pull_surjective_of_generalizing`: the pull-back of Picard groups along `j` is surjective.

## Relation to the literature

Known: on a Noetherian integral scheme with factorial local rings, the closure of a Cartier divisor
of a dense open is Cartier, so restriction of Picard groups is surjective (EGA IV 21.6; Hartshorne,
*Algebraic Geometry*, II.6). The argument is that of the main development of this project
(`GlobalTheory.exists_lineBundle_extension_of_generalizing`), rewritten for line bundles with
transition functions on points; it uses Mathlib and `Lib.General.Geometry.RationalUnits` only.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace New.RationalUnits

/-- The pull-back of a unit section along a morphism. -/
def pullU {X Y : Scheme.{0}} (f : Y ⟶ X) (U : X.Opens) : Γ(X, U)ˣ →* Γ(Y, f ⁻¹ᵁ U)ˣ :=
  Units.map (f.app U).hom

theorem exists_specializes_of_mem_closure {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    [QuasiSober X] {O F : Set X} (hO : IsOpen O) (hF : IsClosed F) {y : X}
    (hy : y ∈ closure (O ∩ F)) : ∃ z ∈ O ∩ F, z ⤳ y := by
  obtain ⟨S, hS, hc, hi, hU⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hF
  have h1 : O ∩ F ⊆ ⋃ s ∈ {s ∈ S | (s ∩ O).Nonempty}, s := by
    rintro x ⟨hxO, hxF⟩
    rw [hU] at hxF
    obtain ⟨s, hs, hx⟩ := hxF
    exact Set.mem_biUnion (show s ∈ {s ∈ S | (s ∩ O).Nonempty} from ⟨hs, x, hx, hxO⟩) hx
  have h2 : IsClosed (⋃ s ∈ {s ∈ S | (s ∩ O).Nonempty}, s) :=
    (hS.subset (Set.sep_subset _ _)).isClosed_biUnion fun s hs => hc s hs.1
  obtain ⟨s, ⟨hs, hsO⟩, hys⟩ := Set.mem_iUnion₂.1 (closure_minimal h1 h2 hy)
  obtain ⟨z, hz⟩ := QuasiSober.sober (hi s hs) (hc s hs)
  refine ⟨z, ⟨(hz.mem_open_set_iff hO).2 hsO, ?_⟩, hz.specializes hys⟩
  rw [hU]
  exact ⟨s, hs, hz.mem⟩

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]


variable (j : Y ⟶ X) (hη : j (genericPoint Y) ⤳ genericPoint X)

def fieldMap : X.functionField →+* Y.functionField :=
  (X.presheaf.stalkSpecializes hη ≫ j.stalkMap (genericPoint Y)).hom

theorem fieldMap_germ {U : X.Opens} (h : genericPoint X ∈ U) (h' : genericPoint Y ∈ j ⁻¹ᵁ U)
    (s : Γ(X, U)) :
    fieldMap j hη (X.presheaf.germ U _ h s) = Y.presheaf.germ (j ⁻¹ᵁ U) _ h' (j.app U s) := by
  change j.stalkMap _ (X.presheaf.stalkSpecializes hη (X.presheaf.germ U _ h s)) = _
  rw [TopCat.Presheaf.germ_stalkSpecializes_apply]
  exact Scheme.Hom.germ_stalkMap_apply j U _ _ s

theorem exists_fieldMap_eq [IsPreimmersion j] {y : Y} {u : Y.functionField}
    (hu : u ∈ localSubring y) : ∃ t ∈ localSubring (j y), fieldMap j hη t = u := by
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, rfl⟩ := j.stalkMap_surjective y a
  obtain ⟨U, hx, s, rfl⟩ := X.presheaf.exists_germ_eq b
  refine ⟨_, germ_mem hx (genericPoint_mem hx) s, ?_⟩
  have hy : y ∈ j ⁻¹ᵁ U := hx
  rw [fieldMap_germ j hη _ (genericPoint_mem hy), ← algebraMap_germ hy]
  exact congrArg _ (Scheme.Hom.germ_stalkMap_apply j U _ _ s).symm

theorem fieldMap_surjective [IsPreimmersion j] : Function.Surjective (fieldMap j hη) := by
  intro u
  obtain ⟨U, hx, s, rfl⟩ := Y.presheaf.exists_germ_eq (x := genericPoint Y) u
  obtain ⟨t, -, ht⟩ := exists_fieldMap_eq j hη (germ_mem hx hx s)
  exact ⟨t, ht⟩

theorem fieldMap_mem_iff [IsPreimmersion j] {y : Y} {t : X.functionField} :
    fieldMap j hη t ∈ localSubring y ↔ t ∈ localSubring (j y) := by
  constructor
  · intro h
    obtain ⟨t', ht', e⟩ := exists_fieldMap_eq j hη h
    rwa [← (fieldMap j hη).injective e]
  · intro h
    obtain ⟨U, hx, s, rfl⟩ := exists_section_of_mem h
    have hy : y ∈ j ⁻¹ᵁ U := hx
    rw [fieldMap_germ j hη _ (genericPoint_mem hy)]
    exact germ_mem hy _ _

def unitMap : X.functionFieldˣ →* Y.functionFieldˣ := Units.map (fieldMap j hη).toMonoidHom

theorem unitMap_mem_iff [IsPreimmersion j] {y : Y} {t : X.functionFieldˣ} :
    unitMap j hη t ∈ localUnits y ↔ t ∈ localUnits (j y) := by
  rw [mem_localUnits, mem_localUnits, ← fieldMap_mem_iff j hη, ← fieldMap_mem_iff j hη, map_inv₀]
  rfl

theorem unitMap_surjective [IsPreimmersion j] : Function.Surjective (unitMap j hη) := by
  intro u
  obtain ⟨t, ht⟩ := fieldMap_surjective j hη u
  have h0 : t ≠ 0 := by
    rintro rfl
    exact u.ne_zero (ht.symm.trans (map_zero _))
  exact ⟨Units.mk0 t h0, Units.ext ht⟩

theorem unitVal_pullU {U : X.Opens} (h' : genericPoint Y ∈ j ⁻¹ᵁ U) (a : Γ(X, U)ˣ) :
    unitVal (j ⁻¹ᵁ U) (pullU j U a) = unitMap j hη (unitVal U a) := by
  have h : genericPoint X ∈ U := genericPoint_mem (x := j (genericPoint Y)) h'
  apply Units.ext
  rw [val_unitVal h']
  change _ = fieldMap j hη (unitVal U a).val
  rw [val_unitVal h, fieldMap_germ j hη h h']
  rfl

omit [IsIntegral Y] in
theorem isOpen_localUnits (t : X.functionFieldˣ) : IsOpen {x : X | t ∈ localUnits x} := by
  rw [isOpen_iff_eventually]
  intro x hx
  have := mem_localUnits.1 hx
  filter_upwards [eventually_mem this.1, eventually_mem this.2] with y h1 h2
  exact mem_localUnits.2 ⟨h1, h2⟩


end New.RationalUnits

namespace New

open PointFn RationalUnits

variable {X Y : Scheme.{0}}

/-! ### Unit sections at points -/

namespace PointFn

variable {U V : X.Opens} {R : CommRingCat.{0}} {t : Spec R ⟶ X}

/-- Two sections over `U` with the same value at every point landing in `U` are equal. -/
lemma section_ext_of_points {s s' : Γ(X, U)}
    (h : ∀ (A : CommRingCat.{0}) (x : Spec A ⟶ X), LandsIn x U →
      ofSection s A x = ofSection s' A x) : s = s' := by
  refine TopCat.Presheaf.section_ext X.sheaf U s s' fun x hx ↦ ?_
  exact (ofSection_fromSpecStalk hx s).symm.trans
    ((h _ _ (landsIn_fromSpecStalk hx)).trans (ofSection_fromSpecStalk hx s'))

/-- The value of a unit section over `U` at a point `t` landing in `U`, as a unit. -/
def unitAt (t : Spec R ⟶ X) (h : LandsIn t U) : Γ(X, U)ˣ →* Rˣ :=
  Units.map (evalSection t h).hom

lemma coe_unitAt (h : LandsIn t U) (u : Γ(X, U)ˣ) :
    (unitAt t h u : R) = ofSection (u : Γ(X, U)) R t :=
  (ofSection_eq h _).symm

/-- The value of the restriction of a unit is the value of the unit. -/
lemma unitAt_res (hVU : V ≤ U) (h : LandsIn t V) (u : Γ(X, U)ˣ) :
    unitAt t h (res hVU u) = unitAt t (h.mono hVU) u := by
  ext
  rw [coe_unitAt, coe_unitAt]
  exact ofSection_map _ (homOfLE hVU).op h

/-- The value at `t` of the pull-back of a unit along `f` is the value of the unit at `t ≫ f`. -/
lemma unitAt_pullU (f : Y ⟶ X) {t : Spec R ⟶ Y} (h : LandsIn t (f ⁻¹ᵁ U)) (u : Γ(X, U)ˣ) :
    unitAt t h (pullU f U u) = unitAt (t ≫ f) (landsIn_preimage.1 h) u := by
  ext
  rw [coe_unitAt, coe_unitAt]
  have h_app := ofSection_appLE f (le_refl (f ⁻¹ᵁ U)) (u : Γ(X, U)) h
  rwa [← Scheme.Hom.app_eq_appLE] at h_app

/-- Two units over `U` with the same value at every point landing in `U` are equal. -/
lemma unit_ext_of_points {u v : Γ(X, U)ˣ}
    (h : ∀ (A : CommRingCat.{0}) (t : Spec A ⟶ X) (ht : LandsIn t U),
      unitAt t ht u = unitAt t ht v) : u = v := by
  refine Units.ext (section_ext_of_points fun A t ht ↦ ?_)
  rw [← coe_unitAt ht, ← coe_unitAt ht, h A t ht]

end PointFn

namespace LineBundle

variable {κ : Type}

/-- The transition function `g_ik` of a line bundle is the function of a unit over
`U_i ⊓ U_k`. -/
lemma exists_unit_transition (L : LineBundle Y κ) (i k : κ) :
    ∃ u : Γ(Y, L.opens i ⊓ L.opens k)ˣ, ∀ (A : CommRingCat.{0}) (t : Spec A ⟶ Y),
      LandsIn t (L.opens i ⊓ L.opens k) →
        ofSection (u : Γ(Y, L.opens i ⊓ L.opens k)) A t = L.transition i k A t := by
  obtain ⟨s, hs⟩ := (L.regular i k).exists_ofSection
  obtain ⟨s', hs'⟩ := ((L.regular k i).mono (le_of_eq (inf_comm _ _))).exists_ofSection
  have h_mul : s * s' = 1 := by
    refine section_ext_of_points fun A t ht ↦ ?_
    obtain ⟨hi, hk⟩ := landsIn_inf.1 ht
    rw [map_mul, Pi.mul_apply, Pi.mul_apply, hs A t ht, hs' A t ht,
      L.transition_trans i k i A t hi hk hi, L.transition_self i A t hi, ofSection_eq ht, map_one]
  exact ⟨⟨s, s', h_mul, by rw [mul_comm, h_mul]⟩, hs⟩

/-- **Extension of line bundles.** Let `X` be an integral, quasi-compact, locally Noetherian scheme
with factorial local rings and `j : Y ⟶ X` a pre-immersion with integral source whose image is
stable under generalisation. Every line bundle on `Y` is, up to isomorphism, the pull-back of a
line bundle on `X`. -/
theorem exists_picClass_pull_eq [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X]
    [CompactSpace X] (j : Y ⟶ X) [IsPreimmersion j] (hj : GeneralizingMap j)
    (hX : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) (L : LineBundle Y κ) :
    ∃ (ι : Type) (L' : LineBundle X ι), (L'.pull j).picClass = L.picClass := by
  classical
  have : IsNoetherian X := {}
  have hη : j (genericPoint Y) ⤳ genericPoint X := by
    obtain ⟨y, -, hy⟩ := hj (genericPoint_specializes (j (genericPoint Y)))
    rw [← hy]
    exact (genericPoint_specializes y).map j.continuous
  have : NoetherianSpace Y := j.isEmbedding.isInducing.noetherianSpace
  -- the transition units of `L` and their cocycle relation
  choose g hg using fun i k ↦ L.exists_unit_transition i k
  have hg_val (i k : κ) {A : CommRingCat.{0}} {t : Spec A ⟶ Y}
      (ht : LandsIn t (L.opens i ⊓ L.opens k)) :
      ((unitAt t ht (g i k) : Aˣ) : A) = L.transition i k A t :=
    (coe_unitAt ht _).trans (hg i k A t ht)
  have h_cocycle (i k l : κ) :
      res (inf_le_left : L.opens i ⊓ L.opens k ⊓ L.opens l ≤ L.opens i ⊓ L.opens k) (g i k) *
        res (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
          L.opens i ⊓ L.opens k ⊓ L.opens l ≤ L.opens k ⊓ L.opens l) (g k l) =
        res (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
          L.opens i ⊓ L.opens k ⊓ L.opens l ≤ L.opens i ⊓ L.opens l) (g i l) := by
    refine unit_ext_of_points fun A t ht ↦ Units.ext ?_
    obtain ⟨hik, hl⟩ := landsIn_inf.1 ht
    obtain ⟨hi, hk⟩ := landsIn_inf.1 hik
    rw [map_mul, unitAt_res, unitAt_res, unitAt_res, Units.val_mul, hg_val, hg_val, hg_val,
      L.transition_trans i k l A t hi hk hl]
  -- rational equations of `L`, and lifts of them to rational functions on `X`
  obtain ⟨f', hf'⟩ : ∃ f : κ → Y.functionFieldˣ, ∀ i k, genericPoint Y ∈ L.opens i →
      genericPoint Y ∈ L.opens k → unitVal _ (g i k) = f i / f k := by
    by_cases h : ∃ i₀, genericPoint Y ∈ L.opens i₀
    · obtain ⟨i₀, h₀⟩ := h
      refine ⟨fun i ↦ unitVal _ (g i i₀), fun i k hi hk ↦ ?_⟩
      have hη' : genericPoint Y ∈ L.opens i ⊓ L.opens k ⊓ L.opens i₀ := ⟨⟨hi, hk⟩, h₀⟩
      have e := congrArg (unitVal _) (h_cocycle i k i₀)
      rw [map_mul, unitVal_res _ hη', unitVal_res _ hη', unitVal_res _ hη'] at e
      exact eq_div_iff_mul_eq'.2 e
    · exact ⟨1, fun i _ hi ↦ (h ⟨i, hi⟩).elim⟩
  choose f hf using fun i ↦ unitMap_surjective j hη (f' i)
  have hfu : ∀ i k y, y ∈ L.opens i → y ∈ L.opens k → f i / f k ∈ localUnits (j y) :=
    fun i k y hi hk ↦ by
      rw [← unitMap_mem_iff j hη, map_div, hf, hf,
        ← hf' i k (genericPoint_mem hi) (genericPoint_mem hk)]
      exact unitVal_mem (U := L.opens i ⊓ L.opens k) ⟨hi, hk⟩ _
  choose V hVo hV using fun i ↦ j.isEmbedding.isInducing.isOpen_iff.1 (L.opens i).isOpen
  have hV' : ∀ i y, j y ∈ V i ↔ y ∈ L.opens i := fun i y ↦ Set.ext_iff.1 (hV i) y
  obtain ⟨ι₀, hι₀⟩ := (NoetherianSpace.isCompact (Set.univ : Set Y)).elim_finite_subcover
    (fun i ↦ (L.opens i : Set Y)) (fun i ↦ (L.opens i).isOpen) (fun y _ ↦ by
      have : y ∈ ⨆ i, L.opens i := L.cover ▸ trivial
      exact Set.mem_iUnion.2 (Opens.mem_iSup.1 this))
  -- shrink the opens so that the equations are compatible on `X`
  let Z : ι₀ × ι₀ → Set X :=
    fun p ↦ (V p.1 ∩ V p.2) ∩ {x : X | f p.1 / f p.2 ∈ localUnits x}ᶜ
  let W : Set X := ⋂ p, (closure (Z p))ᶜ
  have hWo : IsOpen W := isOpen_iInter_of_finite fun p ↦ isClosed_closure.isOpen_compl
  have hW : ∀ y, j y ∈ W := fun y ↦ Set.mem_iInter.2 fun p hp ↦ by
    obtain ⟨z, hz, hzy⟩ := exists_specializes_of_mem_closure ((hVo _).inter (hVo _))
      (isOpen_localUnits _).isClosed_compl hp
    obtain ⟨y', -, rfl⟩ := hj hzy
    exact hz.2 (hfu _ _ y' ((hV' _ _).1 hz.1.1) ((hV' _ _).1 hz.1.2))
  obtain ⟨T, h₀, hT, hc⟩ := exists_compatible_cover hX
    (T₀ := Set.range fun i : ι₀ ↦ ((⟨V i ∩ W, (hVo i).inter hWo⟩ : X.Opens), f i)) (by
      rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ x hi hk
      by_contra h
      exact Set.mem_iInter.1 hi.2 (i, k) (subset_closure ⟨⟨hi.1, hk.1⟩, h⟩))
  -- the transition units of the extension
  choose g' hg' using fun p q : T ↦ exists_unit (U := p.1.1 ⊓ q.1.1) (t := p.1.2 / q.1.2)
    fun y hy ↦ hT _ p.2 _ q.2 y hy.1 hy.2
  have hg'_self (p : T) :
      res (le_inf le_rfl le_rfl : p.1.1 ≤ p.1.1 ⊓ p.1.1) (g' p p) = 1 :=
    unit_ext fun h ↦ by
      rw [unitVal_res _ h, map_one]
      exact (hg' p p ⟨h, h⟩).trans (div_self' _)
  have hg'_cocycle (p q r : T) :
      res (inf_le_left : p.1.1 ⊓ q.1.1 ⊓ r.1.1 ≤ p.1.1 ⊓ q.1.1) (g' p q) *
        res (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
          p.1.1 ⊓ q.1.1 ⊓ r.1.1 ≤ q.1.1 ⊓ r.1.1) (g' q r) =
        res (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
          p.1.1 ⊓ q.1.1 ⊓ r.1.1 ≤ p.1.1 ⊓ r.1.1) (g' p r) :=
    unit_ext fun h ↦ by
      rw [map_mul, unitVal_res _ h, unitVal_res _ h, unitVal_res _ h]
      exact (congrArg₂ (· * ·) (hg' p q h.1) (hg' q r ⟨h.1.2, h.2⟩)).trans
        ((div_mul_div_cancel _ _ _).trans (hg' p r ⟨h.1.1, h.2⟩).symm)
  let L' : LineBundle X T :=
    { opens := fun p ↦ p.1.1
      transition := fun p q ↦ ofSection (g' p q : Γ(X, p.1.1 ⊓ q.1.1))
      cover := top_unique fun x _ ↦ by
        obtain ⟨p, hp, hx⟩ := hc x
        exact Opens.mem_iSup.2 ⟨⟨p, hp⟩, hx⟩
      regular := fun p q ↦ isRegularOn_ofSection _
      transition_self := fun p A t ht ↦ by
        have h : LandsIn t (p.1.1 ⊓ p.1.1) := landsIn_inf.2 ⟨ht, ht⟩
        have h1 := congrArg (fun u ↦ ((unitAt t ht u : A))) (hg'_self p)
        simp only [unitAt_res, map_one, Units.val_one] at h1
        rw [← coe_unitAt h]
        exact h1
      transition_trans := fun p q r A t hp hq hr ↦ by
        have h3 : LandsIn t (p.1.1 ⊓ q.1.1 ⊓ r.1.1) :=
          landsIn_inf.2 ⟨landsIn_inf.2 ⟨hp, hq⟩, hr⟩
        have h1 := congrArg (fun u ↦ ((unitAt t h3 u : A))) (hg'_cocycle p q r)
        simp only [map_mul, unitAt_res, Units.val_mul] at h1
        rw [← coe_unitAt (landsIn_inf.2 ⟨hp, hq⟩), ← coe_unitAt (landsIn_inf.2 ⟨hq, hr⟩),
          ← coe_unitAt (landsIn_inf.2 ⟨hp, hr⟩)]
        exact h1 }
  -- a frame of `L ⊗ (j^* L')⁻¹`
  choose s hs using fun a : κ × T ↦ exists_unit (U := L.opens a.1 ⊓ j ⁻¹ᵁ a.2.1.1)
    (t := f' a.1 / unitMap j hη a.2.1.2) fun y hy ↦ by
      obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (hι₀ (Set.mem_univ y))
      rw [← hf, ← map_div, unitMap_mem_iff]
      have := mul_mem (hfu a.1 i y hy.1 hyi) (hT _ (h₀ ⟨⟨i, hi⟩, rfl⟩) _ a.2.2 (j y)
        ⟨(hV' _ _).2 hyi, hW y⟩ hy.2)
      rwa [div_mul_div_cancel] at this
  have h_frame (a b : κ × T) :
      res (inf_le_left : (L.opens a.1 ⊓ j ⁻¹ᵁ a.2.1.1) ⊓ (L.opens b.1 ⊓ j ⁻¹ᵁ b.2.1.1) ≤
          L.opens a.1 ⊓ j ⁻¹ᵁ a.2.1.1) (s a) =
        res (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left) :
          (L.opens a.1 ⊓ j ⁻¹ᵁ a.2.1.1) ⊓ (L.opens b.1 ⊓ j ⁻¹ᵁ b.2.1.1) ≤
            L.opens a.1 ⊓ L.opens b.1) (g a.1 b.1) *
        res (le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right) :
          (L.opens a.1 ⊓ j ⁻¹ᵁ a.2.1.1) ⊓ (L.opens b.1 ⊓ j ⁻¹ᵁ b.2.1.1) ≤
            j ⁻¹ᵁ (b.2.1.1 ⊓ a.2.1.1)) (pullU j _ (g' b.2 a.2)) *
        res (inf_le_right : (L.opens a.1 ⊓ j ⁻¹ᵁ a.2.1.1) ⊓ (L.opens b.1 ⊓ j ⁻¹ᵁ b.2.1.1) ≤
          L.opens b.1 ⊓ j ⁻¹ᵁ b.2.1.1) (s b) :=
    unit_ext fun h ↦ by
      have ha := h.1
      have hb := h.2
      have hba : genericPoint Y ∈ j ⁻¹ᵁ (b.2.1.1 ⊓ a.2.1.1) := ⟨hb.2, ha.2⟩
      have e1 := unitVal_res (inf_le_left : (L.opens a.1 ⊓ j ⁻¹ᵁ a.2.1.1) ⊓
        (L.opens b.1 ⊓ j ⁻¹ᵁ b.2.1.1) ≤ L.opens a.1 ⊓ j ⁻¹ᵁ a.2.1.1) h (s a)
      have e2 := unitVal_res (le_inf (inf_le_left.trans inf_le_left)
        (inf_le_right.trans inf_le_left) : (L.opens a.1 ⊓ j ⁻¹ᵁ a.2.1.1) ⊓
          (L.opens b.1 ⊓ j ⁻¹ᵁ b.2.1.1) ≤ L.opens a.1 ⊓ L.opens b.1) h (g a.1 b.1)
      have e3 := unitVal_res (le_inf (inf_le_right.trans inf_le_right)
        (inf_le_left.trans inf_le_right) : (L.opens a.1 ⊓ j ⁻¹ᵁ a.2.1.1) ⊓
          (L.opens b.1 ⊓ j ⁻¹ᵁ b.2.1.1) ≤ j ⁻¹ᵁ (b.2.1.1 ⊓ a.2.1.1)) h
        (pullU j _ (g' b.2 a.2))
      have e4 := unitVal_res (inf_le_right : (L.opens a.1 ⊓ j ⁻¹ᵁ a.2.1.1) ⊓
        (L.opens b.1 ⊓ j ⁻¹ᵁ b.2.1.1) ≤ L.opens b.1 ⊓ j ⁻¹ᵁ b.2.1.1) h (s b)
      have k1 : unitVal _ (g a.1 b.1) = f' a.1 / f' b.1 := hf' a.1 b.1 ha.1 hb.1
      have k2 : unitVal _ (pullU j _ (g' b.2 a.2)) =
          unitMap j hη b.2.1.2 / unitMap j hη a.2.1.2 := by
        rw [unitVal_pullU j hη hba,
          hg' b.2 a.2 (genericPoint_mem (x := j (genericPoint Y)) hba), map_div]
      refine e1.trans ((hs a ha).trans ?_)
      refine Eq.trans ?_ ((map_mul _ _ _).trans (congrArg₂ (· * ·) ((map_mul _ _ _).trans
        (congrArg₂ (· * ·) (e2.trans k1) (e3.trans k2))) (e4.trans (hs b hb)))).symm
      rw [mul_right_comm, div_mul_div_cancel, div_mul_div_cancel]
  refine ⟨T, L', (picClass_eq_iff.2 ⟨fun a ↦ ofSection (s a).val,
    ⟨fun a ↦ isRegularOn_ofSection _, fun a b A x ha hb ↦ ?_⟩, fun a A x ha ↦ ?_⟩).symm⟩
  · have hx : LandsIn x ((L.opens a.1 ⊓ j ⁻¹ᵁ a.2.1.1) ⊓ (L.opens b.1 ⊓ j ⁻¹ᵁ b.2.1.1)) :=
      landsIn_inf.2 ⟨ha, hb⟩
    have hL : LandsIn x (L.opens a.1 ⊓ L.opens b.1) :=
      landsIn_inf.2 ⟨(landsIn_inf.1 ha).1, (landsIn_inf.1 hb).1⟩
    have hj' : LandsIn x (j ⁻¹ᵁ (b.2.1.1 ⊓ a.2.1.1)) :=
      landsIn_preimage.2 (landsIn_inf.2 ⟨landsIn_preimage.1 (landsIn_inf.1 hb).2,
        landsIn_preimage.1 (landsIn_inf.1 ha).2⟩)
    have h : unitAt x hx _ = unitAt x hx _ := congrArg (unitAt x hx) (h_frame a b)
    have q1 := unitAt_res (inf_le_left : (L.opens a.1 ⊓ j ⁻¹ᵁ a.2.1.1) ⊓
      (L.opens b.1 ⊓ j ⁻¹ᵁ b.2.1.1) ≤ L.opens a.1 ⊓ j ⁻¹ᵁ a.2.1.1) hx (s a)
    have q2 := unitAt_res (le_inf (inf_le_left.trans inf_le_left)
      (inf_le_right.trans inf_le_left) : (L.opens a.1 ⊓ j ⁻¹ᵁ a.2.1.1) ⊓
        (L.opens b.1 ⊓ j ⁻¹ᵁ b.2.1.1) ≤ L.opens a.1 ⊓ L.opens b.1) hx (g a.1 b.1)
    have q3 := (unitAt_res (le_inf (inf_le_right.trans inf_le_right)
      (inf_le_left.trans inf_le_right) : (L.opens a.1 ⊓ j ⁻¹ᵁ a.2.1.1) ⊓
        (L.opens b.1 ⊓ j ⁻¹ᵁ b.2.1.1) ≤ j ⁻¹ᵁ (b.2.1.1 ⊓ a.2.1.1)) hx
      (pullU j _ (g' b.2 a.2))).trans (unitAt_pullU j hj' (g' b.2 a.2))
    have q4 := unitAt_res (inf_le_right : (L.opens a.1 ⊓ j ⁻¹ᵁ a.2.1.1) ⊓
      (L.opens b.1 ⊓ j ⁻¹ᵁ b.2.1.1) ≤ L.opens b.1 ⊓ j ⁻¹ᵁ b.2.1.1) hx (s b)
    have h' : unitAt x ha (s a) = unitAt x hL (g a.1 b.1) *
        unitAt (x ≫ j) (landsIn_preimage.1 hj') (g' b.2 a.2) * unitAt x hb (s b) :=
      q1.symm.trans (h.trans ((map_mul _ _ _).trans (congrArg₂ (· * ·)
        ((map_mul _ _ _).trans (congrArg₂ (· * ·) q2 q3)) q4)))
    have h'' := congrArg Units.val h'
    rw [Units.val_mul, Units.val_mul] at h''
    exact (coe_unitAt ha _).symm.trans (h''.trans (congrArg₂ (· * ·)
      (congrArg₂ (· * ·) (hg_val a.1 b.1 hL) (coe_unitAt _ _)) (coe_unitAt hb _)))
  · exact (congrArg IsUnit (coe_unitAt ha _)).mp (Units.isUnit _)

end LineBundle

/-- **Surjectivity of restriction of Picard groups.** For `X` integral, quasi-compact, locally
Noetherian with factorial local rings and `j : Y ⟶ X` a pre-immersion with integral source whose
image is stable under generalisation, the pull-back `Pic X → Pic Y` is surjective. -/
theorem Pic.pull_surjective_of_generalizing [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X]
    [CompactSpace X] (j : Y ⟶ X) [IsPreimmersion j] (hj : GeneralizingMap j)
    (hX : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) :
    Function.Surjective (Pic.pull j) := by
  intro c
  obtain ⟨κ, L, rfl⟩ := c.exists_picClass_eq
  obtain ⟨ι, L', h⟩ := L.exists_picClass_pull_eq j hj hX
  exact ⟨L'.picClass, h⟩

end New
