import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.AwayLocalThirteenFrob

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4: `q = 13` Moving Lemma & Gauss-Norm Evaluation Unit Lemma

Proves `exists_avoiding_form_eff_13`, `exists_moving_func_13`, and
`padicValRat_evalDiv_eq_zero_of_disjRed13` on top of `AwayLocalThirteenFrob`.
-/

namespace BdmtvSplitCartan13.Stage4

open BdmtvSplitCartan13.Stage2
open scoped Classical

/-! ## Section 2b: Helper Lemmas on `redPts13` and `evalDiv` -/

theorem redPts13_sub_subset (D E : Stage2.Div ℚ) :
    redPts13 (D - E) ⊆ redPts13 D ∪ redPts13 E := by
  rw [sub_eq_add_neg, ← redPts13_neg E]
  exact redPts13_add_subset D (-E)

theorem redPts13_divPosPart_subset (D : Stage2.Div ℚ) :
    redPts13 (divPosPart D) ⊆ redPts13 D := by
  intro q hq
  rw [redPts13_of_nonneg (divPosPart_nonneg D), Finset.mem_image] at hq
  rcases hq with ⟨v, hv, rfl⟩
  refine Finset.mem_image.mpr ⟨v, ?_, rfl⟩
  rw [map_add, Finsupp.mem_support_iff, Finsupp.add_apply]
  have hp := mapDiv_nonneg (Rat.castHom Qbar) (divPosPart_nonneg D) v
  have hn := mapDiv_nonneg (Rat.castHom Qbar) (divNegPart_nonneg D) v
  have hne := Finsupp.mem_support_iff.mp hv
  simp only [Finsupp.zero_apply] at hp hn; omega

theorem redPts13_divNegPart_subset (D : Stage2.Div ℚ) :
    redPts13 (divNegPart D) ⊆ redPts13 D := by
  intro q hq
  rw [redPts13_of_nonneg (divNegPart_nonneg D), Finset.mem_image] at hq
  rcases hq with ⟨v, hv, rfl⟩
  refine Finset.mem_image.mpr ⟨v, ?_, rfl⟩
  rw [map_add, Finsupp.mem_support_iff, Finsupp.add_apply]
  have hp := mapDiv_nonneg (Rat.castHom Qbar) (divPosPart_nonneg D) v
  have hn := mapDiv_nonneg (Rat.castHom Qbar) (divNegPart_nonneg D) v
  have hne := Finsupp.mem_support_iff.mp hv
  simp only [Finsupp.zero_apply] at hp hn; omega

private lemma ordAt_eq_zero_of_disj_13 {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {f : (QfFuncField F)ˣ} {E : Stage2.Div F}
    (hdisj : Disjoint (divFuncRaw f).support E.support) :
    ∀ v ∈ E.support, ordAt v f = 0 := fun v hv => by
  have hnot : v ∉ (divFuncRaw f).support := Finset.disjoint_right.mp hdisj hv
  simpa [divFuncRaw_apply] using Finsupp.notMem_support_iff.mp hnot

private lemma zpow_sum_field_13 {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {c : F} (hc : c ≠ 0) (f : ι → ℤ) :
    c ^ (∑ i ∈ s, f i) = ∏ i ∈ s, c ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hc, ih]

private lemma evalDiv_const_unit_13 {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (c : Fˣ) (E : Stage2.Div F) :
    evalDiv (Units.map (algebraMap F (QfFuncField F)).toMonoidHom c) E = c.1 ^ degDiv E := by
  have hnr : ∀ v : Place F, normRes v (algebraMap F (QfFuncField F) c.1) = c.1 ^ placeDeg v := fun v => by
    cases v with
    | inl w =>
      have hres : resAtFin w (algebraMap F (QfFuncField F) c.1) = algebraMap F (QfAffRing F ⧸ w.asIdeal) c.1 := by
        have _ : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
        let _ : Field (QfAffRing F ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
        have h1 : algebraMap (QfAffRing F) (QfFuncField F) 1 * algebraMap F (QfFuncField F) c.1 =
            algebraMap (QfAffRing F) (QfFuncField F) (algebraMap F (QfAffRing F) c.1) := by
          rw [map_one, one_mul, IsScalarTower.algebraMap_apply F (QfAffRing F) (QfFuncField F)]
        have hnot : (1 : QfAffRing F) ∉ w.asIdeal := fun h => w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
        rw [resAtFin_eq_of_mul w hnot h1, map_one, inv_one, mul_one]; rfl
      change Algebra.norm F (resAtFin w (algebraMap F (QfFuncField F) c.1)) = c.1 ^ placeDeg (Place.fin w)
      rw [hres, Algebra.norm_algebraMap]
      rfl
    | inr p =>
      change (infEmb F p (algebraMap F (QfFuncField F) c.1)).coeff 0 = c.1 ^ placeDeg (Place.inf p)
      rw [infEmb_algebraMap_F, HahnSeries.C_apply, HahnSeries.coeff_single_same]
      cases p <;> simp [placeDeg]
  unfold evalDiv
  rw [degDiv_apply, zpow_sum_field_13 _ c.ne_zero]
  refine Finset.prod_congr rfl fun v _ => ?_
  change (normRes v (algebraMap F (QfFuncField F) c.1)) ^ E v = _
  rw [hnr v, ← zpow_natCast, ← zpow_mul]

private lemma evalDiv_const_map_13 {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (φ : F →+* QfFuncField F) (hφ : φ = algebraMap F (QfFuncField F))
    (c : Fˣ) (E : Stage2.Div F) :
    evalDiv (Units.map φ.toMonoidHom c) E = c.1 ^ degDiv E := by
  subst hφ
  exact evalDiv_const_unit_13 c E

private lemma evalDiv_const_unit_rat_13 (c : ℚˣ) (E : Stage2.Div ℚ) :
    evalDiv (Units.map (algebraMap ℚ (QfFuncField ℚ)).toMonoidHom c) E = c.1 ^ degDiv E :=
  evalDiv_const_map_13 (algebraMap ℚ (QfFuncField ℚ)) (Subsingleton.elim _ _) c E

private lemma normRes_ptPlace_zero (P : QfPoint Qbar) : normRes (ptPlace P) 0 = 0 := by
  induction P using Quotient.inductionOn with
  | h t =>
    let A0 : V 0 Qbar := 0
    let B0 : V 0 Qbar := monToV 0 0 0 0
    have hBne : evalV 0 B0 t.x t.y t.z ≠ 0 := by
      have h1 := evalV_monToV (R := Qbar) (d := 0) (a := 0) (b := 0) (c := 0) rfl t.x t.y t.z t.hQ
      change evalV 0 (monToV 0 0 0 0) t.x t.y t.z ≠ 0
      rw [h1]; norm_num
    have hnr := normRes_ptPlace_divHomRatio A0 B0 t.hne t.hQ hBne
    change normRes (ptPlace (mkPt t.x t.y t.z t.hne t.hQ)) 0 = 0
    have h0 : (toFuncField 0 A0 : QfFuncField Qbar) / toFuncField 0 B0 = 0 := by
      simp [A0]
    rw [← h0, hnr, show evalV 0 A0 t.x t.y t.z = 0 by simp [A0, evalV], zero_div]

private lemma powV_ne_zero_k13 (n : ℕ) {L : V 1 k13} (hL : L ≠ 0) : powV n L ≠ 0 := by
  induction n with
  | zero =>
    intro h0
    have h1 := evalV_powV 0 L (x := (1 : k13)) (y := 0) (z := 0) (by unfold qfPoly; ring)
    rw [h0] at h1; simp [evalV] at h1
  | succ k ih =>
    simp only [powV]
    intro h0
    apply mulV_ne_zero_k13 hL ih
    have h1 : ∀ {d1 d2 : ℕ} (h : d1 = d2) (v : V d1 k13), castV h v = 0 → v = 0 := by
      intro d1 d2 h v hv; subst h; exact hv
    exact h1 (Nat.add_comm 1 k) _ h0

private lemma transport_local_form {n1 n2 : ℕ} (heq : n1 = n2) (A : V n1 O13)
    (hAK : mapV n1 O13.subtype A ≠ 0) (hAbar : mapV n1 ψ13 A ≠ 0) :
    ∃ (hK2 : mapV n2 O13.subtype (heq ▸ A) ≠ 0),
      mapV n2 ψ13 (heq ▸ A) ≠ 0 ∧
      divHom n2 (mapV n2 O13.subtype (heq ▸ A)) hK2 = divHom n1 (mapV n1 O13.subtype A) hAK ∧
      (∀ Q, evalVZero (mapV n2 ψ13 (heq ▸ A)) Q ↔ evalVZero (mapV n1 ψ13 A) Q) := by
  subst heq; exact ⟨hAK, hAbar, rfl, fun _ => Iff.rfl⟩

private lemma frob13_orbit_return (S : Finset (QfPoint k13))
    (hS_frob : ∀ Q ∈ S, mapPt (frobenius k13 13) Q ∈ S)
    {R0 Q : QfPoint k13} (hR0 : R0 ∈ S) {m0 : ℕ}
    (hm0 : (mapPt (frobenius k13 13))^[m0] R0 = Q) :
    ∃ n : ℕ, (mapPt (frobenius k13 13))^[n] Q = R0 := by
  let f := mapPt (frobenius k13 13)
  have hmem_S : ∀ n : ℕ, f^[n] R0 ∈ S := fun n => by
    induction n with
    | zero => exact hR0
    | succ n ih => rw [Function.iterate_succ_apply']; exact hS_frob _ ih
  have hnot_inj : ¬ Set.InjOn (fun n : ℕ => f^[n] R0) (Finset.range (S.card + 1) : Set ℕ) := by
    intro hinj
    have hcard := Finset.card_image_of_injOn hinj
    have hle := Finset.card_le_card (show (Finset.range (S.card + 1)).image (fun n => f^[n] R0) ⊆ S by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩; exact hmem_S n)
    rw [hcard, Finset.card_range] at hle; omega
  simp only [Set.InjOn, Finset.mem_coe, Finset.mem_range, not_forall, exists_prop] at hnot_inj
  rcases hnot_inj with ⟨a, _, b, _, hab, hne⟩
  have hf_inj : Function.Injective f := by
    intro P1 P2 h12
    induction P1 using Quotient.inductionOn with
    | h t1 =>
      induction P2 using Quotient.inductionOn with
      | h t2 =>
        rcases mkPt_eq_iff.mp h12 with ⟨u, _, hx, hy, hz⟩
        have hfr : ∀ x1 x2 : k13, x1 ^ 13 = x2 ^ 13 → x1 = x2 :=
          fun x1 x2 h => (frobenius k13 13).injective h
        have hxy : t1.x * t2.y = t1.y * t2.x := hfr _ _ (by
          have hx' : t1.x ^ 13 = u * t2.x ^ 13 := hx
          have hy' : t1.y ^ 13 = u * t2.y ^ 13 := hy
          simp only [mul_pow]; rw [hx', hy']; ring)
        have hxz : t1.x * t2.z = t1.z * t2.x := hfr _ _ (by
          have hx' : t1.x ^ 13 = u * t2.x ^ 13 := hx
          have hz' : t1.z ^ 13 = u * t2.z ^ 13 := hz
          simp only [mul_pow]; rw [hx', hz']; ring)
        have hyz : t1.y * t2.z = t1.z * t2.y := hfr _ _ (by
          have hy' : t1.y ^ 13 = u * t2.y ^ 13 := hy
          have hz' : t1.z ^ 13 = u * t2.z ^ 13 := hz
          simp only [mul_pow]; rw [hy', hz']; ring)
        apply mkPt_eq_iff.mpr
        rcases t2.hne with h2x | h2y | h2z
        · have h1x : t1.x ≠ 0 := fun h0 => by
            rw [h0, zero_mul] at hxy hxz
            have h1y : t1.y = 0 := (mul_eq_zero.mp hxy.symm).resolve_right h2x
            have h1z : t1.z = 0 := (mul_eq_zero.mp hxz.symm).resolve_right h2x
            rcases t1.hne with h | h | h <;> contradiction
          exact ⟨t1.x * t2.x⁻¹, mul_ne_zero h1x (inv_ne_zero h2x), by field_simp [h2x],
            by field_simp [h2x]; linear_combination -hxy, by field_simp [h2x]; linear_combination -hxz⟩
        · have h1y : t1.y ≠ 0 := fun h0 => by
            rw [h0, zero_mul] at hxy hyz
            have h1x : t1.x = 0 := (mul_eq_zero.mp hxy).resolve_right h2y
            have h1z : t1.z = 0 := (mul_eq_zero.mp hyz.symm).resolve_right h2y
            rcases t1.hne with h | h | h <;> contradiction
          exact ⟨t1.y * t2.y⁻¹, mul_ne_zero h1y (inv_ne_zero h2y),
            by field_simp [h2y]; linear_combination hxy, by field_simp [h2y],
            by field_simp [h2y]; linear_combination -hyz⟩
        · have h1z : t1.z ≠ 0 := fun h0 => by
            rw [h0, zero_mul] at hxz hyz
            have h1x : t1.x = 0 := (mul_eq_zero.mp hxz).resolve_right h2z
            have h1y : t1.y = 0 := (mul_eq_zero.mp hyz).resolve_right h2z
            rcases t1.hne with h | h | h <;> contradiction
          exact ⟨t1.z * t2.z⁻¹, mul_ne_zero h1z (inv_ne_zero h2z),
            by field_simp [h2z]; linear_combination hxz, by field_simp [h2z]; linear_combination hyz,
            by field_simp [h2z]⟩
  have hper : ∃ k > 0, f^[k] R0 = R0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨b - a, by omega, hf_inj.iterate a (by
        rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact hab.symm)⟩
    · exact ⟨a - b, by omega, hf_inj.iterate b (by
        rw [← Function.iterate_add_apply, show b + (a - b) = a by omega]; exact hab)⟩
  rcases hper with ⟨k, hk, hfk⟩
  have hmul : ∀ t : ℕ, f^[t * k] R0 = R0 := fun t => by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hfk]
  refine ⟨(m0 + 1) * k - m0, ?_⟩
  rw [← hm0]
  change f^[((m0 + 1) * k - m0)] (f^[m0] R0) = R0
  rw [← Function.iterate_add_apply]
  have hle : m0 ≤ (m0 + 1) * k := by nlinarith
  rw [Nat.sub_add_cancel hle]; exact hmul (m0 + 1)

/-! ## Section 3: Local `O13` Reference Forms & Unified Avoiding-Form / Moving Theorem -/

private lemma homSpace_mapDiv_eq_span {d : ℕ} {X : Stage2.Div ℚ} (hX : 0 ≤ X)
    (hd : (degDiv X).toNat + 7 ≤ 4 * d) :
    Submodule.span Qbar (mapV d (Rat.castHom Qbar) '' (homSpace d X : Set (V d ℚ))) =
      homSpace d (mapDiv (Rat.castHom Qbar) X) := by
  let W : Submodule ℚ (V d ℚ) := homSpace d X
  let WQbar : Submodule Qbar (V d Qbar) :=
    Submodule.span Qbar (mapV d (Rat.castHom Qbar) '' (W : Set (V d ℚ)))
  have hle : WQbar ≤ homSpace d (mapDiv (Rat.castHom Qbar) X) := by
    rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    intro hvQ
    have hv_ne : v ≠ 0 := fun h0 => hvQ (by rw [h0, mapV_zero])
    have hdiv_eq : divHom d (mapV d (Rat.castHom Qbar) v) hvQ =
        mapDiv (Rat.castHom Qbar) (divHom d v hv_ne) :=
      (mapDiv_divHom (Rat.castHom Qbar) v hv_ne).symm
    rw [hdiv_eq]
    have hsub : 0 ≤ divHom d v hv_ne - X := sub_nonneg.mpr (hv hv_ne)
    have hnn := mapDiv_nonneg (Rat.castHom Qbar) hsub
    rw [map_sub] at hnn; exact sub_nonneg.mp hnn
  have hfin_eq : Module.finrank Qbar WQbar = Module.finrank Qbar (homSpace d (mapDiv (Rat.castHom Qbar) X)) := by
    have h1 : Module.finrank Qbar (homSpace d (mapDiv (Rat.castHom Qbar) X)) =
        4 * d - 2 - (degDiv X).toNat := by
      have hX_Qbar : 0 ≤ mapDiv (Rat.castHom Qbar) X := mapDiv_nonneg _ hX
      have hdeg_Qbar : degDiv (mapDiv (Rat.castHom Qbar) X) = degDiv X := by
        rw [mapDiv, degDiv_specDiv (R := ℚ) (Rat.castHom Qbar)]
      rw [finrank_homSpace_eq d hX_Qbar (by rw [hdeg_Qbar]; exact hd), hdeg_Qbar]
    have h2 : Module.finrank ℚ W = 4 * d - 2 - (degDiv X).toNat :=
      finrank_homSpace_eq d hX hd
    -- `Module.finrank Qbar WQbar = Module.finrank ℚ W` via linear independence of `ℚ`-basis mapped to `Qbar`!
    let b := Module.finBasis ℚ W
    let vQ : Fin (Module.finrank ℚ W) → V d Qbar := fun i => mapV d (Rat.castHom Qbar) (b i).1
    have hli : LinearIndependent Qbar vQ := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      -- Prove `c = 0` by evaluating on a `ℚ`-basis of `V d ℚ` (or by extending `b` to a basis of `V d ℚ`)!
      -- Even simpler: `vQ` is `ℚ`-linearly independent in `V d ℚ`, so its coordinate matrix has a nonzero minor!
      -- Use `LinearIndependent.map_baseChange` / dual functionals `φ_j : V d ℚ →ₗ[ℚ] ℚ`!
      have hdual : ∀ i0 : Fin (Module.finrank ℚ W),
          ∃ φ : V d ℚ →ₗ[ℚ] ℚ, ∀ j : Fin (Module.finrank ℚ W), φ (b j).1 = if j = i0 then 1 else 0 := by
        intro i0
        let fW : W →ₗ[ℚ] ℚ := b.coord i0
        obtain ⟨φ, hφ⟩ := fW.exists_extend
        refine ⟨φ, fun j => ?_⟩
        have h := LinearMap.congr_fun hφ (b j)
        simpa [fW, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm] using h
      intro i0
      obtain ⟨φ, hφ⟩ := hdual i0
      -- Extend `φ : V d ℚ →ₗ[ℚ] ℚ` to `φQ : V d Qbar →ₗ[Qbar] Qbar` via coordinates!
      let φQ : V d Qbar →ₗ[Qbar] Qbar :=
        ∑ m : ReducedMon d, (Rat.castHom Qbar (φ (Pi.single m 1))) • LinearMap.proj m
      have hφQ_map : ∀ u : V d ℚ, φQ (mapV d (Rat.castHom Qbar) u) = Rat.castHom Qbar (φ u) := by
        intro u
        have hu_sum : u = ∑ m : ReducedMon d, u m • Pi.single m (1 : ℚ) := by
          ext m; simp [Finset.sum_apply, Pi.single_apply]
        have h1 : φ u = ∑ m : ReducedMon d, u m * φ (Pi.single m 1) := by
          conv_lhs => rw [hu_sum]
          rw [map_sum]; exact Finset.sum_congr rfl fun m _ => by simp
        rw [h1, map_sum]
        simp only [φQ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
          smul_eq_mul, mapV, map_mul]
        exact Finset.sum_congr rfl fun m _ => mul_comm _ _
      have h0 := congrArg φQ hc
      rw [map_zero, map_sum] at h0
      simp only [LinearMap.map_smul, smul_eq_mul, vQ, hφQ_map, hφ] at h0
      simpa [mul_ite, mul_one, mul_zero] using h0
    have hspan : Submodule.span Qbar (Set.range vQ) = WQbar := by
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨(b i).1, (b i).2, rfl⟩
      · rw [Submodule.span_le]; rintro _ ⟨u, hu, rfl⟩
        have hrepr : (⟨u, hu⟩ : W) = ∑ i, b.repr ⟨u, hu⟩ i • b i := (b.sum_repr ⟨u, hu⟩).symm
        have hu_eq : u = ∑ i, b.repr ⟨u, hu⟩ i • (b i).1 := by
          have h1 := congrArg W.subtype hrepr
          simpa only [map_sum, LinearMap.map_smul, Submodule.coe_subtype] using h1
        rw [hu_eq, mapV_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [mapV_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have h3 : Module.finrank Qbar WQbar = Module.finrank ℚ W := by
      rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
    rw [h3, h2, h1]
  exact Submodule.eq_of_le_of_finrank_eq hle hfin_eq

/-- Building a local primitive `O13`-form `A ∈ V d O13` matching `mapDiv (Rat.castHom Qbar) X`
EXACTLY on the mod-13 disk of `Qbar_13` (for any effective `X : Stage2.Div ℚ` and
`Qbar_13 ∈ QfPoint k13` with `Qbar_13 ∈ redPts13 X → Qbar_13 ≠ S13_pt`). -/
private lemma exists_local_ref_form_O13 {X : Stage2.Div ℚ} (hX : 0 ≤ X)
    {d : ℕ} (hd : (degDiv X).toNat ≤ d) (Qbar_13 : QfPoint k13)
    (hQ_sm : Qbar_13 ∈ redPts13 X → Qbar_13 ≠ S13_pt) :
    ∃ (A : V d O13) (hAK : mapV d O13.subtype A ≠ 0),
      mapV d ψ13 A ≠ 0 ∧
      mapV d O13.subtype A ∈ homSpace d (mapDiv (Rat.castHom Qbar) X) ∧
      (∀ v : Place Qbar, redPt13 (ptOfPlaceQbar v) = Qbar_13 →
        divHom d (mapV d O13.subtype A) hAK v = mapDiv (Rat.castHom Qbar) X v) ∧
      (Qbar_13 ∉ redPts13 X → ¬ evalVZero (mapV d ψ13 A) Qbar_13) := by
  set XQ := mapDiv (Rat.castHom Qbar) X
  have hXQ_nn : 0 ≤ XQ := mapDiv_nonneg _ hX
  have hXQ_deg : degDiv XQ = degDiv X := by
    dsimp only [XQ]; rw [mapDiv, degDiv_specDiv (R := ℚ) (Rat.castHom Qbar)]
  -- Express `XQ` as a sum of `degDiv X` singletons by induction on `(degDiv XQ).toNat`.
  have hsum_deg : ∑ v ∈ XQ.support, (XQ v).toNat = (degDiv X).toNat := by
    have h1 : ((∑ v ∈ XQ.support, (XQ v).toNat : ℕ) : ℤ) = degDiv XQ := by
      rw [Nat.cast_sum, degDiv_apply]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hnn : 0 ≤ XQ v := hXQ_nn v
      have hpd : placeDeg v = 1 := by
        rw [← ptPlace_ptOfPlaceQbar v, placeDeg_ptPlace]
      rw [hpd, Nat.cast_one, one_mul, Int.toNat_of_nonneg hnn]
    rw [hXQ_deg] at h1
    have hnnX := degDiv_nonneg_of_nonneg hX
    omega
  -- For each `v ∈ XQ.support`, choose a line `L_v : V 1 O13` matching `v` on the `Qbar_13` disk!
  have hline_v : ∀ v ∈ XQ.support, ∃ (L : V 1 O13) (hLK : mapV 1 O13.subtype L ≠ 0),
      mapV 1 ψ13 L ≠ 0 ∧
      1 ≤ divHom 1 (mapV 1 O13.subtype L) hLK v ∧
      (redPt13 (ptOfPlaceQbar v) = Qbar_13 →
        divHom 1 (mapV 1 O13.subtype L) hLK v = 1 ∧
        ∀ w : Place Qbar, w ∈ (divHom 1 (mapV 1 O13.subtype L) hLK).support →
          redPt13 (ptOfPlaceQbar w) = Qbar_13 → w = v) ∧
      (redPt13 (ptOfPlaceQbar v) ≠ Qbar_13 → ¬ evalVZero (mapV 1 ψ13 L) Qbar_13) := by
    intro v hv
    by_cases hred : redPt13 (ptOfPlaceQbar v) = Qbar_13
    · have hQ_in : Qbar_13 ∈ redPts13 X := by
        rw [redPts13_of_nonneg hX, Finset.mem_image]; exact ⟨v, hv, hred⟩
      have hsm : redPt13 (ptOfPlaceQbar v) ≠ S13_pt := hred ▸ hQ_sm hQ_in
      obtain ⟨L, hLK, hL_bar, _, hmult1, huniq⟩ :=
        exists_transversal_linForm_O13 (ptOfPlaceQbar v) hsm ∅ (by simp)
      rw [ptPlace_ptOfPlaceQbar] at hmult1
      refine ⟨L, hLK, hL_bar, by omega, fun _ => ⟨hmult1, fun w hw hredw => ?_⟩, fun hne => absurd hred hne⟩
      have hPeq := huniq (ptOfPlaceQbar w) (by rwa [ptPlace_ptOfPlaceQbar]) (hredw.trans hred.symm)
      have h1 := congrArg ptPlace hPeq
      rwa [ptPlace_ptOfPlaceQbar, ptPlace_ptOfPlaceQbar] at h1
    · obtain ⟨L, hL_bar, hL_thru, hL_av⟩ :=
        exists_linForm_through_avoiding_O13 (ptOfPlaceQbar v) {Qbar_13} (by simpa using hred)
      have hLK : mapV 1 O13.subtype L ≠ 0 := fun h0 => hL_bar (by
        ext j; have := congrFun h0 j; change ψ13 (L j) = 0
        rw [show L j = 0 from Subtype.ext this, map_zero])
      have hpos : 0 < divHom 1 (mapV 1 O13.subtype L) hLK v := by
        rw [← ptPlace_ptOfPlaceQbar v]
        have hnn := divHom_nonneg 1 (mapV 1 O13.subtype L) hLK (ptPlace (ptOfPlaceQbar v))
        have hne := Finsupp.mem_support_iff.mp (ptPlace_mem_divHom_of_evalVZero hLK hL_thru)
        simp only [Finsupp.zero_apply] at hnn; omega
      exact ⟨L, hLK, hL_bar, by omega, fun heq => absurd heq hred,
        fun _ => hL_av Qbar_13 (Finset.mem_singleton_self _)⟩
  -- Build the product over `U ⊆ XQ.support` by `Finset.induction_on`!
  have hprod_sub : ∀ U : Finset (Place Qbar), U ⊆ XQ.support →
      ∃ (AU : V (∑ v ∈ U, (XQ v).toNat) O13) (hAUK : mapV _ O13.subtype AU ≠ 0),
        mapV _ ψ13 AU ≠ 0 ∧
        (∀ v ∈ U, XQ v ≤ divHom _ (mapV _ O13.subtype AU) hAUK v) ∧
        (∀ w : Place Qbar, redPt13 (ptOfPlaceQbar w) = Qbar_13 →
          divHom _ (mapV _ O13.subtype AU) hAUK w = if w ∈ U then XQ w else 0) ∧
        ((∀ v ∈ U, redPt13 (ptOfPlaceQbar v) ≠ Qbar_13) → ¬ evalVZero (mapV _ ψ13 AU) Qbar_13) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty, Finset.notMem_empty, ↓reduceIte]
      let A0 : V 0 O13 := monToV 0 0 0 0
      have hA0_bar : mapV 0 ψ13 A0 ≠ 0 := by
        intro h0
        have h1 := evalV_monToV (R := k13) (d := 0) (a := 0) (b := 0) (c := 0) rfl (1 : k13) 0 0 (by unfold qfPoly; ring)
        have h2 : mapV 0 ψ13 A0 = monToV 0 0 0 0 := mapV_monToV 0 0 0 0 ψ13
        rw [← h2, h0] at h1; simp [evalV] at h1
      have hA0K : mapV 0 O13.subtype A0 ≠ 0 := fun h0 => hA0_bar (by
        ext j; have := congrFun h0 j; change ψ13 (A0 j) = 0
        rw [show A0 j = 0 from Subtype.ext this, map_zero])
      have hdiv0 : divHom 0 (mapV 0 O13.subtype A0) hA0K = 0 := by
        have hnn := divHom_nonneg 0 (mapV 0 O13.subtype A0) hA0K
        have hdeg := degDiv_divHom 0 (mapV 0 O13.subtype A0) hA0K
        ext w; simp only [Finsupp.zero_apply]
        by_contra hne
        have hpos : 0 < divHom 0 (mapV 0 O13.subtype A0) hA0K w := by
          have := hnn w; simp only [Finsupp.zero_apply] at this; omega
        have hge : 1 ≤ degDiv (divHom 0 (mapV 0 O13.subtype A0) hA0K) := by
          rw [degDiv_apply]
          have hmem : w ∈ (divHom 0 (mapV 0 O13.subtype A0) hA0K).support :=
            Finsupp.mem_support_iff.mpr hne
          calc (1 : ℤ) ≤ (placeDeg w : ℤ) * divHom 0 (mapV 0 O13.subtype A0) hA0K w := by
                have hpd : 1 ≤ (placeDeg w : ℤ) := by exact_mod_cast placeDeg_pos w
                nlinarith
            _ ≤ _ := Finset.single_le_sum (fun u _ => mul_nonneg (Nat.cast_nonneg _) (hnn u)) hmem
        omega
      refine ⟨A0, hA0K, hA0_bar, by simp, fun w _ => by rw [hdiv0]; rfl, fun _ => ?_⟩
      induction Qbar_13 using Quotient.inductionOn with
      | h t =>
        change evalV 0 (mapV 0 ψ13 A0) t.x t.y t.z ≠ 0
        rw [mapV_monToV]
        have h1 := evalV_monToV (R := k13) (d := 0) (a := 0) (b := 0) (c := 0) rfl t.x t.y t.z t.hQ
        rw [h1]; norm_num
    | @insert v0 U' hv0U' ih =>
      intro hsub
      obtain ⟨AU', hAU'K, hAU'_bar, hAU'_ge, hAU'_disk, hAU'_av⟩ :=
        ih (Finset.Subset.trans (Finset.subset_insert _ _) hsub)
      obtain ⟨L, hLK, hL_bar, hL_ge, hL_eq, hL_av⟩ := hline_v v0 (hsub (Finset.mem_insert_self _ _))
      let m0 : ℕ := (XQ v0).toNat
      let dU' : ℕ := ∑ v ∈ U', (XQ v).toNat
      have hsum_eq : dU' + m0 = ∑ v ∈ insert v0 U', (XQ v).toNat := by
        rw [Finset.sum_insert hv0U', add_comm]
      let P0 : V m0 O13 := powV m0 L
      have hP0_bar : mapV m0 ψ13 P0 ≠ 0 := by
        rw [mapV_powV]; exact powV_ne_zero_k13 m0 hL_bar
      have hP0K : mapV m0 O13.subtype P0 ≠ 0 := by
        rw [mapV_powV]; exact powV_ne_zero m0 hLK
      let Anew : V (dU' + m0) O13 := mulV dU' m0 AU' P0
      have hAnew_bar : mapV (dU' + m0) ψ13 Anew ≠ 0 := by
        rw [mapV_mulV]; exact mulV_ne_zero_k13 hAU'_bar hP0_bar
      have hAnewK : mapV (dU' + m0) O13.subtype Anew ≠ 0 := fun h0 => hAnew_bar (by
        ext j; have := congrFun h0 j; change ψ13 (Anew j) = 0
        rw [show Anew j = 0 from Subtype.ext this, map_zero])
      have hdiv_new : divHom (dU' + m0) (mapV (dU' + m0) O13.subtype Anew) hAnewK =
          divHom dU' (mapV dU' O13.subtype AU') hAU'K +
          (m0 : ℤ) • divHom 1 (mapV 1 O13.subtype L) hLK := by
        have hm1 : mapV (dU' + m0) O13.subtype Anew =
            mulV dU' m0 (mapV dU' O13.subtype AU') (mapV m0 O13.subtype P0) := mapV_mulV _ _ _ _ _
        rw [divHom_congr hm1 hAnewK (mulV_ne_zero hAU'K hP0K),
          divHom_mulV dU' m0 (mapV dU' O13.subtype AU') (mapV m0 O13.subtype P0) hAU'K hP0K]
        congr 1
        have hp1 : mapV m0 O13.subtype P0 = powV m0 (mapV 1 O13.subtype L) := mapV_powV _ _ _
        rw [divHom_congr hp1 hP0K (powV_ne_zero m0 hLK),
          divHom_powV m0 (mapV 1 O13.subtype L) hLK, natCast_zsmul]
      obtain ⟨hK2, hbar2, hdiv2, hev2⟩ := transport_local_form hsum_eq Anew hAnewK hAnew_bar
      refine ⟨hsum_eq ▸ Anew, hK2, hbar2, ?_, ?_, ?_⟩
      · intro v hv
        rw [hdiv2, hdiv_new, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        rcases Finset.mem_insert.mp hv with rfl | hvU'
        · have h1 := divHom_nonneg dU' (mapV dU' O13.subtype AU') hAU'K v
          simp only [Finsupp.zero_apply] at h1
          have hnn0 : 0 ≤ XQ v := hXQ_nn v
          have hm0_eq : (m0 : ℤ) = XQ v := Int.toNat_of_nonneg hnn0
          nlinarith
        · have h1 := divHom_nonneg 1 (mapV 1 O13.subtype L) hLK v
          simp only [Finsupp.zero_apply] at h1
          have h2 := hAU'_ge v hvU'
          nlinarith
      · intro w hw
        rw [hdiv2, hdiv_new, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hAU'_disk w hw]
        by_cases hwv0 : w = v0
        · subst hwv0
          simp only [hv0U', ↓reduceIte, Finset.mem_insert_self, zero_add]
          rw [(hL_eq hw).1, mul_one]
          exact Int.toNat_of_nonneg (hXQ_nn w)
        · by_cases hred0 : redPt13 (ptOfPlaceQbar v0) = Qbar_13
          · have hw_not : w ∉ (divHom 1 (mapV 1 O13.subtype L) hLK).support := fun hmem =>
              hwv0 ((hL_eq hred0).2 w hmem hw)
            rw [Finsupp.notMem_support_iff.mp hw_not, mul_zero, add_zero]
            simp [hwv0]
          · have hw_not : w ∉ (divHom 1 (mapV 1 O13.subtype L) hLK).support := fun hmem => by
              have hmem' : ptPlace (ptOfPlaceQbar w) ∈ (divHom 1 (mapV 1 O13.subtype L) hLK).support := by
                rwa [ptPlace_ptOfPlaceQbar]
              have h0 : evalVZero (mapV 1 ψ13 L) Qbar_13 := by
                rw [← hw]
                exact evalVZero_redPt13_of_evalVZero L (evalVZero_of_ptPlace_mem_divHom hLK hmem')
              exact hL_av hred0 h0
            rw [Finsupp.notMem_support_iff.mp hw_not, mul_zero, add_zero]
            simp [hwv0]
      · intro hall
        rw [hev2]
        induction Qbar_13 using Quotient.inductionOn with
        | h t =>
          change evalV (dU' + m0) (mapV (dU' + m0) ψ13 Anew) t.x t.y t.z ≠ 0
          rw [mapV_mulV, mapV_powV, evalV_mulV dU' m0 _ _ t.x t.y t.z t.hQ, evalV_powV m0 _ t.hQ]
          refine mul_ne_zero (hAU'_av fun v hv => hall v (Finset.mem_insert_of_mem hv)) ?_
          exact pow_ne_zero m0 (hL_av (hall v0 (Finset.mem_insert_self _ _)))
  obtain ⟨AX, hAXK, hAX_bar, hAX_ge, hAX_disk, hAX_av⟩ := hprod_sub XQ.support (Finset.Subset.refl _)
  -- Pad from `∑ v ∈ XQ.support, (XQ v).toNat = (degDiv X).toNat` up to `d` with a line avoiding `Qbar_13`!
  obtain ⟨Lpad, hLpad_bar, hLpad_av⟩ := exists_linForm_avoiding_O13 {Qbar_13}
  have hLpadK : mapV 1 O13.subtype Lpad ≠ 0 := fun h0 => hLpad_bar (by
    ext j; have := congrFun h0 j; change ψ13 (Lpad j) = 0
    rw [show Lpad j = 0 from Subtype.ext this, map_zero])
  let k : ℕ := d - (degDiv X).toNat
  have hdeg_eq : (∑ v ∈ XQ.support, (XQ v).toNat) + k = d := by rw [hsum_deg]; omega
  let Ppad : V k O13 := powV k Lpad
  have hPpad_bar : mapV k ψ13 Ppad ≠ 0 := by
    rw [mapV_powV]; exact powV_ne_zero_k13 k hLpad_bar
  have hPpadK : mapV k O13.subtype Ppad ≠ 0 := by rw [mapV_powV]; exact powV_ne_zero k hLpadK
  let A0 : V ((∑ v ∈ XQ.support, (XQ v).toNat) + k) O13 := mulV _ k AX Ppad
  have hA0_bar : mapV _ ψ13 A0 ≠ 0 := by rw [mapV_mulV]; exact mulV_ne_zero_k13 hAX_bar hPpad_bar
  have hA0K : mapV _ O13.subtype A0 ≠ 0 := fun h0 => hA0_bar (by
    ext j; have := congrFun h0 j; change ψ13 (A0 j) = 0
    rw [show A0 j = 0 from Subtype.ext this, map_zero])
  have hdiv0 : divHom _ (mapV _ O13.subtype A0) hA0K =
      divHom _ (mapV _ O13.subtype AX) hAXK + (k : ℤ) • divHom 1 (mapV 1 O13.subtype Lpad) hLpadK := by
    have hm1 : mapV _ O13.subtype A0 = mulV _ k (mapV _ O13.subtype AX) (mapV k O13.subtype Ppad) :=
      mapV_mulV _ _ _ _ _
    rw [divHom_congr hm1 hA0K (mulV_ne_zero hAXK hPpadK),
      divHom_mulV _ k _ _ hAXK hPpadK]
    congr 1
    have hp1 : mapV k O13.subtype Ppad = powV k (mapV 1 O13.subtype Lpad) := mapV_powV _ _ _
    rw [divHom_congr hp1 hPpadK (powV_ne_zero k hLpadK),
      divHom_powV k (mapV 1 O13.subtype Lpad) hLpadK, natCast_zsmul]
  obtain ⟨hK2, hbar2, hdiv2, hev2⟩ := transport_local_form hdeg_eq A0 hA0K hA0_bar
  refine ⟨hdeg_eq ▸ A0, hK2, hbar2, ?_, ?_, ?_⟩
  · intro hne w
    rw [divHom_congr rfl hne hK2, hdiv2, hdiv0, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have hpad_nn := divHom_nonneg 1 (mapV 1 O13.subtype Lpad) hLpadK w
    have hAX_nn := divHom_nonneg _ (mapV _ O13.subtype AX) hAXK w
    simp only [Finsupp.zero_apply] at hpad_nn hAX_nn
    by_cases hw : w ∈ XQ.support
    · have := hAX_ge w hw; nlinarith
    · rw [Finsupp.notMem_support_iff.mp hw]; nlinarith
  · intro w hw
    rw [hdiv2, hdiv0, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hAX_disk w hw]
    have hnotL : w ∉ (divHom 1 (mapV 1 O13.subtype Lpad) hLpadK).support := fun hmem => by
      have hmem' : ptPlace (ptOfPlaceQbar w) ∈ (divHom 1 (mapV 1 O13.subtype Lpad) hLpadK).support := by
        rwa [ptPlace_ptOfPlaceQbar]
      have h0 : evalVZero (mapV 1 ψ13 Lpad) Qbar_13 := by
        rw [← hw]
        exact evalVZero_redPt13_of_evalVZero Lpad (evalVZero_of_ptPlace_mem_divHom hLpadK hmem')
      exact hLpad_av Qbar_13 (Finset.mem_singleton_self _) h0
    rw [Finsupp.notMem_support_iff.mp hnotL, mul_zero, add_zero]
    by_cases hws : w ∈ XQ.support
    · simp [hws]
    · simp [hws, Finsupp.notMem_support_iff.mp hws]
  · intro hnotX
    rw [hev2]
    induction Qbar_13 using Quotient.inductionOn with
    | h t =>
      change evalV _ (mapV _ ψ13 A0) t.x t.y t.z ≠ 0
      rw [mapV_mulV, mapV_powV, evalV_mulV _ k _ _ t.x t.y t.z t.hQ, evalV_powV k _ t.hQ]
      refine mul_ne_zero (hAX_av fun v hv heq => hnotX (by
        rw [redPts13_of_nonneg hX]; exact Finset.mem_image.mpr ⟨v, hv, heq⟩)) ?_
      exact pow_ne_zero k (hLpad_av _ (Finset.mem_singleton_self _))

/-- Scaling any nonzero `B : V d ℤ` by a power of `13` to a primitive `B0 : V d ℤ` with
`mapV d (Int.castRingHom k13) B0 ≠ 0`. -/
private lemma exists_prim13_of_V_int {d : ℕ} {B : V d ℤ} (hB : B ≠ 0) :
    ∃ (k : ℕ) (B0 : V d ℤ),
      B = ((13 : ℤ) ^ k) • B0 ∧ mapV d (Int.castRingHom k13) B0 ≠ 0 := by
  let supp : Finset (ReducedMon d) := Finset.univ.filter fun m => B m ≠ 0
  have hsupp_ne : supp.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    apply hB; ext m
    by_contra hm
    have : m ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
    rw [h0] at this; exact Finset.notMem_empty _ this
  let k : ℕ := supp.inf' hsupp_ne fun m => padicValInt 13 (B m)
  have hk_dvd : ∀ m : ReducedMon d, ((13 : ℤ) ^ k) ∣ B m := by
    intro m
    by_cases hm : B m = 0
    · rw [hm]; exact dvd_zero _
    · have hmem : m ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
      exact dvd_trans (pow_dvd_pow 13 (Finset.inf'_le _ hmem)) (padicValInt_dvd (B m))
  let B0 : V d ℤ := fun m => B m / (13 : ℤ) ^ k
  refine ⟨k, B0, ?_, ?_⟩
  · ext m; exact (Int.mul_ediv_cancel' (hk_dvd m)).symm
  · obtain ⟨m0, hm0, hmin⟩ := Finset.exists_mem_eq_inf' hsupp_ne fun m => padicValInt 13 (B m)
    have hne : B m0 ≠ 0 := (Finset.mem_filter.mp hm0).2
    intro h0
    have hc : (B0 m0 : k13) = 0 := congrFun h0 m0
    have hdvd13 : (13 : ℤ) ∣ B0 m0 := by
      have hz : ((B0 m0 : ZMod 13) : ZMod 13) = 0 := by
        apply (ZMod.castHom (dvd_refl 13) k13).injective
        simpa [map_intCast, map_zero] using hc
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mp hz
    have h1 : (13 : ℤ) ^ (k + 1) ∣ B m0 := by
      have hmul : (13 : ℤ) ^ k * B0 m0 = B m0 := Int.mul_ediv_cancel' (hk_dvd m0)
      rw [← hmul, pow_succ]; exact mul_dvd_mul_left _ hdvd13
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    have hle : k + 1 ≤ padicValInt 13 (B m0) := by
      rw [padicValInt, ← multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr hne)]
      exact Int.natCast_dvd.mp h1
    have hk_eq : k = padicValInt 13 (B m0) := hmin
    omega

/-- Local integer form in `homSpace d X ∩ V d ℤ` primitive mod 13 avoiding a single `R ∈ QfPoint k13`. -/
private lemma exists_local_int_form_13 {X : Stage2.Div ℚ} (hX : 0 ≤ X)
    {d : ℕ} (hd : (degDiv X).toNat + 2 ≤ d) (R : QfPoint k13)
    (hR_sm : R ∈ redPts13 X → R ≠ S13_pt) :
    ∃ (BR : V d ℤ) (hBRQ : mapV d (algebraMap ℤ ℚ) BR ≠ 0),
      mapV d (algebraMap ℤ ℚ) BR ∈ homSpace d X ∧
      mapV d (Int.castRingHom k13) BR ≠ 0 ∧
      R ∉ redPts13 (divHom d (mapV d (algebraMap ℤ ℚ) BR) hBRQ - X) ∧
      (R ∉ redPts13 X → ¬ evalVZero (mapV d (Int.castRingHom k13) BR) R) := by
  have hd7 : (degDiv X).toNat + 7 ≤ 4 * d := by omega
  obtain ⟨k_b, basisZ, hbasis_mem, hbasis_span⟩ := exists_int_basis_O13_span (homSpace d X)
  have hspan_eq : Submodule.span Qbar (mapV d (Rat.castHom Qbar) '' (homSpace d X : Set (V d ℚ))) =
      homSpace d (mapDiv (Rat.castHom Qbar) X) := homSpace_mapDiv_eq_span hX hd7
  obtain ⟨AR, hARK, hAR_bar, hAR_mem, hAR_disk, hAR_av⟩ :=
    exists_local_ref_form_O13 hX (d := d) (by omega) R hR_sm
  rw [← hspan_eq] at hAR_mem
  obtain ⟨c, hc_eq⟩ := hbasis_span AR hAR_mem
  have hAR_O : AR = ∑ i, c i • mapV d (Int.castRingHom O13) (basisZ i) := by
    funext m; simpa [mapV, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc_eq m
  by_cases hRX : R ∈ redPts13 X
  · have hR_ne_S13 : R ≠ S13_pt := hR_sm hRX
    let T_avoid : Finset (QfPoint Qbar) :=
      (divHom d (mapV d O13.subtype AR) hARK).support.image ptOfPlaceQbar
    obtain ⟨P0, hP0_red, hP0_notT⟩ := exists_smooth_lift_avoiding R hR_ne_S13 T_avoid
    have hP0_notA : ptPlace P0 ∉ (divHom d (mapV d O13.subtype AR) hARK).support := fun hmem =>
      hP0_notT (Finset.mem_image.mpr ⟨ptPlace P0, hmem, ptOfPlaceQbar_ptPlace P0⟩)
    have hP0_evA_ne : ¬ evalVZero (mapV d O13.subtype AR) P0 := fun h0 =>
      hP0_notA (ptPlace_mem_divHom_of_evalVZero hARK h0)
    have hri_O13 : ∀ i : Fin k_b,
        normRes (ptPlace P0) (toFuncField d (mapV d (Int.castRingHom Qbar) (basisZ i)) /
          toFuncField d (mapV d O13.subtype AR)) ∈ O13 := by
      intro i
      by_cases hbi0 : basisZ i = 0
      · rw [hbi0, mapV_zero, map_zero, zero_div, normRes_ptPlace_zero]; exact O13.zero_mem
      · obtain ⟨kp, B0, hB0_eq, hB0_prim⟩ := exists_prim13_of_V_int hbi0
        let B0O : V d O13 := mapV d (Int.castRingHom O13) B0
        have hB0O_bar : mapV d ψ13 B0O ≠ 0 := by
          have heq : mapV d ψ13 B0O = mapV d (Int.castRingHom k13) B0 := by ext m; simp [B0O, mapV]
          rwa [heq]
        have hB0K : mapV d O13.subtype B0O ≠ 0 := fun h0 => hB0O_bar (by
          ext j; have := congrFun h0 j; change ψ13 (B0O j) = 0
          rw [show B0O j = 0 from Subtype.ext this, map_zero])
        have hB0_mem : mapV d O13.subtype B0O ∈ homSpace d (mapDiv (Rat.castHom Qbar) X) := by
          have hbiQ : mapV d (algebraMap ℤ ℚ) (basisZ i) = ((13 : ℚ) ^ kp) • mapV d (algebraMap ℤ ℚ) B0 := by
            rw [hB0_eq, mapV_smul]; simp
          have hB0_Qmem : mapV d (algebraMap ℤ ℚ) B0 ∈ homSpace d X := by
            have h1 : mapV d (algebraMap ℤ ℚ) (basisZ i) ∈ homSpace d X := hbasis_mem i
            rw [hbiQ] at h1
            have h2 := Submodule.smul_mem (homSpace d X) (((13 : ℚ) ^ kp)⁻¹) h1
            rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero kp (by norm_num)), one_smul] at h2
          have h1 : mapV d O13.subtype B0O = mapV d (Rat.castHom Qbar) (mapV d (algebraMap ℤ ℚ) B0) := by
            ext m; simp [B0O, mapV]
          rw [h1, ← hspan_eq]
          exact Submodule.subset_span ⟨_, hB0_Qmem, rfl⟩
        have hno_pole : ∀ v : Place Qbar, redPt13 (ptOfPlaceQbar v) = redPt13 P0 →
            divHom d (mapV d O13.subtype AR) hARK v ≤ divHom d (mapV d O13.subtype B0O) hB0K v := by
          intro v hv
          rw [hAR_disk v (hv.trans hP0_red)]
          exact hB0_mem hB0K v
        have hcrit := v13_ratio_eval_le_one_and_eq_one_iff AR B0O hAR_bar hB0O_bar hARK hB0K
          P0 (hP0_red.symm ▸ hR_ne_S13) hP0_notA hno_pole
        have hratio : normRes (ptPlace P0) (toFuncField d (mapV d (Int.castRingHom Qbar) (basisZ i)) /
            toFuncField d (mapV d O13.subtype AR)) =
            ((13 : Qbar) ^ kp) * normRes (ptPlace P0) (toFuncField d (mapV d O13.subtype B0O) /
            toFuncField d (mapV d O13.subtype AR)) := by
          induction P0 using Quotient.inductionOn with
          | h t =>
            have hA_ne : evalV d (mapV d O13.subtype AR) t.x t.y t.z ≠ 0 := hP0_evA_ne
            change normRes (ptPlace (mkPt t.x t.y t.z t.hne t.hQ)) _ =
              _ * normRes (ptPlace (mkPt t.x t.y t.z t.hne t.hQ)) _
            rw [normRes_ptPlace_divHomRatio _ _ t.hne t.hQ hA_ne,
              normRes_ptPlace_divHomRatio _ _ t.hne t.hQ hA_ne]
            have hbi_eq : mapV d (Int.castRingHom Qbar) (basisZ i) =
                ((13 : Qbar) ^ kp) • mapV d O13.subtype B0O := by
              ext m; simp [B0O, hB0_eq, mapV]
            rw [hbi_eq, evalV_smul, mul_div_assoc]
        rw [← O13.valuation_le_one_iff, hratio, map_mul, map_pow]
        have h13_le : v13 (13 : Qbar) ≤ 1 := le_of_lt v13_thirteen_lt_one
        calc v13 (13 : Qbar) ^ kp * _ ≤ 1 * 1 :=
              mul_le_mul' (pow_le_one' h13_le kp) hcrit.1
          _ = 1 := by simp
    let rO : Fin k_b → O13 := fun i => ⟨_, hri_O13 i⟩
    have hsum1 : ∑ i : Fin k_b, c i * rO i = 1 := by
      apply Subtype.ext
      have hcoe : ((∑ i : Fin k_b, c i * rO i : O13) : Qbar) =
          ∑ i : Fin k_b, (c i : Qbar) * (rO i : Qbar) := by
        change O13.subtype (∑ i : Fin k_b, c i * rO i) = ∑ i : Fin k_b, O13.subtype (c i) * O13.subtype (rO i)
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_mul O13.subtype _ _
      rw [hcoe, show ((1 : O13) : Qbar) = 1 from rfl]
      change ∑ i : Fin k_b, (c i : Qbar) * normRes (ptPlace P0)
        (toFuncField d (mapV d (Int.castRingHom Qbar) (basisZ i)) /
          toFuncField d (mapV d O13.subtype AR)) = 1
      induction P0 using Quotient.inductionOn with
      | h t =>
        have hA_ne : evalV d (mapV d O13.subtype AR) t.x t.y t.z ≠ 0 := hP0_evA_ne
        have h1 : ∀ i : Fin k_b, normRes (ptPlace (mkPt t.x t.y t.z t.hne t.hQ))
            (toFuncField d (mapV d (Int.castRingHom Qbar) (basisZ i)) /
              toFuncField d (mapV d O13.subtype AR)) =
            evalV d (mapV d (Int.castRingHom Qbar) (basisZ i)) t.x t.y t.z /
            evalV d (mapV d O13.subtype AR) t.x t.y t.z := fun i =>
          normRes_ptPlace_divHomRatio _ _ t.hne t.hQ hA_ne
        change ∑ i : Fin k_b, (c i : Qbar) * normRes (ptPlace (mkPt t.x t.y t.z t.hne t.hQ)) _ = 1
        simp_rw [h1, ← mul_div_assoc, ← Finset.sum_div]
        have hnum : ∑ i : Fin k_b, (c i : Qbar) *
            evalV d (mapV d (Int.castRingHom Qbar) (basisZ i)) t.x t.y t.z =
            evalV d (mapV d O13.subtype AR) t.x t.y t.z := by
          have hAR_sum : mapV d O13.subtype AR =
              ∑ i : Fin k_b, (c i : Qbar) • mapV d (Int.castRingHom Qbar) (basisZ i) := by
            rw [hAR_O, mapV_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mapV_smul]; ext m; simp [mapV]
          rw [hAR_sum, evalV_sum]
          exact Finset.sum_congr rfl fun i _ => (evalV_smul _ _ _ _ _ _).symm
        rw [hnum, div_self hA_ne]
    have hψ1 : ∑ i : Fin k_b, ψ13 (c i) * ψ13 (rO i) = 1 := by
      simpa [map_sum, map_mul] using congrArg ψ13 hsum1
    have hex_i : ∃ i : Fin k_b, ψ13 (rO i) ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : Fin k_b, ψ13 (c i) * ψ13 (rO i) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hall i, mul_zero]
      rw [h0] at hψ1; exact zero_ne_one hψ1
    obtain ⟨i0, hi0⟩ := hex_i
    have hv1 : v13 (rO i0 : Qbar) = 1 := (isUnit_O13_iff_v13_eq_one (rO i0)).mp
      ((isUnit_O13_iff_ψ13_ne_zero (rO i0)).mpr hi0)
    have hbi0_ne : basisZ i0 ≠ 0 := fun h0 => by
      have hr0 : (rO i0 : Qbar) = 0 := by
        change normRes (ptPlace P0) (toFuncField d (mapV d (Int.castRingHom Qbar) (basisZ i0)) / _) = 0
        rw [h0, mapV_zero, map_zero, zero_div, normRes_ptPlace_zero]
      rw [hr0, map_zero] at hv1; exact zero_ne_one hv1
    have hbi0_prim : mapV d (Int.castRingHom k13) (basisZ i0) ≠ 0 := by
      obtain ⟨kp, B0, hB0_eq, hB0_prim⟩ := exists_prim13_of_V_int hbi0_ne
      by_cases hkp : kp = 0
      · subst hkp; simp only [pow_zero, one_smul] at hB0_eq; rwa [hB0_eq]
      · exfalso
        let B0O : V d O13 := mapV d (Int.castRingHom O13) B0
        have hB0O_bar : mapV d ψ13 B0O ≠ 0 := by
          have heq : mapV d ψ13 B0O = mapV d (Int.castRingHom k13) B0 := by ext m; simp [B0O, mapV]
          rwa [heq]
        have hB0K : mapV d O13.subtype B0O ≠ 0 := fun h0 => hB0O_bar (by
          ext j; have := congrFun h0 j; change ψ13 (B0O j) = 0
          rw [show B0O j = 0 from Subtype.ext this, map_zero])
        have hB0_mem : mapV d O13.subtype B0O ∈ homSpace d (mapDiv (Rat.castHom Qbar) X) := by
          have hbiQ : mapV d (algebraMap ℤ ℚ) (basisZ i0) = ((13 : ℚ) ^ kp) • mapV d (algebraMap ℤ ℚ) B0 := by
            rw [hB0_eq, mapV_smul]; simp
          have hB0_Qmem : mapV d (algebraMap ℤ ℚ) B0 ∈ homSpace d X := by
            have h1 : mapV d (algebraMap ℤ ℚ) (basisZ i0) ∈ homSpace d X := hbasis_mem i0
            rw [hbiQ] at h1
            have h2 := Submodule.smul_mem (homSpace d X) (((13 : ℚ) ^ kp)⁻¹) h1
            rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero kp (by norm_num)), one_smul] at h2
          have h1 : mapV d O13.subtype B0O = mapV d (Rat.castHom Qbar) (mapV d (algebraMap ℤ ℚ) B0) := by
            ext m; simp [B0O, mapV]
          rw [h1, ← hspan_eq]; exact Submodule.subset_span ⟨_, hB0_Qmem, rfl⟩
        have hcrit := v13_ratio_eval_le_one_and_eq_one_iff AR B0O hAR_bar hB0O_bar hARK hB0K
          P0 (hP0_red.symm ▸ hR_ne_S13) hP0_notA
          (fun v hv => by rw [hAR_disk v (hv.trans hP0_red)]; exact hB0_mem hB0K v)
        have hratio : (rO i0 : Qbar) = ((13 : Qbar) ^ kp) *
            normRes (ptPlace P0) (toFuncField d (mapV d O13.subtype B0O) /
              toFuncField d (mapV d O13.subtype AR)) := by
          induction P0 using Quotient.inductionOn with
          | h t =>
            have hA_ne : evalV d (mapV d O13.subtype AR) t.x t.y t.z ≠ 0 := hP0_evA_ne
            change normRes (ptPlace (mkPt t.x t.y t.z t.hne t.hQ)) _ =
              _ * normRes (ptPlace (mkPt t.x t.y t.z t.hne t.hQ)) _
            rw [normRes_ptPlace_divHomRatio _ _ t.hne t.hQ hA_ne,
              normRes_ptPlace_divHomRatio _ _ t.hne t.hQ hA_ne]
            have hbi_eq : mapV d (Int.castRingHom Qbar) (basisZ i0) =
                ((13 : Qbar) ^ kp) • mapV d O13.subtype B0O := by
              ext m; simp [B0O, hB0_eq, mapV]
            rw [hbi_eq, evalV_smul, mul_div_assoc]
        have hlt1 : v13 (rO i0 : Qbar) < 1 := by
          rw [hratio, map_mul, map_pow]
          calc v13 (13 : Qbar) ^ kp * _ ≤ v13 (13 : Qbar) ^ kp * 1 :=
                mul_le_mul_of_nonneg_left hcrit.1 zero_le
            _ = v13 (13 : Qbar) ^ kp := mul_one _
            _ < 1 := pow_lt_one₀ zero_le v13_thirteen_lt_one hkp
        rw [hv1] at hlt1; exact lt_irrefl _ hlt1
    let BiO : V d O13 := mapV d (Int.castRingHom O13) (basisZ i0)
    have hBiO_bar : mapV d ψ13 BiO ≠ 0 := by
      have heq : mapV d ψ13 BiO = mapV d (Int.castRingHom k13) (basisZ i0) := by ext m; simp [BiO, mapV]
      rwa [heq]
    have hBiQ : mapV d (algebraMap ℤ ℚ) (basisZ i0) ≠ 0 := fun h0 => hbi0_ne (by
      ext m; exact Int.cast_injective (α := ℚ) (congrFun h0 m))
    have hBiK : mapV d O13.subtype BiO ≠ 0 := fun h0 => hBiO_bar (by
      ext j; have := congrFun h0 j; change ψ13 (BiO j) = 0
      rw [show BiO j = 0 from Subtype.ext this, map_zero])
    have hBi_mem_Qbar : mapV d O13.subtype BiO ∈ homSpace d (mapDiv (Rat.castHom Qbar) X) := by
      have h1 : mapV d O13.subtype BiO = mapV d (Rat.castHom Qbar) (mapV d (algebraMap ℤ ℚ) (basisZ i0)) := by
        ext m; simp [BiO, mapV]
      rw [h1, ← hspan_eq]; exact Submodule.subset_span ⟨_, hbasis_mem i0, rfl⟩
    have hcrit := v13_ratio_eval_le_one_and_eq_one_iff AR BiO hAR_bar hBiO_bar hARK hBiK
      P0 (hP0_red.symm ▸ hR_ne_S13) hP0_notA
      (fun v hv => by rw [hAR_disk v (hv.trans hP0_red)]; exact hBi_mem_Qbar hBiK v)
    have hBi_eq_Qbar : mapV d O13.subtype BiO = mapV d (Int.castRingHom Qbar) (basisZ i0) := by
      ext m; simp [BiO, mapV]
    have hdisk_eq := hcrit.2.mp (by rwa [hBi_eq_Qbar])
    refine ⟨basisZ i0, hBiQ, hbasis_mem i0, hbi0_prim, ?_, fun hnot => absurd hRX hnot⟩
    intro hmem
    have hnn_sub : 0 ≤ divHom d (mapV d (algebraMap ℤ ℚ) (basisZ i0)) hBiQ - X :=
      sub_nonneg.mpr (hbasis_mem i0 hBiQ)
    rw [redPts13_of_nonneg hnn_sub, Finset.mem_image] at hmem
    rcases hmem with ⟨v, hv, hv_red⟩
    rw [map_sub, mapDiv_divHom (Rat.castHom Qbar) _ hBiQ, Finsupp.mem_support_iff, Finsupp.sub_apply] at hv
    have hmap_eq : mapV d (Rat.castHom Qbar) (mapV d (algebraMap ℤ ℚ) (basisZ i0)) = mapV d O13.subtype BiO := by
      ext m; simp [BiO, mapV]
    have h1 := hdisk_eq v (hv_red.trans hP0_red.symm)
    rw [hAR_disk v hv_red] at h1
    rw [divHom_congr hmap_eq _ hBiK, h1, sub_self] at hv
    exact hv rfl
  · have hAR_ne_R : ¬ evalVZero (mapV d ψ13 AR) R := hAR_av hRX
    have hex_i : ∃ i : Fin k_b, ¬ evalVZero (mapV d (Int.castRingHom k13) (basisZ i)) R := by
      by_contra hall; push Not at hall
      apply hAR_ne_R
      induction R using Quotient.inductionOn with
      | h t =>
        change evalV d (mapV d ψ13 AR) t.x t.y t.z = 0
        rw [hAR_O, mapV_sum, evalV_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [mapV_smul, evalV_smul]
        have h1 : mapV d ψ13 (mapV d (Int.castRingHom O13) (basisZ i)) =
            mapV d (Int.castRingHom k13) (basisZ i) := by ext m; simp [mapV]
        rw [h1, show evalV d (mapV d (Int.castRingHom k13) (basisZ i)) t.x t.y t.z = 0 from hall i, mul_zero]
    obtain ⟨i0, hi0⟩ := hex_i
    have hbi0_prim : mapV d (Int.castRingHom k13) (basisZ i0) ≠ 0 := fun h0 => hi0 (by
      induction R using Quotient.inductionOn with
      | h t => change evalV d (mapV d (Int.castRingHom k13) (basisZ i0)) t.x t.y t.z = 0; rw [h0]; simp [evalV])
    have hBiQ : mapV d (algebraMap ℤ ℚ) (basisZ i0) ≠ 0 := fun h0 => hbi0_prim (by
      ext m; have := congrFun h0 m; change ((basisZ i0 m : ℤ) : ℚ) = 0 at this
      have hz : basisZ i0 m = 0 := Int.cast_injective (α := ℚ) this
      simp [mapV, hz])
    refine ⟨basisZ i0, hBiQ, hbasis_mem i0, hbi0_prim, ?_, fun _ => hi0⟩
    intro hmem
    have hsub := redPts13_sub_subset (divHom d (mapV d (algebraMap ℤ ℚ) (basisZ i0)) hBiQ) X hmem
    rcases Finset.mem_union.mp hsub with hBmem | hXmem
    · rw [redPts13_of_nonneg (divHom_nonneg _ _ _), Finset.mem_image] at hBmem
      rcases hBmem with ⟨v, hv, hv_red⟩
      rw [mapDiv_divHom (Rat.castHom Qbar) _ hBiQ] at hv
      let BiO : V d O13 := mapV d (Int.castRingHom O13) (basisZ i0)
      have hmap_eq : mapV d (Rat.castHom Qbar) (mapV d (algebraMap ℤ ℚ) (basisZ i0)) = mapV d O13.subtype BiO := by
        ext m; simp [BiO, mapV]
      have hBiK : mapV d O13.subtype BiO ≠ 0 := hmap_eq ▸ fun h0 => hBiQ (by
        ext m; exact (Rat.castHom Qbar).injective ((congrFun h0 m).trans (map_zero _).symm))
      rw [divHom_congr hmap_eq _ hBiK, ← ptPlace_ptOfPlaceQbar v] at hv
      have h0 := evalVZero_redPt13_of_evalVZero BiO (evalVZero_of_ptPlace_mem_divHom hBiK hv)
      rw [hv_red] at h0
      have heq : mapV d ψ13 BiO = mapV d (Int.castRingHom k13) (basisZ i0) := by ext m; simp [BiO, mapV]
      rw [heq] at h0; exact hi0 h0
    · exact hRX hXmem

/-- **Unified `q = 13` Avoiding-Form Theorem** (powers BOTH `exists_moving_func_13` AND
`padicValRat_evalDiv_eq_zero_of_disjRed13`!):
Given an effective `X : Stage2.Div ℚ`, a `Frob_13`-invariant `S : Finset (QfPoint k13)` such that
`∀ Q ∈ S, Q ∈ redPts13 X → Q ≠ S13_pt`, a degree `d ≥ (degDiv X).toNat + 2`, and uniform orbit
separators `(reps, d2, P)` for `S`, there exists `B : V (d + d2) ℤ` in `homSpace (d + d2) X` such
that:
1. `∀ Q ∈ S, Q ∉ redPts13 (divHom (d + d2) B_Q - X)`, AND
2. `∀ Q ∈ S, Q ∉ redPts13 X → ¬ evalVZero (mapV (d + d2) (Int.castRingHom k13) B) Q`. -/
theorem exists_avoiding_form_eff_13 {X : Stage2.Div ℚ} (hX : 0 ≤ X)
    (S : Finset (QfPoint k13)) (hS_frob : ∀ Q ∈ S, mapPt (frobenius k13 13) Q ∈ S)
    (hX_sm : ∀ Q ∈ S, Q ∈ redPts13 X → Q ≠ S13_pt)
    {d : ℕ} (hd : (degDiv X).toNat + 2 ≤ d)
    {reps : Finset (QfPoint k13)} {d2 : ℕ} {P : QfPoint k13 → V d2 ℤ}
    (hreps_sub : reps ⊆ S)
    (huniq : ∀ Q ∈ S, ∃! R ∈ reps, ∃ m : ℕ, (mapPt (frobenius k13 13))^[m] R = Q)
    (hP : ∀ R ∈ reps, ∀ Q ∈ S,
      ((∃ m : ℕ, (mapPt (frobenius k13 13))^[m] R = Q) →
        ¬ evalVZero (mapV d2 (Int.castRingHom k13) (P R)) Q) ∧
      ((∀ m : ℕ, (mapPt (frobenius k13 13))^[m] R ≠ Q) →
        evalVZero (mapV d2 (Int.castRingHom k13) (P R)) Q)) :
    ∃ (B : V (d + d2) ℤ) (hBQ : mapV (d + d2) (algebraMap ℤ ℚ) B ≠ 0),
      mapV (d + d2) (algebraMap ℤ ℚ) B ∈ homSpace (d + d2) X ∧
      (∀ Q ∈ S, Q ∉ redPts13 (divHom (d + d2) (mapV (d + d2) (algebraMap ℤ ℚ) B) hBQ - X)) ∧
      (∀ Q ∈ S, Q ∉ redPts13 X → ¬ evalVZero (mapV (d + d2) (Int.castRingHom k13) B) Q) := by
  have hd7 : (degDiv X).toNat + 7 ≤ 4 * d := by omega
  by_cases hS_empty : S = ∅
  · have hd7' : (degDiv X).toNat + 7 ≤ 4 * (d + d2) := by omega
    have hfr : 0 < Module.finrank ℚ (homSpace (d + d2) X) := by
      rw [finrank_homSpace_eq (d + d2) hX hd7']; omega
    obtain ⟨v, hv_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hfr
    have hv1 : v.1 ≠ 0 := fun h0 => hv_ne (Subtype.ext h0)
    let N : ℕ := ∏ m : ReducedMon (d + d2), (v.1 m).den
    have hN_pos : 0 < N := Finset.prod_pos fun m _ => (v.1 m).pos
    let B : V (d + d2) ℤ := fun m => (v.1 m * (N : ℚ)).num
    have hB_eq : mapV (d + d2) (algebraMap ℤ ℚ) B = (N : ℚ) • v.1 := by
      ext m
      change ((B m : ℤ) : ℚ) = (N : ℚ) * v.1 m
      have hdvd : (v.1 m).den ∣ N := Finset.dvd_prod_of_mem (fun m => (v.1 m).den) (Finset.mem_univ m)
      rcases hdvd with ⟨k, hk⟩
      have hrat : v.1 m * (N : ℚ) = (((v.1 m).num * (k : ℤ) : ℤ) : ℚ) := by
        rw [hk, Nat.cast_mul, ← mul_assoc]
        have h1 : v.1 m * ((v.1 m).den : ℚ) = ((v.1 m).num : ℚ) := by
          exact_mod_cast Rat.mul_den_eq_num (v.1 m)
        rw [h1]; push_cast; ring
      dsimp only [B]; rw [hrat, Rat.num_intCast, ← hrat, mul_comm]
    have hBQ : mapV (d + d2) (algebraMap ℤ ℚ) B ≠ 0 := by
      rw [hB_eq]; exact smul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)) hv1
    refine ⟨B, hBQ, ?_, by simp [hS_empty], by simp [hS_empty]⟩
    rw [hB_eq]; exact Submodule.smul_mem _ _ v.2
  have hspan_eq : Submodule.span Qbar (mapV d (Rat.castHom Qbar) '' (homSpace d X : Set (V d ℚ))) =
      homSpace d (mapDiv (Rat.castHom Qbar) X) := homSpace_mapDiv_eq_span hX hd7
  have hlocal_R : ∀ R ∈ reps, ∃ (BR : V d ℤ) (hBRQ : mapV d (algebraMap ℤ ℚ) BR ≠ 0),
      mapV d (algebraMap ℤ ℚ) BR ∈ homSpace d X ∧
      mapV d (Int.castRingHom k13) BR ≠ 0 ∧
      R ∉ redPts13 (divHom d (mapV d (algebraMap ℤ ℚ) BR) hBRQ - X) ∧
      (R ∉ redPts13 X → ¬ evalVZero (mapV d (Int.castRingHom k13) BR) R) := fun R hR =>
    exists_local_int_form_13 hX hd R (hX_sm R (hreps_sub hR))
  -- Step 2: Glue across all orbits `B := ∑ R ∈ reps, mulV d d2 (B_R) (P R)`!
  let BR_fun : QfPoint k13 → V d ℤ := fun R =>
    if h : R ∈ reps then Classical.choose (hlocal_R R h) else 0
  have hBR_spec : ∀ R (hR : R ∈ reps), ∃ hBRQ : mapV d (algebraMap ℤ ℚ) (BR_fun R) ≠ 0,
      mapV d (algebraMap ℤ ℚ) (BR_fun R) ∈ homSpace d X ∧
      mapV d (Int.castRingHom k13) (BR_fun R) ≠ 0 ∧
      R ∉ redPts13 (divHom d (mapV d (algebraMap ℤ ℚ) (BR_fun R)) hBRQ - X) ∧
      (R ∉ redPts13 X → ¬ evalVZero (mapV d (Int.castRingHom k13) (BR_fun R)) R) := fun R hR => by
    simp only [BR_fun, hR, ↓reduceDIte]; exact Classical.choose_spec (hlocal_R R hR)
  let B : V (d + d2) ℤ := ∑ R ∈ reps, mulV d d2 (BR_fun R) (P R)
  have hB_mem : mapV (d + d2) (algebraMap ℤ ℚ) B ∈ homSpace (d + d2) X := by
    dsimp only [B]
    rw [mapV_sum]
    refine Submodule.sum_mem _ fun R hR => ?_
    obtain ⟨hBRQ, hBR_mem, _, _, _⟩ := hBR_spec R hR
    rw [mapV_mulV]
    intro hmul_ne
    have hPRQ : mapV d2 (algebraMap ℤ ℚ) (P R) ≠ 0 := fun h0 =>
      hmul_ne (by rw [h0]; exact LinearMap.map_zero (mulV d d2 _))
    rw [divHom_mulV d d2 _ _ hBRQ hPRQ]
    intro v
    have h1 := hBR_mem hBRQ v
    have h2 := divHom_nonneg d2 (mapV d2 (algebraMap ℤ ℚ) (P R)) hPRQ v
    simp only [Finsupp.add_apply, Finsupp.zero_apply] at h2 ⊢
    omega
  -- Verify `B` at EVERY `Q ∈ S`!
  -- First prove `B` is primitive mod 13 (and in particular `hBQ : B_Q ≠ 0`)!
  have hB_at_Q : ∀ Q ∈ S,
      (Q ∉ redPts13 X → ¬ evalVZero (mapV (d + d2) (Int.castRingHom k13) B) Q) ∧
      (Q ∈ redPts13 X →
        ∃ (hBQ : mapV (d + d2) (algebraMap ℤ ℚ) B ≠ 0),
          Q ∉ redPts13 (divHom (d + d2) (mapV (d + d2) (algebraMap ℤ ℚ) B) hBQ - X)) := by
    intro Q hQS
    obtain ⟨R0, ⟨hR0_reps, m0, hm0⟩, hR0_uniq⟩ := huniq Q hQS
    obtain ⟨hBR0Q, hBR0_mem, hBR0_prim, hBR0_not, hBR0_av⟩ := hBR_spec R0 hR0_reps
    have hother : ∀ R ∈ reps, R ≠ R0 → ∀ m : ℕ, (mapPt (frobenius k13 13))^[m] R ≠ Q := by
      intro R hR hne m hm
      exact hne (hR0_uniq R ⟨hR, m, hm⟩)
    -- `Q ∉ redPts13 (divHom d B_{R0} - X)` by `Frob_13`-invariance of `redPts13`!
    have hQ_not_BR0 : Q ∉ redPts13 (divHom d (mapV d (algebraMap ℤ ℚ) (BR_fun R0)) hBR0Q - X) := by
      intro hQ_in
      -- Since `Q = Frob^m0 R0` and `Frob` is periodic on `S`, actually `R0 = Frob^n Q` too!
      -- Use a direct iterate lemma: `∀ n, Frob^n Q ∈ redPts13 D`.
      have hiter : ∀ (D : Stage2.Div ℚ) (n : ℕ) (P0 : QfPoint k13),
          P0 ∈ redPts13 D → (mapPt (frobenius k13 13))^[n] P0 ∈ redPts13 D := fun D n => by
        induction n with
        | zero => intro P0 h; exact h
        | succ n ih =>
          intro P0 h; rw [Function.iterate_succ_apply']; exact mapPt_frob13_mem_redPts13 D (ih P0 h)
      -- By `huniq`, `R0 ∈ S` and `Q = f^m0 R0`; find `n` with `f^n Q = R0` using `f` injective on `S`!
      -- Wait: `mapPt (frobenius k13 13)` maps `redPts13 D` into `redPts13 D`!
      -- So `Q ∈ redPts13 D` implies `f^n Q ∈ redPts13 D`; just prove `∃ n, f^n Q = R0` from finiteness of `S`!
      have hback : ∃ n : ℕ, (mapPt (frobenius k13 13))^[n] Q = R0 :=
        frob13_orbit_return S hS_frob (hreps_sub hR0_reps) hm0
      obtain ⟨n, hn⟩ := hback
      have hmem := hiter _ n Q hQ_in
      rw [hn] at hmem
      exact hBR0_not hmem
    constructor
    · intro hQ_notX
      -- Case A: `Q ∉ redPts13 X`!
      have hR0_notX : R0 ∉ redPts13 X := fun hR0_in => by
        have hiter : ∀ (n : ℕ) (P0 : QfPoint k13),
            P0 ∈ redPts13 X → (mapPt (frobenius k13 13))^[n] P0 ∈ redPts13 X := fun n => by
          induction n with
          | zero => intro P0 h; exact h
          | succ n ih => intro P0 h; rw [Function.iterate_succ_apply']; exact mapPt_frob13_mem_redPts13 X (ih P0 h)
        exact hQ_notX (hm0 ▸ hiter m0 R0 hR0_in)
      have hBR0_ne_Q : ¬ evalVZero (mapV d (Int.castRingHom k13) (BR_fun R0)) Q := by
        rw [← hm0, evalVZero_int_frob13]; exact hBR0_av hR0_notX
      have hPR0_ne_Q : ¬ evalVZero (mapV d2 (Int.castRingHom k13) (P R0)) Q :=
        (hP R0 hR0_reps Q hQS).1 ⟨m0, hm0⟩
      induction Q using Quotient.inductionOn with
      | h t =>
        change evalV (d + d2) (mapV (d + d2) (Int.castRingHom k13) B) t.x t.y t.z ≠ 0
        dsimp only [B]
        rw [mapV_sum, evalV_sum, Finset.sum_eq_single R0]
        · rw [mapV_mulV, evalV_mulV d d2 _ _ t.x t.y t.z t.hQ]
          exact mul_ne_zero hBR0_ne_Q hPR0_ne_Q
        · intro R hR hne
          rw [mapV_mulV, evalV_mulV d d2 _ _ t.x t.y t.z t.hQ]
          have h0 : evalV d2 (mapV d2 (Int.castRingHom k13) (P R)) t.x t.y t.z = 0 :=
            (hP R hR _ hQS).2 (hother R hR hne)
          rw [h0, mul_zero]
        · intro hnot; exact absurd hR0_reps hnot
    · intro hQX
      -- Case B: `Q ∈ redPts13 X` (so `Q ≠ S13_pt` is smooth!): use `Φ'_Q` with `A'_Q = A_Q * L_ref^d2`!
      have hQ_sm : Q ≠ S13_pt := hX_sm Q hQS hQX
      obtain ⟨AQ, hAQK, hAQ_bar, hAQ_mem, hAQ_disk, _⟩ :=
        exists_local_ref_form_O13 hX (d := d) (by omega) Q (hX_sm Q hQS)
      obtain ⟨Lref, hLref_bar, hLref_av⟩ := exists_linForm_avoiding_O13 {Q}
      have hLrefK : mapV 1 O13.subtype Lref ≠ 0 := fun h0 => hLref_bar (by
        ext j; have := congrFun h0 j; change ψ13 (Lref j) = 0
        rw [show Lref j = 0 from Subtype.ext this, map_zero])
      let P_ref : V d2 O13 := powV d2 Lref
      have hPref_bar : mapV d2 ψ13 P_ref ≠ 0 := by
        rw [mapV_powV]; exact powV_ne_zero_k13 d2 hLref_bar
      have hPrefK : mapV d2 O13.subtype P_ref ≠ 0 := by rw [mapV_powV]; exact powV_ne_zero d2 hLrefK
      let AQ' : V (d + d2) O13 := mulV d d2 AQ P_ref
      have hAQ'_bar : mapV (d + d2) ψ13 AQ' ≠ 0 := by rw [mapV_mulV]; exact mulV_ne_zero_k13 hAQ_bar hPref_bar
      have hAQ'K : mapV (d + d2) O13.subtype AQ' ≠ 0 := fun h0 => hAQ'_bar (by
        ext j; have := congrFun h0 j; change ψ13 (AQ' j) = 0
        rw [show AQ' j = 0 from Subtype.ext this, map_zero])
      have hdivAQ' : divHom (d + d2) (mapV (d + d2) O13.subtype AQ') hAQ'K =
          divHom d (mapV d O13.subtype AQ) hAQK + (d2 : ℤ) • divHom 1 (mapV 1 O13.subtype Lref) hLrefK := by
        have hm1 : mapV (d + d2) O13.subtype AQ' = mulV d d2 (mapV d O13.subtype AQ) (mapV d2 O13.subtype P_ref) :=
          mapV_mulV _ _ _ _ _
        rw [divHom_congr hm1 hAQ'K (mulV_ne_zero hAQK hPrefK),
          divHom_mulV d d2 _ _ hAQK hPrefK]
        congr 1
        have hp1 : mapV d2 O13.subtype P_ref = powV d2 (mapV 1 O13.subtype Lref) := mapV_powV _ _ _
        rw [divHom_congr hp1 hPrefK (powV_ne_zero d2 hLrefK),
          divHom_powV d2 (mapV 1 O13.subtype Lref) hLrefK, natCast_zsmul]
      have hAQ'_disk : ∀ v : Place Qbar, redPt13 (ptOfPlaceQbar v) = Q →
          divHom (d + d2) (mapV (d + d2) O13.subtype AQ') hAQ'K v = mapDiv (Rat.castHom Qbar) X v := by
        intro v hv
        rw [hdivAQ', Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hAQ_disk v hv]
        have hnotL : v ∉ (divHom 1 (mapV 1 O13.subtype Lref) hLrefK).support := fun hmem => by
          have hmem' : ptPlace (ptOfPlaceQbar v) ∈ (divHom 1 (mapV 1 O13.subtype Lref) hLrefK).support := by
            rwa [ptPlace_ptOfPlaceQbar]
          have h0 : evalVZero (mapV 1 ψ13 Lref) Q := by
            rw [← hv]
            exact evalVZero_redPt13_of_evalVZero Lref (evalVZero_of_ptPlace_mem_divHom hLrefK hmem')
          exact hLref_av Q (Finset.mem_singleton_self _) h0
        rw [Finsupp.notMem_support_iff.mp hnotL, mul_zero, add_zero]
      let T_avoid : Finset (QfPoint Qbar) :=
        (divHom (d + d2) (mapV (d + d2) O13.subtype AQ') hAQ'K).support.image ptOfPlaceQbar
      obtain ⟨P0, hP0_red, hP0_notT⟩ := exists_smooth_lift_avoiding Q hQ_sm T_avoid
      have hP0_notA' : ptPlace P0 ∉ (divHom (d + d2) (mapV (d + d2) O13.subtype AQ') hAQ'K).support :=
        fun hmem => hP0_notT (Finset.mem_image.mpr ⟨ptPlace P0, hmem, ptOfPlaceQbar_ptPlace P0⟩)
      have hP0_notA : ptPlace P0 ∉ (divHom d (mapV d O13.subtype AQ) hAQK).support := fun hmem => by
        apply hP0_notA'
        rw [hdivAQ', Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        have h1 := divHom_nonneg d (mapV d O13.subtype AQ) hAQK (ptPlace P0)
        have h2 := divHom_nonneg 1 (mapV 1 O13.subtype Lref) hLrefK (ptPlace P0)
        have hne := Finsupp.mem_support_iff.mp hmem
        simp only [Finsupp.zero_apply] at h1 h2
        have hmul : 0 ≤ (d2 : ℤ) * divHom 1 (mapV 1 O13.subtype Lref) hLrefK (ptPlace P0) :=
          mul_nonneg (Nat.cast_nonneg d2) h2
        omega
      have hP0_notLref : ¬ evalVZero (mapV d2 ψ13 P_ref) (redPt13 P0) := by
        rw [hP0_red]
        induction Q using Quotient.inductionOn with
        | h t =>
          change evalV d2 (mapV d2 ψ13 P_ref) t.x t.y t.z ≠ 0
          rw [mapV_powV, evalV_powV d2 _ t.hQ]
          exact pow_ne_zero d2 (hLref_av _ (Finset.mem_singleton_self _))
      -- Evaluate `v13 (normRes (ptPlace P0) (B / AQ')) = 1` term-by-term across `R ∈ reps`!
      have hterm : ∀ R ∈ reps,
          let fR := normRes (ptPlace P0) (toFuncField d (mapV d (Int.castRingHom Qbar) (BR_fun R)) /
            toFuncField d (mapV d O13.subtype AQ))
          let gR := normRes (ptPlace P0) (toFuncField d2 (mapV d2 (Int.castRingHom Qbar) (P R)) /
            toFuncField d2 (mapV d2 O13.subtype P_ref))
          v13 fR ≤ 1 ∧ v13 gR ≤ 1 ∧ (R = R0 → v13 fR = 1 ∧ v13 gR = 1) ∧ (R ≠ R0 → v13 gR < 1) := by
        intro R hR
        obtain ⟨hBRQ, hBR_mem, hBR_prim, _, _⟩ := hBR_spec R hR
        let BRO : V d O13 := mapV d (Int.castRingHom O13) (BR_fun R)
        have hBRO_bar : mapV d ψ13 BRO ≠ 0 := by
          have heq : mapV d ψ13 BRO = mapV d (Int.castRingHom k13) (BR_fun R) := by ext m; simp [BRO, mapV]
          rwa [heq]
        have hBROK : mapV d O13.subtype BRO ≠ 0 := fun h0 => hBRO_bar (by
          ext j; have := congrFun h0 j; change ψ13 (BRO j) = 0
          rw [show BRO j = 0 from Subtype.ext this, map_zero])
        have hBRO_eq : mapV d O13.subtype BRO = mapV d (Int.castRingHom Qbar) (BR_fun R) := by
          ext m; simp [BRO, mapV]
        have hBRO_mem : mapV d O13.subtype BRO ∈ homSpace d (mapDiv (Rat.castHom Qbar) X) := by
          have h1 : mapV d O13.subtype BRO = mapV d (Rat.castHom Qbar) (mapV d (algebraMap ℤ ℚ) (BR_fun R)) := by
            ext m; simp [BRO, mapV]
          rw [h1, ← hspan_eq]; exact Submodule.subset_span ⟨_, hBR_mem, rfl⟩
        have hcrit_f := v13_ratio_eval_le_one_and_eq_one_iff AQ BRO hAQ_bar hBRO_bar hAQK hBROK
          P0 (hP0_red.symm ▸ hQ_sm) hP0_notA
          (fun v hv => by rw [hAQ_disk v (hv.trans hP0_red)]; exact hBRO_mem hBROK v)
        let PRO : V d2 O13 := mapV d2 (Int.castRingHom O13) (P R)
        have hPRO_eq : mapV d2 O13.subtype PRO = mapV d2 (Int.castRingHom Qbar) (P R) := by
          ext m; simp [PRO, mapV]
        have hcrit_g := v13_normRes_divHomRatio_O13 PRO P_ref P0 hP0_notLref
        have hPRO_bar : mapV d2 ψ13 PRO = mapV d2 (Int.castRingHom k13) (P R) := by ext m; simp [PRO, mapV]
        dsimp only
        rw [← hBRO_eq, ← hPRO_eq]
        refine ⟨hcrit_f.1, hcrit_g.1, fun hReq => ?_, fun hRne => ?_⟩
        · subst hReq
          constructor
          · refine hcrit_f.2.mpr fun v hv => ?_
            rw [hAQ_disk v (hv.trans hP0_red)]
            by_contra hne
            apply hQ_not_BR0
            have hnn_sub : 0 ≤ divHom d (mapV d (algebraMap ℤ ℚ) (BR_fun R)) hBR0Q - X :=
              sub_nonneg.mpr (hBR0_mem hBR0Q)
            rw [redPts13_of_nonneg hnn_sub, Finset.mem_image]
            refine ⟨v, ?_, hv.trans hP0_red⟩
            rw [map_sub, mapDiv_divHom (Rat.castHom Qbar) _ hBR0Q, Finsupp.mem_support_iff, Finsupp.sub_apply]
            have h1 : mapV d (Rat.castHom Qbar) (mapV d (algebraMap ℤ ℚ) (BR_fun R)) =
                mapV d O13.subtype BRO := by ext m; simp [BRO, mapV]
            rw [divHom_congr h1 _ hBROK]; exact sub_ne_zero.mpr hne
          · refine hcrit_g.2.mpr ?_
            rw [hPRO_bar, hP0_red]; exact (hP R hR Q hQS).1 ⟨m0, hm0⟩
        · refine lt_of_le_of_ne hcrit_g.1 fun h1 => ?_
          have hnot0 := hcrit_g.2.mp h1
          rw [hPRO_bar, hP0_red] at hnot0
          exact hnot0 ((hP R hR Q hQS).2 (hother R hR hRne))
      -- Sum in `O13` and evaluate `v13` of `normRes (ptPlace P0) (B / AQ')`!
      have hB_ratio_eq : normRes (ptPlace P0) (toFuncField (d + d2) (mapV (d + d2) (Int.castRingHom Qbar) B) /
            toFuncField (d + d2) (mapV (d + d2) O13.subtype AQ')) =
          ∑ R ∈ reps,
            normRes (ptPlace P0) (toFuncField d (mapV d (Int.castRingHom Qbar) (BR_fun R)) /
              toFuncField d (mapV d O13.subtype AQ)) *
            normRes (ptPlace P0) (toFuncField d2 (mapV d2 (Int.castRingHom Qbar) (P R)) /
              toFuncField d2 (mapV d2 O13.subtype P_ref)) := by
        have hP0_evA'_ne : ¬ evalVZero (mapV (d + d2) O13.subtype AQ') P0 := fun h0 =>
          hP0_notA' (ptPlace_mem_divHom_of_evalVZero hAQ'K h0)
        have hP0_evA_ne : ¬ evalVZero (mapV d O13.subtype AQ) P0 := fun h0 =>
          hP0_notA (ptPlace_mem_divHom_of_evalVZero hAQK h0)
        have hP0_evPref_ne : ¬ evalVZero (mapV d2 O13.subtype P_ref) P0 := fun h0 =>
          hP0_notLref (evalVZero_redPt13_of_evalVZero P_ref h0)
        induction P0 using Quotient.inductionOn with
        | h t =>
          have hA'ne : evalV (d + d2) (mapV (d + d2) O13.subtype AQ') t.x t.y t.z ≠ 0 := hP0_evA'_ne
          have hAne : evalV d (mapV d O13.subtype AQ) t.x t.y t.z ≠ 0 := hP0_evA_ne
          have hPne : evalV d2 (mapV d2 O13.subtype P_ref) t.x t.y t.z ≠ 0 := hP0_evPref_ne
          change normRes (ptPlace (mkPt t.x t.y t.z t.hne t.hQ)) _ =
            ∑ R ∈ reps, normRes (ptPlace (mkPt t.x t.y t.z t.hne t.hQ)) _ *
              normRes (ptPlace (mkPt t.x t.y t.z t.hne t.hQ)) _
          rw [normRes_ptPlace_divHomRatio _ _ t.hne t.hQ hA'ne]
          simp_rw [normRes_ptPlace_divHomRatio _ _ t.hne t.hQ hAne,
            normRes_ptPlace_divHomRatio _ _ t.hne t.hQ hPne]
          have hAQ'_ev : evalV (d + d2) (mapV (d + d2) O13.subtype AQ') t.x t.y t.z =
              evalV d (mapV d O13.subtype AQ) t.x t.y t.z *
              evalV d2 (mapV d2 O13.subtype P_ref) t.x t.y t.z := by
            rw [show mapV (d + d2) O13.subtype AQ' =
                mulV d d2 (mapV d O13.subtype AQ) (mapV d2 O13.subtype P_ref) from mapV_mulV _ _ _ _ _,
              evalV_mulV d d2 _ _ t.x t.y t.z t.hQ]
          dsimp only [B]
          rw [hAQ'_ev, mapV_sum, evalV_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun R _ => ?_
          rw [mapV_mulV, evalV_mulV d d2 _ _ t.x t.y t.z t.hQ, div_mul_div_comm]
      have hB_v13 : v13 (normRes (ptPlace P0) (toFuncField (d + d2) (mapV (d + d2) (Int.castRingHom Qbar) B) /
            toFuncField (d + d2) (mapV (d + d2) O13.subtype AQ'))) = 1 := by
        rw [hB_ratio_eq, ← Finset.add_sum_erase _ _ hR0_reps]
        have hR0_val : v13 (normRes (ptPlace P0) (toFuncField d (mapV d (Int.castRingHom Qbar) (BR_fun R0)) /
              toFuncField d (mapV d O13.subtype AQ)) *
            normRes (ptPlace P0) (toFuncField d2 (mapV d2 (Int.castRingHom Qbar) (P R0)) /
              toFuncField d2 (mapV d2 O13.subtype P_ref))) = 1 := by
          have ht := (hterm R0 hR0_reps).2.2.1 rfl
          rw [map_mul, ht.1, ht.2, mul_one]
        have hrest_lt : v13 (∑ R ∈ reps.erase R0,
            normRes (ptPlace P0) (toFuncField d (mapV d (Int.castRingHom Qbar) (BR_fun R)) /
              toFuncField d (mapV d O13.subtype AQ)) *
            normRes (ptPlace P0) (toFuncField d2 (mapV d2 (Int.castRingHom Qbar) (P R)) /
              toFuncField d2 (mapV d2 O13.subtype P_ref))) < 1 := by
          refine Valuation.map_sum_lt v13 (by norm_num) fun R hR => ?_
          have hht := hterm R (Finset.mem_of_mem_erase hR)
          rw [map_mul]
          calc v13 _ * v13 _ ≤ 1 * v13 _ := mul_le_mul_of_nonneg_right hht.1 zero_le
            _ = v13 _ := one_mul _
            _ < 1 := hht.2.2.2 (Finset.ne_of_mem_erase hR)
        rw [Valuation.map_add_eq_of_lt_left v13 (hR0_val.symm ▸ hrest_lt), hR0_val]
      -- `v13 (B / AQ') = 1` implies `B` is primitive mod 13 (and `hBQ : B_Q ≠ 0`)!
      have hB_ne : B ≠ 0 := fun h0 => by
        rw [h0, mapV_zero, map_zero, zero_div, normRes_ptPlace_zero, map_zero] at hB_v13
        exact zero_ne_one hB_v13
      have hB_prim : mapV (d + d2) (Int.castRingHom k13) B ≠ 0 := by
        obtain ⟨kp, B0, hB0_eq, hB0_prim⟩ := exists_prim13_of_V_int hB_ne
        by_cases hkp : kp = 0
        · subst hkp; simp only [pow_zero, one_smul] at hB0_eq; rwa [hB0_eq]
        · exfalso
          let B0O : V (d + d2) O13 := mapV (d + d2) (Int.castRingHom O13) B0
          have hB0O_bar : mapV (d + d2) ψ13 B0O ≠ 0 := by
            have heq : mapV (d + d2) ψ13 B0O = mapV (d + d2) (Int.castRingHom k13) B0 := by ext m; simp [B0O, mapV]
            rwa [heq]
          have hB0K : mapV (d + d2) O13.subtype B0O ≠ 0 := fun h0 => hB0O_bar (by
            ext j; have := congrFun h0 j; change ψ13 (B0O j) = 0
            rw [show B0O j = 0 from Subtype.ext this, map_zero])
          have hB0_Qmem : mapV (d + d2) (algebraMap ℤ ℚ) B0 ∈ homSpace (d + d2) X := by
            have h1 := hB_mem
            rw [hB0_eq, mapV_smul] at h1
            have h2 := Submodule.smul_mem (homSpace (d + d2) X) (((13 : ℚ) ^ kp)⁻¹) h1
            simp only [map_pow, map_ofNat] at h2
            rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero kp (by norm_num)), one_smul] at h2
          have hB0_Qbar : mapV (d + d2) O13.subtype B0O ∈ homSpace (d + d2) (mapDiv (Rat.castHom Qbar) X) := by
            have h1 : mapV (d + d2) O13.subtype B0O =
                mapV (d + d2) (Rat.castHom Qbar) (mapV (d + d2) (algebraMap ℤ ℚ) B0) := by
              ext m; simp [B0O, mapV]
            rw [h1, ← homSpace_mapDiv_eq_span hX (by omega)]
            exact Submodule.subset_span ⟨_, hB0_Qmem, rfl⟩
          have hcrit := v13_ratio_eval_le_one_and_eq_one_iff AQ' B0O hAQ'_bar hB0O_bar hAQ'K hB0K
            P0 (hP0_red.symm ▸ hQ_sm) hP0_notA'
            (fun v hv => by rw [hAQ'_disk v (hv.trans hP0_red)]; exact hB0_Qbar hB0K v)
          have hratio : normRes (ptPlace P0) (toFuncField (d + d2) (mapV (d + d2) (Int.castRingHom Qbar) B) /
                toFuncField (d + d2) (mapV (d + d2) O13.subtype AQ')) =
              ((13 : Qbar) ^ kp) * normRes (ptPlace P0) (toFuncField (d + d2) (mapV (d + d2) O13.subtype B0O) /
                toFuncField (d + d2) (mapV (d + d2) O13.subtype AQ')) := by
            have hP0_evA'_ne : ¬ evalVZero (mapV (d + d2) O13.subtype AQ') P0 := fun h0 =>
              hP0_notA' (ptPlace_mem_divHom_of_evalVZero hAQ'K h0)
            induction P0 using Quotient.inductionOn with
            | h t =>
              have hA'ne : evalV (d + d2) (mapV (d + d2) O13.subtype AQ') t.x t.y t.z ≠ 0 := hP0_evA'_ne
              change normRes (ptPlace (mkPt t.x t.y t.z t.hne t.hQ)) _ =
                _ * normRes (ptPlace (mkPt t.x t.y t.z t.hne t.hQ)) _
              rw [normRes_ptPlace_divHomRatio _ _ t.hne t.hQ hA'ne,
                normRes_ptPlace_divHomRatio _ _ t.hne t.hQ hA'ne]
              have hB_sc : mapV (d + d2) (Int.castRingHom Qbar) B =
                  ((13 : Qbar) ^ kp) • mapV (d + d2) O13.subtype B0O := by
                ext m; simp [B0O, hB0_eq, mapV]
              rw [hB_sc, evalV_smul, mul_div_assoc]
          have hlt1 : v13 (normRes (ptPlace P0) (toFuncField (d + d2) (mapV (d + d2) (Int.castRingHom Qbar) B) /
              toFuncField (d + d2) (mapV (d + d2) O13.subtype AQ'))) < 1 := by
            rw [hratio, map_mul, map_pow]
            calc v13 (13 : Qbar) ^ kp * _ ≤ v13 (13 : Qbar) ^ kp * 1 :=
                  mul_le_mul_of_nonneg_left hcrit.1 zero_le
              _ = v13 (13 : Qbar) ^ kp := mul_one _
              _ < 1 := pow_lt_one₀ zero_le v13_thirteen_lt_one hkp
          rw [hB_v13] at hlt1; exact lt_irrefl _ hlt1
      have hBQ : mapV (d + d2) (algebraMap ℤ ℚ) B ≠ 0 := fun h0 => hB_ne (by
        ext m; exact Int.cast_injective (α := ℚ) (congrFun h0 m))
      let BO : V (d + d2) O13 := mapV (d + d2) (Int.castRingHom O13) B
      have hBO_bar : mapV (d + d2) ψ13 BO ≠ 0 := by
        have heq : mapV (d + d2) ψ13 BO = mapV (d + d2) (Int.castRingHom k13) B := by ext m; simp [BO, mapV]
        rwa [heq]
      have hBOK : mapV (d + d2) O13.subtype BO ≠ 0 := fun h0 => hBO_bar (by
        ext j; have := congrFun h0 j; change ψ13 (BO j) = 0
        rw [show BO j = 0 from Subtype.ext this, map_zero])
      have hBO_mem : mapV (d + d2) O13.subtype BO ∈ homSpace (d + d2) (mapDiv (Rat.castHom Qbar) X) := by
        have h1 : mapV (d + d2) O13.subtype BO =
            mapV (d + d2) (Rat.castHom Qbar) (mapV (d + d2) (algebraMap ℤ ℚ) B) := by
          ext m; simp [BO, mapV]
        rw [h1, ← homSpace_mapDiv_eq_span hX (by omega)]
        exact Submodule.subset_span ⟨_, hB_mem, rfl⟩
      have hcrit := v13_ratio_eval_le_one_and_eq_one_iff AQ' BO hAQ'_bar hBO_bar hAQ'K hBOK
        P0 (hP0_red.symm ▸ hQ_sm) hP0_notA'
        (fun v hv => by rw [hAQ'_disk v (hv.trans hP0_red)]; exact hBO_mem hBOK v)
      have hBO_eq : mapV (d + d2) O13.subtype BO = mapV (d + d2) (Int.castRingHom Qbar) B := by
        ext m; simp [BO, mapV]
      have hdisk_eq := hcrit.2.mp (by rwa [hBO_eq])
      refine ⟨hBQ, fun hmem => ?_⟩
      have hnn_sub : 0 ≤ divHom (d + d2) (mapV (d + d2) (algebraMap ℤ ℚ) B) hBQ - X :=
        sub_nonneg.mpr (hB_mem hBQ)
      rw [redPts13_of_nonneg hnn_sub, Finset.mem_image] at hmem
      rcases hmem with ⟨v, hv, hv_red⟩
      rw [map_sub, mapDiv_divHom (Rat.castHom Qbar) _ hBQ, Finsupp.mem_support_iff, Finsupp.sub_apply] at hv
      have h1 : mapV (d + d2) (Rat.castHom Qbar) (mapV (d + d2) (algebraMap ℤ ℚ) B) =
          mapV (d + d2) O13.subtype BO := by ext m; simp [BO, mapV]
      have h2 := hdisk_eq v (hv_red.trans hP0_red.symm)
      rw [hAQ'_disk v hv_red] at h2
      rw [divHom_congr h1 _ hBOK, h2, sub_self] at hv
      exact hv rfl
  -- Extract `hBQ : B_Q ≠ 0` from any `Q0 ∈ S`!
  obtain ⟨Q0, hQ0S⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty
  have hBQ : mapV (d + d2) (algebraMap ℤ ℚ) B ≠ 0 := by
    by_cases hQ0X : Q0 ∈ redPts13 X
    · exact ((hB_at_Q Q0 hQ0S).2 hQ0X).1
    · have hne := (hB_at_Q Q0 hQ0S).1 hQ0X
      intro h0
      have hB0 : B = 0 := by ext m; exact Int.cast_injective (α := ℚ) (congrFun h0 m)
      apply hne; rw [hB0, mapV_zero]
      induction Q0 using Quotient.inductionOn with
      | h t => change evalV (d + d2) 0 t.x t.y t.z = 0; simp [evalV]
  refine ⟨B, hBQ, hB_mem, fun Q hQS => ?_, fun Q hQS hnot => (hB_at_Q Q hQS).1 hnot⟩
  by_cases hQX : Q ∈ redPts13 X
  · obtain ⟨hBQ', hnot⟩ := (hB_at_Q Q hQS).2 hQX
    exact hnot
  · have hne := (hB_at_Q Q hQS).1 hQX
    intro hmem
    rcases Finset.mem_union.mp (redPts13_sub_subset _ X hmem) with hBmem | hXmem
    · rw [redPts13_of_nonneg (divHom_nonneg _ _ _), Finset.mem_image] at hBmem
      rcases hBmem with ⟨v, hv, hv_red⟩
      rw [mapDiv_divHom (Rat.castHom Qbar) _ hBQ] at hv
      let BO : V (d + d2) O13 := mapV (d + d2) (Int.castRingHom O13) B
      have hmap_eq : mapV (d + d2) (Rat.castHom Qbar) (mapV (d + d2) (algebraMap ℤ ℚ) B) =
          mapV (d + d2) O13.subtype BO := by ext m; simp [BO, mapV]
      have hBOK : mapV (d + d2) O13.subtype BO ≠ 0 := hmap_eq ▸ fun h0 => hBQ (by
        ext m; exact (Rat.castHom Qbar).injective ((congrFun h0 m).trans (map_zero _).symm))
      rw [divHom_congr hmap_eq _ hBOK, ← ptPlace_ptOfPlaceQbar v] at hv
      have h0 := evalVZero_redPt13_of_evalVZero BO (evalVZero_of_ptPlace_mem_divHom hBOK hv)
      rw [hv_red] at h0
      have heq : mapV (d + d2) ψ13 BO = mapV (d + d2) (Int.castRingHom k13) B := by ext m; simp [BO, mapV]
      rw [heq] at h0; exact hne h0
    · exact hQX hXmem

/-- **`q = 13` Moving Lemma (`exists_moving_func_13`)**:
For any `D : Div0 ℚ` with `SmoothAt13 D.1` and ANY `E : Stage2.Div ℚ`, there exists
`f : (QfFuncField ℚ)ˣ` such that `D.1 + divFuncRaw f` is BOTH `SmoothAt13` AND has
`DisjRed13 (D.1 + divFuncRaw f) E`! -/
theorem exists_moving_func_13 (D : Div0 ℚ) (hD_sm : SmoothAt13 D.1) (E : Stage2.Div ℚ) :
    ∃ f : (QfFuncField ℚ)ˣ,
      SmoothAt13 (D.1 + divFuncRaw f) ∧ DisjRed13 (D.1 + divFuncRaw f) E := by
  let S : Finset (QfPoint k13) := redPts13 E ∪ {S13_pt}
  have hS_frob : ∀ Q ∈ S, mapPt (frobenius k13 13) Q ∈ S := by
    intro Q hQ
    rcases Finset.mem_union.mp hQ with hE | hS13
    · exact Finset.mem_union_left _ (mapPt_frob13_mem_redPts13 E hE)
    · rw [Finset.mem_singleton.mp hS13, mapPt_frob13_S13_pt]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  obtain ⟨reps, d2, P, hreps_sub, huniq, hP⟩ := exists_orbit_separator_int S hS_frob
  let Dp := divPosPart D.1
  let Dn := divNegPart D.1
  have hDp_nn : 0 ≤ Dp := divPosPart_nonneg _
  have hDn_nn : 0 ≤ Dn := divNegPart_nonneg _
  have hdeg_eq : degDiv Dp = degDiv Dn := by
    have h0 : degDiv D.1 = 0 := D.2
    rw [← divPosPart_sub_divNegPart D.1, map_sub] at h0
    dsimp only [Dp, Dn]; omega
  have hDp_sm : ∀ Q ∈ S, Q ∈ redPts13 Dp → Q ≠ S13_pt := fun Q _ hQ heq =>
    hD_sm (redPts13_divPosPart_subset D.1 (heq ▸ hQ))
  have hDn_sm : ∀ Q ∈ S, Q ∈ redPts13 Dn → Q ≠ S13_pt := fun Q _ hQ heq =>
    hD_sm (redPts13_divNegPart_subset D.1 (heq ▸ hQ))
  let d : ℕ := (degDiv Dp).toNat + 2
  obtain ⟨Bp, hBpQ, _, hBp_av, _⟩ := exists_avoiding_form_eff_13 hDp_nn S hS_frob hDp_sm
    (d := d) le_rfl hreps_sub huniq hP
  obtain ⟨Bn, hBnQ, _, hBn_av, _⟩ := exists_avoiding_form_eff_13 hDn_nn S hS_frob hDn_sm
    (d := d) (by dsimp only [d]; rw [hdeg_eq]) hreps_sub huniq hP
  let f : (QfFuncField ℚ)ˣ :=
    toFuncFieldUnit (d + d2) (mapV (d + d2) (algebraMap ℤ ℚ) Bn) hBnQ /
    toFuncFieldUnit (d + d2) (mapV (d + d2) (algebraMap ℤ ℚ) Bp) hBpQ
  have hdiv_eq : D.1 + divFuncRaw f =
      (divHom (d + d2) (mapV (d + d2) (algebraMap ℤ ℚ) Bn) hBnQ - Dn) -
      (divHom (d + d2) (mapV (d + d2) (algebraMap ℤ ℚ) Bp) hBpQ - Dp) := by
    have hf_div : divFuncRaw f =
        divHom (d + d2) (mapV (d + d2) (algebraMap ℤ ℚ) Bn) hBnQ -
        divHom (d + d2) (mapV (d + d2) (algebraMap ℤ ℚ) Bp) hBpQ := by
      ext v; simp [f, divHom, divFuncRaw_apply, ordAt_div]
    rw [hf_div]
    conv_lhs => rw [← divPosPart_sub_divNegPart D.1]
    abel
  have hnot_S : ∀ Q ∈ S, Q ∉ redPts13 (D.1 + divFuncRaw f) := by
    intro Q hQS hmem
    rw [hdiv_eq] at hmem
    rcases Finset.mem_union.mp (redPts13_sub_subset _ _ hmem) with hn | hp
    · exact hBn_av Q hQS hn
    · exact hBp_av Q hQS hp
  refine ⟨f, hnot_S S13_pt (Finset.mem_union_right _ (Finset.mem_singleton_self _)), ?_⟩
  rw [DisjRed13, Finset.disjoint_right]
  intro Q hQE
  exact hnot_S Q (Finset.mem_union_left _ hQE)

/-! ## Section 4: `q = 13` Gauss-Norm Unit Evaluation Lemma (NO Smoothness Hypothesis!) -/

private lemma ordAt_const_map_13 {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (φ : F →+* QfFuncField F) (hφ : φ = algebraMap F (QfFuncField F))
    (v : Place F) {c : F} (hc : c ≠ 0) :
    ordAt v (Units.map φ.toMonoidHom (Units.mk0 c hc)) = 0 := by
  subst hφ
  have heq : Units.map (algebraMap F (QfFuncField F)).toMonoidHom (Units.mk0 c hc) =
      Units.mk0 (algebraMap F (QfFuncField F) c) (by
        intro h0; exact hc ((algebraMap F (QfFuncField F)).injective (by rwa [map_zero]))) :=
    Units.ext rfl
  rw [heq]; exact ordAt_const v hc

private lemma ordAt_const_rat_13 (v : Place ℚ) {c : ℚ} (hc : c ≠ 0) :
    ordAt v (Units.map (algebraMap ℚ (QfFuncField ℚ)).toMonoidHom (Units.mk0 c hc)) = 0 :=
  ordAt_const_map_13 (algebraMap ℚ (QfFuncField ℚ)) (Subsingleton.elim _ _) v hc

private lemma toFuncField_smul_map_13 {F : Type*} [Field F] {d : ℕ}
    (φ : F →+* QfFuncField F) (hφ : φ = algebraMap F (QfFuncField F))
    (c : F) (g : V d F) :
    toFuncField d (c • g) = φ c * toFuncField d g := by
  subst hφ; rw [LinearMap.map_smul, Algebra.smul_def]

private lemma toFuncField_smul_rat_13 {d : ℕ} (c : ℚ) (g : V d ℚ) :
    toFuncField d (c • g) = algebraMap ℚ (QfFuncField ℚ) c * toFuncField d g :=
  toFuncField_smul_map_13 (algebraMap ℚ (QfFuncField ℚ)) (Subsingleton.elim _ _) c g

/-- **`q = 13` Gauss-Norm Unit Evaluation Lemma**:
For ANY `f : (QfFuncField ℚ)ˣ` and ANY `E : Div0 ℚ` with `DisjRed13 (divFuncRaw f) E.1`
(NO `SmoothAt13` hypothesis on either `f` or `E`!), `padicValRat 13 (evalDiv f E.1) = 0`! -/
theorem padicValRat_evalDiv_eq_zero_of_disjRed13 (f : (QfFuncField ℚ)ˣ) (E : Div0 ℚ)
    (hdisj : DisjRed13 (divFuncRaw f) E.1) :
    padicValRat 13 (evalDiv f E.1) = 0 := by
  let S : Finset (QfPoint k13) := redPts13 E.1
  by_cases hSE : S = ∅
  · have hE0 : E.1 = 0 := by
      ext v
      by_contra hne
      have hmap_ne : mapDiv (Rat.castHom Qbar) E.1 ≠ 0 := fun h0 =>
        hne (congrFun (congrArg DFunLike.coe (mapDiv_injective (Rat.castHom Qbar) (h0.trans (map_zero _).symm))) v)
      obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr hmap_ne
      have hmem : redPt13 (ptOfPlaceQbar w) ∈ S := mem_redPts13_of_support hw
      rw [hSE] at hmem; exact Finset.notMem_empty _ hmem
    rw [hE0, evalDiv_zero, padicValRat.one]
  have hS_frob : ∀ Q ∈ S, mapPt (frobenius k13 13) Q ∈ S := fun Q hQ =>
    mapPt_frob13_mem_redPts13 E.1 hQ
  obtain ⟨reps, d2, P, hreps_sub, huniq, hP⟩ := exists_orbit_separator_int S hS_frob
  let Fn := divNegPart (divFuncRaw f)
  let Fp := divPosPart (divFuncRaw f)
  have hFn_nn : 0 ≤ Fn := divNegPart_nonneg _
  have hFp_nn : 0 ≤ Fp := divPosPart_nonneg _
  have hFn_disj : ∀ Q ∈ S, Q ∉ redPts13 Fn := fun Q hQS hQFn =>
    Finset.disjoint_right.mp hdisj hQS (redPts13_divNegPart_subset (divFuncRaw f) hQFn)
  let d : ℕ := (degDiv Fn).toNat + 2
  obtain ⟨B, hBQ, hB_mem, _, hB_av⟩ := exists_avoiding_form_eff_13 hFn_nn S hS_frob
    (fun Q hQS hQFn => absurd hQFn (hFn_disj Q hQS)) (d := d) le_rfl hreps_sub huniq hP
  -- Construct `g ∈ V (d + d2) ℚ` with `toFuncField (d + d2) g = f * toFuncField (d + d2) B`!
  have hfB_mem : f.val * toFuncField (d + d2) (mapV (d + d2) (algebraMap ℤ ℚ) B) ∈
      rrSpace ((d + d2) • H_Z ℚ) := by
    intro h0 p
    have hu : Units.mk0 (f.val * toFuncField (d + d2) (mapV (d + d2) (algebraMap ℤ ℚ) B)) h0 =
        f * toFuncFieldUnit (d + d2) (mapV (d + d2) (algebraMap ℤ ℚ) B) hBQ := by ext; rfl
    rw [hu, ordAt_mul]
    have hBh := hB_mem hBQ p
    have hfp := congrFun (congrArg DFunLike.coe (divPosPart_sub_divNegPart (divFuncRaw f)).symm) p
    have hFpp : 0 ≤ Fp p := hFp_nn p
    simp only [divHom, Finsupp.add_apply, Finsupp.sub_apply, divFuncRaw_apply,
      Finsupp.smul_apply, nsmul_eq_mul] at hBh hfp ⊢
    dsimp only [Fn, Fp] at hBh hFpp
    omega
  obtain ⟨g, hg_eq⟩ := toFuncField_surj_rrSpace (d + d2) hfB_mem
  have hg_ne : g ≠ 0 := fun h0 => mul_ne_zero f.ne_zero (toFuncFieldUnit (d + d2) _ hBQ).ne_zero
    (by change f.val * toFuncField (d + d2) _ = 0; rw [← hg_eq, h0, map_zero])
  -- Scale `g` to primitive `A ∈ V (d + d2) ℤ` mod 13!
  let N : ℕ := ∏ m : ReducedMon (d + d2), (g m).den
  have hN_pos : 0 < N := Finset.prod_pos fun m _ => (g m).pos
  let AZ0 : V (d + d2) ℤ := fun m => (g m * (N : ℚ)).num
  have hAZ0_eq : mapV (d + d2) (algebraMap ℤ ℚ) AZ0 = (N : ℚ) • g := by
    ext m
    change ((AZ0 m : ℤ) : ℚ) = (N : ℚ) * g m
    have hdvd : (g m).den ∣ N := Finset.dvd_prod_of_mem (fun m => (g m).den) (Finset.mem_univ m)
    rcases hdvd with ⟨k, hk⟩
    have hrat : g m * (N : ℚ) = (((g m).num * (k : ℤ) : ℤ) : ℚ) := by
      rw [hk, Nat.cast_mul, ← mul_assoc]
      have h1 : g m * ((g m).den : ℚ) = ((g m).num : ℚ) := by exact_mod_cast Rat.mul_den_eq_num (g m)
      rw [h1]; push_cast; ring
    dsimp only [AZ0]; rw [hrat, Rat.num_intCast, ← hrat, mul_comm]
  have hAZ0_ne : AZ0 ≠ 0 := fun h0 => smul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)) hg_ne
    (by rw [← hAZ0_eq, h0, mapV_zero])
  obtain ⟨kp, A, hA_sc, hA_prim⟩ := exists_prim13_of_V_int hAZ0_ne
  let c : ℚ := (N : ℚ) / ((13 : ℚ) ^ kp)
  have hc_ne : c ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)) (pow_ne_zero kp (by norm_num))
  have hAQ_eq : mapV (d + d2) (algebraMap ℤ ℚ) A = c • g := by
    have h1 : mapV (d + d2) (algebraMap ℤ ℚ) AZ0 = ((13 : ℚ) ^ kp) • mapV (d + d2) (algebraMap ℤ ℚ) A := by
      rw [hA_sc, mapV_smul]; simp
    rw [hAZ0_eq] at h1
    ext m
    have hm := congrFun h1 m
    simp only [Pi.smul_apply, smul_eq_mul, c] at hm ⊢
    field_simp [pow_ne_zero kp (by norm_num : (13 : ℚ) ≠ 0)]
    linear_combination -hm
  have hAQ : mapV (d + d2) (algebraMap ℤ ℚ) A ≠ 0 := by rw [hAQ_eq]; exact smul_ne_zero hc_ne hg_ne
  -- Therefore `f = c⁻¹ * (A / B)` and `divHom A = divFuncRaw f + divHom B`!
  let u : (QfFuncField ℚ)ˣ :=
    toFuncFieldUnit (d + d2) (mapV (d + d2) (algebraMap ℤ ℚ) A) hAQ /
    toFuncFieldUnit (d + d2) (mapV (d + d2) (algebraMap ℤ ℚ) B) hBQ
  have hf_eq : f = Units.map (algebraMap ℚ (QfFuncField ℚ)).toMonoidHom (Units.mk0 c⁻¹ (inv_ne_zero hc_ne)) * u := by
    apply Units.ext
    change f.val = algebraMap ℚ (QfFuncField ℚ) c⁻¹ *
      (toFuncField (d + d2) (mapV (d + d2) (algebraMap ℤ ℚ) A) /
       toFuncField (d + d2) (mapV (d + d2) (algebraMap ℤ ℚ) B))
    have hBff : toFuncField (d + d2) (mapV (d + d2) (algebraMap ℤ ℚ) B) ≠ 0 :=
      (toFuncFieldUnit (d + d2) _ hBQ).ne_zero
    have hsm : toFuncField (d + d2) (mapV (d + d2) (algebraMap ℤ ℚ) A) =
        algebraMap ℚ (QfFuncField ℚ) c * toFuncField (d + d2) g := by
      rw [hAQ_eq, toFuncField_smul_rat_13]
    rw [hsm, mul_div_assoc, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hc_ne, map_one, one_mul, hg_eq, mul_div_cancel_right₀ _ hBff]
  have hdivA_eq : divHom (d + d2) (mapV (d + d2) (algebraMap ℤ ℚ) A) hAQ =
      divFuncRaw f + divHom (d + d2) (mapV (d + d2) (algebraMap ℤ ℚ) B) hBQ := by
    ext v
    have h1 := congrFun (congrArg DFunLike.coe (show divFuncRaw f = divFuncRaw u by
      ext w; rw [hf_eq, divFuncRaw_apply, divFuncRaw_apply, ordAt_mul,
        ordAt_const_rat_13 w (inv_ne_zero hc_ne), zero_add])) v
    simp only [u, divHom, divFuncRaw_apply, ordAt_div, Finsupp.add_apply] at h1 ⊢
    omega
  -- Show `¬ evalVZero (A mod 13) (redPt13 P_v)` for ALL `P_v : QfPoint Qbar` with `redPt13 P_v ∈ S`!
  let AO : V (d + d2) O13 := mapV (d + d2) (Int.castRingHom O13) A
  let BO : V (d + d2) O13 := mapV (d + d2) (Int.castRingHom O13) B
  have hAO_bar : mapV (d + d2) ψ13 AO ≠ 0 := by
    have heq : mapV (d + d2) ψ13 AO = mapV (d + d2) (Int.castRingHom k13) A := by ext m; simp [AO, mapV]
    rwa [heq]
  have hAOK : mapV (d + d2) O13.subtype AO ≠ 0 := fun h0 => hAO_bar (by
    ext j; have := congrFun h0 j; change ψ13 (AO j) = 0
    rw [show AO j = 0 from Subtype.ext this, map_zero])
  have hA_av : ∀ P_v : QfPoint Qbar, redPt13 P_v ∈ S → ¬ evalVZero (mapV (d + d2) ψ13 AO) (redPt13 P_v) := by
    intro P_v hPvS
    refine evalV_ne_zero_of_notMem_redPts13_divHom AO hAO_bar hAOK P_v ?_
    intro hmem
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨v, hv, hv_red⟩
    have hA_in : redPt13 P_v ∈ redPts13 (divHom (d + d2) (mapV (d + d2) (algebraMap ℤ ℚ) A) hAQ) := by
      rw [redPts13_of_nonneg (divHom_nonneg _ _ _), Finset.mem_image]
      refine ⟨v, ?_, hv_red⟩
      rw [mapDiv_divHom (Rat.castHom Qbar) _ hAQ]
      have heq : mapV (d + d2) (Rat.castHom Qbar) (mapV (d + d2) (algebraMap ℤ ℚ) A) =
          mapV (d + d2) O13.subtype AO := by ext m; simp [AO, mapV]
      rwa [divHom_congr heq _ hAOK]
    rw [hdivA_eq] at hA_in
    rcases Finset.mem_union.mp (redPts13_add_subset _ _ hA_in) with hQf | hQB
    · exact Finset.disjoint_right.mp hdisj hPvS hQf
    · rw [redPts13_of_nonneg (divHom_nonneg _ _ _), Finset.mem_image] at hQB
      rcases hQB with ⟨w, hw, hw_red⟩
      rw [mapDiv_divHom (Rat.castHom Qbar) _ hBQ] at hw
      have hBOK : mapV (d + d2) O13.subtype BO ≠ 0 := fun h0 => hBQ (by
        ext m; have := congrFun h0 m; change ((B m : ℤ) : Qbar) = 0 at this
        have hz : B m = 0 := Int.cast_injective (α := Qbar) (this.trans (Int.cast_zero (R := Qbar)).symm)
        simp [mapV, hz])
      have heq : mapV (d + d2) (Rat.castHom Qbar) (mapV (d + d2) (algebraMap ℤ ℚ) B) =
          mapV (d + d2) O13.subtype BO := by ext m; simp [BO, mapV]
      rw [divHom_congr heq _ hBOK, ← ptPlace_ptOfPlaceQbar w] at hw
      have h0 := evalVZero_redPt13_of_evalVZero BO (evalVZero_of_ptPlace_mem_divHom hBOK hw)
      rw [hw_red] at h0
      have hBbar : mapV (d + d2) ψ13 BO = mapV (d + d2) (Int.castRingHom k13) B := by ext m; simp [BO, mapV]
      rw [hBbar] at h0
      exact hB_av _ hPvS (hFn_disj _ hPvS) h0
  -- Conclude `v13 (evalDiv f E.1 : Qbar) = 1` via `evalDiv_mapDiv` + `v13_normRes_divHomRatio_O13`!
  have hdisj_fE : Disjoint (divFuncRaw f).support E.1.support := disjoint_of_disjRed13 hdisj
  have hdisj_uE : Disjoint (divFuncRaw u).support E.1.support := by
    have hdiv_u : divFuncRaw u = divFuncRaw f := by
      ext v; rw [hf_eq, divFuncRaw_apply, divFuncRaw_apply, ordAt_mul,
        ordAt_const_rat_13 v (inv_ne_zero hc_ne), zero_add]
    rwa [hdiv_u]
  have hev_eq : evalDiv f E.1 = evalDiv u E.1 := by
    have hc_ord : ∀ v : Place ℚ,
        ordAt v (Units.map (algebraMap ℚ (QfFuncField ℚ)).toMonoidHom (Units.mk0 c⁻¹ (inv_ne_zero hc_ne))) = 0 :=
      fun v => ordAt_const_rat_13 v (inv_ne_zero hc_ne)
    rw [hf_eq, evalDiv_mul _ _ (fun v _ => hc_ord v) (ordAt_eq_zero_of_disj_13 hdisj_uE)]
    have hconst : evalDiv (Units.map (algebraMap ℚ (QfFuncField ℚ)).toMonoidHom (Units.mk0 c⁻¹ (inv_ne_zero hc_ne))) E.1 = 1 := by
      rw [evalDiv_const_unit_rat_13 (Units.mk0 c⁻¹ (inv_ne_zero hc_ne)) E.1,
        show degDiv E.1 = 0 from E.2, zpow_zero]
    rw [hconst, one_mul]
  rw [hev_eq]
  apply padicValRat_13_eq_zero_of_v13_eq_one
  have hmap_ev := evalDiv_mapDiv (Rat.castHom Qbar) u hdisj_uE
  change v13 (Rat.castHom Qbar (evalDiv u E.1)) = 1
  rw [← hmap_ev, evalDiv, map_prod]
  refine Finset.prod_eq_one fun v hv => ?_
  rw [map_zpow₀]
  have hQv : redPt13 (ptOfPlaceQbar v) ∈ S := mem_redPts13_of_support hv
  have hB_not0 : ¬ evalVZero (mapV (d + d2) ψ13 BO) (redPt13 (ptOfPlaceQbar v)) := by
    have hBbar : mapV (d + d2) ψ13 BO = mapV (d + d2) (Int.castRingHom k13) B := by ext m; simp [BO, mapV]
    rw [hBbar]; exact hB_av _ hQv (hFn_disj _ hQv)
  have hA_not0 : ¬ evalVZero (mapV (d + d2) ψ13 AO) (redPt13 (ptOfPlaceQbar v)) :=
    hA_av (ptOfPlaceQbar v) hQv
  have huK : (mapFuncFieldUnit (Rat.castHom Qbar) u).val =
      toFuncField (d + d2) (mapV (d + d2) O13.subtype AO) /
      toFuncField (d + d2) (mapV (d + d2) O13.subtype BO) := by
    have hAe : mapV (d + d2) (Rat.castHom Qbar) (mapV (d + d2) (algebraMap ℤ ℚ) A) =
        mapV (d + d2) O13.subtype AO := by ext m; simp [AO, mapV]
    have hBe : mapV (d + d2) (Rat.castHom Qbar) (mapV (d + d2) (algebraMap ℤ ℚ) B) =
        mapV (d + d2) O13.subtype BO := by ext m; simp [BO, mapV]
    change mapFuncField (Rat.castHom Qbar)
      (toFuncField (d + d2) (mapV (d + d2) (algebraMap ℤ ℚ) A) /
       toFuncField (d + d2) (mapV (d + d2) (algebraMap ℤ ℚ) B)) = _
    rw [map_div₀, mapFuncField_toFuncField, mapFuncField_toFuncField, hAe, hBe]
  have h1 : v13 (normRes v (mapFuncFieldUnit (Rat.castHom Qbar) u).val) = 1 := by
    rw [huK, ← ptPlace_ptOfPlaceQbar v]
    exact (v13_normRes_divHomRatio_O13 AO BO (ptOfPlaceQbar v) hB_not0).2.mpr hA_not0
  rw [h1, one_zpow]

end BdmtvSplitCartan13.Stage4
