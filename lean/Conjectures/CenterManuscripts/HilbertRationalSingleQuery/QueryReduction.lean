import Mathlib
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.VeluDefs
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.VeluBridge
import Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz

/-!
# QueryReduction

Pure mathematical reduction connecting the computable Vélu stripping loop
(`VeluBridge.velu_strip_to_16`) and emitter (`VeluBridge.curve_delete_xs`)
to the exact `hgen` input of `Conjectures.CenterManuscripts.SingleFromGenusBranches`,
plus the Mazur-free genus-1 finite-table reduction for `PlaneNegativeReply`.

Case B (`pull.length ≥ 17`) avoids any birational search entirely:
`pull.length ≥ 17` implies `(S l).Nonempty`, so the map `t` already returned by
`GenusOneMapSearch` gives BOTH directions of `(Z l).Infinite ↔ Infinite (W t.1 t.2.1).Point`
via `GenusOneFiniteImageTarget` and `JacobianDescent.finite_zeros_of_finite_elliptic`.
-/

namespace QueryReduction

open Conjectures.CenterManuscripts.PlaneCandidateTables
open WeierstrassCurve.Affine

abbrev Code := List (ℤ × ℕ × ℕ)
abbrev U := ℚ × ℚ
abbrev DType := ℚ × ℚ × Code × Code × Code

noncomputable abbrev poly (l : Code) : MvPolynomial (Fin 2) ℤ :=
  (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 :
    ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum

noncomputable abbrev Z (l : Code) : Set U :=
  {u : U | MvPolynomial.aeval ![u.1, u.2] (poly l) = 0}

noncomputable abbrev absq (l : Code) : Prop :=
  Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l))

noncomputable abbrev high (l : Code) : Prop :=
  Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧
  ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [_h : E.IsElliptic],
    ∀ x y : E.toAffine.FunctionField,
      MvPolynomial.aeval ![x, y] (poly l) = 0 →
        IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y

noncomputable abbrev K : Type := AlgebraicClosure ℚ

noncomputable abbrev par (l : Code) : Prop :=
  ∃ x y : RatFunc K, MvPolynomial.aeval ![x, y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y)

noncomputable abbrev one (l : Code) : Prop := absq l ∧ ¬ high l ∧ ¬ par l

noncomputable abbrev bad (l : Code) (u : U) : Prop :=
  u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.pderiv i (poly l)) = 0

noncomputable abbrev S (l : Code) : Set U := {u : U | u ∈ Z l ∧ ¬ bad l u}

abbrev W (a b : ℚ) : WeierstrassCurve ℚ := ⟨0, 0, 0, a, b⟩

noncomputable abbrev q (l : Code) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ) (poly l)

noncomputable abbrev ev (l : Code) (u : U) : ℚ := MvPolynomial.aeval ![u.1, u.2] (poly l)

noncomputable abbrev good (l : Code) (t : DType) : Prop :=
  let a := t.1; let b := t.2.1; let r := q t.2.2.1; let s := q t.2.2.2.1; let d := q t.2.2.2.2
  (W a b).IsElliptic ∧ ¬ (q l ∣ d) ∧ (∀ c : ℚ, ¬ (q l ∣ r - MvPolynomial.C c * d)) ∧
    q l ∣ s ^ 2 * d - (r ^ 3 + MvPolynomial.C a * r * d ^ 2 + MvPolynomial.C b * d ^ 3)

noncomputable abbrev hit (l : Code) (t : DType) (v : List ℚ) : Set U :=
  {u : U | u ∈ S l ∧ (ev t.2.2.2.2 u = 0 ∨ ev t.2.2.1 u / ev t.2.2.2.2 u ∈ v)}

/-! ## Section 1: Mazur-Free Genus-1 Finite Table Hypothesis -/

/-- Produces the exact `hOne` hypothesis of `PlaneCandidateTables.TableReduction.tables_of_genus_one_smooth`
with zero Mazur bound: `NagellLutz.shortTorsionList` enumerates ALL rational torsion points. -/
theorem genus_one_table_no_mazur
    (hMapSearch : ∃ f : Code →. DType, Partrec f ∧ ∀ l, one l → ∃ t ∈ f l, good l t)
    (hFinTarget : ∀ l, one l → (Z l).Finite → (S l).Nonempty →
      ∀ t : DType, good l t → Finite (W t.1 t.2.1).toAffine.Point)
    (hPullback : ∃ g : Code × DType × List ℚ →. List U, Partrec g ∧
      ∀ l, one l → ∀ t : DType, good l t → ∀ v,
        ∃ w ∈ g (l, t, v), w.Nodup ∧ ∀ u, (u ∈ w ↔ u ∈ hit l t v)) :
    ∃ F : Code →. List U, Partrec F ∧
      ∀ l, one l → ∃ v ∈ F l,
        (∀ u ∈ v, u ∈ Z l ∧ ¬ bad l u) ∧
        ((Z l).Finite → ∀ u ∈ Z l, ¬ bad l u → u ∈ v) := by
  obtain ⟨f1, hf1p, hf1s⟩ := hMapSearch
  obtain ⟨g, hgp, hgs⟩ := hPullback
  have hfstMap : Primrec (fun l : List U => l.map Prod.fst) :=
    Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂
  have hxs : Computable (fun t : DType =>
      ((NagellLutz.shortTorsionList t.1 t.2.1).map Prod.fst).dedup) :=
    VeluBridge.cDedup.comp (hfstMap.to_comp.comp
      (NagellLutz.computable_shortTorsionList.comp
        Computable.fst (Computable.fst.comp Computable.snd)))
  refine ⟨fun l => (f1 l).bind fun t =>
      g (l, t, ((NagellLutz.shortTorsionList t.1 t.2.1).map Prod.fst).dedup),
    hf1p.bind (hgp.comp (Computable.fst.pair
      (Computable.snd.pair (hxs.comp Computable.snd)))), ?_⟩
  intro l hl
  obtain ⟨t, ht, hgood⟩ := hf1s l hl
  have : (W t.1 t.2.1).IsElliptic := hgood.1
  let xs := ((NagellLutz.shortTorsionList t.1 t.2.1).map Prod.fst).dedup
  obtain ⟨w, hw, _, hwm⟩ := hgs l hl t hgood xs
  have hevq : ∀ (m : Code) (u : U), MvPolynomial.aeval ![u.1, u.2] (q m) = ev m u := fun m u => by
    show MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.map (Int.castRingHom ℚ) (poly m)) = _
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  refine ⟨w, Part.mem_bind_iff.mpr ⟨t, ht, hw⟩,
    fun u hu => ((hwm u).mp hu).1, fun hfin u hu hb => ?_⟩
  have hS : u ∈ S l := ⟨hu, hb⟩
  have hWfin : Finite (W t.1 t.2.1).toAffine.Point := hFinTarget l hl hfin ⟨u, hS⟩ t hgood
  refine (hwm u).mpr ⟨hS, ?_⟩
  by_cases hd : ev t.2.2.2.2 u = 0
  · exact Or.inl hd
  · right
    obtain ⟨c, hc⟩ := hgood.2.2.2
    have h0 := congrArg (MvPolynomial.aeval ![u.1, u.2]) hc
    simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_C, hevq,
      Algebra.algebraMap_self, RingHom.id_apply] at h0
    have hz : ev l u = 0 := hu
    rw [hz, zero_mul] at h0
    set R := ev t.2.2.1 u
    set Sv := ev t.2.2.2.1 u
    set Dv := ev t.2.2.2.2 u
    have hns : (W t.1 t.2.1).toAffine.Nonsingular (R / Dv) (Sv / Dv) := by
      rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
      simp only; field_simp [hd]; linear_combination h0
    let P : (W t.1 t.2.1).toAffine.Point := Point.some (R / Dv) (Sv / Dv) hns
    have : Finite (W t.1 t.2.1).toAffine.Point := hWfin
    have hmem : (R / Dv, Sv / Dv) ∈ NagellLutz.shortTorsionList t.1 t.2.1 :=
      (NagellLutz.mem_shortTorsionList_iff t.1 t.2.1 (R / Dv) (Sv / Dv)).mpr
        ⟨hns, addOrderOf P, addOrderOf_pos P, addOrderOf_nsmul_eq_zero P⟩
    exact List.mem_dedup.mpr (List.mem_map.mpr ⟨(R / Dv, Sv / Dv), hmem, rfl⟩)

/-! ## Section 2: Exact `hgen` Reduction (Case A Direct Deletion, Case B Vélu Strip) -/

private lemma vertical_fiber_finite {l : Code} (hl : one l) (a : ℚ) :
    {u : U | u ∈ Z l ∧ u.1 = a}.Finite := by
  let slice : MvPolynomial (Fin 2) ℤ → Polynomial ℚ := fun p =>
    MvPolynomial.aeval ![Polynomial.C a, Polynomial.X] p
  have hspec : ∀ (p : MvPolynomial (Fin 2) ℤ) {A : Type} [CommRing A] [Algebra ℚ A] (y : A),
      Polynomial.aeval y (slice p) = MvPolynomial.aeval ![algebraMap ℚ A a, y] p := by
    intro p A _ _ y
    induction p using MvPolynomial.induction_on with
    | C z => simp [slice]
    | add p₁ p₂ h₁ h₂ => simp only [slice, map_add, h₁, h₂]
    | mul_X p k h =>
      simp only [slice, map_mul, MvPolynomial.aeval_X] at h ⊢
      rw [h]; fin_cases k <;> simp
  have hnz : slice (poly l) ≠ 0 := by
    intro h0
    apply hl.2.2
    refine ⟨algebraMap ℚ (RatFunc K) a, RatFunc.X, ?_, fun h => RatFunc.transcendental_X h.2⟩
    have hspecK : ∀ p : MvPolynomial (Fin 2) ℤ,
        Polynomial.aeval (RatFunc.X : RatFunc K) (slice p) =
          MvPolynomial.aeval ![algebraMap ℚ (RatFunc K) a, RatFunc.X] p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C z => simp [slice]
      | add p₁ p₂ h₁ h₂ => simp only [slice, map_add, h₁, h₂]
      | mul_X p k h =>
        simp only [slice, map_mul, MvPolynomial.aeval_X] at h ⊢
        rw [h]; fin_cases k <;> simp
    have hs := hspecK (poly l)
    rw [h0, map_zero] at hs
    exact hs.symm
  refine Set.Finite.of_injOn (f := Prod.snd) ?_ ?_ (Polynomial.finite_setOfPred_isRoot hnz)
  · rintro ⟨b, c⟩ ⟨hc, rfl⟩
    change MvPolynomial.aeval ![b, c] (poly l) = 0 at hc
    simpa [Polynomial.IsRoot, Polynomial.aeval_def] using
      (hspec (poly l) (A := ℚ) c).trans hc
  · rintro u hu t ht heq
    exact Prod.ext (hu.2.trans ht.2.symm) heq

/-- Exact `hgen` input to `Conjectures.CenterManuscripts.SingleFromGenusBranches`,
combining Case A (`pull.length ≤ 16`) and Case B (`pull.length ≥ 17` via `VeluBridge`). -/
theorem hgen_of_strip
    (hMapSearch : ∃ f : Code →. DType, Partrec f ∧ ∀ l, one l → ∃ t ∈ f l, good l t)
    (hFinTarget : ∀ l, one l → (Z l).Finite → (S l).Nonempty →
      ∀ t : DType, good l t → Finite (W t.1 t.2.1).toAffine.Point)
    (hFinZeros : ∀ {l : Code}, one l → ∀ (A B : ℚ) [(W A B).IsElliptic] (r₁ d₁ r₂ d₂ : Code),
      ¬ (q l ∣ q d₁) → ¬ (q l ∣ q d₂) →
      (∀ x₀ : ℚ, ¬ (q l ∣ q r₁ - MvPolynomial.C x₀ * q d₁)) →
      q l ∣ q r₂ ^ 2 * q d₁ ^ 3 -
        (q r₁ ^ 3 + MvPolynomial.C A * q r₁ * q d₁ ^ 2 + MvPolynomial.C B * q d₁ ^ 3) * q d₂ ^ 2 →
      Finite (W A B).toAffine.Point → (Z l).Finite)
    (hPullback : ∃ g : Code × DType × List ℚ →. List U, Partrec g ∧
      ∀ l, one l → ∀ t : DType, good l t → ∀ v,
        ∃ w ∈ g (l, t, v), w.Nodup ∧ ∀ u, (u ∈ w ↔ u ∈ hit l t v))
    (hSing : ∃ s : Code →. List U, Partrec s ∧
      ∀ l, one l → ∃ v ∈ s l, v.Nodup ∧ ∀ u, (u ∈ v ↔ bad l u))
    (hBudget : ∀ l, one l → {u : U | bad l u}.ncard < ((poly l).totalDegree - 1).choose 2)
    (hOneDeg : ∀ l, one l → 3 ≤ (poly l).totalDegree)
    (hDel : ∃ g : Code × List ℚ →. Code, Partrec g ∧
      ∀ l, one l → ∀ v : List ℚ, v.Nodup →
        ∃ w ∈ g (l, v),
          (poly w).totalDegree ≤ (poly l).totalDegree * (1 + v.length) ∧
          Nonempty (Z w ≃ {u : U | u ∈ Z l ∧ u.1 ∉ v}))
    (hstrip : ∃ strip : ℚ × ℚ → ℚ × ℚ × List ℚ,
      Computable strip ∧
      ∀ (A B : ℚ), VeluStrip.shortDisc A B ≠ 0 →
        let (A', B', xs) := strip (A, B)
        VeluStrip.shortDisc A' B' ≠ 0 ∧
        (Finite (VeluStrip.shortCurve A B).toAffine.Point ↔
          Finite (VeluStrip.shortCurve A' B').toAffine.Point) ∧
        xs.Nodup ∧ xs.length ≤ 15 ∧
        ∀ (x y : ℚ) (hns : (VeluStrip.shortCurve A' B').toAffine.Nonsingular x y),
          (∃ n : ℕ, 0 < n ∧ n • (Point.some x y hns :
            (VeluStrip.shortCurve A' B').toAffine.Point) = 0) → x ∈ xs)
    (hemit : ∃ emit : ℚ × ℚ × List ℚ → Code,
      Computable emit ∧
      ∀ (A' B' : ℚ) (xs : List ℚ),
        VeluStrip.shortDisc A' B' ≠ 0 → xs.Nodup → xs.length ≤ 15 →
        let w := emit (A', B', xs)
        (∀ (x y : ℚ) (hns : (VeluStrip.shortCurve A' B').toAffine.Nonsingular x y),
          (∃ n : ℕ, 0 < n ∧ n • (Point.some x y hns :
            (VeluStrip.shortCurve A' B').toAffine.Point) = 0) → x ∈ xs) →
        (poly w).totalDegree ≤ 51 ∧
        ((Z w).Nonempty ↔ Infinite (VeluStrip.shortCurve A' B').toAffine.Point) ∧
        ((Z w).Nonempty ↔ (Z w).Infinite)) :
    ∃ f : Code →. Code, Partrec f ∧
      ∀ l, one l →
        ∃ w ∈ f l,
          ((Z l).Infinite ↔ (Z w).Nonempty) ∧
          ((Z w).Nonempty ↔ (Z w).Infinite) ∧
          (poly w).totalDegree ≤ (poly l).totalDegree * (16 + ((poly l).totalDegree - 1).choose 2) := by
  obtain ⟨f1, hf1p, hf1s⟩ := hMapSearch
  obtain ⟨gpull, hgpullp, hgpulls⟩ := hPullback
  obtain ⟨gsing, hsingp, hsings⟩ := hSing
  obtain ⟨gdel, hgdelp, hgdels⟩ := hDel
  obtain ⟨strip, hstripp, hstrips⟩ := hstrip
  obtain ⟨emit, hemitp, hemits⟩ := hemit
  have hfstMap : Primrec (fun l : List U => l.map Prod.fst) :=
    Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂
  have hxs_comp : Computable (fun t : DType =>
      ((NagellLutz.shortTorsionList t.1 t.2.1).map Prod.fst).dedup) :=
    VeluBridge.cDedup.comp (hfstMap.to_comp.comp
      (NagellLutz.computable_shortTorsionList.comp
        Computable.fst (Computable.fst.comp Computable.snd)))
  have hjoin_comp : Computable (fun p : List U × List U => ((p.1 ++ p.2).map Prod.fst).dedup) :=
    VeluBridge.cDedup.comp (hfstMap.to_comp.comp
      (Computable.list_append.comp Computable.fst Computable.snd))
  have hcaseB_comp : Computable (fun t : DType => emit (strip (t.1, t.2.1))) :=
    hemitp.comp (hstripp.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
  let go : Code →. Code := fun l =>
    (f1 l).bind fun t =>
      (gpull (l, t, ((NagellLutz.shortTorsionList t.1 t.2.1).map Prod.fst).dedup)).bind fun pull =>
        (gsing l).bind fun sing =>
          cond (decide (pull.length ≤ 16))
            (gdel (l, ((pull ++ sing).map Prod.fst).dedup))
            (Part.some (emit (strip (t.1, t.2.1))))
  have pGo : Partrec go := by
    refine hf1p.bind ?_
    refine Partrec.bind
      (hgpullp.comp (Computable.fst.pair (Computable.snd.pair (hxs_comp.comp Computable.snd)))) ?_
    refine Partrec.bind (hsingp.comp (Computable.fst.comp Computable.fst)) ?_
    have hlen : Computable (fun x : ((Code × DType) × List U) × List U => x.1.2.length) :=
      (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.fst)).of_eq fun _ => rfl
    have hcond : Computable (fun x : ((Code × DType) × List U) × List U =>
        decide (x.1.2.length ≤ 16)) :=
      (Computable.comp (f := fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
        (g := fun x : ((Code × DType) × List U) × List U => (x.1.2.length, 16))
        VeluBridge.cNatLe (hlen.pair (Computable.const 16))).of_eq fun _ => rfl
    have hpairU : Computable (fun x : ((Code × DType) × List U) × List U => (x.1.2, x.2)) :=
      (Computable.snd.comp Computable.fst).pair Computable.snd
    have hjoinX : Computable (fun x : ((Code × DType) × List U) × List U =>
        ((x.1.2 ++ x.2).map Prod.fst).dedup) :=
      (Computable.comp (f := fun p : List U × List U => ((p.1 ++ p.2).map Prod.fst).dedup)
        (g := fun x : ((Code × DType) × List U) × List U => (x.1.2, x.2))
        hjoin_comp hpairU).of_eq fun _ => rfl
    have hA : Partrec (fun x : ((Code × DType) × List U) × List U =>
        gdel (x.1.1.1, ((x.1.2 ++ x.2).map Prod.fst).dedup)) :=
      (Partrec.comp (f := gdel)
        (g := fun x : ((Code × DType) × List U) × List U =>
          (x.1.1.1, ((x.1.2 ++ x.2).map Prod.fst).dedup))
        hgdelp ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair hjoinX)).of_eq
          fun _ => rfl
    have hB : Partrec (fun x : ((Code × DType) × List U) × List U =>
        Part.some (emit (strip (x.1.1.2.1, x.1.1.2.2.1)))) :=
      ((Computable.comp (f := fun t : DType => emit (strip (t.1, t.2.1)))
        (g := fun x : ((Code × DType) × List U) × List U => x.1.1.2)
        hcaseB_comp (Computable.snd.comp (Computable.fst.comp Computable.fst))).of_eq
          fun _ => rfl).partrec
    exact (Partrec.cond hcond hA hB).of_eq fun _ => rfl
  refine ⟨go, pGo, ?_⟩
  intro l hl
  obtain ⟨t, ht, hgood⟩ := hf1s l hl
  have : (W t.1 t.2.1).IsElliptic := hgood.1
  let xsTors := ((NagellLutz.shortTorsionList t.1 t.2.1).map Prod.fst).dedup
  obtain ⟨pull, hpull, _, hpull_mem⟩ := hgpulls l hl t hgood xsTors
  obtain ⟨sing, hsing, hsing_nd, hsing_mem⟩ := hsings l hl
  have hevq : ∀ (m : Code) (u : U), MvPolynomial.aeval ![u.1, u.2] (q m) = ev m u := fun m u => by
    show MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.map (Int.castRingHom ℚ) (poly m)) = _
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  by_cases h16 : pull.length ≤ 16
  · -- Case A: direct abscissa deletion via `SingleEffectiveDeletion`
    let xs := ((pull ++ sing).map Prod.fst).dedup
    have hxs_nd : xs.Nodup := List.nodup_dedup _
    obtain ⟨w, hw, hw_deg, ⟨e⟩⟩ := hgdels l hl xs hxs_nd
    have hsing_lt : sing.length < ((poly l).totalDegree - 1).choose 2 := by
      have hset : {u : U | bad l u} = (sing.toFinset : Set U) := by
        ext u; simp [hsing_mem]
      have hb := hBudget l hl
      rwa [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hsing_nd] at hb
    have hxs_len : xs.length ≤ 15 + ((poly l).totalDegree - 1).choose 2 := by
      have hle : xs.length ≤ ((pull ++ sing).map Prod.fst).length :=
        (List.dedup_sublist _).length_le
      rw [List.length_map, List.length_append] at hle; omega
    have hall : (Z l).Finite → ∀ u ∈ Z l, u.1 ∈ xs := by
      intro hfin u hu
      refine List.mem_dedup.mpr (List.mem_map.mpr ⟨u, List.mem_append.mpr ?_, rfl⟩)
      by_cases hb : bad l u
      · exact Or.inr ((hsing_mem u).mpr hb)
      · left
        have hS : u ∈ S l := ⟨hu, hb⟩
        have hWfin : Finite (W t.1 t.2.1).toAffine.Point := hFinTarget l hl hfin ⟨u, hS⟩ t hgood
        refine (hpull_mem u).mpr ⟨hS, ?_⟩
        by_cases hd : ev t.2.2.2.2 u = 0
        · exact Or.inl hd
        · right
          obtain ⟨c, hc⟩ := hgood.2.2.2
          have h0 := congrArg (MvPolynomial.aeval ![u.1, u.2]) hc
          simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_C, hevq,
            Algebra.algebraMap_self, RingHom.id_apply] at h0
          have hz : ev l u = 0 := hu
          rw [hz, zero_mul] at h0
          set R := ev t.2.2.1 u
          set Sv := ev t.2.2.2.1 u
          set Dv := ev t.2.2.2.2 u
          have hns : (W t.1 t.2.1).toAffine.Nonsingular (R / Dv) (Sv / Dv) := by
            rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
              WeierstrassCurve.Affine.equation_iff]
            simp only; field_simp [hd]; linear_combination h0
          let P : (W t.1 t.2.1).toAffine.Point := Point.some (R / Dv) (Sv / Dv) hns
          have : Finite (W t.1 t.2.1).toAffine.Point := hWfin
          have hmem : (R / Dv, Sv / Dv) ∈ NagellLutz.shortTorsionList t.1 t.2.1 :=
            (NagellLutz.mem_shortTorsionList_iff t.1 t.2.1 (R / Dv) (Sv / Dv)).mpr
              ⟨hns, addOrderOf P, addOrderOf_pos P, addOrderOf_nsmul_eq_zero P⟩
          exact List.mem_dedup.mpr (List.mem_map.mpr ⟨(R / Dv, Sv / Dv), hmem, rfl⟩)
    have fwd : (Z l).Infinite → (Z w).Infinite := fun hi => by
      have hfin_fib := xs.toFinset.finite_toSet.biUnion (fun a _ => vertical_fiber_finite hl a)
      have hsub : (Z l \ ⋃ a ∈ xs.toFinset, {u : U | u ∈ Z l ∧ u.1 = a}) ⊆
          {u : U | u ∈ Z l ∧ u.1 ∉ xs} :=
        fun u ⟨hu1, hu2⟩ =>
          ⟨hu1, fun h => hu2 (Set.mem_iUnion₂.mpr ⟨u.1, List.mem_toFinset.mpr h, hu1, rfl⟩)⟩
      have hrest : {u : U | u ∈ Z l ∧ u.1 ∉ xs}.Infinite := (hi.sdiff hfin_fib).mono hsub
      let _ : Infinite {u : U | u ∈ Z l ∧ u.1 ∉ xs} := Set.infinite_coe_iff.mpr hrest
      exact Set.infinite_coe_iff.mp (Infinite.of_injective e.symm e.symm.injective)
    have bwd : (Z w).Nonempty → (Z l).Infinite := fun ⟨u, hu⟩ hfin => by
      obtain ⟨v, hv, hnot⟩ := e ⟨u, hu⟩
      exact hnot (hall hfin v hv)
    refine ⟨w, ?_, ⟨fun h => (fwd h).nonempty, bwd⟩,
      ⟨fun h => fwd (bwd h), Set.Infinite.nonempty⟩,
      hw_deg.trans (Nat.mul_le_mul_left _ (by omega))⟩
    simp only [go, Part.mem_bind_iff]
    exact ⟨t, ht, pull, hpull, sing, hsing, by rw [decide_eq_true h16, Bool.cond_true]; exact hw⟩
  · -- Case B: `pull.length ≥ 17`, so `(S l).Nonempty` and Vélu stripping closes directly
    have hpull_ne : pull ≠ [] := fun h0 => by simp [h0] at h16
    obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil pull hpull_ne
    have hS_ne : (S l).Nonempty := ⟨u₀, ((hpull_mem u₀).mp hu₀).1⟩
    have hΔ : VeluStrip.shortDisc t.1 t.2.1 ≠ 0 :=
      (VeluBridge.shortDisc_ne_zero_iff_isElliptic t.1 t.2.1).mpr hgood.1
    obtain ⟨hΔ', hfin_iff, hxs_nd, hxs_le, htors⟩ := hstrips t.1 t.2.1 hΔ
    let res := strip (t.1, t.2.1)
    change VeluStrip.shortDisc res.1 res.2.1 ≠ 0 at hΔ'
    change Finite (VeluStrip.shortCurve t.1 t.2.1).toAffine.Point ↔
      Finite (VeluStrip.shortCurve res.1 res.2.1).toAffine.Point at hfin_iff
    change res.2.2.Nodup at hxs_nd
    change res.2.2.length ≤ 15 at hxs_le
    obtain ⟨hw_deg, hw_ne, hw_inf⟩ := hemits res.1 res.2.1 res.2.2 hΔ' hxs_nd hxs_le htors
    have hZ_iff_E : (Z l).Infinite ↔ Infinite (W t.1 t.2.1).toAffine.Point := by
      constructor
      · intro hZinf
        by_contra hnot
        have : Finite (W t.1 t.2.1).toAffine.Point := not_infinite_iff_finite.mp hnot
        have hwe' : q l ∣ q t.2.2.2.1 ^ 2 * q t.2.2.2.2 ^ 3 -
            (q t.2.2.1 ^ 3 + MvPolynomial.C t.1 * q t.2.2.1 * q t.2.2.2.2 ^ 2 +
              MvPolynomial.C t.2.1 * q t.2.2.2.2 ^ 3) * q t.2.2.2.2 ^ 2 := by
          convert dvd_mul_of_dvd_left hgood.2.2.2 (q t.2.2.2.2 ^ 2) using 1; ring
        exact hZinf (hFinZeros hl t.1 t.2.1 t.2.2.1 t.2.2.2.2 t.2.2.2.1 t.2.2.2.2
          hgood.2.1 hgood.2.1 hgood.2.2.1 hwe' this)
      · intro hEinf hZfin
        have := hFinTarget l hl hZfin hS_ne t hgood
        exact not_finite_iff_infinite.mpr hEinf this
    have hinf_iff : Infinite (VeluStrip.shortCurve t.1 t.2.1).toAffine.Point ↔
        Infinite (VeluStrip.shortCurve res.1 res.2.1).toAffine.Point := by
      rw [← not_finite_iff_infinite, ← not_finite_iff_infinite, hfin_iff]
    have hD3 : 3 ≤ (poly l).totalDegree := hOneDeg l hl
    have h51_le : 51 ≤ (poly l).totalDegree * (16 + ((poly l).totalDegree - 1).choose 2) := by
      have hch : 1 ≤ ((poly l).totalDegree - 1).choose 2 :=
        Nat.choose_le_choose 2 (by omega : 2 ≤ (poly l).totalDegree - 1)
      nlinarith
    refine ⟨emit res, ?_, hZ_iff_E.trans (hinf_iff.trans hw_ne.symm), hw_inf, hw_deg.trans h51_le⟩
    simp only [go, Part.mem_bind_iff]
    exact ⟨t, ht, pull, hpull, sing, hsing, by simp [h16, res]⟩

end QueryReduction
