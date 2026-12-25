import Mathlib
import Conjectures.CenterManuscripts.PlaneSameDegreeCleanup
import Conjectures.CenterManuscripts.PlanePointedCompactQuery
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U61
import Conjectures.CenterManuscripts.PlaneGenusOneModel.VPlaneCubicCompactQuery
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U07
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U06
import Conjectures.CenterManuscripts.GenusOnePullbackTable
import Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz

theorem Conjectures.CenterManuscripts.PlaneGenusOneModel : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; ∃ F : List (ℤ × ℕ × ℕ) →. List (ℤ × ℕ × ℕ), Partrec F ∧ ∀ l, one l → ∃ q ∈ F l, one q ∧ (∀ u, ¬ bad q u) ∧ ((poly q).totalDegree = (poly l).totalDegree ∨ (3 ≤ (poly q).totalDegree ∧ (poly q).totalDegree ≤ 16)) ∧ ((Z l).Infinite ↔ (Z q).Nonempty) ∧ ((Z l).Infinite ↔ (Z q).Infinite)) := by
  classical
  intro poly Z absq high K par one bad
  obtain ⟨fclean, hfclean, hclean⟩ := Conjectures.CenterManuscripts.PlaneSameDegreeCleanup
  obtain ⟨hpt, hhpt, hpoint⟩ := Conjectures.CenterManuscripts.PlanePointedCompactQuery
    Conjectures.CenterManuscripts.PlanePointedCubicReduction
    Conjectures.CenterManuscripts.PlaneGenusOneModel.vPlaneCubicCompactQuery
  obtain ⟨f1, hf1p, hf1s⟩ := Conjectures.CenterManuscripts.GenusOneMapSearch
  have hFinTarget := Conjectures.CenterManuscripts.GenusOneFiniteImageTarget
  obtain ⟨gpull, hgp, hgs⟩ := Conjectures.CenterManuscripts.GenusOnePullbackTable
  let torsXs : (ℚ × ℚ × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ)) → List ℚ :=
    fun t => (Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.shortTorsionList t.1 t.2.1).map Prod.fst
  have hfstMap : Primrec (fun l : List (ℚ × ℚ) => l.map Prod.fst) :=
    Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂
  have cTorsXs : Computable torsXs :=
    hfstMap.to_comp.comp
      (Computable.comp
        (f := fun ab : ℚ × ℚ =>
          Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.shortTorsionList ab.1 ab.2)
        (g := fun t : ℚ × ℚ × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) => (t.1, t.2.1))
        Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.computable_shortTorsionList
        (Computable.fst.pair (Computable.fst.comp Computable.snd)))
  let g : List (ℤ × ℕ × ℕ) →. List (ℚ × ℚ) :=
    fun w => (f1 w).bind fun t => gpull (w, t, torsXs t)
  have hg : Partrec g :=
    hf1p.bind (hgp.comp (Computable.fst.pair (Computable.snd.pair (cTorsXs.comp Computable.snd))))
  let act : List (ℤ × ℕ × ℕ) → List (ℚ × ℚ) → Part (List (ℤ × ℕ × ℕ)) :=
    fun w pull => Option.casesOn pull.head? (Part.some w) fun u => hpt (w, u)
  have hact : Partrec₂ act :=
    Partrec.optionCasesOn_right
      (Primrec.list_head?.to_comp.comp Computable.snd)
      Computable.fst
      (hhpt.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
  refine ⟨fun l => (fclean l).bind fun w => (g w).bind (act w),
    hfclean.bind ((hg.bind hact).comp Computable.snd), ?_⟩
  intro l hl
  obtain ⟨w, hw, hw₁, hw₂, hwd, hwi⟩ := hclean l hl
  obtain ⟨t, ht, hgood⟩ := hf1s w hw₁
  obtain ⟨pull, hpull, _, hpmem⟩ := hgs w hw₁ t hgood (torsXs t)
  have hgmem : pull ∈ g w := Part.mem_bind ht hpull
  cases pull with
  | nil =>
    refine ⟨w, Part.mem_bind hw (Part.mem_bind hgmem (Part.mem_some w)),
      hw₁, hw₂, Or.inl hwd, hwi.trans ⟨Set.Infinite.nonempty, fun ⟨u, hu⟩ hfin => ?_⟩, hwi⟩
    have hS : u ∈ {v : ℚ × ℚ | v ∈ Z w ∧ ¬ bad w v} := ⟨hu, hw₂ u⟩
    have hEt : ((⟨0, 0, 0, t.1, t.2.1⟩ : WeierstrassCurve ℚ)).IsElliptic :=
      hgood.1
    have hWfin : Finite ((⟨0, 0, 0, t.1, t.2.1⟩ : WeierstrassCurve ℚ)).toAffine.Point :=
      hFinTarget w hw₁ hfin ⟨u, hS⟩ t hgood
    have hhit : u ∈ ([] : List (ℚ × ℚ)) := (hpmem u).mpr ⟨hS, by
      by_cases hd : MvPolynomial.aeval ![u.1, u.2] (poly t.2.2.2.2) = 0
      · exact Or.inl hd
      · right
        have hevq : ∀ (p : MvPolynomial (Fin 2) ℤ),
            MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.map (Int.castRingHom ℚ) p) =
              MvPolynomial.aeval ![u.1, u.2] p := fun p => by
          rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
        obtain ⟨c, hc⟩ := hgood.2.2.2
        have h0 := congrArg (MvPolynomial.aeval ![u.1, u.2]) hc
        simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_C, hevq,
          Algebra.algebraMap_self, RingHom.id_apply] at h0
        have hz : MvPolynomial.aeval ![u.1, u.2] (poly w) = 0 := hu
        change MvPolynomial.aeval ![u.1, u.2] (poly t.2.2.2.1) ^ 2 *
            MvPolynomial.aeval ![u.1, u.2] (poly t.2.2.2.2) -
          (MvPolynomial.aeval ![u.1, u.2] (poly t.2.2.1) ^ 3 +
            t.1 * MvPolynomial.aeval ![u.1, u.2] (poly t.2.2.1) *
              MvPolynomial.aeval ![u.1, u.2] (poly t.2.2.2.2) ^ 2 +
            t.2.1 * MvPolynomial.aeval ![u.1, u.2] (poly t.2.2.2.2) ^ 3) =
          MvPolynomial.aeval ![u.1, u.2] (poly w) * MvPolynomial.aeval ![u.1, u.2] c at h0
        rw [hz, zero_mul] at h0
        set R := MvPolynomial.aeval ![u.1, u.2] (poly t.2.2.1)
        set Sv := MvPolynomial.aeval ![u.1, u.2] (poly t.2.2.2.1)
        set Dv := MvPolynomial.aeval ![u.1, u.2] (poly t.2.2.2.2)
        have hns : ((⟨0, 0, 0, t.1, t.2.1⟩ : WeierstrassCurve ℚ)).toAffine.Nonsingular
            (R / Dv) (Sv / Dv) := by
          rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
          simp only
          field_simp [hd]
          linear_combination h0
        let P : ((⟨0, 0, 0, t.1, t.2.1⟩ : WeierstrassCurve ℚ)).toAffine.Point :=
          WeierstrassCurve.Affine.Point.some (R / Dv) (Sv / Dv) hns
        have : Finite ((⟨0, 0, 0, t.1, t.2.1⟩ : WeierstrassCurve ℚ)).toAffine.Point := hWfin
        have hm := (Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.mem_shortTorsionList_iff
          t.1 t.2.1 (R / Dv) (Sv / Dv)).mpr ⟨hns, addOrderOf P, addOrderOf_pos P, addOrderOf_nsmul_eq_zero P⟩
        exact List.mem_map.mpr ⟨(R / Dv, Sv / Dv), hm, rfl⟩⟩
    exact List.not_mem_nil hhit
  | cons u us =>
    have hu : u ∈ Z w ∧ ¬ bad w u := ((hpmem u).mp List.mem_cons_self).1
    obtain ⟨q, hq, hq₁, hq₂, hq₃, hq₄, hq₅⟩ := hpoint w u hw₁ hu.1 hu.2
    exact ⟨q, Part.mem_bind hw (Part.mem_bind hgmem hq),
      hq₁, hq₂, Or.inr hq₃, hwi.trans hq₄, hwi.trans hq₅⟩
