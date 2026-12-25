import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.ArithmeticCondition

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (intermediateFieldAlgebraicClosure IdealIndRenameBindData MatrixMvPolynomialMatrixZeroLocus fIff existsCastSubmatrix)
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials (elimInr)

section Chain
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {κ : Type} [DecidableEq κ]

private theorem subLeProd (V : Finset κ → M.Sub Unit) (f : κ → M.toSubmoduleSystem.subalgebraEnd) (c : ℝ)
    (short : ∀ I β, β ∉ I → rank (V I ⊓ Sub.subInProof_18 (f β) ⊥) ≤ c)
    (atTopAlgebraMap : ∀ I β, β ∉ I → (V I).subInProof_3 (f β) ≤ V (insert β I)) :
    ∀ l : List κ, l.Nodup → ∀ I, (∀ β ∈ l, β ∉ I) →
      rank (V I ⊓ Sub.subInProof_18 (l.map f).prod ⊥) ≤ l.length * c ∧
        (V I).subInProof_3 (l.map f).prod ≤ V (I ∪ l.toFinset)
  | [], _, I, _ => by
    have bot : Sub.subInProof_18 (1 : M.toSubmoduleSystem.subalgebraEnd) (⊥ : M.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.aIdentity_4 _).ge.trans ((Sub.galoisConnectionSub _).l_u_le _))
    simp [bot, FiniteMassSubmoduleSystem.rank_bot, Sub.aIdentity_4]
  | β :: l, hl, I, hI => by
    obtain ⟨hFalseIdentity_2, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨ih₁, ih₂⟩ :=
      subLeProd V f c short atTopAlgebraMap l hl I fun β' h => hI β' (List.mem_cons_of_mem _ h)
    have hβ : β ∉ I ∪ l.toFinset := by
      simp only [Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨hI β List.mem_cons_self, hFalseIdentity_2⟩
    rw [List.map_cons, List.prod_cons]
    refine ⟨?_, ?_⟩
    · rw [subIdentity_6 (l.map f).prod, List.length_cons, Nat.cast_succ, add_one_mul, add_comm _ c]
      refine add_le_add ((powLePowLeftSuccLeSuccLe (le_inf ?_ ?_)).trans (short _ β hβ))
        ((powLePowLeftSuccLeSuccLe (inf_le_inf_right _ inf_le_left)).trans ih₁)
      · exact (Sub.monotoneLLe _ inf_le_left).trans ih₂
      · refine (Sub.galoisConnectionSub _).le_u ?_
        rw [← Sub.mulIdentity_15]
        exact (Sub.galoisConnectionSub _).l_le inf_le_right
    · rw [Sub.mulIdentity_15, List.toFinset_cons, Finset.union_insert]
      exact (Sub.monotoneLLe _ ih₂).trans (atTopAlgebraMap _ β hβ)
end Chain

section Shift
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private theorem powEqSingle_3 (Z : PrimeDepElimInrDepData p dep) (β : elimInr dep) (k : ℕ) (t : elimInr dep → ℕ) :
    Z.ν β ^ k * Z.G.π t = Z.G.π (t + k • Pi.single β 1) * Z.ν β ^ k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Z.atTopAlgebraMap, ← mul_assoc, ih, mul_assoc, succ_nsmul, add_assoc,
      add_comm (Pi.single β 1)]

private theorem icoLeInsert (Z : PrimeDepElimInrDepData p dep) (h : ℕ) (lo hi : ℝ)
    (I : Finset (elimInr dep)) (β : elimInr dep) (hβ : β ∉ I) :
    (Z.G.intermediateFieldGt {t | ∀ β', elimInrDep_5 p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈ Set.Ico lo hi}).subInProof_3
        (Z.ν β ^ (p ^ β.1.2 * h)) ≤
      Z.G.intermediateFieldGt {t | ∀ β',
        elimInrDep_5 p t β' - (if β' ∈ insert β I then (h : ℝ) else 0) ∈ Set.Ico lo hi} := by
  refine (Z.G.sBoundSubIdentityLe (φ := fun t => t + (p ^ β.1.2 * h) • Pi.single β 1)
    (fun t => ?_) _).trans (Z.G.sBoundSubLe ?_)
  · rw [powEqSingle_3, mul_assoc, powEqSingle_3, ← mul_assoc, Z.G.idem]
  · rintro _ ⟨t, ht, rfl⟩ - β'
    have hp : ((p : ℝ) ^ β.1.2) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    rcases eq_or_ne β' β with rfl | hNeInProof
    · have e : elimInrDep_5 p (t + (p ^ β'.1.2 * h) • Pi.single β' 1) β' = elimInrDep_5 p t β' + h := by
        simp only [elimInrDep_5, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        push_cast
        field_simp
      have h₀ : elimInrDep_5 p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈ Set.Ico lo hi := ht β'
      simp only [hβ, ↓reduceIte, sub_zero] at h₀
      change elimInrDep_5 p (t + (p ^ β'.1.2 * h) • Pi.single β' 1) β' - _ ∈ _
      simpa only [e, Finset.mem_insert_self, ↓reduceIte, add_sub_cancel_right] using h₀
    · have e : elimInrDep_5 p (t + (p ^ β.1.2 * h) • Pi.single β 1) β' = elimInrDep_5 p t β' := by
        simp [elimInrDep_5, Pi.single_eq_of_ne hNeInProof]
      change elimInrDep_5 p (t + (p ^ β.1.2 * h) • Pi.single β 1) β' - _ ∈ _
      simp only [e, Finset.mem_insert, hNeInProof, false_or]
      exact ht β'
end Shift

theorem boxBlock : LiftCondition_5 := by
  intro _ box block p _ ι _ _ dep n a e σ S
  set P := distBound_6 (Fintype.card (elimInr dep)) n a e σ
  obtain ⟨v, hvImpl, hdescInProof_2, hSupportEqBy_2, htail⟩ := box ι dep n a e σ P (fun l => (S.depth l).2) S.sizes rfl
  have hv₀ : 0 ≤ v := by
    refine le_trans ?_ hvImpl
    have : 0 ≤ elimInrDep_9 dep n a e := by
      unfold elimInrDep_9
      exact div_nonneg (Finset.prod_nonneg fun _ _ => by positivity) zero_le_two
    linarith
  set E := P.subringPadicAlgCl ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}
  have hE : MeasurableSet E := by
    have := P.measurableSubring (B := elimInr dep)
    refine P.measurableSetSubring_2.inter ?_
    measurability
  have hFIffEqBy : (existsCastSubmatrix (fIff dep) (σ ^ 2)).real E ≤ rank (S.Z.L.lift (S.X.C.cell E)) := by
    have matrixIdentityMass : E ∩ P.subringInProof_28 = E :=
      Set.inter_eq_left.2 fun ω hω β => ⟨(hω.1.1 β).1, (hω.1.2 β).1⟩
    have hAlgebraicClosureIdentity_3 : E ∩ (P.subringInProof_28 \ P.subringPadicAlgCl) = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 hω.1.1
    have cell : rank (S.X.C.cell E) = (existsCastSubmatrix (fIff dep) (σ ^ 2)).real E := by
      rw [← S.X.law]
      exact S.X.C.hCellEqReal E hE
    have len := (S.Z.L.length (S.X.C.cell E)).1
    rw [MatrixMvPolynomialMatrixZeroLocus.M, MatrixMvPolynomialMatrixZeroLocus.submoduleMatrix_5, ← S.X.C.hCellIdentity _ _ hE P.measurableSetSubring,
      ← S.X.C.hCellIdentity _ _ hE (P.measurableSetSubring.diff P.measurableSetSubring_2), matrixIdentityMass, hAlgebraicClosureIdentity_3,
      S.X.C.cellEqBot, FiniteMassSubmoduleSystem.rank_bot, sub_zero, cell] at len
    linarith
  have hPowBound_12 : v ≤ rank (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) := by
    refine hdescInProof_2.trans (hFIffEqBy.trans (powLePowLeftSuccLeSuccLe ((S.Z.L.lift_le _ hE).trans (S.Z.G.sBoundSubLe ?_))))
    rintro t ⟨ω, ⟨⟨-, hω⟩, -⟩, hd⟩ - β
    have isOpenMemTarget := abs_le.1 (hd β)
    have hDep_3 := hω β
    constructor <;> linarith
  let V : Finset (elimInr dep) → S.Z.N.Sub Unit := fun I => S.Z.G.intermediateFieldGt {t | ∀ β',
    elimInrDep_5 p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)}
  let c := Real.exp (-(a - 1) ^ 2 / 4) * (3 * v) +
    (existsCastSubmatrix (fIff dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)
  have short : ∀ I β, β ∉ I →
      rank (V I ⊓ Sub.subInProof_18 (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤ c :=
    fun I β hβ => (block p ι dep n a e σ S I β hβ).trans
      (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (hSupportEqBy_2 I) (Real.exp_pos _).le) le_rfl) le_rfl)
  have chain := (subLeProd V (fun β => S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) c short
    (fun I β hβ => icoLeInsert S.Z.toPrimeDepElimInrDepData _ _ _ I β hβ) _
    (Finset.nodup_toList Finset.univ) ∅ (by simp)).1
  have powBoundInProof_418 : rank (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊) ≤
      Fintype.card (elimInr dep) * c := by
    have boxLePow : S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ≤ V ∅ := by
      refine S.Z.G.sBoundSubLe fun t ht _ β' => ?_
      simpa using ht β'
    refine (powLePowLeftSuccLeSuccLe (inf_le_inf_right _ boxLePow)).trans (chain.trans_eq ?_)
    rw [Finset.length_toList, Finset.card_univ]
  have hx : Real.exp (-(a - 1) ^ 2 / 4) * (6 * Fintype.card (elimInr dep)) ≤ 1 := by
    calc Real.exp (-(a - 1) ^ 2 / 4) * (6 * Fintype.card (elimInr dep))
        ≤ Real.exp (-(a - 1) ^ 2 / 4) * Real.exp ((a - 1) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left S.sizes.tail.2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hb : (0 : ℝ) ≤ Fintype.card (elimInr dep) := Nat.cast_nonneg _
  have h₁ : (Fintype.card (elimInr dep) : ℝ) * (Real.exp (-(a - 1) ^ 2 / 4) * (3 * v)) ≤ v / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hx hv₀]
  have h₂ : (Fintype.card (elimInr dep) : ℝ) *
      (existsCastSubmatrix (fIff dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} ≤ Fintype.card (elimInr dep) * (1 / σ) :=
    mul_le_mul_of_nonneg_left htail hb
  have h₃ : (Fintype.card (elimInr dep) : ℝ) * c ≤
      v / 2 + 3 / 2 * (Fintype.card (elimInr dep) : ℝ) / σ := by
    have e₁ : (Fintype.card (elimInr dep) : ℝ) * (1 / σ) = Fintype.card (elimInr dep) / σ := by ring
    have e₂ : (Fintype.card (elimInr dep) : ℝ) * (1 / (2 * σ)) = Fintype.card (elimInr dep) / σ / 2 := by
      ring
    have e₃ : 3 / 2 * (Fintype.card (elimInr dep) : ℝ) / σ =
        3 / 2 * (Fintype.card (elimInr dep) / σ) := by ring
    simp only [c, mul_add]
    linarith
  linarith

end Arithmetic.AbcPolynomialMethod
