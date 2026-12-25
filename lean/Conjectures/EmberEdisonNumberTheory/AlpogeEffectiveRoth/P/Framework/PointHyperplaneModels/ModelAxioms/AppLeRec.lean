module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.UltrafilterActAppClsData

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.BiInfCongrLeRecTheory
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] {G : Type} [Group G]

theorem iciMemHyperfilter (n : ℕ) : Set.Ici n ∈ hyperfilter ℕ := Nat.hyperfilter_le_atTop (mem_atTop n)

section LaxHom
variable {O : ℕ → FamIsClosedIInterData K G} (d : ∀ n, ZModSubAppLeComapData (O n).a (O (n + 1)).a)
def isHomogeneousEqMatrix {n m : ℕ} (h : n ≤ m) : ZModSubAppLeComapData (O n).a (O m).a :=
  Nat.leRec (motive := fun m _ => ZModSubAppLeComapData (O n).a (O m).a) (SubAppZModLeComapData.reflImpl _).valueNonnegPolynomialLe (fun k _ D => D.trans (d k)) h
theorem leReflEqX (n : ℕ) (x) : (isHomogeneousEqMatrix d (le_refl n)).linearMapIff x = x := by
  rw [isHomogeneousEqMatrix, Nat.leRec_self]; rfl
theorem leSuccIdentity_3 {n m : ℕ} (h : n ≤ m) (x) :
    (isHomogeneousEqMatrix d (h.trans m.le_succ)).linearMapIff x = (d m).linearMapIff ((isHomogeneousEqMatrix d h).linearMapIff x) := by
  rw [isHomogeneousEqMatrix, Nat.leRec_succ (h1 := h)]; rfl
theorem leInductionBaseEq {n : ℕ} {x : ∀ m, (O m).M.F} (hx : ∀ m ≥ n, x (m + 1) = (d m).linearMapIff (x m)) {m : ℕ} (h : n ≤ m) :
    x m = (isHomogeneousEqMatrix d h).linearMapIff (x n) := by
  induction m, h using Nat.le_induction with
  | base => rw [leReflEqX]
  | succ m h ih => rw [leSuccIdentity_3 d h, ← ih, hx m h]
theorem leSuccIdentity {n m : ℕ} (h : n + 1 ≤ m) (x) :
    (isHomogeneousEqMatrix d (n.le_succ.trans h)).linearMapIff x = (isHomogeneousEqMatrix d h).linearMapIff ((d n).linearMapIff x) := by
  induction m, h using Nat.le_induction with
  | base => rw [leReflEqX, leSuccIdentity_3 d (le_refl n), leReflEqX]
  | succ m h ih => rw [leSuccIdentity_3 d h, ← ih, leSuccIdentity_3 d (n.le_succ.trans h)]
end LaxHom

theorem evalEqTotalDegree (O : ℕ → FamIsClosedIInterData K G) (d : ∀ n, ZModSubAppLeComapData (O n).a (O (n + 1)).a) :
    ∃ (Ω : FamIsClosedIInterData K G) (l : ∀ n, ZModSubAppLeComapData (O n).a Ω.a), (∀ n x, (l (n + 1)).linearMapIff ((d n).linearMapIff x) = (l n).linearMapIff x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).linearMapIff (x m) ∧ y (m + 1) = (d m).linearMapIff (y m) ∧ conePairing (x m) (y m) = t) →
        conePairing ((l n).linearMapIff (x n)) ((l n).linearMapIff (y n)) = t := by
  obtain ⟨Ω, ⟨U⟩⟩ := existsOfForallSubgroup (hyperfilter ℕ) O
  choose l hl using fun n => U.valuationPrimesEqLim_2 (iciMemHyperfilter n) fun m (h : n ≤ m) => isHomogeneousEqMatrix d h
  refine ⟨Ω, l, fun n x => ?_, fun n x y t h => ?_⟩
  · obtain ⟨y, hy⟩ := appEqRel (α := fun m => (O m).M.F) (Set.Ici n) fun m h => (isHomogeneousEqMatrix d h).linearMapIff x
    rw [(hl n x y hy).2]
    exact (hl (n + 1) _ y fun m h => (hy m (n.le_succ.trans h)).trans (leSuccIdentity d h x)).2
  · obtain ⟨matrixAddBoundGt, ex⟩ := hl n (x n) x fun m => leInductionBaseEq d fun k hk => (h k hk).1
    obtain ⟨ty, eyImpl⟩ := hl n (y n) y fun m => leInductionBaseEq d fun k hk => (h k hk).2.1
    rw [ex, eyImpl]
    refine tendsto_nhds_unique (U.toLieFinrankCondition.tendstoGtLim (fun m => (O m).one) matrixAddBoundGt ty) (tendsto_const_nhds.congr' ?_)
    filter_upwards [iciMemHyperfilter n] with m hm using (h m hm).2.2.symm

section Ext
variable {S : ℕ → MetricSpaceCountablePolynomialDep K G} (E : ∀ n, Ext (S n) (S (n + 1)))
def extInProof_118 {n m : ℕ} (h : n ≤ m) : Ext (S n) (S m) :=
  Nat.leRec (motive := fun m _ => Ext (S n) (S m)) (Ext.reflImpl _) (fun k _ D => D.trans (E k)) h
theorem leReflEqExt (n : ℕ) : extInProof_118 E (le_refl n) = Ext.reflImpl _ := Nat.leRec_self _ _
theorem leSuccIdentity_4 {n m : ℕ} (h : n ≤ m) : extInProof_118 E (h.trans m.le_succ) = (extInProof_118 E h).trans (E m) :=
  Nat.leRec_succ _ _ h
theorem leSuccIdentity_2 {n m : ℕ} (h : n + 1 ≤ m) : extInProof_118 E (n.le_succ.trans h) = (E n).trans (extInProof_118 E h) := by
  induction m, h using Nat.le_induction with
  | base => rw [leReflEqExt, leSuccIdentity_4 E (le_refl n), leReflEqExt]; rfl
  | succ m h ih => rw [leSuccIdentity_4 E h, leSuccIdentity_4 E (n.le_succ.trans h), ih]; rfl
end Ext

theorem extEqApp (S : ℕ → MetricSpaceCountablePolynomialDep K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : MetricSpaceCountablePolynomialDep K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A := by
  obtain ⟨P, ⟨U⟩⟩ := existsOfForallSubgroup (hyperfilter ℕ) fun m => (S m).src
  obtain ⟨P', ⟨U'⟩⟩ := existsOfForallSubgroup (hyperfilter ℕ) fun m => (S m).tgt
  obtain ⟨D, grImpl, linearMapIff⟩ := U.toLieFinrankCondition.limIdentity_11 (fun m => (S m).src.one) U'.toLieFinrankCondition fun m => (S m).d.toLaxHom
  have zMod_5 : ∀ g ι [Fintype ι] A, D.app ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.app ι A) := fun g ι _ A => by
    obtain ⟨A, rfl⟩ := U.surj ι A
    simp only [U.act, U'.act, grImpl, ZModSubAppLeComapData.zMod_5]
  choose j app lim using fun n => U.subEqLim (iciMemHyperfilter n) fun m (h : n ≤ m) => (extInProof_118 E h).i
  choose j' app' lim' using fun n => U'.subEqLim (iciMemHyperfilter n) fun m (h : n ≤ m) => (extInProof_118 E h).i'
  have comm : ∀ n x, D.mapFiltration ((j n).linearMapIff x) = (j' n).linearMapIff ((S n).d.linearMapIff x) := fun n x => by
    obtain ⟨y, hy⟩ := appEqRel (α := fun m => (S m).src.M.F) (Set.Ici n) fun m h => (extInProof_118 E h).i.linearMapIff x
    obtain ⟨valuationPrimesMulVecLin, e⟩ := lim n x y hy
    rw [e, linearMapIff y valuationPrimesMulVecLin]
    exact (lim' n _ _ fun m h => by rw [hy m h]; exact (extInProof_118 E h).comm x).2.symm
  refine ⟨⟨P, P', ⟨D, zMod_5⟩⟩, fun n => ⟨j n, j' n, comm n⟩, fun n => ⟨fun ι _ A => ?_, fun ι _ A => ?_⟩⟩
  · obtain ⟨T, hT⟩ := appEqRel (α := fun m => (S m).src.M.Sub ι) (Set.Ici n)
      fun m h => (extInProof_118 E h).i.hom.app ι A
    exact (app (n + 1) ι _ T fun m h => by rw [hT m (n.le_succ.trans h), leSuccIdentity_2 E h]; rfl).trans
      (app n ι A T hT).symm
  · obtain ⟨T, hT⟩ := appEqRel (α := fun m => (S m).tgt.M.Sub ι) (Set.Ici n)
      fun m h => (extInProof_118 E h).i'.hom.app ι A
    exact (app' (n + 1) ι _ T fun m h => by rw [hT m (n.le_succ.trans h), leSuccIdentity_2 E h]; rfl).trans
      (app' n ι A T hT).symm

end ArithmeticProofFramework.ResidueGeometry.BiInfCongrLeRecTheory
