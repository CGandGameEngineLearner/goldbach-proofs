module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SummableGtStep

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def integrableGtNorm (f : M.toSubmoduleSystem.subalgebraEnd) : M.Sub Unit := SubmoduleSystem.Sub.subInProof_3 f ⊤
def Stab (f : M.toSubmoduleSystem.subalgebraEnd) (S : M.Sub Unit) : Prop := S.subInProof_3 f ≤ S
theorem appIdentitySubalgebraEnd (u : M.toSubmoduleSystem.subalgebraEndˣ) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (M := M) (S.subInProof_3 u.1) = FiniteMassSubmoduleSystem.rank S := by
  obtain ⟨φ, hφ, h⟩ := FiniteMassSubmoduleSystem.appIdentity_12 u
  rw [← h, hφ ι S]
theorem subIdentity_157 (u : M.toSubmoduleSystem.subalgebraEndˣ) : ∃ φ : M.toSubmoduleSystem.Hom M.toSubmoduleSystem,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), φ.app ι S = S.subInProof_3 u.1 := SubmoduleSystem.appIdentity_12 u
def subIdentitySubalgebraEnd (u : M.toSubmoduleSystem.subalgebraEndˣ) : M.toSubmoduleSystem.Hom M.toSubmoduleSystem := (subIdentity_157 u).choose
theorem appIdentity_44 (u : M.toSubmoduleSystem.subalgebraEndˣ) (ι : Type) [Fintype ι] (S : M.Sub ι) : (subIdentitySubalgebraEnd u).app ι S = S.subInProof_3 u.1 :=
  (subIdentity_157 u).choose_spec ι S
theorem appAppIdentity_2 (u : M.toSubmoduleSystem.subalgebraEndˣ) (S : M.Sub Unit) : FiniteMassSubmoduleSystem.rank (M := M) ((subIdentitySubalgebraEnd u).app Unit S) = FiniteMassSubmoduleSystem.rank S := by
  rw [appIdentity_44, appIdentitySubalgebraEnd]
def subalgebraEndStep (u : M.toSubmoduleSystem.subalgebraEndˣ) (x : M.F) : M.F := FiniteMassSubmoduleSystem.mapFiltration (subIdentitySubalgebraEnd u) (appAppIdentity_2 u) x
theorem stepIdentity_6 (u : M.toSubmoduleSystem.subalgebraEndˣ) (x : M.F) (a : ℝ) : (subalgebraEndStep u x).step a = (x.step a).subInProof_3 u.1 :=
  appIdentity_44 u Unit _
theorem mulIdentity_313 (u u' : M.toSubmoduleSystem.subalgebraEndˣ) (x : M.F) : subalgebraEndStep (u * u') x = subalgebraEndStep u (subalgebraEndStep u' x) :=
  L2Filtration.ext (funext fun a => by simp only [stepIdentity_6, Units.val_mul, SubmoduleSystem.Sub.mulIdentity_15])
theorem subalgebraEndMatrixEq_2 (u : M.toSubmoduleSystem.subalgebraEndˣ) (x y : M.F) : subalgebraEndStep u (x ⊞₂ y) = subalgebraEndStep u x ⊞₂ subalgebraEndStep u y := FiniteMassSubmoduleSystem.coneIdentity _ _ x y
theorem subalgebraEndMatrixEq (u : M.toSubmoduleSystem.subalgebraEndˣ) (c : ℝ≥0) (x : M.F) : subalgebraEndStep u (c • x) = c • subalgebraEndStep u x := FiniteMassSubmoduleSystem.coneIdentity_2 _ _ c x
theorem matrixIdentity_219 (u : M.toSubmoduleSystem.subalgebraEndˣ) (x y : M.F) : conePairing (subalgebraEndStep u x) (subalgebraEndStep u y) = conePairing x y := FiniteMassSubmoduleSystem.matrixIdentity_43 _ _ x y
theorem xIdentity_29 {u : M.toSubmoduleSystem.subalgebraEndˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : subalgebraEndStep u x = x :=
  L2Filtration.ext (funext fun a => (stepIdentity_6 u x a).trans (FiniteMassSubmoduleSystem.aEqB_4 (h a) (appIdentitySubalgebraEnd u _).ge))

section Calculus
variable {e f g : M.toSubmoduleSystem.subalgebraEnd} {S : M.Sub Unit}
theorem mulIdentity_48 (f g : M.toSubmoduleSystem.subalgebraEnd) : integrableGtNorm (f * g) = (integrableGtNorm g).subInProof_3 f := SubmoduleSystem.Sub.mulIdentity_15 f g ⊤
theorem mulBoundInProof_24 (f g : M.toSubmoduleSystem.subalgebraEnd) : integrableGtNorm (f * g) ≤ integrableGtNorm f := SubmoduleSystem.Sub.subBound_9 f g
theorem addBound_309 (f g : M.toSubmoduleSystem.subalgebraEnd) : integrableGtNorm (f + g) ≤ integrableGtNorm f ⊔ integrableGtNorm g := SubmoduleSystem.Sub.addBound_11 f g ⊤
theorem botIff : integrableGtNorm f = ⊥ ↔ f = 0 := SubmoduleSystem.Sub.subIff_8
theorem mulIff (he : e * e = e) : integrableGtNorm f ≤ integrableGtNorm e ↔ e * f = f := SubmoduleSystem.Sub.subIffMul he
theorem submoduleSystemSubLe (f : M.toSubmoduleSystem.subalgebraEnd) (S : M.Sub Unit) : S.subInProof_3 f ≤ integrableGtNorm f := SubmoduleSystem.Sub.monotoneLLe f le_top
theorem stabEq (f : M.toSubmoduleSystem.subalgebraEnd) : FiniteMassSubmoduleSystem.rank (integrableGtNorm f) = FiniteMassSubmoduleSystem.finrankLeMinpoly f := rfl

theorem Stab.aevalIff (S : M.Sub Unit) : Stab 0 S := (SubmoduleSystem.Sub.botIdentity S).trans_le bot_le
theorem Stab.ackMembership (S : M.Sub Unit) : Stab 1 S := (SubmoduleSystem.Sub.aIdentity_4 S).le
theorem Stab.mul (hf : Stab f S) (hg : Stab g S) : Stab (f * g) S :=
  (SubmoduleSystem.Sub.mulIdentity_15 f g S).trans_le ((SubmoduleSystem.Sub.monotoneLLe f hg).trans hf)
theorem Stab.add (hf : Stab f S) (hg : Stab g S) : Stab (f + g) S := (SubmoduleSystem.Sub.addBound_11 f g S).trans (sup_le hf hg)
theorem Stab.intermediateFieldGt (hf : Stab f S) (hg : Stab g S) : Stab (f - g) S := (SubmoduleSystem.Sub.sBound_3 f g S).trans (sup_le hf hg)
theorem Stab.smul (c : K) (hf : Stab f S) : Stab (c • f) S := (SubmoduleSystem.Sub.smulMemLe c f S).trans hf
theorem Stab.mprInProof {J : Type*} {s : Finset J} {a : J → M.toSubmoduleSystem.subalgebraEnd} (h : ∀ j ∈ s, Stab (a j) S) :
    Stab (∑ j ∈ s, a j) S := SubmoduleSystem.Sub.sumLeB h

theorem fEqZero_3 {α : Type*} {l : Filter α} [l.NeBot] {r : α → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ n in l, FiniteMassSubmoduleSystem.finrankLeMinpoly f ≤ r n) : f = 0 :=
  FiniteMassSubmoduleSystem.iffSubIffSub_2.1 (le_antisymm (ge_of_tendsto hr h) (FiniteMassSubmoduleSystem.valueNonneg_36 f))
end Calculus

structure SubalgebraEndIdemSupportIdentityData_2 (M : FiniteMassSubmoduleSystem.{0} K) where
  π : ℤ → M.toSubmoduleSystem.subalgebraEnd
  idem : ∀ i, π i * π i = π i
  supportIdentity : ∀ i j, i ≠ j → π i * π j = 0
  total : ⨆ i, integrableGtNorm (π i) = ⊤
  sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * FiniteMassSubmoduleSystem.rank (integrableGtNorm (π i))
namespace SubalgebraEndIdemSupportIdentityData_2
variable (G : SubalgebraEndIdemSupportIdentityData_2 M)
def oneLeFinrank (i : ℤ) : M.Sub Unit := ⨆ l ≥ i, integrableGtNorm (G.π l)
def valuationStrictBound_2 (i : ℤ) : M.Sub Unit := ⨆ l < i, integrableGtNorm (G.π l)
def lamInProof_5 (n : ℕ) : Prop := ∀ i : ℤ, i < -n ∨ n ≤ i → G.π i = 0

theorem mulIdentity_76 (i j : ℤ) : G.π i * G.π j = if i = j then G.π i else 0 := by
  split_ifs with h
  exacts [h ▸ G.idem i, G.supportIdentity i j h]

theorem sumEqMul_3 (a : ℤ → M.toSubmoduleSystem.subalgebraEnd) {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) :
    (∑ j ∈ s, a j * G.π j) * G.π i = a i * G.π i := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi fun j _ h => by rw [mul_assoc, G.supportIdentity j i h, mul_zero],
    mul_assoc, G.idem]

theorem sumIdentity_191 {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) : (∑ j ∈ s, G.π j) * G.π i = G.π i := by
  simpa using G.sumEqMul_3 1 hi

theorem sumIdentity_370 {s t : Finset ℤ} (h : s ⊆ t) : (∑ j ∈ t, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s, G.π j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => G.sumIdentity_191 (h hi)

theorem tendstoGtAtTop_14 : Tendsto (fun s : Finset ℤ => FiniteMassSubmoduleSystem.finrankLeMinpoly (1 - ∑ i ∈ s, G.π i)) atTop (𝓝 0) := by
  have idem : ∀ s : Finset ℤ, (∑ j ∈ s, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s, G.π j := fun s =>
    G.sumIdentity_370 subset_rfl
  have mono : Monotone fun s : Finset ℤ => integrableGtNorm (∑ i ∈ s, G.π i) := fun s t h =>
    (mulIff (idem t)).2 (G.sumIdentity_370 h)
  have top : ⨆ s : Finset ℤ, integrableGtNorm (∑ i ∈ s, G.π i) = ⊤ :=
    top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le {i} (by rw [Finset.sum_singleton])))
  have lim := (CompleteRankLattice.tendstoGtAtTop_7 mono).const_sub M.mass
  rw [top, FiniteMassSubmoduleSystem.subCardEq, ← FiniteMassSubmoduleSystem.mass, sub_self] at lim
  exact lim.congr fun s => sub_eq_of_eq_add' (FiniteMassSubmoduleSystem.addIdentity_64 (SubmoduleSystem.Sub.isComplSub (idem s))).symm

theorem summableGt_2 : Summable fun i : ℤ => FiniteMassSubmoduleSystem.rank (integrableGtNorm (G.π i)) := by
  refine G.sq.of_norm_bounded_eventually ((eventually_cofinite_ne 0).mono fun i hi => ?_)
  rw [Real.norm_of_nonneg (FiniteMassSubmoduleSystem.valueNonneg_5 _)]
  exact le_mul_of_one_le_left (FiniteMassSubmoduleSystem.valueNonneg_5 _) (by exact_mod_cast (one_le_sq_iff_one_le_abs i).2 (Int.one_le_abs hi))

theorem summableGtPow_4 (t : ℝ) : Summable fun i : ℤ => (i + t) ^ 2 * FiniteMassSubmoduleSystem.rank (integrableGtNorm (G.π i)) := by
  refine ((G.sq.mul_left 2).add (G.summableGt_2.mul_left (2 * t ^ 2))).of_nonneg_of_le
    (fun i => mul_nonneg (sq_nonneg _) (FiniteMassSubmoduleSystem.valueNonneg_5 _)) fun i => ?_
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (i - t)]) (FiniteMassSubmoduleSystem.valueNonneg_5 _)

theorem mulIdentity_406 (f : M.toSubmoduleSystem.subalgebraEnd) : integrableGtNorm f = ⨆ i, integrableGtNorm (f * G.π i) := by
  simp only [mulIdentity_48, ← FiniteMassSubmoduleSystem.subIdentity_11, G.total]
  rfl

theorem fEqG {f g : M.toSubmoduleSystem.subalgebraEnd} (h : ∀ i, f * G.π i = g * G.π i) : f = g := by
  rw [← sub_eq_zero, ← botIff, G.mulIdentity_406]
  exact iSup_eq_bot.2 fun i => by rw [sub_mul, h, sub_self, botIff]

theorem fEqG_2 {f g : M.toSubmoduleSystem.subalgebraEnd} (h : ∀ i, G.π i * f = G.π i * g) : f = g := by
  refine sub_eq_zero.1 (fEqZero_3 G.tendstoGtAtTop_14 (.of_forall fun s => ?_))
  have : (1 - ∑ i ∈ s, G.π i) * (f - g) = f - g := by simp [sub_mul, mul_sub, Finset.sum_mul, h]
  exact this ▸ (FiniteMassSubmoduleSystem.mulBoundInProof_19 _ _).1

theorem existsSpanUniv (a : ℤ → M.toSubmoduleSystem.subalgebraEnd) : ∃ u : M.toSubmoduleSystem.subalgebraEnd, ∀ i, u * G.π i = a i * G.π i := by
  obtain ⟨u, hu⟩ := FiniteMassSubmoduleSystem.tendstoGtAtTop_16 (fun i => a i * G.π i)
    (G.summableGt_2.of_nonneg_of_le (fun _ => FiniteMassSubmoduleSystem.valueNonneg_36 _) fun i => (FiniteMassSubmoduleSystem.mulBoundInProof_19 _ _).2)
  refine ⟨u, fun i => (sub_eq_zero.1 (fEqZero_3 hu ((eventually_ge_atTop {i}).mono fun s hi => ?_))).symm⟩
  rw [← G.sumEqMul_3 a (Finset.singleton_subset_iff.1 hi), ← sub_mul]
  exact (FiniteMassSubmoduleSystem.mulBoundInProof_19 _ _).1

def instMulIdentityCard (f : ℤ → K) : M.toSubmoduleSystem.subalgebraEnd := (G.existsSpanUniv fun i => f i • 1).choose
theorem mulIdentity_39 (f : ℤ → K) (i : ℤ) : G.instMulIdentityCard f * G.π i = f i • G.π i := by
  rw [instMulIdentityCard, (G.existsSpanUniv fun i => f i • 1).choose_spec i, smul_one_mul]
theorem mulIdentity_78 (f : ℤ → K) (i : ℤ) : G.π i * G.instMulIdentityCard f = f i • G.π i := G.fEqG fun j => by
  rw [mul_assoc, mulIdentity_39, mul_smul_comm, smul_mul_assoc, mulIdentity_76]
  split_ifs with h
  exacts [by rw [h], by simp]
theorem mulIdentity_91 (f g : ℤ → K) : G.instMulIdentityCard (f * g) = G.instMulIdentityCard f * G.instMulIdentityCard g := G.fEqG fun i => by
  rw [mul_assoc, mulIdentity_39, mulIdentity_39, mul_smul_comm, mulIdentity_39, smul_smul, Pi.mul_apply, mul_comm]
theorem addIdentity_109 (f g : ℤ → K) : G.instMulIdentityCard (f + g) = G.instMulIdentityCard f + G.instMulIdentityCard g := G.fEqG fun i => by
  rw [add_mul, mulIdentity_39, mulIdentity_39, mulIdentity_39, Pi.add_apply, add_smul]
theorem smulMulAssocMulIdentityEq (c : K) (f : ℤ → K) : G.instMulIdentityCard (c • f) = c • G.instMulIdentityCard f := G.fEqG fun i => by
  rw [smul_mul_assoc, mulIdentity_39, mulIdentity_39, smul_smul, Pi.smul_apply, smul_eq_mul]
theorem oneIdentity_22 : G.instMulIdentityCard 1 = 1 := G.fEqG fun i => by rw [mulIdentity_39, Pi.one_apply, one_smul, one_mul]

theorem stabInProof_6 {f : M.toSubmoduleSystem.subalgebraEnd} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S) :
    Stab f S := by
  let e := fun s : Finset ℤ => ∑ i ∈ s, G.π i
  refine FiniteMassSubmoduleSystem.aLeB_4 (l := atTop) (T := fun s => integrableGtNorm ((1 - e s) * f + e s * f * (1 - e s))) ?_
    (.of_forall fun s => ?_)
  · refine squeeze_zero (fun _ => FiniteMassSubmoduleSystem.valueNonneg_5 _) (fun s => ?_)
      (by simpa using G.tendstoGtAtTop_14.add G.tendstoGtAtTop_14)
    exact (FiniteMassSubmoduleSystem.addLeS _ _).trans (add_le_add (FiniteMassSubmoduleSystem.mulBoundInProof_19 _ _).1 (FiniteMassSubmoduleSystem.mulBoundInProof_19 _ _).2)
  · have block : Stab (e s * f * e s) S := by
      simp only [e, Finset.sum_mul, Finset.mul_sum]
      exact Stab.mprInProof fun j _ => Stab.mprInProof fun i _ => h i j
    have split : f = e s * f * e s + ((1 - e s) * f + e s * f * (1 - e s)) := by noncomm_ring
    conv_lhs => rw [split]
    exact (SubmoduleSystem.Sub.addBound_11 _ _ S).trans (sup_le_sup block (submoduleSystemSubLe _ S))

theorem stabInProof_21 {f : M.toSubmoduleSystem.subalgebraEnd} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S)
    (stabInProof_29 : ∀ i, Stab (G.π i) S) : Stab f S := G.stabInProof_6 h

theorem stabInProof {S : M.Sub Unit} (hS : ∀ i, Stab (G.π i) S) (f : ℤ → K) : Stab (G.instMulIdentityCard f) S :=
  G.stabInProof_6 fun i j => by rw [mulIdentity_78]; exact ((hS i).smul _).mul (hS j)

def degreeOfEqMinpoly (s : Set ℤ) : M.toSubmoduleSystem.subalgebraEnd := G.instMulIdentityCard (s.indicator 1)

open Classical in
theorem mulIdentity_88 (s : Set ℤ) (i : ℤ) : G.degreeOfEqMinpoly s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [degreeOfEqMinpoly, mulIdentity_39, Set.indicator_apply]
  split_ifs <;> simp

theorem mulEqInter (s t : Set ℤ) : G.degreeOfEqMinpoly s * G.degreeOfEqMinpoly t = G.degreeOfEqMinpoly (s ∩ t) := by rw [degreeOfEqMinpoly, degreeOfEqMinpoly, degreeOfEqMinpoly, ← mulIdentity_91, Set.inter_indicator_one]
theorem mulIdentity_67 (s : Set ℤ) : G.degreeOfEqMinpoly s * G.degreeOfEqMinpoly s = G.degreeOfEqMinpoly s := by rw [mulEqInter, Set.inter_self]
theorem subIdentity_163 (s : Set ℤ) : 1 - G.degreeOfEqMinpoly s = G.degreeOfEqMinpoly sᶜ := by
  rw [sub_eq_iff_eq_add, degreeOfEqMinpoly, degreeOfEqMinpoly, ← addIdentity_109, Set.indicator_compl_add_self, oneIdentity_22]
theorem inlIdentitySumEqSingleEq (i : ℤ) : G.degreeOfEqMinpoly {i} = G.π i := G.fEqG fun j => by
  rw [mulIdentity_88, mulIdentity_76]
  by_cases h : i = j <;> simp [h, eq_comm]
theorem iciIdentity_2 (i : ℤ) : G.degreeOfEqMinpoly (Set.Ici i) - G.degreeOfEqMinpoly (Set.Ici (i + 1)) = G.π i := by
  rw [← G.inlIdentitySumEqSingleEq, sub_eq_iff_eq_add, degreeOfEqMinpoly, degreeOfEqMinpoly, degreeOfEqMinpoly, ← addIdentity_109, ← Set.Ioi_insert, Set.insert_eq,
    Set.indicator_union_of_disjoint (by simp)]
  rfl

theorem mulIdentity_451 (f : M.toSubmoduleSystem.subalgebraEnd) (s : Set ℤ) : (integrableGtNorm (G.degreeOfEqMinpoly s)).subInProof_3 f = ⨆ l ∈ s, integrableGtNorm (f * G.π l) := by
  rw [← mulIdentity_48, G.mulIdentity_406]
  refine iSup_congr fun l => ?_
  rw [mul_assoc, mulIdentity_88]
  split_ifs with h <;> simp [h, botIff]

theorem framePreIdentity_3 (s : Set ℤ) : integrableGtNorm (G.degreeOfEqMinpoly s) = ⨆ l ∈ s, integrableGtNorm (G.π l) := by
  simpa only [SubmoduleSystem.Sub.aIdentity_4, one_mul] using G.mulIdentity_451 1 s
theorem iciIdentity (i : ℤ) : G.oneLeFinrank i = integrableGtNorm (G.degreeOfEqMinpoly (Set.Ici i)) := by
  simpa only [oneLeFinrank, Set.mem_Ici] using
    (G.framePreIdentity_3 (Set.Ici i)).symm
theorem iioIdentity (i : ℤ) : G.valuationStrictBound_2 i = integrableGtNorm (G.degreeOfEqMinpoly (Set.Iio i)) := by
  simpa only [valuationStrictBound_2, Set.mem_Iio] using
    (G.framePreIdentity_3 (Set.Iio i)).symm
theorem antitoneInProof_7 : Antitone G.oneLeFinrank := fun _ _ h => biSup_mono fun _ hl => h.trans hl
theorem monotoneInProof_21 : Monotone G.valuationStrictBound_2 := fun _ _ h => biSup_mono fun _ hl => hl.trans_le h
theorem leISupOfLeLe {i l : ℤ} (h : i ≤ l) : integrableGtNorm (G.π l) ≤ G.oneLeFinrank i := le_iSup₂_of_le l h le_rfl
theorem leISupOfLeLe_2 {i l : ℤ} (h : l < i) : integrableGtNorm (G.π l) ≤ G.valuationStrictBound_2 i := le_iSup₂_of_le l h le_rfl

theorem isComplLinearMap (i : ℤ) : IsCompl (G.oneLeFinrank i) (G.valuationStrictBound_2 i) := by
  rw [iciIdentity, iioIdentity, ← Set.compl_Ici, ← subIdentity_163]
  exact SubmoduleSystem.Sub.isComplSub (G.mulIdentity_67 _)

theorem mulIdentity_142 (f : M.toSubmoduleSystem.subalgebraEnd) (i : ℤ) : (G.oneLeFinrank i).subInProof_3 f = ⨆ l ≥ i, integrableGtNorm (f * G.π l) := by
  rw [iciIdentity, mulIdentity_451]
  rfl
theorem mulIdentity_339 (f : M.toSubmoduleSystem.subalgebraEnd) (i : ℤ) : (G.valuationStrictBound_2 i).subInProof_3 f = ⨆ l < i, integrableGtNorm (f * G.π l) := by
  rw [iioIdentity, mulIdentity_451]
  rfl

theorem stabIff_2 (S : M.Sub Unit) : (∀ i, Stab (G.π i) S) ↔ ∀ i, S = S ⊓ G.oneLeFinrank i ⊔ S ⊓ G.valuationStrictBound_2 i := by
  have cut : ∀ i, Stab (G.degreeOfEqMinpoly (Set.Ici i)) S ↔ S = S ⊓ G.oneLeFinrank i ⊔ S ⊓ G.valuationStrictBound_2 i := fun i => by
    rw [iciIdentity, iioIdentity, ← Set.compl_Ici, ← subIdentity_163]
    exact SubmoduleSystem.subIff_10 (G.mulIdentity_67 _) S
  simp only [← cut]
  exact ⟨fun h i => G.stabInProof h _, fun h i => G.iciIdentity_2 i ▸ (h i).intermediateFieldGt (h (i + 1))⟩

def evalEqZero_8 : SubalgebraEndIdemSupportIdentityData_2 M where
  π i := G.π (-i - 1)
  idem _ := G.idem _
  supportIdentity i j h := G.supportIdentity _ _ (by omega)
  total := top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le (-i - 1) (by simp)))
  sq := by
    have inj : Function.Injective fun i : ℤ => -i - 1 := fun i j (h : -i - 1 = -j - 1) => by omega
    simpa [Function.comp_def] using (G.summableGtPow_4 1).comp_injective inj

theorem leAntisymmISupEq (i : ℤ) : G.evalEqZero_8.oneLeFinrank i = G.valuationStrictBound_2 (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.leISupOfLeLe_2 (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [evalEqZero_8]))

theorem indicatorBound_2 (s : Set ℤ) : FiniteMassSubmoduleSystem.rank (integrableGtNorm (G.degreeOfEqMinpoly s)) ≤ ∑' l, s.indicator (fun l => FiniteMassSubmoduleSystem.rank (integrableGtNorm (G.π l))) l := by
  have val : ∀ l, val (⨆ _ : l ∈ s, integrableGtNorm (G.π l)) = s.indicator (fun l => FiniteMassSubmoduleSystem.rank (integrableGtNorm (G.π l))) l := fun l => by
    by_cases h : l ∈ s <;> simp [h, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.rank_bot]
  rw [framePreIdentity_3, ← FiniteMassSubmoduleSystem.subCardEq, ← tsum_congr val]
  exact CompleteRankLattice.sumBound_49 ((G.summableGt_2.indicator s).congr fun l => (val l).symm)

theorem tendstoGtAtTop_44 : Tendsto (fun n : ℕ => (n : ℝ) * FiniteMassSubmoduleSystem.rank (G.oneLeFinrank n)) atTop (𝓝 0) := by
  let c := fun l => FiniteMassSubmoduleSystem.rank (integrableGtNorm (G.π l))
  have lim : Tendsto (fun n : ℕ => ∑' l, n * (Set.Ici (n : ℤ)).indicator c l) atTop (𝓝 (∑' _ : ℤ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence G.sq (fun l => tendsto_const_nhds.congr' ?_)
      (.of_forall fun n l => ?_)
    · filter_upwards [eventually_gt_atTop l.toNat] with n hn
      rw [Set.indicator_of_notMem (by simp only [Set.mem_Ici]; omega), mul_zero]
    · by_cases h : l ∈ Set.Ici (n : ℤ)
      · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (mul_nonneg n.cast_nonneg (FiniteMassSubmoduleSystem.valueNonneg_5 _))]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.trans (Int.le_self_sq l)) (FiniteMassSubmoduleSystem.valueNonneg_5 _)
      · rw [Set.indicator_of_notMem h, mul_zero, norm_zero]
        exact mul_nonneg (sq_nonneg _) (FiniteMassSubmoduleSystem.valueNonneg_5 _)
  rw [tsum_zero] at lim
  refine squeeze_zero (fun n => mul_nonneg n.cast_nonneg (FiniteMassSubmoduleSystem.valueNonneg_5 _)) (fun n => ?_) lim
  rw [tsum_mul_left, iciIdentity]
  exact mul_le_mul_of_nonneg_left (G.indicatorBound_2 _) n.cast_nonneg

theorem topIdentity_18 : ⨆ i, G.oneLeFinrank i = ⊤ :=
  top_le_iff.1 (G.total.ge.trans (iSup_mono fun _ => G.leISupOfLeLe le_rfl))

theorem botIdentity_15 : ⨅ i, G.oneLeFinrank i = ⊥ := by
  refine CompleteRankLattice.aEqBot (ge_of_tendsto G.tendstoGtAtTop_44 ((eventually_ge_atTop 1).mono fun n hn => ?_))
  exact (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (iInf_le _ _)).trans (le_mul_of_one_le_left (FiniteMassSubmoduleSystem.valueNonneg_5 _) (by exact_mod_cast hn))

private theorem integrableOnGtIoi_12 : IntegrableOn (fun a : ℝ => a * FiniteMassSubmoduleSystem.rank (G.oneLeFinrank ⌈a - 1 / 2⌉)) (Set.Ioi 0) := by
  refine integrableOnGtIoi_2 (fun l => FiniteMassSubmoduleSystem.valueNonneg_5 (integrableGtNorm (G.π l))) (G.summableGtPow_4 (1 / 2))
    (fun a b h => FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (G.antitoneInProof_7 (Int.ceil_mono (by linarith)))) (fun _ => FiniteMassSubmoduleSystem.valueNonneg_5 _) fun a _ => ?_
  rw [iciIdentity]
  refine (ENNReal.ofReal_le_ofReal (G.indicatorBound_2 _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => FiniteMassSubmoduleSystem.valueNonneg_5 _) _)
    (G.summableGt_2.indicator _)]
  refine tsum_congr fun l => ?_
  simp only [Set.indicator_apply, Set.mem_Ici, Set.mem_Iic, Int.ceil_le, sub_le_iff_le_add]
  split_ifs <;> simp

theorem subGt_16 : IsL2Filtration fun a : ℝ => G.oneLeFinrank ⌈a - 1 / 2⌉ where
  anti a b h := G.antitoneInProof_7 (Int.ceil_mono (by linarith))
  left a := by
    refine le_antisymm (le_iInf₂ fun b hb => G.antitoneInProof_7 (Int.ceil_mono (by linarith [hb.le]))) ?_
    obtain ⟨b, h₁, h₂⟩ := exists_between
      (show (⌈a - 1 / 2⌉ : ℝ) - 1 / 2 < a by linarith [Int.ceil_lt_add_one (a - 1 / 2)])
    exact iInf₂_le_of_le b h₂ (G.antitoneInProof_7 (Int.le_ceil_iff.2 (by linarith)))
  top := top_le_iff.1 (G.topIdentity_18.ge.trans (iSup_le fun i => le_iSup_of_le (i + 1 / 2) (by simp)))
  bot := le_bot_iff.1 ((le_iInf fun i => iInf_le_of_le ((i : ℤ) + 1 / 2 : ℝ) (by simp)).trans G.botIdentity_15.le)
  integrableOn_Ioi_mul_val := G.integrableOnGtIoi_12
  integrableOn_Iio_mul_sub_val := by
    have rev : IntegrableOn (fun a : ℝ => -a * FiniteMassSubmoduleSystem.rank (G.evalEqZero_8.oneLeFinrank ⌈-a - 1 / 2⌉)) (Set.Iio 0) :=
      IntegrableOn.comp_neg_Iio (f := fun a : ℝ => a * FiniteMassSubmoduleSystem.rank (G.evalEqZero_8.oneLeFinrank ⌈a - 1 / 2⌉))
        (by rw [neg_zero]; exact G.evalEqZero_8.integrableOnGtIoi_12)
    have anti : Antitone fun a : ℝ => val (G.oneLeFinrank ⌈a - 1 / 2⌉) := fun a b h =>
      FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (G.antitoneInProof_7 (Int.ceil_mono (by linarith)))
    refine rev.mono' (measurable_id.mul (measurable_const.sub anti.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [FiniteMassSubmoduleSystem.matrixEqRange, FiniteMassSubmoduleSystem.subCardEq, sub_eq_of_eq_add' (FiniteMassSubmoduleSystem.addIdentity_64 (G.isComplLinearMap _)).symm, norm_mul,
      Real.norm_of_nonpos ha.le, Real.norm_of_nonneg (FiniteMassSubmoduleSystem.valueNonneg_5 _), leAntisymmISupEq]
    refine mul_le_mul_of_nonneg_left (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (G.monotoneInProof_21 ?_)) (neg_nonneg.2 ha.le)
    rw [le_neg, Int.ceil_le]
    push_cast
    linarith [Int.ceil_lt_add_one (a - 1 / 2)]

theorem subGt_25 : IsL2Filtration fun a : ℝ => G.valuationStrictBound_2 (-⌈a - 1 / 2⌉) := by simpa only [leAntisymmISupEq] using G.evalEqZero_8.subGt_16
def valuationInProof_2 : M.F := G.subGt_16.toL2Filtration
def w' : M.F := G.subGt_25.toL2Filtration
theorem valuationEqSub (a : ℝ) : G.valuationInProof_2.step a = G.oneLeFinrank ⌈a - 1 / 2⌉ := rfl
theorem stepEqSub (a : ℝ) : G.w'.step a = G.valuationStrictBound_2 (-⌈a - 1 / 2⌉) := rfl

theorem valuationInProof_9 : L2Filtration.IsOpposite G.valuationInProof_2 G.w' := by
  refine L2Filtration.matrixInProof_166 ((Set.countable_range fun i : ℤ => (i : ℝ) + 1 / 2).dense_compl ℝ) fun a ha => ?_
  have ne : a - 1 / 2 ≠ ⌈a - 1 / 2⌉ := fun h => ha ⟨_, eq_add_of_sub_eq h |>.symm⟩
  have : ⌈-a - 1 / 2⌉ = -⌈a - 1 / 2⌉ := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [(Int.le_ceil (a - 1 / 2)).lt_of_ne ne, Int.ceil_lt_add_one (a - 1 / 2)]
  rw [valuationEqSub, stepEqSub, this, neg_neg]
  exact G.isComplLinearMap _

theorem sEqStep_2 (S : M.Sub Unit) : L2Filtration.PairingsCancelAt G.valuationInProof_2 G.w' S ↔ ∀ i, Stab (G.π i) S := by
  rw [stabIff_2]
  constructor
  · intro h i
    refine le_antisymm ((G.valuationInProof_9.sEqStep_3 h (i + 1 / 2)).trans_le ?_) (sup_le inf_le_left inf_le_left)
    rw [valuationEqSub, add_sub_cancel_right, Int.ceil_intCast]
    refine sup_le_sup_left (inf_le_inf_left S (iSup₂_le fun b hb => G.monotoneInProof_21 ?_)) _
    rw [neg_le, Int.le_ceil_iff]
    push_cast
    linarith [Set.mem_Ioi.1 hb]
  · refine fun h => (G.valuationInProof_9.sEqStep_2 S).2 fun a _ => ?_
    refine le_antisymm ((h ⌈a - 1 / 2⌉).trans_le ?_) (sup_le inf_le_left inf_le_left)
    refine sup_le_sup_left (inf_le_inf_left S (G.monotoneInProof_21 ?_)) _
    rw [le_neg, Int.ceil_le]
    push_cast
    linarith [Int.ceil_lt_add_one (a - 1 / 2)]

theorem lamInProof_5.botIdentity_30 {G : SubalgebraEndIdemSupportIdentityData_2 M} {n : ℕ} (h : G.lamInProof_5 n) {i : ℤ} (hi : n ≤ i) : G.oneLeFinrank i = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun l hl => (botIff.2 (h l (.inr (hi.trans hl)))).le)
theorem lamInProof_5.botIdentity_37 {G : SubalgebraEndIdemSupportIdentityData_2 M} {n : ℕ} (h : G.lamInProof_5 n) {i : ℤ} (hi : i ≤ -n) : G.valuationStrictBound_2 i = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun l hl => (botIff.2 (h l (.inl (hl.trans_le hi)))).le)
theorem lamInProof_5.topIdentity_65 {G : SubalgebraEndIdemSupportIdentityData_2 M} {n : ℕ} (h : G.lamInProof_5 n) {i : ℤ} (hi : i ≤ -n) : G.oneLeFinrank i = ⊤ := by
  rw [← (G.isComplLinearMap i).sup_eq_top, h.botIdentity_37 hi, sup_bot_eq]

theorem lamInProof_5.mulGeValuation {G : SubalgebraEndIdemSupportIdentityData_2 M} {n : ℕ} (h : G.lamInProof_5 n) (m : ℕ) : IsIntegerStepWithin (((2 * m : ℕ) : ℝ≥0) • G.valuationInProof_2) (2 * m * n) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using IsIntegerStepWithin.aevalIff
  have pos : (0 : ℝ) < 2 * m := by positivity
  have step : ∀ a, (((2 * m : ℕ) : ℝ≥0) • G.valuationInProof_2).step a = G.oneLeFinrank ⌈a / (2 * m) - 1 / 2⌉ := fun a => by
    rw [L2Filtration.stepBoundInProof (by positivity), valuationEqSub]
    simp
  have ceil : ∀ (a : ℝ) (k : ℤ), ⌈a / (2 * m) - 1 / 2⌉ ≤ k ↔ a ≤ (2 * m * k + m : ℤ) := fun a k => by
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ pos]
    exact iff_of_eq (by push_cast; ring_nf)
  simp only [IsIntegerStepWithin, step]
  refine ⟨fun a => congrArg G.oneLeFinrank (eq_of_forall_ge_iff fun k => ?_), h.topIdentity_65 ?_, h.botIdentity_30 ?_⟩
  · rw [ceil, ceil, ← Int.ceil_le, Int.cast_le]
  · rw [ceil]
    push_cast
    linarith
  · rw [← Int.sub_one_lt_iff, ← not_le, ceil, not_le]
    push_cast
    linarith

section Chain
variable {A : Type*} [Ring A] {e : ℤ → A} (mul : ∀ i j, e i * e j = e (max i j))
include mul
private theorem addIdentity_601 (i l : ℤ) : e i * (e l - e (l + 1)) = if i ≤ l then e l - e (l + 1) else 0 := by
  rw [mul_sub, mul, mul]
  split_ifs with hl
  · rw [max_eq_right hl, max_eq_right (by omega)]
  · rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]

private theorem addIdentity_363 (i j : ℤ) :
    (e i - e (i + 1)) * (e j - e (j + 1)) = if i = j then e j - e (j + 1) else 0 := by
  rw [sub_mul, addIdentity_601 mul, addIdentity_601 mul]
  split_ifs <;> first | omega | simp

private theorem addEqZero_12 (i : ℤ) : (e i - e (i + 1)) * e (i + 1) = 0 := by simp [sub_mul, mul]
end Chain

private theorem evalEqTotalDegree {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C)
    (h : ∀ i, IsCompl (A i) (C i)) : ∃ e : ℤ → M.toSubmoduleSystem.subalgebraEnd, (∀ i j, e i * e j = e (max i j)) ∧
      (∀ i, integrableGtNorm (e i) = A i) ∧ ∀ i, integrableGtNorm (1 - e i) = C i := by
  choose e idem idemImC imC using fun i => SubmoduleSystem.mulEqSub (h i)
  refine ⟨e, fun i j => ?_, idemImC, imC⟩
  rcases le_total i j with hij | hij
  · rw [max_eq_right hij]
    exact (mulIff (idem i)).1 ((idemImC j).trans_le ((hA hij).trans (idemImC i).ge))
  · have := (mulIff (IsIdempotentElem.one_sub (idem i))).1 ((imC j).trans_le ((hC hij).trans (imC i).ge))
    rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero] at this
    rw [max_eq_left hij, ← this]

private theorem addBound_446 {e : ℤ → M.toSubmoduleSystem.subalgebraEnd} (small : Tendsto (fun k => FiniteMassSubmoduleSystem.rank (integrableGtNorm (e k))) atTop (𝓝 0))
    (i : ℤ) : integrableGtNorm (e i) ≤ ⨆ l ≥ i, integrableGtNorm (e l - e (l + 1)) := by
  refine FiniteMassSubmoduleSystem.aLeB_4 small ((eventually_ge_atTop i).mono fun k hk => ?_)
  induction k, hk using Int.leInduction with
  | base => exact le_sup_right
  | succ k hk ih =>
    refine ih.trans (sup_le le_sup_left ?_)
    have := addBound_309 (e k - e (k + 1)) (e (k + 1))
    rw [sub_add_cancel] at this
    exact this.trans (sup_le_sup_right (le_iSup₂ (f := fun l (_ : l ≥ i) => integrableGtNorm (e l - e (l + 1))) k hk) _)

theorem existsImCIdem {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C) (h : ∀ i, IsCompl (A i) (C i))
    (top : ⨆ i, A i = ⊤) (bot : ⨅ i, A i = ⊥)
    (sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * (FiniteMassSubmoduleSystem.rank (A i) - FiniteMassSubmoduleSystem.rank (A (i + 1)))) :
    ∃ G : SubalgebraEndIdemSupportIdentityData_2 M, (∀ i, G.oneLeFinrank i = A i) ∧ ∀ i, G.valuationStrictBound_2 i = C i := by
  obtain ⟨e, mul, idemImC, imC⟩ := evalEqTotalDegree hA hC h
  have idem : ∀ i, e i * e i = e i := fun i => by rw [mul, max_self]
  have hAddIdentityIdentity_12 := fun i => (addIdentity_363 mul i i).trans (ite_eq_left rfl)
  have hAddIdentity_348 : ∀ i, FiniteMassSubmoduleSystem.rank (integrableGtNorm (e i - e (i + 1))) = FiniteMassSubmoduleSystem.rank (A i) - FiniteMassSubmoduleSystem.rank (A (i + 1)) := fun i => by
    have := FiniteMassSubmoduleSystem.addIdentity_145 (hAddIdentityIdentity_12 i) (idem (i + 1)) (addEqZero_12 mul i)
      ((addIdentity_601 mul _ _).trans (ite_eq_right (by omega)))
    rw [sub_add_cancel] at this
    rw [← idemImC i, ← idemImC (i + 1)]
    exact eq_sub_of_add_eq this.symm
  have le : ∀ i, A i ≤ ⨆ l ≥ i, integrableGtNorm (e l - e (l + 1)) := fun i => (idemImC i).ge.trans <| addBound_446
    (by simpa only [bot, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.rank_bot, idemImC] using CompleteRankLattice.tendstoGtAtTop_6 hA) i
  let G : SubalgebraEndIdemSupportIdentityData_2 M := ⟨fun i => e i - e (i + 1), hAddIdentityIdentity_12, fun i j hij => (addIdentity_363 mul i j).trans (ite_eq_right hij),
    top_le_iff.1 (top.ge.trans (iSup_le fun i => (le i).trans (iSup₂_le fun l _ => le_iSup_of_le l le_rfl))),
    by simpa only [hAddIdentity_348] using sq⟩
  have ge : ∀ i, G.oneLeFinrank i = A i := fun i => le_antisymm (iSup₂_le fun l hl =>
    ((mulIff (idem i)).2 ((addIdentity_601 mul i l).trans (ite_eq_left hl))).trans (idemImC i).le) (le i)
  refine ⟨G, ge, fun i => FiniteMassSubmoduleSystem.aEqB_4 (iSup₂_le fun l hl => ?_) ?_⟩
  · refine ((mulIff (IsIdempotentElem.one_sub (idem i))).2 ?_).trans (imC i).le
    rw [sub_mul, one_mul, sub_eq_self]
    exact (addIdentity_601 mul i l).trans (ite_eq_right hl.not_ge)
  · linarith [FiniteMassSubmoduleSystem.addIdentity_64 (h i), FiniteMassSubmoduleSystem.addIdentity_64 (ge i ▸ G.isComplLinearMap i)]
end SubalgebraEndIdemSupportIdentityData_2

theorem existsStepStab {n n' : M.F} (h : L2Filtration.IsOpposite n n') {δ : ℝ} (hδ : 0 < δ) : ∃ G : SubalgebraEndIdemSupportIdentityData_2 M,
    (∀ i : ℤ, G.oneLeFinrank i = n.step (i * δ)) ∧ (∀ i : ℤ, n.rankMeasure {i * δ} = 0 → G.valuationStrictBound_2 i = n'.step (-(i * δ))) ∧
      ∀ S, L2Filtration.PairingsCancelAt n n' S → ∀ i, Stab (G.π i) S := by
  have mono : Monotone fun i : ℤ => (i : ℝ) * δ := fun i j hij =>
    mul_le_mul_of_nonneg_right (Int.cast_le.2 hij) hδ.le
  obtain ⟨G, ge, lt⟩ := SubalgebraEndIdemSupportIdentityData_2.existsImCIdem (A := fun i => n.step (i * δ))
    (C := fun i => ⨆ b ∈ Set.Ioi (-(i * δ)), n'.step b) (n.anti.comp_monotone mono)
    (fun i j hij => biSup_mono fun b hb => (neg_le_neg (mono hij)).trans_lt hb) (fun i => h.isComplMemIoi _)
    (top_le_iff.1 (n.top.ge.trans (iSup_le fun a => le_iSup_of_le ⌊a / δ⌋
      (n.anti ((le_div_iff₀ hδ).1 (Int.floor_le _))))))
    (le_bot_iff.1 ((le_iInf fun a => iInf_le_of_le ⌈a / δ⌉
      (n.anti ((div_le_iff₀ hδ).1 (Int.le_ceil _)))).trans n.bot.le))
    (n.summableGtStep hδ)
  refine ⟨G, ge, fun i hi => FiniteMassSubmoduleSystem.aEqB_4 ?_ ?_, fun S hS => (G.stabIff_2 S).2 fun i => ?_⟩
  · exact (lt i).trans_le (iSup₂_le fun b hb => n'.anti (le_of_lt hb))
  · linarith [FiniteMassSubmoduleSystem.addIdentity_64 (h.isComplLinearMap hi), FiniteMassSubmoduleSystem.addIdentity_64 (ge i ▸ G.isComplLinearMap i)]
  · rw [ge, lt]
    exact h.sEqStep_3 hS _
end ArithmeticProofFramework.ResidueGeometry
