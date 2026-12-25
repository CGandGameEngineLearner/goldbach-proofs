module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.WindowRange
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.LeShift
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.AddMem
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.DropMaps
import all Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.HGToNNReal

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.EqvHjTheory
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {n j j' : ℕ} {η l η' l' η'' l'' : ℝ}

def lowInProof_3 (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0
def low (D : PrimeDigitModel W) (n : ℕ) (γ : ℝ → ℝ≥0) (j : ℕ) : PrimePowerFiltrationRule W n := digitFiltration D n (lowInProof_3 γ j)

theorem lowInProof_4 {γ : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) (j i : ℕ) : IsBoundedWeight p (lowInProof_3 γ j i) := by
  unfold lowInProof_3
  split_ifs
  exacts [h, IsDenseHjTheory.constMeasure]

variable {D : PrimeDigitModel W} [W.IsDense] {E : MixedSampleSpace → ZMod (p ^ n)}

theorem matrixEqMin_2 (hp : 7 ≤ p) (hE : IsUniformLocal E) {γ γ' : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) (h' : IsBoundedWeight p γ') (hj : j ≤ n) :
    conePairing (low D n γ j E) (low D n γ' j' E) = (min j j' : ℕ) * weightInner p γ γ' := by
  rw [low, low, (spanRangeIdentity (lowInProof_4 h j) (lowInProof_4 h' j') 1 hE).2.2, D.measureIdentity_2 (by omega),
    ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi => ?_,
    Finset.sum_congr rfl (g := fun _ => weightInner p γ γ') fun i hi => ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · obtain ⟨h₁, h₂⟩ := lt_min_iff.1 (Finset.mem_range.1 hi)
    simp only [lowInProof_3, h₁, h₂, ite_true, weightInner]
  · rcases min_le_iff.1 (not_lt.1 (Finset.mem_range.not.1 hi)) with h₁ | h₁ <;> simp [lowInProof_3, h₁.not_gt]

theorem lamEqFinrankIdentity (D : PrimeDigitModel W) (hE : IsUniformLocal E) :
    ∃ hyInProof_2, L2Filtration.IsOpposite (truncEntropySum W n E) hyInProof_2 ∧ ∀ y ∈ IsDenseHjTheory.spanRange_7 D E, L2Filtration.PairingsCancelOnSteps (truncEntropySum W n E) hyInProof_2 y := by
  obtain ⟨E', -, ind⟩ := isRatLeSqrt Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.rangeIdentity ind.symm
  obtain ⟨topInProof, -, -, comapBound, -⟩ := matrixSpanRange (D := D) hE hB
  refine ⟨_, topInProof, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact comapBound γ hγ

omit [W.IsDense] in
theorem lowMembership {γ : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) (j : ℕ) : low D n γ j E ∈ IsDenseHjTheory.spanRange_7 D E :=
  ⟨_, lowInProof_4 h j, rfl⟩

section One
variable (h : ResidueGeometry.IsAdmissibleWindow p η l) (L : GoodRuleTower D η l)
include h
theorem matrixLow_2 (hj : j ≤ n) (hE : IsUniformLocal E) : IsAsymptotic (truncEntropySum W n E) ((L.G j).up n E) (low D n (windowIndicator η l) j E) :=
  ((L.good j).matrixGtIndicatorBase h hj).2.2.2.2.2 E hE
theorem powEqMul_10 (hj : j ≤ n) (hE : IsUniformLocal E) : radius ((L.G j).up n E) ^ 2 = j * windowMass η :=
  (L.good j).powEqFinrank h (PrimeCharPCondition_3.polynomialIdentity_4 hj hE)
theorem matrixNonneg_4 (hj : j ≤ n) (hE : IsUniformLocal E) {u : W.M.F} (hu : IsFixedByStabilizer E u) : 0 ≤ conePairing ((L.G j).up n E) u :=
  matrixNonneg ((L.good j).matrixGtIndicatorBase h hj).1 ((L.good j).matrixGtIndicatorBase h hj).2.1 hE (hu.impMono hE.1)
theorem mulLeMatrix_8 (hj : j ≤ n) (hE : IsUniformLocal E) {y : PrimePowerFiltrationRule W n} (hy : Eqv y) (le : Le ((L.G j).up n) y) :
    j * windowMass η ≤ conePairing ((L.G j).up n E) (y E) := by
  obtain ⟨eqvRefl, -, rBound_10, -⟩ := (L.good j).matrixGtIndicatorBase h hj
  have := powLeMatrix (ϱ := 1) eqvRefl (by simpa only [one_smul] using rBound_10) hE.1 (f := id) hE (hy.aevalEqU hE)
    (iffHEIndepIff.1 (valuationIffComap.1 le) E hE)
  rwa [zero_mul, sub_zero, Function.id_comp, powEqMul_10 h L hj hE] at this
theorem submoduleZMod_61 (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    IsDenseHjTheory.LeShift ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((L.G j).up n) ((L.G j').up n) := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (IsDenseHjTheory.submoduleIff_11.2 (L.xLePow_3 h hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ))
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    obtain ⟨O, hG', -⟩ := L.step j'
    intro E E' hE
    simpa using PrimeCharPCondition_3.valueEqExp h (L.good j') hj hG' hE
end One

section Two
variable (h : ResidueGeometry.IsAdmissibleWindow p η l) (h' : ResidueGeometry.IsAdmissibleWindow p η' l') (L : GoodRuleTower D η l) (L' : GoodRuleTower D η' l')
include h h'
theorem matrixLeMin (hj : j ≤ n) (hj' : j' ≤ n) (hE : IsUniformLocal E) :
    conePairing ((L.G j).up n E) ((L'.G j').up n E) ≤ (min j j' : ℕ) * weightInner p (windowIndicator η l) (windowIndicator η' l') := by
  obtain ⟨hyInProof_2, topInProof, comapBound⟩ := lamEqFinrankIdentity D hE
  rw [← matrixEqMin_2 (D := D) h.seven_le hE (indicatorBase_2 η l) (indicatorBase_2 η' l') hj]
  exact (matrixInProof_107 topInProof (comapBound _ (lowMembership (indicatorBase_2 η l) j)) (comapBound _ (lowMembership (indicatorBase_2 η' l') j'))
    (matrixLow_2 h L hj hE) (matrixLow_2 h' L' hj' hE)).1
theorem mulLeMatrix_9 (sub : window η' l' ⊆ window η l) (hj : j ≤ j') (hj' : j' ≤ n) (hE : IsUniformLocal E) :
    j * windowMass η' ≤ conePairing ((L'.G j).up n E) ((L.G j').up n E) := by
  have eqvRefl := fun i (hi : i ≤ n) => PrimeCharPCondition_3.eqvTop hi (L'.good i).isCenteredEquivariant
  have top := (PrimeCharPCondition_3.eqvTop hj' (L.good j').isCenteredEquivariant).eqv
  exact mulLeMatrix_8 h' L' (hj.trans hj') hE top (Le.trans (eqvRefl j (hj.trans hj')).eqv (eqvRefl j' hj') top
    (L'.xLePow_3 h' hj hj') (PrimeCharPCondition_3.xLePow_3 hj' (add_memInProof h h' sub L L' j')))
end Two

omit [Fact p.Prime] in
theorem valuePos_9 (h : ResidueGeometry.IsAdmissibleWindow p η l) : 0 < lo η l := mul_pos (by linarith [h.two_le_l]) (by linarith [h.eta_lt])
omit [Fact p.Prime] in
theorem iooIooSubsetIooIffLt (h : ResidueGeometry.IsAdmissibleWindow p η l) : lo η l < hiEnd η l := by rw [lo, hiEnd]; nlinarith [h.eta_pos, h.two_le_l]
omit [Fact p.Prime] in
theorem xMemSpan (h : ResidueGeometry.IsAdmissibleWindow p η l) : 5 * hiEnd η l < 6 * lo η l := by rw [lo, hiEnd]; nlinarith [h.eta_lt, h.two_le_l]
omit [Fact p.Prime] in
theorem logIdentity_42 (h : ResidueGeometry.IsAdmissibleWindow p η l) : windowMass η = Real.log (hiEnd η l) - Real.log (lo η l) := by
  have analyticAtInProof : l ≠ 0 := ne_of_gt (by linarith [h.two_le_l])
  rw [← Real.log_div ((valuePos_9 h).trans (iooIooSubsetIooIffLt h)).ne' (valuePos_9 h).ne', lo, hiEnd, mul_div_mul_left _ _ analyticAtInProof, windowMass]

omit [Fact p.Prime] in
theorem mulEqIoo (η l η' l' μ : ℝ) : (windowIndicator η l μ * windowIndicator η' l' μ : ℝ) =
    (Set.Ioo (max (lo η l) (lo η' l')) (min (hiEnd η l) (hiEnd η' l'))).indicator 1 μ := by
  rw [← Set.Ioo_inter_Ioo, Set.inter_indicator_one]
  by_cases a : μ ∈ window η l <;> by_cases b : μ ∈ window η' l' <;> simp [windowIndicator, a, b, ← window.eq_1]
theorem valueEqZero_249 (h : min (hiEnd η l) (hiEnd η' l') ≤ max (lo η l) (lo η' l')) :
    weightInner p (windowIndicator η l) (windowIndicator η' l') = 0 := by
  simp [weightInner, mulEqIoo, Set.Ioo_eq_empty h.not_gt]
theorem integralCongrAeOfForallEq (h : ResidueGeometry.IsAdmissibleWindow p η'' l'') (a : lo η'' l'' = max (lo η l) (lo η' l'))
    (b : hiEnd η'' l'' = min (hiEnd η l) (hiEnd η' l')) : weightInner p (windowIndicator η l) (windowIndicator η' l') = windowMass η'' := by
  rw [← h.indicatorBaseIdentity.1, weightInner]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  simp only [mulEqIoo, ← a, ← b]
  by_cases c : μ ∈ window η'' l'' <;> simp [windowIndicator, c, ← window.eq_1]

theorem symEqElim (h : ResidueGeometry.IsAdmissibleWindow p η l) (h' : ResidueGeometry.IsAdmissibleWindow p η' l') (h'' : ResidueGeometry.IsAdmissibleWindow p η'' l'') (L : GoodRuleTower D η l)
    (L' : GoodRuleTower D η' l') (L'' : GoodRuleTower D η'' l'') (a : lo η' l' = lo η l) (b : hiEnd η' l' = lo η'' l'')
    (c : hiEnd η'' l'' = hiEnd η l) (hj : j ≤ n) (hE : IsUniformLocal E) :
    (L.G j).up n E = (L'.G j).up n E ⊞₂ (L''.G j).up n E := by
  have sub' : window η' l' ⊆ window η l := Set.Ioo_subset_Ioo a.ge (by rw [b, ← c]; exact (iooIooSubsetIooIffLt h'').le)
  have hLEqIooSubsetIoo : window η'' l'' ⊆ window η l := Set.Ioo_subset_Ioo (by rw [← a, ← b]; exact (iooIooSubsetIooIffLt h').le) c.le
  have h₁ := mulLeMatrix_9 h h' L L' sub' le_rfl hj hE
  have h₂ := mulLeMatrix_9 h h'' L L'' hLEqIooSubsetIoo le_rfl hj hE
  have h₃ := matrixLeMin h' h'' L' L'' hj hj hE
  rw [valueEqZero_249 ((min_le_left _ _).trans (b.le.trans (le_max_right _ _))), mul_zero] at h₃
  have h₄ := matrixBound ((L.G j).up n E) ((L'.G j).up n E) ((L''.G j).up n E)
  have add : windowMass η = windowMass η' + windowMass η'' := by rw [logIdentity_42 h, logIdentity_42 h', logIdentity_42 h'', a, b, c]; ring
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [integrableOnEqIoi, powEqMatrix, powEqMul_10 h L hj hE, powEqMul_10 h' L' hj hE, powEqMul_10 h'' L'' hj hE, add]
  rw [matrixIdentity] at h₁ h₂
  linarith

variable (D) in
theorem isAlgebraicGt (h : ResidueGeometry.IsAdmissibleWindow p η l) (hI : window η l ⊆ windowRange p) {a b : ℝ} (ha : lo η l ≤ a) (hab : a < b)
    (hb : b ≤ hiEnd η l) : ∃ η' l', ResidueGeometry.IsAdmissibleWindow p η' l' ∧ lo η' l' = a ∧ hiEnd η' l' = b ∧ Nonempty (GoodRuleTower D η' l') := by
  obtain ⟨h₁, h₂⟩ := (Set.Ioo_subset_Ioo_iff (iooIooSubsetIooIffLt h)).1 hI
  obtain ⟨η', l', h', e₁, e₂⟩ := existsPosFieldSimp h.seven_le (h₁.trans ha) hab (hb.trans h₂) (by linarith [xMemSpan h])
  exact ⟨η', l', h', e₁, e₂, strictMonoEqUniv h'⟩

def BelowInProof (L' : GoodRuleTower D η' l') (L : GoodRuleTower D η l) : Prop :=
  ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : MixedSampleSpace → ZMod (p ^ n)⦄, IsUniformLocal E → ∀ ⦃u : W.M.F⦄, IsFixedByStabilizer E u →
    conePairing u ((L'.G j).up n E) ≤ conePairing u ((L.G j).up n E)

theorem belowL (h : ResidueGeometry.IsAdmissibleWindow p η l) (h' : ResidueGeometry.IsAdmissibleWindow p η' l') (h'' : ResidueGeometry.IsAdmissibleWindow p η'' l'') (L : GoodRuleTower D η l)
    (L' : GoodRuleTower D η' l') (L'' : GoodRuleTower D η'' l'') (a : lo η' l' = lo η l) (b : hiEnd η' l' = lo η'' l'')
    (c : hiEnd η'' l'' = hiEnd η l) : BelowInProof L' L ∧ BelowInProof L'' L := by
  constructor <;> intro n j hj E hE u hu <;> rw [symEqElim h h' h'' L L' L'' a b c hj hE] <;>
    refine le_trans ?_ (matrixBound _ _ _)
  · exact le_add_of_nonneg_right (matrixIdentity u _ ▸ matrixNonneg_4 h'' L'' hj hE hu)
  · exact le_add_of_nonneg_left (matrixIdentity u _ ▸ matrixNonneg_4 h' L' hj hE hu)

theorem differentiableAtIdentity (h : ResidueGeometry.IsAdmissibleWindow p η l) (hI : window η l ⊆ windowRange p) (L : GoodRuleTower D η l) {a : ℝ} (ha : lo η l ≤ a)
    (hb : a < hiEnd η l) :
    ∃ η' l', ResidueGeometry.IsAdmissibleWindow p η' l' ∧ lo η' l' = a ∧ hiEnd η' l' = hiEnd η l ∧ ∃ L' : GoodRuleTower D η' l', BelowInProof L' L := by
  rcases ha.eq_or_lt with e | lt
  · exact ⟨η, l, h, e, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  · obtain ⟨η₁, l₁, h₁, a₁, b₁, ⟨L₁⟩⟩ := isAlgebraicGt D h hI le_rfl lt hb.le
    obtain ⟨η₂, l₂, h₂, a₂, b₂, ⟨L₂⟩⟩ := isAlgebraicGt D h hI ha hb le_rfl
    exact ⟨η₂, l₂, h₂, a₂, b₂, L₂, (belowL h h₁ h₂ L L₁ L₂ a₁ (b₁.trans a₂.symm) b₂).2⟩
theorem vIdentity_11 (h : ResidueGeometry.IsAdmissibleWindow p η l) (hI : window η l ⊆ windowRange p) (L : GoodRuleTower D η l) {b : ℝ} (ha : lo η l < b)
    (hb : b ≤ hiEnd η l) :
    ∃ η' l', ResidueGeometry.IsAdmissibleWindow p η' l' ∧ lo η' l' = lo η l ∧ hiEnd η' l' = b ∧ ∃ L' : GoodRuleTower D η' l', BelowInProof L' L := by
  rcases hb.eq_or_lt with e | lt
  · exact ⟨η, l, h, rfl, e.symm, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  · obtain ⟨η₁, l₁, h₁, a₁, b₁, ⟨L₁⟩⟩ := isAlgebraicGt D h hI le_rfl ha hb
    obtain ⟨η₂, l₂, h₂, a₂, b₂, ⟨L₂⟩⟩ := isAlgebraicGt D h hI ha.le lt le_rfl
    exact ⟨η₁, l₁, h₁, a₁, b₁, L₁, (belowL h h₁ h₂ L L₁ L₂ a₁ (b₁.trans a₂.symm) b₂).1⟩

theorem mulLeMatrix_6 (h : ResidueGeometry.IsAdmissibleWindow p η l) (h' : ResidueGeometry.IsAdmissibleWindow p η' l') (hI : window η l ⊆ windowRange p) (L : GoodRuleTower D η l)
    (L' : GoodRuleTower D η' l') (hj : j ≤ j') (hj' : j' ≤ n) (hE : IsUniformLocal E) :
    j * weightInner p (windowIndicator η l) (windowIndicator η' l') ≤ conePairing ((L.G j).up n E) ((L'.G j').up n E) := by
  have fix := (PrimeCharPCondition_3.eqvTop hj' (L'.good j').isCenteredEquivariant).eqv.aevalEqU hE
  rcases le_or_gt (min (hiEnd η l) (hiEnd η' l')) (max (lo η l) (lo η' l')) with finSuccEquivGtScalarColumnImage | lt
  · rw [valueEqZero_249 finSuccEquivGtScalarColumnImage, mul_zero]
    exact matrixNonneg_4 h L (hj.trans hj') hE fix
  obtain ⟨η₁, l₁, h₁, a₁, b₁, L₁, hLeMaxLeft_3⟩ := differentiableAtIdentity h hI L (le_max_left _ (lo η' l'))
    (lt.trans_le (min_le_left _ _))
  have hI₁ : window η₁ l₁ ⊆ windowRange p := (Set.Ioo_subset_Ioo (a₁ ▸ le_max_left _ _) b₁.le).trans hI
  obtain ⟨η₂, l₂, h₂, a₂, b₂, L₂, hVIdentityMinLeLeft⟩ := vIdentity_11 h₁ hI₁ L₁ (a₁ ▸ lt) (b₁ ▸ min_le_left _ _)
  have sub : window η₂ l₂ ⊆ window η' l' :=
    Set.Ioo_subset_Ioo (by rw [a₂, a₁]; exact le_max_right _ _) (b₂ ▸ min_le_right _ _)
  rw [integralCongrAeOfForallEq h₂ (a₂.trans a₁) b₂, matrixIdentity]
  exact ((mulLeMatrix_9 h' h₂ L' L₂ sub hj hj' hE).trans_eq (matrixIdentity _ _)).trans
    ((hVIdentityMinLeLeft (hj.trans hj') hE fix).trans (hLeMaxLeft_3 (hj.trans hj') hE fix))

omit [W.IsDense] in
theorem mulCommFilterEq (γ γ' : ℝ → ℝ≥0) : weightInner p γ γ' = weightInner p γ' γ := by simp only [weightInner, mul_comm]

theorem matrixEqMin_4 (h : ResidueGeometry.IsAdmissibleWindow p η l) (h' : ResidueGeometry.IsAdmissibleWindow p η' l') (hI : window η l ⊆ windowRange p) (hI' : window η' l' ⊆ windowRange p)
    (L : GoodRuleTower D η l) (L' : GoodRuleTower D η' l') (hj : j ≤ n) (hj' : j' ≤ n) (hE : IsUniformLocal E) :
    conePairing ((L.G j).up n E) ((L'.G j').up n E) = (min j j' : ℕ) * weightInner p (windowIndicator η l) (windowIndicator η' l') := by
  refine le_antisymm (matrixLeMin h h' L L' hj hj' hE) ?_
  rcases le_total j j' with le | le
  · rw [min_eq_left le]
    exact mulLeMatrix_6 h h' hI L L' le hj' hE
  · rw [min_eq_right le, mulCommFilterEq, matrixIdentity]
    exact mulLeMatrix_6 h' h hI' L' L le hj hE

end ArithmeticProofFramework.PrimePowerModules.EqvHjTheory
