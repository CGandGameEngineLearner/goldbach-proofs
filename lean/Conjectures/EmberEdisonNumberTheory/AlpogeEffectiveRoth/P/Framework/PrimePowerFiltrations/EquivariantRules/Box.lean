module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.GoodLam
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisReductionEstimates.UniformModularVariables.FoundationsLemmas
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.LocLeAdd

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

variable {Γ Δ : Type}

def lieLeNorm {q : ℕ} (X : MixedSampleSpace → ZMod q) : MixedSampleSpace → ℤ := fun ω => ((X ω).val : ℤ)
def submoduleInProof_2 (m : ℕ) (V : MixedSampleSpace → ℤ) : MixedSampleSpace → ZMod m := fun ω => (V ω : ZMod m)
def mvPolynomialPolynomial_2 {q : ℕ} (X : MixedSampleSpace → ZMod q) (V : MixedSampleSpace → ℤ) : MixedSampleSpace → ZMod q := fun ω => X ω + (V ω : ZMod q)
def FilterPrimesPrimesCondition (s : Sc) {m : ℕ} [NeZero m] (E : MixedSampleSpace → ZMod m) (V : MixedSampleSpace → ℤ) : Prop :=
  IsUniformLocal E ∧ eventProbability (fun ω => E ω ≠ submoduleInProof_2 m V ω) ≤ s.J⁻¹ ^ 4
instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
instance (p : Nat.Primes) : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
def MatrixPosCardBitsData (s : Sc) (n C₀ : ℕ) (V : MixedSampleSpace → ℤ) : Prop := Loc V ∧ ∀ p : submoduleInProof_12 C₀ s.J,
  ∃ E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n), IsUniformLocal E ∧ eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ V ω) ≤ 2 * s.J⁻¹ ^ 5
open Classical in
def MeasureUniformOnCondition (J z : ℝ) (L : MixedSampleSpace → ℤ) : Prop :=
  ∃ I, SamplePartition.IsSupportedOn (Setoid.ker L) I ∧ ∀ A : Set ℤ, |sizeInProof_3 I (fun ω => L ω ∈ A) -
    (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1)| ≤ J⁻¹ ^ 5
def submoduleInProof_60 (z : ℝ) (l : ℕ) : MixedSampleSpace → ℤ := fun ω => lieLeNorm (coordVar (2 * ⌊Real.exp z⌋₊ + 1) l) ω - ⌊Real.exp z⌋₊
def expInProof_36 (z : ℝ) (l : ℕ) : MixedAlphabetIndex := coordIndex (2 * ⌊Real.exp z⌋₊ + 1) l

structure Box (q q' : ℕ) where
  naturalInProof_3 : ℕ
  naturalInProof_2 : ℕ
  ne : coordIndex q naturalInProof_3 ≠ coordIndex q' naturalInProof_2
  g : ℕ → mixedRenamingGroup
  g_add : ∀ v v', g (v + v') = g v * g v'
  supportEqAlgebraMap : ∀ v, Renaming (g v).1 {coordIndex q naturalInProof_3, coordIndex q' naturalInProof_2}
  mvPolynomialInl : ∀ v : ℕ, moveVar (g v) (coordVar q naturalInProof_3) = mvPolynomialPolynomial_2 (coordVar q naturalInProof_3) fun ω => v * lieLeNorm (coordVar q' naturalInProof_2) ω
  mvPolynomialInl_2 : ∀ v, moveVar (g v) (coordVar q' naturalInProof_2) = coordVar q' naturalInProof_2
namespace Box
variable {q q' : ℕ} (B : Box q q')
abbrev X : MixedSampleSpace → ZMod q := coordVar q B.naturalInProof_3
abbrev Y : MixedSampleSpace → ZMod q' := coordVar q' B.naturalInProof_2
abbrev I : Finset MixedAlphabetIndex := {coordIndex q B.naturalInProof_3, coordIndex q' B.naturalInProof_2}
theorem valuationIdentity_2 [NeZero q] [NeZero q'] (h : 2 ≤ q) (h' : 2 ≤ q') : IsUniformLocal (pairVariables B.X B.Y) :=
  indepIff.2 ⟨AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 h _, AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 h' _, AbsSubLeExpectEqSumDivCardTheory.indepCoord B.ne⟩
theorem submoduleSize_2 (h : 2 ≤ q) (h' : 2 ≤ q') : IsDeterminedBy (pairVariables B.X B.Y) (submoduleSize B.I) ∧ IsDeterminedBy (submoduleSize B.I) (pairVariables B.X B.Y) := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  refine ⟨fun ω ω' e => Prod.ext ?_ ?_, fun ω ω' e => funext fun ⟨n, hn⟩ => ?_⟩
  · exact congrArg (AbsSubLeExpectEqSumDivCardTheory.sizeZMod h _) (congrFun e ⟨coordIndex q B.naturalInProof_3, by simp⟩)
  · exact congrArg (AbsSubLeExpectEqSumDivCardTheory.sizeZMod h' _) (congrFun e ⟨coordIndex q' B.naturalInProof_2, by simp⟩)
  · rcases Finset.mem_insert.1 hn with rfl | hn
    · exact (AbsSubLeExpectEqSumDivCardTheory.sizeZMod h _).injective (congrArg Prod.fst e)
    · obtain rfl := Finset.mem_singleton.1 hn
      exact (AbsSubLeExpectEqSumDivCardTheory.sizeZMod h' _).injective (congrArg Prod.snd e)
end Box
set_option linter.unusedVariables false in
theorem jStrictBound {q q' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') {naturalInProof_3 naturalInProof_2 : ℕ} (ne : coordIndex q naturalInProof_3 ≠ coordIndex q' naturalInProof_2) :
    ∃ B : Box q q', B.naturalInProof_3 = naturalInProof_3 ∧ B.naturalInProof_2 = naturalInProof_2 :=
  have : NeZero q := ⟨by omega⟩
  ⟨⟨naturalInProof_3, naturalInProof_2, ne, fun v => AbsSubLeExpectEqSumDivCardTheory.equivPermSubtype h ne v, fun v v' => by rw [Nat.cast_add, AbsSubLeExpectEqSumDivCardTheory.addEqMul_21],
    fun v => AbsSubLeExpectEqSumDivCardTheory.renamingEquivPerm_2 h ne v, fun v => AbsSubLeExpectEqSumDivCardTheory.coordIdentity_8 h ne v,
    fun v => AbsSubLeExpectEqSumDivCardTheory.coordIdentity_4 h ne v⟩, rfl, rfl⟩
theorem iNotMem (q : ℕ) (I : Finset MixedAlphabetIndex) : ∃ l, coordIndex q l ∉ I := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
  exact ⟨l, fun h => hl (Finset.mem_image_of_mem Prod.snd h)⟩
theorem dependsOnCoord (q l : ℕ) : DependsOn (coordVar q l) (({coordIndex q l} : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
  AbsSubLeExpectEqSumDivCardTheory.dependsOnCoord q l
theorem locEqCoord (q l : ℕ) (I : Finset MixedAlphabetIndex) :
    ∃ (g : mixedRenamingGroup) (l' : ℕ), coordIndex q l' ∉ I ∧ moveVar g (coordVar q l) = coordVar q l' := by
  obtain ⟨g, I', hd, τ, hg, -, hI, -⟩ := existsDisjoint {coordIndex q l} I
  refine ⟨g, τ (q - 2) l, fun h => Finset.disjoint_left.1 hd ?_ (Finset.mem_union_right _ h), ?_⟩
  · exact hI ▸ Finset.mem_image_of_mem (equivPerm_4 τ) (Finset.mem_singleton_self (coordIndex q l))
  · rw [moveVar, hg]
    rfl

theorem disjointBound [Fintype Γ] {Z : MixedSampleSpace → Δ} {V E₀ : MixedSampleSpace → Γ} (hV : Loc V) (h₀ : IsUniformLocal E₀) (hi : Indep E₀ Z)
    (I : Finset MixedAlphabetIndex) : ∃ (E : MixedSampleSpace → Γ) (U : Finset MixedAlphabetIndex), Disjoint I U ∧ IsUniformLocal E ∧ Indep E Z ∧
      eventProbability (fun ω => E ω ≠ V ω) ≤ eventProbability (fun ω => E₀ ω ≠ V ω) ∧ IsDeterminedBy E (pairVariables (pairVariables Z V) (submoduleSize U)) :=
  AbsSubLeExpectEqSumDivCardTheory.disjointBound hV h₀ hi I
theorem FilterPrimesPrimesCondition.locInProof {s : Sc} {m : ℕ} [NeZero m] {E : MixedSampleSpace → ZMod m} {V : MixedSampleSpace → ℤ} (h : FilterPrimesPrimesCondition s E V) (hV : Loc V) (g : mixedRenamingGroup) :
    FilterPrimesPrimesCondition s (moveVar g E) (moveVar g V) :=
  ⟨h.1.locInProof g, (locIdentity_2 g (AbsSubLeExpectEqSumDivCardTheory.locGt h.1.1 hV fun e v => e ≠ (v : ZMod m))).trans_le h.2⟩
theorem submoduleZModLePow {q : ℕ} [NeZero q] {X : MixedSampleSpace → ZMod q} {V : MixedSampleSpace → ℤ} (hX : IsUniformLocal X) (hi : Indep X V) {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) : eventProbability (fun ω => lieLeNorm (mvPolynomialPolynomial_2 X V) ω ≠ lieLeNorm X ω + V ω) ≤ m / q :=
  AbsSubLeExpectEqSumDivCardTheory.submoduleZModLePow hX hi hm
theorem fEqCoeff {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : MixedSampleSpace → ZMod q} {Z : MixedSampleSpace → Δ} (hX : IsUniformLocal X)
    (hi : Indep X Z) : ∃ (E : MixedSampleSpace → ZMod m) (Q : MixedSampleSpace → Fin (q / m)), IsUniformLocal (pairVariables E Q) ∧ Indep (pairVariables E Q) Z ∧
      eventProbability (fun ω => lieLeNorm X ω ≠ lieLeNorm E ω + m * (Q ω : ℕ)) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, hEi, hτ⟩ := AbsSubLeExpectEqSumDivCardTheory.expBound_5 (m := m) rfl hX hi
  exact ⟨E, fun ω => (AbsSubLeExpectEqSumDivCardTheory.zMod_35 _).symm (K ω),
    hE.comp (uniqueApplySymmApply ((Equiv.refl _).prodCongr (AbsSubLeExpectEqSumDivCardTheory.zMod_35 _).symm)),
    AbsSubLeExpectEqSumDivCardTheory.indepInProof_3 hEi fun _ _ e => congrArg (Prod.map id (AbsSubLeExpectEqSumDivCardTheory.zMod_35 _).symm) e, hτ⟩
private theorem oneBound_58 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, s.J ^ 20 ≤ s.algebraMapIdentity n C₀ ∧
    ∀ p : submoduleInProof_12 C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.algebraMapIdentity n C₀ := by
  filter_upwards [mulLePow_2 n h, cBound 1] with s hs hJImpl
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by linarith [one_le_pow₀ (n := C₀) hJImpl]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2, fun p => le_trans ?_ hs.2.2⟩
  push_cast
  gcongr
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
private theorem aLePow_2 {J a q : ℝ} (hJImpl : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q) (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have h10Impl : (64 : ℝ) ≤ J ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hJImpl 10)
  refine ⟨(le_mul_of_one_le_right ha (one_le_pow₀ (by linarith))).trans h, ?_⟩
  rw [inv_pow, ← mul_div_assoc, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
  calc 64 * a * J ^ 5 ≤ J ^ 10 * a * J ^ 5 := by gcongr
    _ = a * J ^ 15 := by ring
    _ ≤ q := h
private theorem zModLeFinrankBound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ (q : ℕ) [NeZero q] (X : MixedSampleSpace → ZMod q)
    (c : ℤ), s.algebraMapIdentity n C₀ ≤ q → IsUniformLocal X → ∀ p : submoduleInProof_12 C₀ s.J, ∃ E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n), IsUniformLocal E ∧
      eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (fun ω => lieLeNorm X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [oneBound_58 n h, cBound 2] with s hs hJImpl q _ X c hq hX p
  have hq' : (s.algebraMapIdentity n C₀ : ℝ) ≤ q := by exact_mod_cast hq
  have depInProof_131 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hm, hτ⟩ := aLePow_2 hJImpl (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (q := q)
    (le_trans (by gcongr) ((hs.2 p).trans hq')) (by exact_mod_cast NeZero.pos q)
  obtain ⟨E, hE, -, hEImpl⟩ := AbsSubLeExpectEqSumDivCardTheory.subgroupEquivEqApp (Nat.cast_le.1 hm) hX (AbsSubLeExpectEqSumDivCardTheory.indepGt hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (uniqueApplySymmApply (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (AbsSubLeExpectEqSumDivCardTheory.submoduleInlLe hEImpl fun ω e => by simp [submoduleInProof_2, lieLeNorm, e]).trans ?_⟩
  linarith [(by positivity : 0 ≤ (((p.1 : ℕ) ^ n : ℕ) : ℝ) / q)]
theorem arithmeticSubIff (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ (q : ℕ) [NeZero q] (X : MixedSampleSpace → ZMod q),
    s.algebraMapIdentity n C₀ ≤ q → IsUniformLocal X → MatrixPosCardBitsData s n C₀ (lieLeNorm X) := by
  filter_upwards [zModLeFinrankBound n h, cBound 0] with s hs hJImpl q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
theorem MatrixPosCardBitsData.hat : ∀ᶠ s : Sc in subIff_2, ∀ {n C₀ : ℕ} {V : MixedSampleSpace → ℤ}, MatrixPosCardBitsData s n C₀ V → ∀ p : submoduleInProof_12 C₀ s.J,
    ∃ E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimesCondition s E V := by
  filter_upwards [cBound 2] with s hJImpl n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  refine ⟨E, hE, hτ.trans ?_⟩
  calc 2 * s.J⁻¹ ^ 5 ≤ s.J * s.J⁻¹ ^ 5 := by gcongr
    _ = s.J⁻¹ ^ 4 := by field_simp
theorem nLeLam (c : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.tiImpl c := by
  filter_upwards [lamBound 3 (4 * c), cBound 1, cLeLam 1] with s hc hJImpl hl τ N h0 hτ hN
  have hJ0Impl : 0 < s.J := by linarith
  have hi : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJImpl
  have h32 : s.J⁻¹ ^ 3 ≤ s.J⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hi (by norm_num)
  have hH : Real.binEntropy τ ≤ 2 * s.J⁻¹ :=
    (AbsSubLeExpectEqSumDivCardTheory.binEntropyLeMul h0 (hτ.trans (pow_le_one₀ (by positivity) hi))).trans
      (by gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, hτ.trans h32⟩)
  have hAlgebraMapMemIdentity : τ * N ≤ s.J⁻¹ :=
    calc τ * N ≤ τ * s.J := by gcongr
      _ ≤ s.J⁻¹ ^ 2 * s.J := by gcongr; exact hτ.trans h32
      _ = s.J⁻¹ := by field_simp
  have hsq : √(Real.binEntropy τ + τ * N) ≤ s.lam⁻¹ ^ (2 * c) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans (show _ ≤ 3 * s.J⁻¹ by linarith) ?_⟩
    rw [← pow_mul, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hJ0Impl (by positivity), one_mul,
      show 2 * c * 2 = 4 * c by ring]
    exact hc
  calc s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.lam ^ c * s.lam⁻¹ ^ (2 * c) := by gcongr
    _ = s.tiImpl c := by rw [Sc.tiImpl, two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity)]; simp

theorem MeasureUniformOnCondition.detLog {J z : ℝ} {L : MixedSampleSpace → ℤ} (h : MeasureUniformOnCondition J z L) : Loc L :=
  let ⟨I, hI, _⟩ := h
  ⟨I, dependsOnIffElimInr.2 hI⟩
open Classical in
private theorem locIff_2 {J z : ℝ} {L : MixedSampleSpace → ℤ} : MeasureUniformOnCondition J z L ↔ Loc L ∧ ∀ A : Set ℤ, |eventProbability (fun ω => L ω ∈ A) -
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤ J⁻¹ ^ 5 := by
  have box : ∀ A : Set ℤ, (𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0) =
      (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1) := fun A => by
    have c : (Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊).card = 2 * ⌊Real.exp z⌋₊ + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, c, ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    push_cast
    rfl
  have count : ∀ {I : Finset MixedAlphabetIndex}, DependsOn L (I : Set MixedAlphabetIndex) → ∀ A : Set ℤ,
      eventProbability (fun ω => L ω ∈ A) = sizeInProof_3 I fun ω => L ω ∈ A := fun hI A => submoduleSizeUnivEq fun _ _ e => by rw [hI e]
  simp only [box]
  exact ⟨fun ⟨I, hI, h⟩ => ⟨⟨I, dependsOnIffElimInr.2 hI⟩, fun A => count (dependsOnIffElimInr.2 hI) A ▸ h A⟩,
    fun ⟨⟨I, hI⟩, h⟩ => ⟨I, dependsOnIffElimInr.1 hI, fun A => count hI A ▸ h A⟩⟩
private theorem sizeBound_4 {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using hz)
  omega
open Classical in
private theorem iccIdentity {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : eventProbability (fun ω => submoduleInProof_60 z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 (sizeBound_4 hz) l
  refine (AbsSubLeExpectEqSumDivCardTheory.indepGtExpectCongrGt hX fun x => (x.val : ℤ) + -⌊Real.exp z⌋₊ ∈ A).trans
    ((AbsSubLeExpectEqSumDivCardTheory.zModEqIco _ _ fun a => if a ∈ A then (1 : ℝ) else 0).trans (Finset.expect_congr ?_ fun _ _ => rfl))
  ext a
  rw [Finset.mem_Ico, Finset.mem_Icc]
  omega
private theorem locInProof_9 (z : ℝ) (l : ℕ) : Loc (submoduleInProof_60 z l) :=
  Loc.comp ⟨_, dependsOnCoord _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem submoduleInProof_83 {J z : ℝ} (hJImpl : 0 ≤ J) (hz : 0 ≤ z) (l : ℕ) : MeasureUniformOnCondition J z (submoduleInProof_60 z l) :=
  locIff_2.2 ⟨locInProof_9 z l, fun A => by rw [iccIdentity hz, sub_self, abs_zero]; positivity⟩
set_option linter.unusedVariables false in
theorem submoduleLeExp {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (ω : MixedSampleSpace) : |(submoduleInProof_60 z l ω : ℝ)| ≤ Real.exp z := by
  have hlt := ZMod.val_lt (coordVar (2 * ⌊Real.exp z⌋₊ + 1) l ω)
  have hb : |submoduleInProof_60 z l ω| ≤ ⌊Real.exp z⌋₊ := by
    rw [submoduleInProof_60, lieLeNorm, abs_le]
    omega
  exact le_trans (by exact_mod_cast hb) (Nat.floor_le (Real.exp_pos z).le)
theorem dependsOnSubmodule (z : ℝ) (l : ℕ) : DependsOn (submoduleInProof_60 z l) (({expInProof_36 z l} : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
  fun _ _ e => by simp only [submoduleInProof_60, lieLeNorm, dependsOnCoord _ l e]
theorem MeasureUniformOnCondition.mulEqCard (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ (z : ℝ) (L : MixedSampleSpace → ℤ),
    s.logSubIff n C₀ ≤ z → MeasureUniformOnCondition s.J z L → MatrixPosCardBitsData s n C₀ L := by
  filter_upwards [zModLeFinrankBound n h, mulLePow_2 n h, evalEqDep 1] with s hs hD ht z L hz hL
  have hz0Impl : 0 ≤ z := by linarith [hD.1]
  refine ⟨hL.detLog, fun p => ?_⟩
  have hq : s.algebraMapIdentity n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have : s.algebraMapIdentity n C₀ ≤ ⌊Real.exp z⌋₊ :=
      Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  obtain ⟨E, hE, hτ⟩ := hs _ _ ⌊Real.exp z⌋₊ hq (AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 (sizeBound_4 hz0Impl) 0) p
  obtain ⟨I, hI, hI'⟩ := AbsSubLeExpectEqSumDivCardTheory.polynomialNeNum (locInProof_9 z 0) hL.detLog
  obtain ⟨g, -, hg⟩ := renamingBound hI hI' (ε := s.J⁻¹ ^ 5) fun A => by
    rw [iccIdentity hz0Impl]
    exact (abs_sub_le_iff.1 ((locIff_2.1 hL).2 A)).2
  replace hτ := (locIdentity_2 g (AbsSubLeExpectEqSumDivCardTheory.locGt hE.1 (locInProof_9 z 0) fun e v => e ≠ (v : ZMod _))).trans_le hτ
  refine ⟨moveVar g E, hE.locInProof g, le_trans (AbsSubLeExpectEqSumDivCardTheory.addBound_5 fun ω h₁ h₂ => ?_) ((add_le_add hτ hg).trans_eq (by ring))⟩
  rw [submoduleInProof_2, ← not_not.1 h₂]
  exact h₁
theorem MeasureUniformOnCondition.conj {J z : ℝ} {L L' : MixedSampleSpace → ℤ} (h : MeasureUniformOnCondition J z L) (h' : MeasureUniformOnCondition J z L') :
    ∃ g : mixedRenamingGroup, eventProbability (fun ω => moveVar g L ω ≠ L' ω) ≤ 2 * J⁻¹ ^ 5 := by
  obtain ⟨I, hI, hI'⟩ := AbsSubLeExpectEqSumDivCardTheory.polynomialNeNum h.detLog h'.detLog
  obtain ⟨g, -, hg⟩ := renamingBound hI hI' (ε := 2 * J⁻¹ ^ 5) fun A => by
    linarith [abs_sub_le_iff.1 ((locIff_2.1 h).2 A), abs_sub_le_iff.1 ((locIff_2.1 h').2 A)]
  exact ⟨g, hg⟩
def expSubIff (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
theorem addNeLog (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ (z : ℝ) (l l' : ℕ), 30 * s.logSubIff n C₀ ≤ z →
    expInProof_36 (z / 2 + s.logSubIff n C₀) l ≠ expInProof_36 (z - Real.log (expSubIff z)) l' →
    let X := submoduleInProof_60 (z / 2 + s.logSubIff n C₀) l
    let Y := submoduleInProof_60 (z - Real.log (expSubIff z)) l'
    let L := fun ω => X ω + expSubIff z * Y ω
    MeasureUniformOnCondition s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : mixedRenamingGroup,
      eventProbability (fun ω => moveVar g (pairVariables X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : submoduleInProof_12 C₀ s.J, ∃ E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n), IsUniformLocal E ∧ Indep E L ∧
      eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [oneBound_58 n h, cBound 2, lamBound_2] with s hs hJImpl hpos z l l' hz ne X Y L
  set D : ℝ := (s.algebraMapIdentity n C₀ : ℝ)
  have depInProof_131 : ∀ a : ℝ, a ≤ s.J ^ 5 → a * s.J ^ 15 ≤ D := fun a ha =>
    le_trans (by rw [show 20 = 5 + 15 from rfl, pow_add]; gcongr) hs.1
  have isCMCondition_4 : s.J ≤ s.J ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have hD : 2 ≤ D := (hJImpl.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hs.1
  have hD0 : 0 < D := by linarith
  have eD : Real.exp (s.logSubIff n C₀) = D := Real.exp_log hD0
  have hΔ : 0 ≤ s.logSubIff n C₀ := Real.log_nonneg (by linarith)
  have hx : D ^ 2 ≤ Real.exp (z / 2) := by
    rw [← eD, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hQ : 0 < expSubIff z := Nat.floor_pos.2 (Real.one_le_exp (by linarith))
  have ez : Real.exp z = Real.exp (z / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨⟨hA, hB, hM₁, hM₂⟩, hk, e₁, e₂, e₃, e₄⟩ := AbsSubLeExpectEqSumDivCardTheory.addBound_70 hD hx (A := ⌊Real.exp (z / 2 + s.logSubIff n C₀)⌋₊)
    (B := ⌊Real.exp (z - Real.log (expSubIff z))⌋₊) (Q := expSubIff z) (M := ⌊Real.exp z⌋₊) (by rw [Real.exp_add, eD]) rfl
    (by rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hQ), ez]) (by rw [ez]) rfl
  have : NeZero (expSubIff z) := ⟨hQ.ne'⟩
  have : NeZero ((2 * ⌊Real.exp (z / 2 + s.logSubIff n C₀)⌋₊ + 1) / expSubIff z) := ⟨fun e => by
    rw [e, Nat.cast_zero] at hk
    linarith⟩
  have hXY := indepIff.2 ⟨AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 (l := l) (by omega), AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 (l := l') (by omega),
    AbsSubLeExpectEqSumDivCardTheory.indepCoord ne⟩
  have small := (aLePow_2 hJImpl zero_le_one (depInProof_131 1 (by linarith)) hD0).2
  have e6 : 6 / D = 6 * (1 / D) := by ring
  have h0 : 0 ≤ 1 / D := by positivity
  refine ⟨locIff_2.2 ⟨AbsSubLeExpectEqSumDivCardTheory.locGt (locInProof_9 _ l) (locInProof_9 _ l') fun a b => a + expSubIff z * b, fun A =>
    (AbsSubLeExpectEqSumDivCardTheory.iccLeAdd rfl hXY hM₁ hM₂ A).trans (by linarith)⟩, fun v hvImpl => ?_, fun p => ?_⟩
  · obtain ⟨g, hg⟩ := AbsSubLeExpectEqSumDivCardTheory.locLeAdd hXY v
    refine ⟨g, hg.trans ?_⟩
    have hv' := (aLePow_2 hJImpl (abs_nonneg (v : ℝ)) (depInProof_131 _ (by linarith [hpos.2.2])) hD0).2
    calc _ ≤ |(v : ℝ)| * (2 / D) := by rw [mul_div_assoc]; gcongr
      _ = 2 * (|(v : ℝ)| / D) := by ring
      _ ≤ _ := by linarith [(by positivity : 0 ≤ |(v : ℝ)| / D)]
  ·
    have hm : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * 4 * s.J ^ 15 ≤ D := by
      refine le_trans ?_ (hs.2 p)
      rw [mul_assoc, show 20 = 5 + 15 from rfl, pow_add]
      gcongr
      exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hJImpl 5)
    obtain ⟨hm₁, hm₂⟩ := aLePow_2 hJImpl (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (le_trans (by linarith) hk) (by linarith)
    obtain ⟨E, hE, hi, hτ⟩ := AbsSubLeExpectEqSumDivCardTheory.zModLeAdd rfl (Nat.cast_le.1 hm₁) hXY
    have hJ0Impl : 0 ≤ s.J⁻¹ ^ 5 := by positivity
    exact ⟨E, hE, hi, hτ.trans (by linarith)⟩

end ArithmeticProofFramework.ResidueGeometry
