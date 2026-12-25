module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.ToNNRealHG
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.PolynomialIdentityIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SubmoduleMatrix

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.IncludeFinTwoArrowEquivTheory
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime]

section flatInProof_16
variable {γ γ' : ℝ → ℝ≥0} {η l : ℝ}

theorem mulCommFilterEq (γ γ' : ℝ → ℝ≥0) : weightInner p γ γ' = weightInner p γ' γ := by simp only [weightInner, mul_comm]
theorem valueEqZero_149 (γ : ℝ → ℝ≥0) : weightInner p γ 0 = 0 := by simp [weightInner]
theorem sumIdentity_61 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hγ : IsWindowRangeWeight p γ) (hf : ∀ i ∈ s, IsWindowRangeWeight p (f i)) :
    weightInner p γ (∑ i ∈ s, f i) = ∑ i ∈ s, weightInner p γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_149]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, IsWindowRangeWeight p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, measurePrimeIdentity (hf a (Finset.mem_insert_self a s)).1 (IsWindowRangeWeight.mprInProof hs).1 hγ.1,
      ih hs]

abbrev tendstoGtElimDistinct (η l : ℝ) : ℝ → ℝ≥0 := (lo η l).toNNReal • windowIndicator η l

omit [Fact p.Prime] in
theorem integralConstMulLe (h : ResidueGeometry.IsAdmissibleWindow p η l) : l / 2 ≤ lo η l := by
  rw [lo]
  nlinarith [h.eta_lt, h.two_le_l]
theorem powIdentity_129 (h : ResidueGeometry.IsAdmissibleWindow p η l) : weightInner p (tendstoGtElimDistinct η l) (tendstoGtElimDistinct η l) = lo η l ^ 2 * windowMass η := by
  have existsToAlgebraIsIntegral : 0 ≤ lo η l := by linarith [integralConstMulLe h, h.two_le_l]
  rw [← h.indicatorBaseIdentity.1, ← MeasureTheory.integral_const_mul, weightInner]
  refine congrArg _ (funext fun μ => ?_)
  by_cases hμ : μ ∈ window η l <;> simp [windowIndicator, hμ, existsToAlgebraIsIntegral, pow_two]
theorem valueEqZero_309 {l' : ℝ} (h : hiEnd η l ≤ lo η l') : weightInner p (tendstoGtElimDistinct η l) (tendstoGtElimDistinct η l') = 0 := by
  refine MeasureTheory.integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ window η l
  · simp [windowIndicator, show μ ∉ window η l' from fun h' => (h'.1.trans hμ.2).not_ge h]
  · simp [windowIndicator, hμ]
theorem sumIdentity_51 {Λ : Finset ℝ} (h : IsDenseHjTheory.ParDisjointSpanSpanData p η Λ) (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) :
    weightInner p (∑ l ∈ Λ, tendstoGtElimDistinct η l) (∑ l ∈ Λ, tendstoGtElimDistinct η l) = ∑ l ∈ Λ, weightInner p (tendstoGtElimDistinct η l) (tendstoGtElimDistinct η l) := by
  have pf : ∀ l ∈ Λ, IsWindowRangeWeight p (tendstoGtElimDistinct η l) := fun l hl => (filterIndicatorBase (hI l hl)).smul _
  rw [sumIdentity_61 (IsWindowRangeWeight.mprInProof pf) pf]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [mulCommFilterEq, sumIdentity_61 (pf l hl) pf]
  refine Finset.sum_eq_single_of_mem l hl fun l' hl' ne => ?_
  rcases ne.lt_or_gt with lt | lt
  · rw [mulCommFilterEq, valueEqZero_309 (h.disjointSpan l' hl' l hl lt)]
  · exact valueEqZero_309 (h.disjointSpan l hl l' hl' lt)
theorem gamBound {U : Set ℝ} (h : window η l ⊆ U) : tendstoGtElimDistinct η l ≤ gam U := fun μ => by
  by_cases hμ : μ ∈ window η l
  · simpa [windowIndicator, gam, hμ, h hμ] using Real.toNNReal_le_toNNReal hμ.1.le
  · simp [windowIndicator, hμ]
theorem powBoundInProof_115 (h : ResidueGeometry.IsAdmissibleWindow p η l) {t : ℝ} (ht : 0 < t) (ht1Impl : t ≤ 1) (hη : η ≤ t ^ 2) :
    √(2 * (η * l) ^ 2 * windowMass η) ≤ 4 * t * weightInner p (tendstoGtElimDistinct η l) (tendstoGtElimDistinct η l) ∧
      2 * (η * l) ^ 2 * windowMass η ≤ 8 * t * weightInner p (tendstoGtElimDistinct η l) (tendstoGtElimDistinct η l) := by
  have hValuePos_3 := h.eta_pos
  have integralBoundIdentity_6 : 0 ≤ windowMass η := by linarith [h.expBound_2.1]
  have mulMemOfReal := integralConstMulLe h
  have one : 1 ≤ lo η l ^ 2 := one_le_pow₀ (by linarith [h.two_le_l])
  have sq : l ^ 2 ≤ 4 * lo η l ^ 2 := by nlinarith [h.two_le_l]
  rw [powIdentity_129 h]
  have low : η / 2 ≤ lo η l ^ 2 * windowMass η := h.expBound_2.1.trans (le_mul_of_one_le_left integralBoundIdentity_6 one)
  have err : 2 * (η * l) ^ 2 * windowMass η ≤ 8 * η ^ 2 * (lo η l ^ 2 * windowMass η) := by
    nlinarith [mul_le_mul_of_nonneg_left sq (mul_nonneg (sq_nonneg η) integralBoundIdentity_6)]
  generalize lo η l ^ 2 * windowMass η = P at low err
  have P0 : 0 ≤ P := by linarith
  have hSubringMembershipEqFieldSimp : η ≤ t := hη.trans (by nlinarith)
  refine ⟨Real.sqrt_le_iff.2 ⟨by positivity, err.trans ?_⟩, err.trans (mul_le_mul_of_nonneg_right ?_ P0)⟩
  · have : η ^ 2 ≤ t ^ 2 * (2 * P) := by rw [pow_two η]; exact mul_le_mul hη (by linarith) hValuePos_3.le (sq_nonneg t)
    nlinarith [mul_le_mul_of_nonneg_right this P0]
  · nlinarith [h.eta_lt]
end flatInProof_16

variable {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} [W.IsDense] (S : PrimePowerFiltrationSystem D) {γ γ' : ℝ → ℝ≥0} {n : ℕ}

theorem iciBound {A B : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables A B)) : ∃ ℒ : Set W.M.F, SmulBoxMatrixInfixlData ℒ ∧
    (∀ {γ j}, IsWindowRangeWeight p γ → j ≤ n → S.G γ n j A ∈ ℒ ∧ S.G γ n j B ∈ ℒ) ∧
    ∀ {γ γ' j j'}, IsWindowRangeWeight p γ → IsWindowRangeWeight p γ' → j ≤ n → j' ≤ n → conePairing (S.G γ n j A) (S.G γ' n j' B) = 0 := by
  have two : IsUniformLocal fun ω α => ![A, B] α ω := by
    convert hE.comp (uniqueApplySymmApply (finTwoArrowEquiv _).symm) using 3 with ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, flat, mem, -, supportIdentity⟩ := S.matrixEqZero_5 two
  have gen : ∀ {γ j} (E : MixedSampleSpace → ZMod (p ^ n)), IsWindowRangeWeight p γ → j ≤ n → Cone (S.rangeEqTop n E) (S.G γ n j E) :=
    fun E hγ hj => .gen (.inl ⟨_, _, hγ, hj, rfl⟩)
  exact ⟨ℒ, flat, fun hγ hj => ⟨mem 0 _ (gen A hγ hj), mem 1 _ (gen B hγ hj)⟩,
    fun hγ hγ' hj hj' => supportIdentity 0 1 _ _ Fin.zero_ne_one (gen A hγ hj) (gen B hγ' hj')⟩

theorem addIdentity_255 (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) {A B : MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal (pairVariables A B)) : S.G (γ + γ') n j A ⊞₂ S.G (γ + γ') n j' B =
      (S.G γ n j A ⊞₂ S.G γ n j' B) ⊞₂ (S.G γ' n j A ⊞₂ S.G γ' n j' B) := by
  obtain ⟨ℒ, flat, mem, -⟩ := iciBound S hE
  obtain ⟨hA, hB, -⟩ := indepIff.1 hE
  rw [S.addIdentity_39 hγ hγ' hj hA, S.addIdentity_39 hγ hγ' hj' hB,
    flat.elimBoxEq_2 (mem hγ hj).1 (mem hγ' hj).1 (mem hγ hj').2 (mem hγ' hj').2]

theorem matrixNonneg_12 (hγ : IsWindowRangeWeight p γ) {j : ℕ} (hj : j ≤ n) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) {u : W.M.F}
    (hu : SubmoduleMatrixSubmoduleSize u) : 0 ≤ conePairing u (S.G γ n j E) :=
  (matrixNonneg (S.eqvReflSubmoduleMatrix hγ hj) (S.diffHj hγ hγ le_rfl le_rfl hj) hE hu).trans_eq (matrixIdentity _ _)

variable {m : ℕ} {X Y : MixedSampleSpace → ZMod (p ^ (m + 1))}

abbrev onePointSubfield (γ : ℝ → ℝ≥0) (X Y : MixedSampleSpace → ZMod (p ^ (m + 1))) : OnePoint (PrimeFieldClosure p) → W.M.F :=
  onePointSubfield_7 (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev onePoint_3 (γ : ℝ → ℝ≥0) (X Y : MixedSampleSpace → ZMod (p ^ (m + 1))) : OnePoint (PrimeFieldClosure p) → W.M.F :=
  onePointSubfield_6 (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev zMod_25 (γ : ℝ → ℝ≥0) (X Y : MixedSampleSpace → ZMod (p ^ (m + 1))) (s : ZMod p) : W.M.F :=
  zMod_38 (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y s

variable (hE : IsUniformLocal (pairVariables X Y))
include hE

omit [W.IsDense] in
theorem addGt_2 : IsUniformLocal (pairVariables (fun ω => X ω + Y ω) Y) := by simpa only [one_mul] using IsDenseHjTheory.addGt_4 hE 1

theorem addIdentity_193 (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (v) : onePointSubfield S (γ + γ') X Y v = onePointSubfield S γ X Y v ⊞₂ onePointSubfield S γ' X Y v := by
  obtain ⟨hX, hY, -⟩ := indepIff.1 hE
  simp only [onePointSubfield, onePointSubfield_7]
  rw [← unfoldEqInProof_2, addIdentity_255 S hγ hγ' le_rfl m.le_succ (addGt_2 hE), S.addIdentity_39 hγ hγ' le_rfl hX,
    S.addIdentity_39 hγ hγ' le_rfl hY]
theorem onePointIdentity_25 (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (v) : onePoint_3 S (γ + γ') X Y v = onePoint_3 S γ X Y v ⊞₂ onePoint_3 S γ' X Y v := by
  obtain ⟨hS, hY, -⟩ := indepIff.1 (addGt_2 hE)
  simp only [onePoint_3, onePointSubfield_6]
  rw [← unfoldEqInProof_2, addIdentity_255 S hγ hγ' le_rfl m.le_succ hE, S.addIdentity_39 hγ hγ' le_rfl hS, S.addIdentity_39 hγ hγ' le_rfl hY]

omit [W.IsDense] in
theorem onePoint_22 {P : W.M.F → Prop} (box : ∀ x y, P x → P y → P (x ⊞₂ y))
    (h : ∀ j ≤ m + 1, ∀ E, IsUniformLocal E → IsDeterminedBy E (pairVariables X Y) → P (S.G γ (m + 1) j E)) (v) :
    P (onePointSubfield S γ X Y v) ∧ P (onePoint_3 S γ X Y v) := by
  obtain ⟨hX, hY, -⟩ := indepIff.1 hE
  have x := h _ le_rfl X hX fun _ _ e => congrArg Prod.fst e
  have y := fun j hj => h j hj Y hY fun _ _ e => congrArg Prod.snd e
  have s := h _ le_rfl _ (indepIff.1 (addGt_2 hE)).1 fun _ _ e =>
    congrArg (fun a : ZMod (p ^ (m + 1)) × ZMod (p ^ (m + 1)) => a.1 + a.2) e
  exact ⟨unfoldOnePoint x (box _ _ s (y _ m.le_succ)) (y _ le_rfl) v, unfoldOnePoint (box _ _ x (y _ m.le_succ)) s (y _ le_rfl) v⟩

theorem submoduleMatrixOnePoint (hγ : IsWindowRangeWeight p γ) (v) : IsFixedByStabilizer (pairVariables X Y) (onePointSubfield S γ X Y v) ∧ IsFixedByStabilizer (pairVariables X Y) (onePoint_3 S γ X Y v) :=
  onePoint_22 S hE (fun x y hx hy => (submoduleMatrixIsClosed _).1.box x hx y hy)
    (fun _ hj _ hEImpl fn => ((S.eqvReflSubmoduleMatrix hγ hj).eqv.aevalEqU hEImpl).mono fn) v
theorem matrixNonneg_22 (hγ : IsWindowRangeWeight p γ) {u : W.M.F} (hu : SubmoduleMatrixSubmoduleSize u) (v) :
    0 ≤ conePairing u (onePointSubfield S γ X Y v) ∧ 0 ≤ conePairing u (onePoint_3 S γ X Y v) :=
  onePoint_22 S hE (P := fun x => 0 ≤ conePairing u x) (fun x y hx hy => (add_nonneg hx hy).trans (matrixBound u x y))
    (fun _ hj _ hEImpl _ => matrixNonneg_12 S hγ hj hEImpl hu) v

theorem powLeMatrix_12 (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (le : γ ≤ γ') :
    radius (submoduleInProof_34 p (onePointZMod_3 p) (onePointSubfield S γ X Y)) ^ 2 ≤ conePairing (submoduleInProof_34 p (onePointZMod_3 p) (onePointSubfield S γ X Y)) (submoduleInProof_34 p (onePointZMod_3 p) (onePointSubfield S γ' X Y)) ∧
    radius (submoduleInProof_34 p (onePointZMod_3 p) (onePoint_3 S γ X Y)) ^ 2 ≤ conePairing (submoduleInProof_34 p (onePointZMod_3 p) (onePoint_3 S γ X Y)) (submoduleInProof_34 p (onePointZMod_3 p) (onePoint_3 S γ' X Y)) := by
  have sumMemSubmodule_2 : IsWindowRangeWeight p (γ' - γ) := hγ'.intermediateFieldGt hγ.1.1
  have split : γ' = γ + (γ' - γ) := funext fun μ => (add_tsub_cancel_of_le (le μ)).symm
  constructor
  · refine powLeMatrix_7 p (r := onePointSubfield S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_
    · rw [← addIdentity_193 S hE hγ sumMemSubmodule_2, ← split]
    · exact ((matrixNonneg_22 S hE sumMemSubmodule_2 ((submoduleMatrix_32 (fun v _ => (submoduleMatrixOnePoint S hE hγ v).1) s).impMono hE.1) v).1).trans_eq
        (matrixIdentity _ _)
  · refine powLeMatrix_7 p (r := onePoint_3 S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_
    · rw [← onePointIdentity_25 S hE hγ sumMemSubmodule_2, ← split]
    · exact ((matrixNonneg_22 S hE sumMemSubmodule_2 ((submoduleMatrix_32 (fun v _ => (submoduleMatrixOnePoint S hE hγ v).2) s).impMono hE.1) v).2).trans_eq
        (matrixIdentity _ _)

theorem matrixEqAdd_13 (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (s : ZMod p) :
    conePairing (zMod_25 S γ X Y s) (zMod_25 S γ' X Y s) = (8 * m + 5) * weightInner p γ γ' := by
  have hEImpl := IsDenseHjTheory.addGt_4 hE (s.val : ZMod (p ^ (m + 1)))
  have frame : ∀ {γ}, IsWindowRangeWeight p γ → S.G γ (m + 1) (m + 1) X ⊞₂ S.G γ (m + 1) (m + 1) Y =
      S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂ S.G γ (m + 1) (m + 1) Y :=
    fun hγ => by simpa only [pow_zero, one_mul] using (S.submoduleZMod_25 (i := 0) hγ le_rfl le_rfl le_rfl s.val X Y hE).symm
  obtain ⟨ℒ, flat, mem, supportIdentity⟩ := iciBound S hEImpl
  obtain ⟨hA, hY, -⟩ := indepIff.1 hEImpl
  simp only [zMod_25, zMod_38]
  rw [frame hγ, frame hγ']
  generalize (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) = A at *
  have right : ∀ {z}, z ∈ ℒ → ∀ {γ}, IsWindowRangeWeight p γ → conePairing z ((S.G γ (m + 1) (m + 1) A ⊞₂ S.G γ (m + 1) (m + 1) Y) ⊞₂
      (S.G γ (m + 1) (m + 1) A ⊞₂ S.G γ (m + 1) m Y)) = 2 * conePairing z (S.G γ (m + 1) (m + 1) A) +
        conePairing z (S.G γ (m + 1) (m + 1) Y) + conePairing z (S.G γ (m + 1) m Y) := fun hz _ hγ => by
    obtain ⟨a, b⟩ := mem hγ le_rfl
    have c := (mem hγ m.le_succ).2
    rw [flat.add _ (flat.box _ a _ b) _ (flat.box _ a _ c) _ hz, flat.add _ a _ b _ hz, flat.add _ a _ c _ hz]
    ring
  obtain ⟨a, b⟩ := mem hγ le_rfl
  have c := (mem hγ m.le_succ).2
  rw [right (flat.box _ (flat.box _ a _ b) _ (flat.box _ a _ c)) hγ', matrixIdentity _ (S.G γ' _ _ A),
    matrixIdentity _ (S.G γ' _ (m + 1) Y), matrixIdentity _ (S.G γ' _ m Y), right (mem hγ' le_rfl).1 hγ, right (mem hγ' le_rfl).2 hγ,
    right (mem hγ' m.le_succ).2 hγ, supportIdentity hγ' hγ le_rfl le_rfl, supportIdentity hγ' hγ le_rfl m.le_succ,
    matrixIdentity (S.G γ' _ (m + 1) Y) (S.G γ _ _ A), matrixIdentity (S.G γ' _ m Y) (S.G γ _ _ A), supportIdentity hγ hγ' le_rfl le_rfl,
    supportIdentity hγ hγ' le_rfl m.le_succ, S.gram _ _ _ _ _ _ hγ' hγ le_rfl le_rfl hA,
    S.gram _ _ _ _ _ _ hγ' hγ le_rfl le_rfl hY, S.gram _ _ _ _ _ _ hγ' hγ le_rfl m.le_succ hY,
    S.gram _ _ _ _ _ _ hγ' hγ m.le_succ le_rfl hY, S.gram _ _ _ _ _ _ hγ' hγ m.le_succ m.le_succ hY,
    min_self, min_self, min_eq_right m.le_succ, min_eq_left m.le_succ, mulCommFilterEq γ' γ]
  push_cast
  ring

theorem zModEqAdd (hγ : IsWindowRangeWeight p γ) (s : ZMod p) : radius (zMod_25 S γ X Y s) ^ 2 = (8 * m + 5) * weightInner p γ γ := by
  rw [← matrixEqPow, matrixEqAdd_13 S hE hγ hγ]
theorem distEqAdd_2 (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (s : ZMod p) :
    dist (zMod_25 S γ X Y s) (zMod_25 S γ' X Y s) ^ 2 = (8 * m + 5) * hasSumGtSum p γ γ' := by
  rw [integrableOnEqIoi, zModEqAdd S hE hγ, zModEqAdd S hE hγ', matrixEqAdd_13 S hE hγ hγ', measurePrimeIdentity_3 hγ.1 hγ'.1]
  ring
theorem zModIdentity_78 (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (s : ZMod p) :
    zMod_25 S (γ + γ') X Y s = zMod_25 S γ X Y s ⊞₂ zMod_25 S γ' X Y s := by
  have sum := hγ.add hγ'
  have norm : radius (zMod_25 S γ X Y s ⊞₂ zMod_25 S γ' X Y s) ^ 2 = (8 * m + 5) * weightInner p (γ + γ') (γ + γ') := by
    rw [powEqMatrix, zModEqAdd S hE hγ, zModEqAdd S hE hγ', matrixEqAdd_13 S hE hγ hγ', measurePrimeIdentity hγ.1 hγ'.1 sum.1,
      mulCommFilterEq (γ + γ') γ, mulCommFilterEq (γ + γ') γ', measurePrimeIdentity hγ.1 hγ'.1 hγ.1, measurePrimeIdentity hγ.1 hγ'.1 hγ'.1, mulCommFilterEq γ' γ]
    ring
  refine wIdentity ((sq_le_sq₀ (valueNonneg _) (valueNonneg _)).1 ?_) ?_
  · rw [norm, zModEqAdd S hE sum]
  · rw [norm, matrixEqAdd_13 S hE sum hγ, matrixEqAdd_13 S hE sum hγ', measurePrimeIdentity hγ.1 hγ'.1 sum.1, mul_add]
theorem matrixBound_35 {ι : Type} {t : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ t, IsWindowRangeWeight p (f i)) (s : ZMod p) (u : W.M.F) :
    ∑ i ∈ t, conePairing u (zMod_25 S (f i) X Y s) ≤ conePairing u (zMod_25 S (∑ i ∈ t, f i) X Y s) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have zero := zModEqAdd S hE IsWindowRangeWeight.aevalIff s
    rw [valueEqZero_149, mul_zero, pow_eq_zero_iff two_ne_zero, iffDistEqZeroDistIdentity] at zero
    rw [Finset.sum_empty, Finset.sum_empty, zero, matrixEqZero]
  | insert a t ha ih =>
    have ht : ∀ i ∈ t, IsWindowRangeWeight p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, zModIdentity_78 S hE (hf a (Finset.mem_insert_self a t)) (IsWindowRangeWeight.mprInProof ht)]
    exact (add_le_add le_rfl (ih ht)).trans (matrixBound ..)

end ArithmeticProofFramework.PrimePowerModules.IncludeFinTwoArrowEquivTheory
