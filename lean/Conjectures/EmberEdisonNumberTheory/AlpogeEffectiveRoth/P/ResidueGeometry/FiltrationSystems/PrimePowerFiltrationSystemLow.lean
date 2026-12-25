module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.LowLam
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W}
namespace PrimePowerFiltrationSystem
variable (S : PrimePowerFiltrationSystem D)

def aevalNeIdeal (γ : ℝ → ℝ≥0) (n : ℕ) (a : Fin n → ℝ≥0) : PrimePowerFiltrationRule W n := fun E =>
  boxSum Finset.univ fun j : Fin n => a j • S.G γ n (j + 1) E

variable {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {E : MixedSampleSpace → ZMod (p ^ n)}

theorem valueEqZero_95 (γ : ℝ → ℝ≥0) (E : MixedSampleSpace → ZMod (p ^ n)) : S.aevalNeIdeal γ n 0 E = 0 :=
  spanEqZero_3 fun _ _ => RadialMetricAction.valueEqZero_3 _

theorem spanIdentityMulSmulEq (γ : ℝ → ℝ≥0) (t : ℝ≥0) (a : Fin n → ℝ≥0) (E : MixedSampleSpace → ZMod (p ^ n)) :
    S.aevalNeIdeal γ n (t • a) E = t • S.aevalNeIdeal γ n a E := by
  rw [aevalNeIdeal, aevalNeIdeal, spanIdentity_3]
  exact spanIdentity fun j _ => mul_smul _ _ _

theorem coneInProof_11 (hγ : IsWindowRangeWeight p γ) {j : ℕ} (hj : j ≤ n) (E : MixedSampleSpace → ZMod (p ^ n)) : Cone (S.rangeEqTop n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem wittVectorMemAdd (hγ : IsWindowRangeWeight p γ) (t : ℝ≥0) (j : Fin n) (E : MixedSampleSpace → ZMod (p ^ n)) :
    Cone (S.rangeEqTop n E) (t • S.G γ n (j + 1) E) := .smul t (S.coneInProof_11 hγ j.2 E)

theorem coneInProof_10 (E : MixedSampleSpace → ZMod (p ^ n)) : Cone (S.rangeEqTop n E) (entropyFiltration W E) := .gen (.inr (.inr rfl))

variable [W.IsDense]

theorem coneInProof_12 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal E) (a : Fin n → ℝ≥0) : Cone (S.rangeEqTop n E) (S.aevalNeIdeal γ n a E) :=
  (S.coneMatrixCondition hE).1.spanMembership fun j _ => S.wittVectorMemAdd hγ (a j) j E

theorem addIdentity_119 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal E) (a b : Fin n → ℝ≥0) :
    S.aevalNeIdeal γ n (a + b) E = S.aevalNeIdeal γ n a E ⊞₂ S.aevalNeIdeal γ n b E := by
  rw [aevalNeIdeal, aevalNeIdeal, aevalNeIdeal, ← (S.coneMatrixCondition hE).1.spanIdentity_5 (fun j _ => S.wittVectorMemAdd hγ (a j) j E)
    fun j _ => S.wittVectorMemAdd hγ (b j) j E]
  exact spanIdentity fun j _ => (addIdentity_5 _ _ _).symm

theorem addIdentity_106 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal E) {a : Fin n → ℝ≥0} (j : Fin n) (ha : ∀ j' ≠ j, a j' = 0) :
    S.aevalNeIdeal γ n a E = a j • S.G γ n (j + 1) E :=
  (S.coneMatrixCondition hE).1.spanIdentity_9 (Finset.mem_univ j) (S.wittVectorMemAdd hγ (a j) j E) fun j' _ e => by
    rw [ha j' e, RadialMetricAction.valueEqZero_3]

theorem matrixEqMin_9 (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (hE : IsUniformLocal E) (a b : Fin n → ℝ≥0) :
    conePairing (S.aevalNeIdeal γ n a E) (S.aevalNeIdeal γ' n b E) =
      ∑ j : Fin n, ∑ j' : Fin n, (a j : ℝ) * ((min (j : ℕ) j' + 1) * weightInner p γ γ') * b j' := by
  rw [aevalNeIdeal, aevalNeIdeal, (S.coneMatrixCondition hE).1.matrixIdentity_76 (fun j _ => S.wittVectorMemAdd hγ (a j) j E)
    fun j _ => S.wittVectorMemAdd hγ' (b j) j E]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [matrixIdentity_4, matrixIdentity_2, S.gram γ γ' n _ _ E hγ hγ' j.2 j'.2 hE, Nat.succ_min_succ]
  push_cast
  ring

theorem matrixIdentity_307 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal E) (a : Fin n → ℝ≥0) :
    conePairing (S.aevalNeIdeal γ n a E) (entropyFiltration W E) = Ultralimits.eNNRealLeMetric n (weightMass p γ) a := by
  rw [matrixIdentity, aevalNeIdeal, (S.coneMatrixCondition hE).1.matrixBound_2 (S.coneInProof_10 E) fun j _ => S.wittVectorMemAdd hγ (a j) j E, Ultralimits.eNNRealLeMetric]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matrixIdentity_2, S.matrixEqMul_2 hγ j.2 hE]
  push_cast
  ring

theorem eqvSpanIdentity_2 (hγ : IsWindowRangeWeight p γ) (a : Fin n → ℝ≥0) : IsCenteredEquivariant (S.aevalNeIdeal γ n a) where
  eqv g E hE := by
    rw [aevalNeIdeal, spanIdentity_2]
    exact spanIdentity fun j _ => by rw [smul_comm, (S.eqvReflSubmoduleMatrix hγ j.2).eqv g E hE]
  isCentered E hE := ((S.coneMatrixCondition hE).2 _ (S.coneInProof_12 hγ hE a)).1

theorem mulIdentity_272 (hγ : IsWindowRangeWeight p γ) (a : Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : IsUniformLocal E) :
    S.aevalNeIdeal γ n a (fun ω => β * E ω) = S.aevalNeIdeal γ n a E :=
  spanIdentity fun j _ => by rw [S.mulIdentity_30 hγ j.2 β hE]

private theorem shiftElimEq {E E' : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.rangeEqTop n E) x) (hx' : Cone (S.rangeEqTop n E) x') (hy : Cone (S.rangeEqTop n E') y)
    (hy' : Cone (S.rangeEqTop n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := indepIff.1 hE
  have sub := (S.coneMatrixCondition h₁).2
  have sub' := (S.coneMatrixCondition h₂).2
  exact (distIdentity_2 ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

private theorem addBound_27 (hγ : IsWindowRangeWeight p γ) {χ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : IsDenseHjTheory.LeShift χ (S.aevalNeIdeal γ n a) (S.aevalNeIdeal γ n b)) (s' : IsDenseHjTheory.LeShift χ (S.aevalNeIdeal γ n a') (S.aevalNeIdeal γ n b')) :
    IsDenseHjTheory.LeShift χ (S.aevalNeIdeal γ n (a + a')) (S.aevalNeIdeal γ n (b + b')) := fun E E' hE => by
  have hEImpl := IsDenseHjTheory.addGt_4 hE χ
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 hE
  have h₃ := (indepIff.1 hEImpl).1
  have m := fun {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) => S.coneInProof_12 hγ hE
  rw [S.addIdentity_119 hγ h₃, S.addIdentity_119 hγ h₁, S.addIdentity_119 hγ h₂, S.shiftElimEq hEImpl (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    S.shiftElimEq hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem submoduleInProof_261 (hγ : IsWindowRangeWeight p γ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0} (hab : ∀ m, Ultralimits.subMembership a m ≤ Ultralimits.subMembership b m) :
    IsDenseHjTheory.LeShift χ (S.aevalNeIdeal γ n a) (S.aevalNeIdeal γ n b) := by
  have single : ∀ (j : Fin n) t E, IsUniformLocal E →
      S.aevalNeIdeal γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E = t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.addIdentity_106 hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine IsDenseHjTheory.sizeStrongInductionOn (ι := Unit) 0
    (P := fun A B => IsDenseHjTheory.LeShift χ (S.aevalNeIdeal γ n fun k => A ((), k)) (S.aevalNeIdeal γ n fun k => B ((), k)))
    (fun A B A' B' s s' => S.addBound_27 hγ s s') (fun B E E' _ => ?_) (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _))
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ m => hab m
  · exact congrArg (· ⊞₂ _) ((S.valueEqZero_95 γ _).trans (S.valueEqZero_95 γ _).symm)
  · have gen := (S.sh γ n (j + 1) (j' + 1) 0 hγ j.2 j'.2 (by simpa using hj)).mul χ
    rw [Fin.val_zero, pow_zero, one_mul] at gen
    exact (gen.smul t).congr (single j t) (single j' t)

theorem lamGt_8 (hγ : IsWindowRangeWeight p γ) (le : ∀ μ, γ μ ≤ lam) (a : Fin n → ℝ≥0) :
    Le (S.aevalNeIdeal γ n a) fun E => (lam * ∑ j, a j) • entropyFiltration W E := by
  cases n with
  | zero => exact fun E E' _ => by simp [aevalNeIdeal]
  | succ m =>
    have top : IsDenseHjTheory.LeShift 1 (S.aevalNeIdeal γ (m + 1) a) fun E => (∑ j, a j) • S.G γ (m + 1) (m + 1) E := by
      refine (S.submoduleInProof_261 hγ 1 (b := Pi.single (Fin.last m) (∑ j, a j)) fun k => ?_).congr (fun _ _ => rfl)
        fun E hE => by rw [S.addIdentity_106 hγ hE (Fin.last m) fun _ e => by simp [e], Pi.single_eq_same, Fin.val_last]
      refine le_of_le_of_eq ?_ (Finset.sum_eq_single (Fin.last m) (fun j _ e => by simp [e]) (by simp)).symm
      rw [Pi.single_eq_same, Fin.val_last]
      split_ifs with hk
      · exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp
      · exact (Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hk (h.trans j.is_le)).le
    have eqvRefl := S.eqvReflSubmoduleMatrix hγ (le_refl (m + 1))
    have mid : IsCenteredEquivariant fun E => (∑ j, a j) • S.G γ (m + 1) (m + 1) E :=
      ⟨fun g E hE => by rw [smul_comm, eqvRefl.eqv g E hE], fun E hE => (eqvRefl.isCentered E hE).smul _⟩
    have last := (S.lamGt_2 hγ le (le_refl (m + 1))).smul (∑ j, a j)
    simp only [smul_smul, mul_comm (∑ j, a j)] at last
    exact (IsDenseHjTheory.submoduleIff_11.1 top).trans (S.eqvSpanIdentity_2 hγ a).eqv mid
      (fun g E hE => by rw [smul_comm, eqvSubmodule g E hE]) last

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem lowInProof_2 (hγ : IsWindowRangeWeight p γ) (j i : ℕ) : IsBoundedWeight p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, IsDenseHjTheory.constMeasure]

include S in
private theorem matrixEqMin_2 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal E) {j j' : ℕ} (hj : j ≤ n) :
    conePairing (digitFiltration D n (low γ j) E) (digitFiltration D n (low γ j') E) = (min j j' : ℕ) * weightInner p γ γ := by
  rw [(spanRangeIdentity (lowInProof_2 hγ j) (lowInProof_2 hγ j') 1 hE).2.2, D.measureIdentity_2 (le_trans (by norm_num) S.seven_le),
    ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi => by
      rcases min_le_iff.1 (not_lt.1 (Finset.mem_range.not.1 hi)) with h | h <;> simp [low, h.not_gt],
    Finset.sum_congr rfl (g := fun _ => weightInner p γ γ) fun i hi => by
      obtain ⟨h, h'⟩ := lt_min_iff.1 (Finset.mem_range.1 hi)
      simp [low, h, h', weightInner]]
  simp

theorem matrixGe (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal E) (a : Fin n → ℝ≥0) :
    ∃ δ : ℕ → ℝ → ℝ≥0, (∀ i, IsBoundedWeight p (δ i)) ∧ IsAsymptotic (truncEntropySum W n E) (S.aevalNeIdeal γ n a E) (digitFiltration D n δ E) := by
  obtain ⟨E', -, ind⟩ := isRatLeSqrt Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.rangeIdentity ind.symm
  obtain ⟨topInProof, -, -, comapBound, -⟩ := matrixSpanRange (D := D) hE hB
  have G : FlatComapBoundMemSpanData (truncEntropySum W n E) (spanRange_15 W n B E) (IsDenseHjTheory.spanRange_7 D E)
      fun x y => ∃ j ≤ n, x = S.G γ n j E ∧ y = digitFiltration D n (low γ j) E := by
    refine ⟨topInProof, IsDenseHjTheory.spanRange_9 hE, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact comapBound δ hδ
    · rintro _ _ ⟨j, -, -, rfl⟩
      exact ⟨_, lowInProof_2 hγ j, rfl⟩
    · rintro _ _ ⟨j, hj, rfl, rfl⟩
      exact S.matrixGt_6 hγ hj hE
    · rintro _ _ _ _ ⟨j, hj, rfl, rfl⟩ ⟨j', hj', rfl, rfl⟩
      rw [S.matrixEqMin_2 hγ hE hj, S.gram γ γ n j j' E hγ hγ hj hj' hE]
  have span : Span _ (S.aevalNeIdeal γ n a E) _ :=
    Span.spanInProof fun (j : Fin n) _ => .smul (a j) (.gen (S := fun x y =>
      ∃ j ≤ n, x = S.G γ n j E ∧ y = digitFiltration D n (low γ j) E) ⟨j + 1, j.2, rfl, rfl⟩)
  obtain ⟨δ, hδ, e⟩ := G.submoduleSystemMembership span
  exact ⟨δ, hδ, e ▸ G.genRefl span⟩

end PrimePowerFiltrationSystem
end ArithmeticProofFramework.PrimePowerModules
