module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittGroupRepresentations.AffineHeight
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.PowAddMulLeAddPowNsmulNonneg

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

section count
variable {σ : Type} [Fintype σ] {w : σ → ℝ}

theorem finsuppBound_2 (hw : ∀ v, 0 < w v) (T : ℝ) : {a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.Finite :=
  BinaryPolynomialTotalDegreeCondition_3.logBound_103 hw T

theorem cardLeFinsupp (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 < T) :
    T ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) ≤
      {a : σ →₀ ℕ | Finsupp.weight w a < T}.ncard := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := BinaryPolynomialTotalDegreeCondition_3.cardPos_4 hw Finset.univ T hT
  rw [BinaryPolynomialTotalDegreeCondition_3.ptsEqFinsupp, Finset.card_univ] at h
  rwa [div_le_iff₀' (by positivity)]

theorem finsuppLeCard (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 ≤ T) :
    ({a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.ncard : ℝ) ≤
      (T + ∑ v, w v) ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := BinaryPolynomialTotalDegreeCondition_3.cardNonneg_2 hw Finset.univ T hT
  rw [BinaryPolynomialTotalDegreeCondition_3.ptsEqFinsupp, Finset.card_univ] at h
  rwa [le_div_iff₀' (by positivity)]
end count

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

def evalEqZero_8 (v : elimInr dep) : elimInr dep := ⟨(v.1.1, dep v.1.1 - 1 - v.1.2), by have := v.2; dsimp only; omega⟩

omit [Fintype ι] [DecidableEq ι] in
theorem vIdentity_10 (v : elimInr dep) : evalEqZero_8 (evalEqZero_8 v) = v := by
  refine Subtype.ext (Prod.ext rfl ?_)
  have := v.2
  show dep v.1.1 - 1 - (dep v.1.1 - 1 - v.1.2) = v.1.2
  omega

private theorem finsuppIdentity_6 {σ τ : Type} (w : τ → ℝ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (a.mapDomain f) = a.sum fun v c => c • w (f v) :=
  Finsupp.sum_mapDomain_index (h := fun v (c : ℕ) => c • w v) (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem mapDomainIdentity_2 (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) : finsuppWeight p ω (a.mapDomain evalEqZero_8) = asIdealEqP p ω a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine (finsuppIdentity_6 _ evalEqZero_8 a).trans (Finset.sum_congr rfl fun v _ => congrArg (a v • ·) ?_)
  have hvImpl : dep v.1.1 = v.1.2 + 1 + (dep v.1.1 - 1 - v.1.2) := by have := v.2; omega
  show ω v.1.1 / (p : ℝ) ^ (dep v.1.1 - 1 - v.1.2) = ω v.1.1 * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1)
  conv_rhs => rw [hvImpl, pow_add _ (v.1.2 + 1)]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
private theorem depIdentity_72 (ω ω' : ι → ℝ) (P : ℝ → ℝ → Prop) :
    {a : ProjectiveVarietiesCondition dep | P (asIdealEqP p ω a) (asIdealEqP p ω' a)}.ncard = {a : ProjectiveVarietiesCondition dep | P (finsuppWeight p ω a) (finsuppWeight p ω' a)}.ncard := by
  have hinv : ∀ a : ProjectiveVarietiesCondition dep, (a.mapDomain evalEqZero_8).mapDomain evalEqZero_8 = a := fun a => by
    rw [← Finsupp.mapDomain_comp, show (evalEqZero_8 ∘ evalEqZero_8 : elimInr dep → elimInr dep) = id from funext vIdentity_10, Finsupp.mapDomain_id]
  refine Set.ncard_congr (fun a _ => a.mapDomain evalEqZero_8) (fun a ha => ?_) (fun a b _ _ h => ?_) fun b hb => ?_
  · simpa only [Set.mem_ofPred_eq, mapDomainIdentity_2] using ha
  · rw [← hinv a, h, hinv]
  · refine ⟨b.mapDomain evalEqZero_8, ?_, hinv b⟩
    simpa only [Set.mem_ofPred_eq, ← mapDomainIdentity_2, hinv] using hb

private theorem finrankEqNcard_2 {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)

private theorem restrictSupportIdentity {σ : Type} (s t : Set (σ →₀ ℕ)) :
    restrictSupport K s ⊓ restrictSupport K t = restrictSupport K (s ∩ t) :=
  Submodule.ext fun _ => Set.subset_inter_iff.symm

omit [DecidableEq ι] in
private theorem depStrictBound (N : ℝ) : {a : ProjectiveVarietiesCondition dep | asIdealEqP p 1 a < N}.Finite :=
  (depBound_4 (p := p) N).subset fun a (ha : asIdealEqP p 1 a < N) => ha.le

omit [DecidableEq ι] in
private theorem finrankIdentity_43 (N : ℝ) (M : Submodule K (idealMvPowerSeries K dep)) :
    Module.finrank K ↥(submoduleDep_5 p dep K N ⊓ M) + Module.finrank K (natDegreeEqPolynomial p dep K N M) = Module.finrank K (submoduleDep_5 p dep K N) := by
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

omit [DecidableEq ι] in
private theorem finrankEqDep_5 {N : ℝ} {M : Submodule K (idealMvPowerSeries K dep)} {s : Set (ProjectiveVarietiesCondition dep)}
    (h : Module.finrank K ↥(submoduleDep_5 p dep K N ⊓ M) = Module.finrank K ↥(submoduleDep_5 p dep K N ⊓ restrictSupport K s)) :
    Module.finrank K (natDegreeEqPolynomial p dep K N M) = ({a : ProjectiveVarietiesCondition dep | asIdealEqP p 1 a < N} \ s).ncard := by
  have h₁ := finrankIdentity_43 (p := p) N M
  have h₂ := Set.ncard_inter_add_ncard_sdiff_eq_ncard _ s (depStrictBound (p := p) (dep := dep) N)
  have h₃ : submoduleDep_5 p dep K N ⊓ restrictSupport K s = restrictSupport K ({a : ProjectiveVarietiesCondition dep | asIdealEqP p 1 a < N} ∩ s) :=
    restrictSupportIdentity _ _
  have h₄ : Module.finrank K (submoduleDep_5 p dep K N) = {a : ProjectiveVarietiesCondition dep | asIdealEqP p 1 a < N}.ncard := finrankEqNcard_2 _
  rw [h, h₃, h₄, finrankEqNcard_2] at h₁
  omega

private theorem finrankIdentity_50 {V : Type} [AddCommGroup V] [Module K V] {f g : V →ₗ[K] V}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) {U : Submodule K V} (hf : ∀ x ∈ U, f x ∈ U)
    (hg : ∀ x ∈ U, g x ∈ U) (M : Submodule K V) :
    Module.finrank K ↥(U ⊓ M.comap f) = Module.finrank K ↥(U ⊓ M) := by
  have h : (U ⊓ M.comap f).map f = U ⊓ M := by
    apply le_antisymm
    · rintro _ ⟨x, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨hf x h₁, h₂⟩
    · rintro x ⟨h₁, h₂⟩
      exact ⟨g x, ⟨hg x h₁, show f (g x) ∈ M from (hfg x).symm ▸ h₂⟩, hfg x⟩
  rw [← h]
  exact (Submodule.equivMapOfInjective f (Function.LeftInverse.injective hgf) _).finrank_eq

private theorem finrankIdentity_35 (N : ℝ) (y : Pt p ι K) (M : Submodule K (idealMvPowerSeries K dep)) :
    Module.finrank K ↥(submoduleDep_5 p dep K N ⊓ M.comap (algebraicIndependentEqZero dep K y).toLinearMap) = Module.finrank K ↥(submoduleDep_5 p dep K N ⊓ M) := by
  have hinv : ∀ (z z' : Pt p ι K), z + z' = 0 → ∀ Q, algebraicIndependentEqZero dep K z (algebraicIndependentEqZero dep K z' Q) = Q := fun z z' h Q => by
    rw [← trdegIdentity_2, h, depEqAlgHom, AlgHom.id_apply]
  exact finrankIdentity_50 (g := (algebraicIndependentEqZero dep K (-y)).toLinearMap) (hinv _ _ (add_neg_cancel y))
    (hinv _ _ (neg_add_cancel y)) (fun _ => depMembership_16 (fun _ => zero_le_one) y)
    (fun _ => depMembership_16 (fun _ => zero_le_one) (-y)) M

theorem finrankEqDep_4 (N : ℝ) :
    Module.finrank K (submoduleDep_6 p dep K 1 N) = {a : ProjectiveVarietiesCondition dep | asIdealEqP p 1 a < N}.ncard :=
  finrankEqNcard_2 _

theorem finrankEqDep_2 (N : ℝ) :
    Module.finrank K (DualSubmoduleDepCarrier p dep K N) = {a : ProjectiveVarietiesCondition dep | finsuppWeight p 1 a < N}.ncard := by
  rw [Subspace.dual_finrank_eq, finrankEqDep_4]
  exact depIdentity_72 1 1 fun x _ => x < N

theorem finrankEqDep (N : ℝ) (y : Pt p ι K) {ω : ι → ℝ} (θ : ℝ) :
    Module.finrank K (natDegreeEqPolynomial p dep K N (submoduleDep_4 dep K y ω θ)) =
      {a : ProjectiveVarietiesCondition dep | finsuppWeight p 1 a < N ∧ finsuppWeight p ω a ≤ θ}.ncard := by
  refine (finrankEqDep_5 (s := {a | θ < asIdealEqP p ω a}) (finrankIdentity_35 N y _)).trans ?_
  rw [← depIdentity_72 1 ω fun x x' => x < N ∧ x' ≤ θ]
  congr 1
  ext a
  simp

theorem finrankEqDep_3 (N : ℝ) (τ : ι → ℝ) (γ : ℝ) :
    Module.finrank K (natDegreeEqPolynomial p dep K N (submoduleDep_6 p dep K τ γ)) =
      {a : ProjectiveVarietiesCondition dep | finsuppWeight p 1 a < N ∧ γ ≤ finsuppWeight p τ a}.ncard := by
  refine (finrankEqDep_5 (s := {a | asIdealEqP p τ a < γ}) rfl).trans ?_
  rw [← depIdentity_72 1 τ fun x x' => x < N ∧ γ ≤ x']
  congr 1
  ext a
  simp

theorem cardLeFinrank_2 {θ N : ℝ} (hθ : 0 < θ) (hN : 0 < N) (hb : (Fintype.card (elimInr dep) : ℝ) ≤ N) :
    (θ / 2) ^ Fintype.card (elimInr dep) * Module.finrank K (DualSubmoduleDepCarrier p dep K N) ≤
      Module.finrank K (submoduleDep_6 p dep K 1 (θ * N)) := by
  let w : elimInr dep → ℝ := fun v => (1 : ι → ℝ) v.1.1 * natDegreeBound p v
  have hw : ∀ v, 0 < w v := fun v => mul_pos one_pos (valuePos_16 v)
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have hS : ∑ v, w v ≤ N := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_) (by simpa using hb)
    exact (one_mul _).trans_le (oneBound_93 v)
  have hS0 : 0 ≤ ∑ v, w v := Finset.sum_nonneg fun v _ => (hw v).le
  have up : ({a : ProjectiveVarietiesCondition dep | asIdealEqP p 1 a < N}.ncard : ℝ) ≤
      (2 * N) ^ Fintype.card (elimInr dep) / ((Fintype.card (elimInr dep)).factorial * ∏ v, w v) := by
    have h₁ : {a : ProjectiveVarietiesCondition dep | asIdealEqP p 1 a < N}.ncard ≤ {a : ProjectiveVarietiesCondition dep | Finsupp.weight w a ≤ N}.ncard :=
      Set.ncard_le_ncard (fun a (ha : asIdealEqP p 1 a < N) => ha.le) (finsuppBound_2 hw N)
    refine (Nat.cast_le.mpr h₁).trans ((finsuppLeCard hw hN.le).trans ?_)
    gcongr
    linarith
  rw [Subspace.dual_finrank_eq, finrankEqDep_4, finrankEqDep_4]
  refine le_trans ?_ (cardLeFinsupp hw (mul_pos hθ hN))
  refine (mul_le_mul_of_nonneg_left up (by positivity)).trans_eq ?_
  rw [← mul_div_assoc, ← mul_pow]
  congr 2
  ring

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
