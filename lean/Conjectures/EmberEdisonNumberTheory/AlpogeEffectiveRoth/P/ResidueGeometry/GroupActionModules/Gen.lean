module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Cone
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.LinearEquivDilatransvection

@[expose] public section
open Filter
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.ValuationSubringMatrixCondition
open ResidueGeometry
variable {p m d : ℕ}

theorem relationReflTransGen_2 {L : Type} [PartialOrder L] {a b : L} (fin : (Set.Icc a b).Finite) (le : a ≤ b) :
    Relation.ReflTransGen (· ⋖ ·) a b := by
  classical
  have := fin.fintype
  have := Fintype.toLocallyFiniteOrder (α := Set.Icc a b)
  have chain := le_iff_reflTransGen_covBy.1 (show (⟨a, le_rfl, le⟩ : Set.Icc a b) ≤ ⟨b, le, le_rfl⟩ from le)
  exact chain.lift Subtype.val fun _ _ h =>
    h.image (OrderEmbedding.subtype _) (Subtype.range_coe.symm ▸ Set.ordConnected_Icc)

def gen (g : stableGLModPow p m) (j : Fin d → ℕ) (l : Fin d) : VectorModPow p m := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) • column g l

theorem evalNeZero_2 (g : stableGLModPow p m) (j : Fin d → ℕ) (l : Fin d) : gen g j l ∈ wittVector_3 g j :=
  Submodule.mem_iSup_of_mem l (Submodule.mem_span_singleton_self _)

theorem mulLeTrace {g : stableGLModPow p m} {j : Fin d → ℕ} {N : subringInProof_5 p m} : wittVector_3 g j ≤ N ↔ ∀ l, gen g j l ∈ N :=
  iSup_le_iff.trans (forall_congr' fun _ => Submodule.span_singleton_le_iff_mem _ _)

theorem zModEqZero_14 : (p : ZMod (p ^ (m + 1))) ^ (m + 1) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem locIdentity_5 (l₀ : Fin d) (c : Fin d → ZMod (p ^ (m + 1))) (h₀ : c l₀ = 0) :
    ∃ h : stableGLModPow p m, stableGL.ActsBelow h d ∧ ∀ l : Fin d, column h l = basisVec l - c l • basisVec l₀ := by
  let ψ : Module.Dual (ZMod (p ^ (m + 1))) (VectorModPow p m) := -∑ l : Fin d, c l • Finsupp.lapply (l : ℕ)
  have isOpenMemTarget : ∀ l : Fin d, ψ (basisVec l) = -c l := fun l => by
    simp [ψ, Finsupp.single_apply, Fin.val_inj]
  have signIdentity : ∀ l, d ≤ l → ψ (basisVec l) = 0 := fun l hl => by
    have ne : ∀ k : Fin d, l ≠ k := fun k => (k.2.trans_le hl).ne'
    simp [ψ, ne]
  have unit : IsUnit (1 + ψ (basisVec l₀)) := by simp [isOpenMemTarget, h₀]
  refine ⟨SupportSingleSubsetIsDenseTheory.linearEquivDilatransvection ψ (basisVec l₀) unit (eventually_atTop.2 ⟨d, signIdentity⟩),
    SupportSingleSubsetIsDenseTheory.subalgebraInProof_42 _ _ signIdentity (SupportSingleSubsetIsDenseTheory.singleMemAevalIdentity (Finset.mem_range.2 l₀.2)), fun l => ?_⟩
  rw [column, SupportSingleSubsetIsDenseTheory.addIdentity_81, isOpenMemTarget, neg_smul, sub_eq_add_neg]

theorem subgroupEqGen (g : stableGLModPow p m) {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) (l₀ : Fin d)
    (χ : Fin d → ZMod (p ^ (m + 1))) (h₀ : χ l₀ = 0) (hχ : ∀ l, χ l = 0 ∨ j l₀ ≤ j l) :
    ∃ h : stableGLModPow p m, stableGL.ActsBelow h d ∧ ∀ l, gen (g * h) j l = gen g j l - χ l • gen g j l₀ := by
  obtain ⟨h, hinImpl, hfr⟩ := locIdentity_5 l₀ (fun l => χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀)) (by simp [h₀])
  have existsMatrixFull : ∀ l : Fin d, column (g * h) l = column g l - (χ l * (p : ZMod (p ^ (m + 1))) ^ (j l - j l₀)) • column g l₀ :=
    fun l => by rw [show column (g * h) l = g.1 (column h l) from rfl, hfr, map_sub, map_smul]
  refine ⟨h, hinImpl, fun l => ?_⟩
  rw [gen, existsMatrixFull, smul_sub, gen, gen, smul_smul, smul_smul]
  rcases hχ l with zero | le
  · simp [zero]
  · have := hj l
    rw [mul_left_comm, ← pow_add, show m + 1 - j l + (j l - j l₀) = m + 1 - j l₀ by omega]

variable [Fact p.Prime]

theorem isUnitDvdC (c : ZMod (p ^ (m + 1))) : IsUnit c ∨ (p : ZMod (p ^ (m + 1))) ∣ c := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
  by_cases h : p ∣ n
  · exact .inr (Nat.cast_dvd_cast h)
  · exact .inl ((ZMod.isUnit_iff_coprime _ _).2
      (((Fact.out : p.Prime).coprime_iff_not_dvd.2 h).symm.pow_right _))

section Cover
variable {N₁ N : subringInProof_5 p m} {v : VectorModPow p m}
omit [Fact p.Prime]

theorem existsNatDegreeDiscr (evalEqFderiv : N₁ ⋖ N) (hvImpl : v ∈ N) (hv₁ : v ∉ N₁) {x : VectorModPow p m} (hx : x ∈ N) :
    ∃ c : ZMod (p ^ (m + 1)), x - c • v ∈ N₁ := by
  have lt : N₁ < N₁ ⊔ .span _ {v} := left_lt_sup.2 fun h => hv₁ (h (Submodule.mem_span_singleton_self v))
  have eq := (evalEqFderiv.eq_or_eq lt.le (sup_le evalEqFderiv.le ((Submodule.span_singleton_le_iff_mem _ _).2 hvImpl))).resolve_left lt.ne'
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (eq.ge hx)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨c, by simpa using hy⟩

theorem zModMembership_6 (evalEqFderiv : N₁ ⋖ N) (hvImpl : v ∈ N) : (p : ZMod (p ^ (m + 1))) • v ∈ N₁ := by
  by_contra hp
  obtain ⟨c, hc⟩ := existsNatDegreeDiscr evalEqFderiv (N.smul_mem _ hvImpl) hp hvImpl
  have nil : IsNilpotent (c * (p : ZMod (p ^ (m + 1)))) :=
    ⟨m + 1, by rw [mul_pow, zModEqZero_14, mul_zero]⟩
  rw [smul_smul, ← one_smul (ZMod (p ^ (m + 1))) v, smul_smul, mul_one, ← sub_smul,
    N₁.smul_mem_iff_of_isUnit nil.isUnit_one_sub] at hc
  exact hp (N₁.smul_mem _ hc)
end Cover

theorem wittVectorIdentity_138 {g : stableGLModPow p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : subringInProof_5 p m} (evalEqFderiv : N₁ ⋖ wittVector_3 g j)
    {l₀ : Fin d} (h₀ : gen g j l₀ ∉ N₁) (h : ∀ l, l ≠ l₀ → gen g j l ∈ N₁) :
    0 < j l₀ ∧ N₁ = wittVector_3 g (Function.update j l₀ (j l₀ - 1)) := by
  have pos : 0 < j l₀ := Nat.pos_of_ne_zero fun e => h₀ (by simp [gen, e, zModEqZero_14])
  set j' := Function.update j l₀ (j l₀ - 1)
  have statement_eq_proof_type : ∀ l, l ≠ l₀ → gen g j' l = gen g j l := fun l hl => by simp [gen, j', hl]
  have lower : gen g j' l₀ = (p : ZMod (p ^ (m + 1))) • gen g j l₀ := by
    have := hj l₀
    rw [gen, gen, smul_smul, ← pow_succ', show j' l₀ = j l₀ - 1 by simp [j'],
      show m + 1 - (j l₀ - 1) = m + 1 - j l₀ + 1 by omega]
  have le : wittVector_3 g j' ≤ N₁ := mulLeTrace.2 fun l => by
    rcases eq_or_ne l l₀ with rfl | hl
    · exact lower ▸ zModMembership_6 evalEqFderiv (evalNeZero_2 g j l)
    · exact (statement_eq_proof_type l hl).symm ▸ h l hl
  have span : wittVector_3 g j ≤ wittVector_3 g j' ⊔ .span _ {gen g j l₀} := mulLeTrace.2 fun l => by
    rcases eq_or_ne l l₀ with rfl | hl
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_left (statement_eq_proof_type l hl ▸ evalNeZero_2 g j' l)
  refine ⟨pos, le_antisymm (fun x hx => ?_) le⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (span (evalEqFderiv.le hx))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases isUnitDvdC c with unit | ⟨c, rfl⟩
  · exact absurd ((N₁.smul_mem_iff_of_isUnit unit).1 ((N₁.add_mem_iff_right (le hy)).1 hx)) h₀
  · rw [mul_comm, mul_smul, ← lower]
    exact add_mem hy (Submodule.smul_mem _ _ (evalNeZero_2 g j' l₀))

theorem subgroupEqWittVector {g : stableGLModPow p m} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) {N₁ : subringInProof_5 p m} (evalEqFderiv : N₁ ⋖ wittVector_3 g j) :
    ∃ (h : stableGLModPow p m) (l₀ : Fin d), stableGL.ActsBelow h d ∧ 0 < j l₀ ∧ wittVector_3 g j = wittVector_3 (g * h) j ∧
      N₁ = wittVector_3 (g * h) (Function.update j l₀ (j l₀ - 1)) := by
  classical
  have some : (Finset.univ.filter fun l => gen g j l ∉ N₁).Nonempty := by
    obtain ⟨l, hl⟩ := not_forall.1 (mt mulLeTrace.2 evalEqFderiv.lt.not_ge)
    exact ⟨l, by simpa using hl⟩
  obtain ⟨l₀, h₀, least⟩ := Finset.exists_min_image _ j some
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₀ least
  have choice : ∀ l, ∃ c : ZMod (p ^ (m + 1)), (l = l₀ → c = 0) ∧ (c = 0 ∨ j l₀ ≤ j l) ∧
      (l ≠ l₀ → gen g j l - c • gen g j l₀ ∈ N₁) := fun l => by
    by_cases hl : l = l₀ ∨ gen g j l ∈ N₁
    · exact ⟨0, fun _ => rfl, .inl rfl, fun ne => by simpa using hl.resolve_left ne⟩
    · obtain ⟨c, hc⟩ := existsNatDegreeDiscr evalEqFderiv (evalNeZero_2 g j l₀) h₀ (evalNeZero_2 g j l)
      exact ⟨c, fun e => (hl (.inl e)).elim, .inr (least l fun e => hl (.inr e)), fun _ => hc⟩
  choose χ χ₀ smulMemIffOfIsUnit_2 smulMemIffOfIsUnit using choice
  obtain ⟨h, hinImpl, hgen⟩ := subgroupEqGen g hj l₀ χ (χ₀ l₀ rfl) smulMemIffOfIsUnit_2
  have fixed : gen (g * h) j l₀ = gen g j l₀ := by simp [hgen, χ₀ l₀ rfl]
  have statement_eq_proof_type : wittVector_3 g j = wittVector_3 (g * h) j := le_antisymm
    (mulLeTrace.2 fun l => by
      rw [← sub_add_cancel (gen g j l) (χ l • gen g j l₀), ← hgen, ← fixed]
      exact add_mem (evalNeZero_2 _ j l) (Submodule.smul_mem _ _ (evalNeZero_2 _ j l₀)))
    (mulLeTrace.2 fun l => hgen l ▸ sub_mem (evalNeZero_2 g j l) (Submodule.smul_mem _ _ (evalNeZero_2 g j l₀)))
  obtain ⟨pos, eq⟩ := wittVectorIdentity_138 hj (statement_eq_proof_type ▸ evalEqFderiv) (fixed ▸ h₀) fun l hl => hgen l ▸ smulMemIffOfIsUnit l hl
  exact ⟨h, l₀, hinImpl, pos, statement_eq_proof_type, eq⟩

end ArithmeticProofFramework.PrimePowerModules.ValuationSubringMatrixCondition
