module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.TilesHz

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {I : Type} [Fintype I]

theorem iffSubCoord {J : Type} [Fintype J] {A : J → M.Sub Unit} {s : J → M.W} :
    s ∈ (piSubspace A).1 ↔ ∀ j, s j ∈ analyticAtIdentity (A j) := iffEquivIdentity A s
theorem coordIff_5 {n : ℕ} (j : Fin n) {S : M.Sub (Fin n)} {y : M.W} :
    y ∈ analyticAtIdentity (S.map (coordImpl K n j)) ↔ ∃ s ∈ S.1, s j = y := by
  have e : ∀ s : Fin n → M.W, arithmeticAction M.W (coordImpl K n j) s = fun _ => s j := fun s =>
    ArithmeticProofFramework.arithmeticActionIdentity_10 (fun _ => j) (coordImpl K n j) (fun _ => ite_eq_left rfl)
      (fun _ _ h => ite_eq_right fun e => h (Fin.ext e)) s
  simp only [iffIffSub_4, SubmoduleSystem.Sub.specIffTop, e]
  exact exists_congr fun s => and_congr_right fun _ => ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

theorem submoduleSystemSub_11 (X : SaturatedFamily M) {u : M.toSubmoduleSystem.subalgebraEnd} (hu : u * u = u) (hX : ∀ e, (X.b e).DerivationIntermediateFieldCondition u.1)
    (γ : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (X.supportMemIdeal γ q).DerivationIntermediateFieldCondition u.1 := by
  refine (SubmoduleSystem.Sub.subIff_35 hu _).1 (le_antisymm (iSup_le fun e => ?_) (sup_le inf_le_left inf_le_left))
  have st : (((X.b e).comap (symPowMatrix γ e)).map (trunc K q e)).DerivationIntermediateFieldCondition u.1 := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.2 (SubmoduleSystem.arithmeticActionIdentity_32 u.1 _ s ▸ hX e _ hs), SubmoduleSystem.arithmeticActionIdentity_32 u.1 _ s⟩
  have le : ((X.b e).comap (symPowMatrix γ e)).map (trunc K q e) ≤ X.supportMemIdeal γ q :=
    le_iSup (fun e => ((X.b e).comap (symPowMatrix γ e)).map (trunc K q e)) e
  exact ((SubmoduleSystem.Sub.subIff_35 hu _).2 st).le.trans (sup_le_sup (inf_le_inf_right _ le) (inf_le_inf_right _ le))

theorem leDivIffMulLeMulCommMem (X : SaturatedFamily M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) {r ρ n m : ℕ} (hρ : ρ < r)
    (hm : r * m + ρ < n + r) {s : Fin n → M.W} (hs : s ∈ (GradedFamily.pull r (X.supportMemIdeal γ) n).1) (ixImpl : Fin m → Fin n)
    (hix : ∀ b, (ixImpl b : ℕ) = r * b + ρ) : (fun b => s (ixImpl b)) ∈ (X.supportMemIdeal γ m).1 := by
  have hr : 0 < r := by omega
  have hL : m ≤ (n + r - 1 - ρ) / r := (Nat.le_div_iff_mul_le hr).2 (by rw [mul_comm]; omega)
  have lt : ∀ b : Fin ((n + r - 1 - ρ) / r), r * b + ρ < n := fun b => by
    have := (Nat.le_div_iff_mul_le hr).1 (Nat.succ_le_of_lt b.2)
    rw [Nat.succ_mul, mul_comm] at this
    omega
  have h₁ := SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.1 ((iInf_le (fun ρ : Fin r => (X.supportMemIdeal γ _).comap (comapEqValuation K r ρ n)) ⟨ρ, hρ⟩ :) hs)
  rw [ArithmeticProofFramework.arithmeticActionIdentity_10 (fun b => (⟨_, lt b⟩ : Fin n)) (comapEqValuation K r ρ n) (fun _ => ite_eq_left rfl)
    fun _ _ h => ite_eq_right fun e => h (Fin.ext e)] at h₁
  rw [← X.truncIdentity hγ hL]
  refine ⟨_, h₁, ?_⟩
  rw [ArithmeticProofFramework.arithmeticActionIdentity_10 (Fin.castLE hL) (trunc K _ _) (fun _ => ite_eq_left rfl)
    fun _ _ h => ite_eq_right fun e => h (Fin.ext e.symm)]
  exact funext fun b => congrArg s (Fin.ext (hix b).symm)

theorem addIff_18 {r a u x w : ℤ} (hu : 0 ≤ u) (hu' : u ≤ r) (hw : 0 ≤ w) (hw' : w < r) :
    r * a + u ≤ r * x + w ↔ a < x ∨ a = x ∧ u ≤ w := by
  rcases lt_trichotomy a x with h | rfl | h
  · exact iff_of_true (by nlinarith) (.inl h)
  · simp
  · exact iff_of_false (by nlinarith) (by omega)

namespace SubalgebraEndIdemSupportIdentityData_3
variable {F : SubalgebraEndIdemSupportIdentityData_3 M I} {x : I → ℤ}
theorem InlCondition.stepIffAdd {c : BinaryForms.TopIntSmulSubData M} {f : I → ℤ} (hc : F.InlCondition c f) (X : SaturatedFamily M) (γ : Matrix (Fin 2) (Fin 2) K)
    (j : Fin (2 * c.R + 1)) {y : M.W} : y ∈ analyticAtIdentity (X.oneLeValuation γ c.z c.R j ⊓ c.z'.step (j - c.R)) ↔
      ∃ s ∈ (X.supportMemIdeal γ (2 * c.R + 1)).1, (∀ i : Fin (2 * c.R + 1),
        s i ∈ analyticAtIdentity (F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k})) ∧
        F.p {k | f k = c.R - (j : ℕ)} (s j) = y := by
  have e₁ : ∀ i : Fin (2 * c.R + 1), c.z.step (c.R - i + if (i : ℕ) < j then 1 else 0) =
      F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k} := fun i => by
    rw [← hc.polynomialIdentity_2]; congr 1; split_ifs <;> simp
  have e₂ : c.z.step (c.R - j + 1) = F.E {k | (c.R : ℤ) - (j : ℕ) + 1 ≤ f k} := by rw [← hc.polynomialIdentity_2]; simp
  have e₃ : c.z'.step (j - c.R) = F.E {k | f k ≤ (c.R : ℤ) - (j : ℕ)} := by rw [← hc.stepIdentity_8]; simp
  simp only [SaturatedFamily.oneLeValuation, e₁, e₂, e₃, iffIffAddIff, addIff_6, coordIff_5]
  constructor
  · rintro ⟨⟨_, ⟨s, ⟨hs, hs'⟩, rfl⟩, v, hvImpl, e⟩, hy⟩
    have hj := iffSubCoord.1 hs' j
    rw [ite_eq_right (lt_irrefl _)] at hj
    refine ⟨s, hs, iffSubCoord.1 hs', ?_⟩
    rw [← F.stepIff.1 hy, ← e, map_add, valueEqZero_53 hvImpl (B := {k | f k ≤ c.R - (j : ℕ)}) (by tiles), add_zero]
    exact stepIffInterIdentityEq hj (by tiles)
  · rintro ⟨s, hs, hs', rfl⟩
    have hj := hs' j
    rw [ite_eq_right (lt_irrefl _)] at hj
    refine ⟨⟨s j, ⟨s, ⟨hs, iffSubCoord.2 hs'⟩, rfl⟩, -F.p (Set.univ ∩ {k | f k = c.R - (j : ℕ)}ᶜ) (s j),
      Submodule.neg_mem _ (stepIffInterIdentityMem hj (by tiles)), ?_⟩, stepIffInterIdentityMem hj (by tiles)⟩
    have := F.addIdentity_164 Set.univ {k | f k = c.R - (j : ℕ)} (s j)
    rw [Set.univ_inter, univEqW] at this
    exact add_neg_eq_iff_eq_add.2 this.symm

variable (F x) in
def subInProof_91 (R : ℕ) (J : M.Sub (Fin (2 * R + 1))) : M.Sub Unit :=
  (((J ⊓ piSubspace fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) ≤ x k}) ⊔
    piSubspace fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) < x k}) ⊓
    piSubspace fun i : Fin (2 * R + 1) => F.E {k | x k ≤ (R : ℤ) - (i : ℕ)}).map fun _ _ => 1
theorem sumIff_5 {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {y : M.W} : y ∈ analyticAtIdentity (F.subInProof_91 x R J) ↔
    ∃ s ∈ J.1, (∀ i : Fin (2 * R + 1), s i ∈ analyticAtIdentity (F.E {k | (R : ℤ) - (i : ℕ) ≤ x k})) ∧
      ∑ i : Fin (2 * R + 1), F.p {k | x k = R - (i : ℕ)} (s i) = y := by
  constructor
  · rintro ⟨t, ⟨ht, ht'⟩, e⟩
    obtain ⟨s, ⟨hs, hs'⟩, v, hvImpl, rfl⟩ := SubmoduleSystem.Sub.addIff_3.1 ht
    refine ⟨s, hs, iffSubCoord.1 hs', Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (congrFun e ())⟩
    rw [one_smul, ← F.stepIff.1 (iffSubCoord.1 ht' i), Pi.add_apply, map_add,
      valueEqZero_53 (iffSubCoord.1 hvImpl i) (B := {k | x k ≤ R - (i : ℕ)}) (by tiles), add_zero]
    exact stepIffInterIdentityEq (iffSubCoord.1 hs' i) (by tiles)
  · rintro ⟨s, hs, hs', rfl⟩
    refine ⟨fun i => F.p {k | x k = R - (i : ℕ)} (s i), ⟨SubmoduleSystem.Sub.addIff_3.2 ⟨s, ⟨hs, iffSubCoord.2 hs'⟩,
      fun i => -F.p (Set.univ ∩ {k | x k = R - (i : ℕ)}ᶜ) (s i), iffSubCoord.2 fun i =>
        Submodule.neg_mem _ (stepIffInterIdentityMem (hs' i) (by tiles)), funext fun i => ?_⟩,
      iffSubCoord.2 fun i => stepIffInterIdentityMem (hs' i) (by tiles)⟩, funext fun _ => ?_⟩
    swap
    · exact (arithmeticActionEqSum _ _ _).trans (Finset.sum_congr rfl fun _ _ => one_smul _ _)
    have := F.addIdentity_164 Set.univ {k | x k = R - (i : ℕ)} (s i)
    rw [Set.univ_inter, univEqW] at this
    exact add_neg_eq_iff_eq_add.2 this.symm
theorem hsSumIff {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {h : I → ℤ} (hJImpl : ∀ m, J.DerivationIntermediateFieldCondition (F.p {k | h k = m})) :
    F.finrankIdentityLowRange h (F.subInProof_91 x R J) := by
  intro m _ hw
  obtain ⟨s, hs, hs', rfl⟩ := sumIff_5.1 hw
  refine sumIff_5.2 ⟨_, hJImpl m s hs, fun i => stepIffInterIdentityMem (hs' i) fun _ hk _ => hk, ?_⟩
  simp only [map_sum, interIdentity, Set.inter_comm]

theorem idealBoundTBoundLe {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : SaturatedFamily M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) :
    val (F.subInProof_91 x R (X.supportMemIdeal γ _)) ≤ X.rank := by
  obtain ⟨c, rfl, hc⟩ := F.idealBound_2 hx
  rw [← SaturatedFamily.swapIdentityEq hγ X c, ← F.subSubBoundEq (-x)]
  refine RealValuedLattice.strictMonotoneLe (tBound_4 fun n _ hz hz' => ?_)
  obtain ⟨s, hs, hs', rfl⟩ := sumIff_5.1 hz
  have comp : ∀ i : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i : ℕ)}
      (∑ i : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i : ℕ)} (s i)) = F.p {k | x k = c.R - (i : ℕ)} (s i) := by
    intro i
    rw [map_sum, Finset.sum_eq_single i (fun l _ hl => valueEqZero_53 (F.zModMembership _ _) ?_) (by simp), interIdentity, Set.inter_self]
    have := Fin.val_ne_of_ne hl
    tiles
  by_cases hn : |n| ≤ c.R
  · have hn' := abs_le.1 hn
    let j : Fin (2 * c.R + 1) := ⟨(n + c.R).toNat, by omega⟩
    have hj : ((j : ℕ) : ℤ) = n + c.R := Int.toNat_of_nonneg (by omega)
    refine hALe (le_iSup _ j) ((hc.stepIffAdd X γ j).2 ⟨s, hs, fun i => ?_, ?_⟩)
    · split_ifs with hi
      · exact wMembership_4 (hs' i) ((comp i).symm.trans (valueEqZero_53 hz' (by tiles))) (by tiles)
      · simpa using hs' i
    · exact (comp j).symm.trans (stepIffInterIdentityEq hz' (by tiles))
  · rw [valueEqZero_53 hz' (B := {k | (-x) k = n}) fun k _ hk => hn (by rw [← show -x k = n from hk, abs_neg]; exact hx k)]
    exact Submodule.zero_mem _

theorem pullIdentity_4 {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : SaturatedFamily M) (Λ : Frobenius K) (s₀ : OnePoint K) {w : I → ℤ}
    (hw : ∀ k, 0 ≤ w k ∧ w k < Λ.q) {c : BinaryForms.TopIntSmulSubData M} (hc : F.InlCondition c fun k => Λ.q * x k + w k) :
    (X.pull Λ).subInProof_12 (toZeroMatrix s₀) c = F.grImpl (-x) (F.grImpl w (F.subInProof_91 x R (X.supportMemIdeal (toZeroMatrix (Λ.up 1 s₀)) _))) := by
  have det : ∀ s : OnePoint K, (toZeroMatrix s).det ≠ 0 := fun s => by rw [matrixEqOne_2]; exact one_ne_zero
  obtain ⟨r, hr⟩ : ∃ r, Λ.q = r + 1 := Nat.exists_eq_succ_of_ne_zero Λ.q_pos.ne'
  obtain ⟨d, hR, hd⟩ := F.idealBound_2 (f := fun k => Λ.q * x k + w k) (R := Λ.q * R + r) fun k => by
    have h₁ := abs_le.1 (hx k)
    have h₂ := hw k
    rw [hr] at h₂ ⊢
    push_cast at h₂ ⊢
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  rw [SaturatedFamily.submonoidEndIsomorphicEq (det s₀) _ d (det s₀) (one_smul K _).symm c 0 (by simpa using (hd.eq hc).1)
    (by simpa using (hd.eq hc).2)]
  refine RealValuedLattice.aEqB_3 (iSup_le fun j => uLeV fun y hy => ?_) ?_
  swap
  · rw [subSubBoundEq, subSubBoundEq, FiniteMassSubmoduleSystem.subCardEq ((X.pull Λ).subInProof_12 _ _), SaturatedFamily.swapIdentityEq (det s₀), (X.pullIdentity_2 Λ).1]
    exact idealBoundTBoundLe hx X (det _)
  obtain ⟨s, hs, hs', rfl⟩ := (hd.stepIffAdd _ _ j).1 hy
  obtain ⟨b₀, ρ, hρ, hj⟩ : ∃ b₀ ρ : ℕ, ρ < Λ.q ∧ (j : ℕ) = Λ.q * b₀ + ρ :=
    ⟨j / Λ.q, j % Λ.q, Nat.mod_lt _ Λ.q_pos, (Nat.div_add_mod _ _).symm⟩
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = r - ρ := ⟨_, rfl⟩
  have subMembership : ∀ b : ℕ, (d.R : ℤ) - (Λ.q * b + ρ : ℕ) = Λ.q * (R - b) + u := fun b => by rw [hR, hu]; push_cast; ring
  have lex : ∀ (a v : ℤ) k, u ≤ v → v ≤ u + 1 → (Λ.q * a + v ≤ Λ.q * x k + w k ↔ a < x k ∨ a = x k ∧ v ≤ w k) :=
    fun a v k h h' => addIff_18 (by omega) (by omega) (hw k).1 (hw k).2
  have top : {k | Λ.q * x k + w k = d.R - (j : ℕ)} = {k | x k = R - b₀ ∧ w k = u} := Set.ext fun k => by
    have h₁ := lex (R - b₀) u k le_rfl (by omega)
    have h₂ := lex (R - b₀) (u + 1) k (by omega) le_rfl
    simp only [Set.mem_ofPred_eq, hj, subMembership]
    omega
  rw [top]
  by_cases hb : b₀ < 2 * R + 1
  swap
  · rw [valueEqZero_53 (F.stepIff.2 (F.univEqW _)) (B := {k | x k = R - b₀ ∧ w k = u}) fun k _ hk => by
      have := abs_le.1 (hx k)
      have := hk.1
      omega]
    exact Submodule.zero_mem _
  have lt : ∀ b : Fin (2 * R + 1), Λ.q * b + ρ < 2 * d.R + 1 := fun b => by
    have := Nat.mul_le_mul_left Λ.q (Nat.le_of_lt_succ b.2)
    rw [hR]; nlinarith
  let ixImpl : Fin (2 * R + 1) → Fin (2 * d.R + 1) := fun b => ⟨_, lt b⟩
  have hf : ∀ b : Fin (2 * R + 1), s (ixImpl b) ∈ analyticAtIdentity (F.E {k | (R : ℤ) - (b : ℕ) < x k ∨
      (R : ℤ) - (b : ℕ) = x k ∧ u + (if (b : ℕ) < b₀ then 1 else 0) ≤ w k}) := fun b => by
    refine hALe (stepIffWIdentityLe fun k hk => (lex _ _ k (by split_ifs <;> omega) (by split_ifs <;> omega)).1 ?_) (hs' (ixImpl b))
    have e : (ixImpl b : ℕ) < j ↔ (b : ℕ) < b₀ := by
      rw [hj, add_lt_add_iff_right]; exact Nat.mul_lt_mul_left Λ.q_pos
    simpa only [Set.mem_ofPred_eq, e, ixImpl, subMembership, add_assoc] using hk
  rw [SaturatedFamily.pullEqFam] at hs
  have hJImpl := leDivIffMulLeMulCommMem X (det _) hρ (m := 2 * R + 1) (by rw [hR]; nlinarith) hs ixImpl fun _ => rfl
  have h₁ := iffInjIsLocalHom (f := w) (n := u)
    ((sumIff_5 (x := x)).2 ⟨_, hJImpl, fun b => hALe (stepIffWIdentityLe (by intro; tiles)) (hf b), rfl⟩)
    (Submodule.sum_mem _ fun b _ => stepIffInterIdentityMem (hf b) (by split_ifs <;> tiles))
  have h₂ := iffInjIsLocalHom (f := -x) (n := -(R - b₀)) h₁ (by
    rw [map_sum]
    exact Submodule.sum_mem _ fun b _ => by rw [interIdentity]; exact stepIffInterIdentityMem (hf b) (by split_ifs <;> tiles))
  rw [map_sum, map_sum, Finset.sum_eq_single ⟨b₀, hb⟩ (fun b _ hb' => ?_) (by simp), interIdentity, interIdentity] at h₂
  · rw [show j = ixImpl ⟨b₀, hb⟩ from Fin.ext hj]
    rwa [stepIffInterIdentityEq (F.stepIff.2 (F.univEqW _)) (B := _ ∩ _ ∩ _) (B' := {k | x k = R - b₀ ∧ w k = u})] at h₂
    tiles
  · have : (b : ℕ) ≠ b₀ := fun e => hb' (Fin.ext e)
    rw [interIdentity, interIdentity]
    exact valueEqZero_53 (hf b) (by tiles)
end SubalgebraEndIdemSupportIdentityData_3
end ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
