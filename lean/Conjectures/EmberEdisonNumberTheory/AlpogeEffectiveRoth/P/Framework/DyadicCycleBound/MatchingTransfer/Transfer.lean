module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.InlIdentityInlCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.ValElim
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.FibreNofun
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.MatchingTransfer.EncardBound

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

abbrev inlInProof_16 (x : ℕ) := (Bool × Bool) ⊕ Fin (4 * x + 6)
def traceLePow_2 {J R T W : Type} [Fintype J] (y : (J × ((Bool × Bool) ⊕ R)) × ((Bool ⊕ T) ⊕ W) → F) (c : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, c)), .inl (.inl true)) = 1 ∧ y ((p.1, .inl (p.2, c)), .inl (.inl false)) = 1}

def FlipClosedCondition (D i : ℕ) (p : AddMonoidAlgebraData) (x x' w s q C : ℕ) : Prop := ∀ (J submoduleSubmonoidEnd : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card submoduleSubmonoidEnd ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ IsOpenIsConnectedCondition : ((J × (Bool ⊕ submoduleSubmonoidEnd) ⊕ J × addSubgroupInProof x' w) ⊕ (J × inlInProof_16 x) × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F) → submoduleInProof_3,
  submoduleInProof_14 (C * N * (s + w)) IsOpenIsConnectedCondition ∧ (∀ z, CoeffSupportCondition i (i + 1) (IsOpenIsConnectedCondition z) ∧ idealEqLog D (IsOpenIsConnectedCondition z) ≤ 2 ^ (C * N * (s + w))) ∧
  ∀ c : J × (Bool ⊕ submoduleSubmonoidEnd) → F, rangeRenaming (fun j k => c (j, k)) →
    FilterExpCondition_2 D i p (2 * N) (N * (x * w)) (fun z : J × addSubgroupInProof x' w → F => adjoinEqTop (∀ a b, InlInrCondition (fun j k => c (j, k)) a b →
      ∀ k, z (a, k) = z (b, k))) (fun z y => IsOpenIsConnectedCondition (Sum.elim (Sum.elim c z) y) * PrImpl y) (fun _ y => traceLePow_2 y) ∧
    (∀ z y, IsOpenIsConnectedCondition (Sum.elim (Sum.elim c z) y) * PrImpl y ≠ 0 →
      ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * traceLePow_2 y b) ∧
    (∃ ρ : J × Bool × Bool → F, ∀ z y, IsOpenIsConnectedCondition (Sum.elim (Sum.elim c z) y) * PrImpl y ≠ 0 →
      ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r) ∧
    ∀ α : J × inlInProof_16 x → F, CutOutInWeightImpl (fun r : J × addSubgroupInProof x' w => decide (c (r.1, .inl false) = 1))
      (wt (fun j => c (j, .inl true)) * (x' * w / 2 + 2 * w) + N * w / q - wt α * w / 4 +
        (x + 1) * w * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, adjoinEqTop (∀ j, y (j, .inl (.inl true)) = α j) * (IsOpenIsConnectedCondition (Sum.elim (Sum.elim c z) y) * PrImpl y)

private def mapDomainInProof_4 (R : Type) : HeightTransferImpl.submoduleInProof_25 (Bool ⊕ R) ≃ (Bool × Bool) ⊕ HeightTransferImpl.submoduleInProof_25 R where
  toFun
    | .inl b => .inr (.inl b)
    | .inr (s, none) => .inr (.inr (s, none))
    | .inr (s, some (.inl b)) => .inl (s, b)
    | .inr (s, some (.inr r)) => .inr (.inr (s, some r))
  invFun
    | .inl (s, b) => .inr (s, some (.inl b))
    | .inr (.inl b) => .inl b
    | .inr (.inr (s, o)) => .inr (s, o.map .inr)
  left_inv := by rintro (b | ⟨s, _ | b | r⟩) <;> rfl
  right_inv := by rintro (⟨s, b⟩ | b | ⟨s, _ | r⟩) <;> rfl

private lemma heightTransfer_5 {submoduleSubmonoidEnd : Type} [Fintype submoduleSubmonoidEnd] {x k τ C w : ℕ} (h1 : card submoduleSubmonoidEnd ≤ τ) (h2 : 2 * k ≤ τ)
    (h3 : 100 * (x + 1) ≤ C) (h4 : C + 99 * τ ≤ w) :
    Nonempty (HeightTransferImpl.MatrixSubmoduleSrcData submoduleSubmonoidEnd (Fin (2 * x + 1)) (Fin (4 * x + 6)) (Fin (τ + C)) k (τ + 1) (k + 1) w) := by
  have emb := fun (A B : Type) [Fintype A] [Fintype B] (h : card A ≤ card B) =>
    (Function.Embedding.nonempty_of_card_le h).some
  exact ⟨emb _ _ (by simp; omega), emb _ _ (by simp; omega), emb _ _ (by simp; omega), emb _ _ (by simp; omega),
    emb _ _ (by simp; omega),
    (mapDomainInProof_4 _).trans ((Equiv.refl _).sumCongr (Fintype.equivFinOfCardEq (by simp; omega))),
    emb _ _ (by simp; omega), fun _ _ => rfl⟩

private lemma cardBound_144 {L : Type} [Fintype L] {x k τ a C w s : ℕ} (hL : card L ≤ x * w) (h2 : 2 * k ≤ τ) (a1 : 1 ≤ a)
    (hC : C = 10 ^ 5 * (x + 1) * a) (w1Impl : C + 99 * τ ≤ w) :
    card (inlInProof_16 x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) + 50 * a * (k + 1 + card (HeightTransferImpl.submoduleInProof_23 (τ + 1 + 1) L) + 1) +
      1000 * (s + card (HeightTransferImpl.submoduleInProof_25 (Bool ⊕ Fin (2 * x + 1)) × HeightTransferImpl.BtImpl (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) +
        card (HeightTransferImpl.submoduleInProof_66 (Bool ⊕ Fin (2 * x + 1)) k w L) + 1) ≤ C * (s + w) ∧
    card (HeightTransferImpl.submoduleInProof_66 (Bool ⊕ Fin (2 * x + 1)) k w L) + 4 * s ≤ C * (s + w) := by
  have C1 : 10 ^ 5 * (x + 1) ≤ C := hC ▸ Nat.le_mul_of_pos_right _ a1
  have b1Impl : card (HeightTransferImpl.submoduleInProof_66 (Bool ⊕ Fin (2 * x + 1)) k w L) ≤ 20 * ((x + 1) * w) := by
    have := Nat.mul_le_mul_left x (by omega : 1 ≤ w)
    simp; ring_nf; omega
  have b2Impl : card (inlInProof_16 x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) ≤ 10 * (x + 1) * (3 * w) := by
    rw [Fintype.card_prod]; gcongr <;> simp <;> omega
  have b3Impl : card (HeightTransferImpl.submoduleInProof_25 (Bool ⊕ Fin (2 * x + 1)) × HeightTransferImpl.BtImpl (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) ≤
      10 * (x + 1) * (3 * w) := by
    rw [Fintype.card_prod]; gcongr <;> simp <;> omega
  have b4Impl : k + 1 + card (HeightTransferImpl.submoduleInProof_23 (τ + 1 + 1) L) + 1 ≤ 2 * ((x + 1) * w) := by
    simp; ring_nf; omega
  have pointSubmoduleLePow : 1 ≤ (x + 1) * w := Nat.mul_pos x.succ_pos (by omega)
  have phiInProof := Nat.mul_le_mul_left (50 * a) b4Impl
  have phiInProof_2 := Nat.mul_le_mul_right ((x + 1) * w) a1
  have aclInProof := Nat.mul_le_mul_right s (by omega : 1000 ≤ C)
  have reindexFromBlocks : C * w = 10 ^ 5 * (a * ((x + 1) * w)) := by rw [hC]; ring
  rw [mul_add C, reindexFromBlocks]
  constructor <;> linarith

private lemma addBound_20 {U n f N x x' w q : ℕ} (hq : 0 < q) (hx : x' ≤ x) (h1 : 2 * U ≤ n + 2 * f)
    (h2 : q * (x + 3) * f ≤ N) : (U * (x' * w + 3 * w) : ℝ) ≤ n * (x' * w / 2 + 2 * w) + N * w / q := by
  rify at h1 h2 hx
  have a : (f * ((x + 3) * w) : ℝ) ≤ N * w / q := by
    rw [le_div_iff₀ (by positivity)]; linarith [mul_le_mul_of_nonneg_right h2 w.cast_nonneg]
  have b := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ x' * w + 3 * w)
  have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx w.cast_nonneg) f.cast_nonneg
  linarith [(by positivity : (0 : ℝ) ≤ n * w)]

theorem transfer (x q : ℕ) (hq : 0 < q) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : AddMonoidAlgebraData) (x' w s : ℕ), x' ≤ x →
    AddSubgroupSubmoduleCondition D i p x x' w s → FlipClosedCondition D i p x x' w s q C := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = q * (x + 3) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * Q * Q := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ HeightTransferImpl.heightTransfer M := ⟨_, rfl⟩
  have a1 : 1 ≤ a := ha ▸ Nat.one_le_two_pow
  obtain ⟨C, hC⟩ : ∃ C, C = 10 ^ 5 * (x + 1) * a := ⟨_, rfl⟩
  refine ⟨C, fun V D i p x' w s hx ⟨A, A1, A2, BallEncardCondition, BallSigCondition, BallDifferentiableOnCondition⟩ J submoduleSubmonoidEnd _ _ N k τ h1 h2 h3 h4 h5 => ?_⟩
  have C1 : 10 ^ 5 * (x + 1) ≤ C := hC ▸ Nat.le_mul_of_pos_right _ a1
  have w1Impl : C + 99 * τ ≤ w := by nlinarith
  have hk := h1.trans h2
  have hn : card J < 2 ^ (k + 1) := by have := Nat.two_pow_pos k; omega
  have hL : card (addSubgroupInProof x' w) ≤ x * w := by simpa using Nat.mul_le_mul_right w hx
  obtain ⟨E⟩ := heightTransfer_5 (x := x) h3 h4 (by omega) w1Impl
  obtain ⟨g₀, hg₀⟩ := hM ▸ cardLtMul (J := J) Q
  let g : ℕ → Equiv.Perm J := fun r => if h : r < M then g₀ ⟨r, h⟩ else 1
  have hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < M, ∃ a ∈ A, g r a ∈ B := fun A B hA hB =>
    let ⟨r, hr⟩ := hg₀ A B hA hB
    ⟨r, r.2, by simpa [g] using hr⟩
  have host : HeightTransferImpl.SubmoduleMaskElimMaskData D i p ((x + 1) * w) A := ⟨fun b a θ y h => (BallEncardCondition b a θ y h).1, fun b a θ y h => (BallEncardCondition b a θ y h).2,
    BallSigCondition, fun a => (BallDifferentiableOnCondition a).mono (le_of_eq (by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring))⟩
  have size : ∀ m, m ≤ C * (s + w) → card J * m ≤ C * N * (s + w) := fun m hm =>
    (Nat.mul_le_mul h1 hm).trans_eq (by ring)
  obtain ⟨s1, s2⟩ := cardBound_144 (s := s) hL h4 a1 hC w1Impl
  refine ⟨E.IsOpenIsConnectedCondition g M A, submoduleInProof_27 (HeightTransferImpl.submoduleCard_11 E g M A1 hk hn) (size _ (ha ▸ s1)), fun z =>
    (HeightTransferImpl.addLeCard_8 E g M A2 z).imp_right fun h => h.trans (pow_le_pow_right₀ one_le_two (size _ s2)), fun c hvImpl => ?_⟩
  obtain ⟨μ, hμ⟩ := HeightTransferImpl.existsGrind hvImpl
  refine ⟨(HeightTransferImpl.elimIdentity_34 E g M hk hn host hμ).mono (by omega) (Nat.mul_le_mul h1 hL), HeightTransferImpl.inlLeEncardBound E g M hk hn host hμ,
    HeightTransferImpl.elimNeInl E g M hk hn host hμ, fun α => (HeightTransferImpl.cutOutInWeightGtInl_2 E g M hk hn host hμ (by positivity) α).mono ?_⟩
  have := addBound_20 hq hx (hμ.comapIdentityLeInl (g := g) (D := M) E.e₄ E.e₅ (HeightTransferImpl.finrankIdentity_2 g M c (k + 1))) (w := w)
    (hQ ▸ (hμ.mvPolynomialLeFinrank hg).trans h1)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  linarith

end
end ArithmeticProofFramework.DyadicCycleBound
