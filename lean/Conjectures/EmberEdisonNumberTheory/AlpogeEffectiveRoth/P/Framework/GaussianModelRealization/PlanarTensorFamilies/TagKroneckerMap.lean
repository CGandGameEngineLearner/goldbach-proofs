module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ComapSubmodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodulesGt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProdConstOneEmpty
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.AddIdentity

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

variable {A B ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (F : Flat)

private theorem expBound_244 {x R c G : ℝ} (hx : 0 ≤ x) (hR : 0 ≤ R) (hc : 0 ≤ c) (hG : 0 < G) :
    x * Real.exp (Real.pi * R * c / G) ≤ x * Real.exp (7 * R * c / G) := by
  have : Real.pi ≤ 7 := Real.pi_le_four.trans (by norm_num)
  gcongr

theorem adjoinIdentityMatrix {s R G : ℝ} (hG : 0 < G) (b : κ → mvPolynomialMatrix A) (a : ι → mvPolynomialMatrix A) (m : Matrix κ ι ℚ) (b' : κ' → mvPolynomialMatrix B)
    (a' : ι' → mvPolynomialMatrix B) (m' : Matrix κ' ι' ℚ) (hR : 0 ≤ R) (hb : ∀ k, (b k).idealMembership ≤ R) (ha : ∀ i, (a i).idealMembership ≤ R)
    (hb' : ∀ k, (b' k).idealMembership ≤ R) (ha' : ∀ i, (a' i).idealMembership ≤ R) [Nonempty A] [Nonempty B] :
    let P := (adjoinIdentity s (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m')).ex F G
    let Q := (adjoinIdentity s b a m).ex F G * (adjoinIdentity s b' a' m').ex F G
    Q ≤ P ∧ P ≤ Q * Real.exp (7 * R *
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) :=
  ⟨ProdConstOnePropextTheory.adjoinIdentityBound F b a m b' a' m' hG, (ProdConstOnePropextTheory.adjoinIdentityBound_4 F b a m b' a' m' hG hR
    (fun k l => ((b k).normBoundInProof_6 l).trans (hb k)) (fun i l => ((a i).normBoundInProof_6 l).trans (ha i))
    (fun k l => ((b' k).normBoundInProof_6 l).trans (hb' k)) fun i l => ((a' i).normBoundInProof_6 l).trans (ha' i)).trans
    (expBound_244 (mul_nonneg (kroneckerMapTraceEnd.valueNonneg_16 ..) (kroneckerMapTraceEnd.valueNonneg_16 ..)) hR
      (add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)) hG)⟩

theorem mulIdentity_69 (s G : ℝ) (t u : mvPolynomialMatrix A) (t' u' : mvPolynomialMatrix B) :
    (evalEqZero s (t.mul t') (u.mul u')).ex F G = (evalEqZero s t u).ex F G * (evalEqZero s t' u').ex F G :=
  ProdConstOnePropextTheory.mulIdentity_69 F s G t u t' u'
theorem adjoinIdentityEqExp_4 (s G c d : ℝ) (b : κ → mvPolynomialMatrix A) (a : ι → mvPolynomialMatrix A) (m : Matrix κ ι ℚ) :
    (adjoinIdentity s (fun k => (b k).up d) (fun i => (a i).up c) m).ex F G =
      Real.exp ((c + d) / G) * (adjoinIdentity s b a m).ex F G := add_comm d c ▸ adjoinIdentityEqExp F b a m d c
theorem productSubmodulesEqProd {P : Type} [Fintype P] [DecidableEq P] {A : P → Type} [∀ p, Fintype (A p)] (s G : ℝ)
    (t u : ∀ p, mvPolynomialMatrix (A p)) :
    (evalEqZero s (mvPolynomialMatrix.productSubmodules t) (mvPolynomialMatrix.productSubmodules u)).ex F G = ∏ p, (evalEqZero s (t p) (u p)).ex F G := ProdConstOnePropextTheory.productSubmodulesEqProd F s G t u
theorem productSubmodulesGt {P : Type} [Fintype P] [DecidableEq P] (s : ℝ) {G : ℝ} (hG : 0 < G) (t : mvPolynomialMatrix A)
    (a : ι → mvPolynomialMatrix A) : (adjoinIdentity s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (adjoinIdentity s (fun _ : Unit => mvPolynomialMatrix.productSubmodules fun _ : P => t) (fun f : P → ι => mvPolynomialMatrix.productSubmodules fun p => a (f p))
        fun _ _ => 1).ex F G := ProdConstOnePropextTheory.productSubmodulesGt F hG t a
theorem zXConditionShift (s s' : ℝ) (t u : mvPolynomialMatrix A) :
    (evalEqZero (s + s') t u).ZXCondition ((evalEqZero s (mvPolynomialMatrix.subInProof_9 A) u).mul ((evalEqZero s' t (mvPolynomialMatrix.subInProof_9 A)).shift !₂[0, s])) :=
  ProdConstOnePropextTheory.zXConditionShift s s' t u

theorem zXConditionShift_2 (s : ℝ) (τ u : mvPolynomialMatrix A) : (evalEqZero s τ u).ZXCondition ((evalEqZero s (mvPolynomialMatrix.subInProof_9 A) u).mul
    ((evalEqZero 0 τ (mvPolynomialMatrix.subInProof_9 A)).shift !₂[0, s])) := by
  simpa only [add_zero] using zXConditionShift s 0 τ u

variable {S C R C' R' : Type} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)] {𝒰 : Filter S} [𝒰.NeBot]
  {s : ℝ} {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {t : R → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {u' : C' → ∀ σ, mvPolynomialMatrix (ℬ σ)} {t' : R' → ∀ σ, mvPolynomialMatrix (ℬ σ)}

theorem TagMatrixCondition_3.mul (hs : 0 < s) {r : CardMonoCondition C R} {r' : CardMonoCondition C' R'} {r₂ : CardMonoCondition (C × C') (R × R')} (h : TagMatrixCondition_3 F 𝒰 s u t r)
    (h' : TagMatrixCondition_3 F 𝒰 s u' t' r')
    (h₂ : TagMatrixCondition_3 F 𝒰 s (fun c σ => (u c.1 σ).mul (u' c.2 σ)) (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂)
    (hu : TendstoIdealMembershipCondition 𝒰 u) (ht : TendstoIdealMembershipCondition 𝒰 t) (hu' : TendstoIdealMembershipCondition 𝒰 u') (ht' : TendstoIdealMembershipCondition 𝒰 t')
    (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ) ∧ Nonempty (ℬ σ))
    (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ) :
    r₂.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = r.N b a m * r'.N b' a' m' := by
  obtain ⟨ρ, hρ, h0, ha, hb⟩ := RpowSumBoolTheory.tendstoBound_14 hu ht (fun i => (a i).c) fun k => (b k).c
  obtain ⟨ρ', hLamBound_4, h0Impl, ha', hb'⟩ := RpowSumBoolTheory.tendstoBound_14 hu' ht' (fun i => (a' i).c) fun k => (b' k).c
  have hP := h₂ (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
    (Matrix.kroneckerMap (· * ·) m m')
  simp only [Tag.mul, mul_add, neg_add, ← TagTransposeTransposeTheory.addIdentity_230] at hP
  have hQ := (h b a m).mul (h' b' a' m')
  refine NNReal.coe_injective (le_antisymm ?_ ?_)
  · refine le_of_tendsto_of_tendsto hP (RpowSumBoolTheory.tendstoGtExp (s := s) hQ (by simpa using hρ.add hLamBound_4)
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ')))) ?_
    filter_upwards [hA] with σ ⟨_, _⟩
    exact ProdConstOnePropextTheory.adjoinIdentityBound_4 F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m (fun k => (t' (b' k).c σ).up (-(s * (b' k).h)))
      (fun i => (u' (a' i).c σ).up (s * (a' i).h)) m' hs (add_nonneg (h0 σ) (h0Impl σ))
      (fun k l => (hb σ k l).trans (le_add_of_nonneg_right (h0Impl σ)))
      (fun i l => (ha σ i l).trans (le_add_of_nonneg_right (h0Impl σ)))
      (fun k l => (hb' σ k l).trans (le_add_of_nonneg_left (h0 σ)))
      fun i l => (ha' σ i l).trans (le_add_of_nonneg_left (h0 σ))
  · refine le_of_tendsto_of_tendsto hQ hP ?_
    filter_upwards [hA] with σ ⟨_, _⟩
    exact ProdConstOnePropextTheory.adjoinIdentityBound F _ _ m _ _ m' hs

private theorem TagMatrixCondition_3.elimNNReal (hs : 0 < s) {r : CardMonoCondition C R} (h : TagMatrixCondition_3 F 𝒰 s u t r) {τ t₀ : R} {ρ : S → ℝ}
    (hρ : Tendsto ρ 𝒰 (𝓝 0)) (h0 : ∀ σ, 0 ≤ ρ σ) (hY : ∀ᶠ σ in 𝒰, ∃ Y : kroneckerMapTraceEnd, Y.T ≠ 0 ∧ Y.zMod_7 F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ ρ σ) ∧ (t τ σ).ZXCondition (ProdConstOnePropextTheory.comapSubmodule_3 (t t₀ σ) Y)) : r.TagMatrixCondition_2 τ t₀ := by
  intro ι κ _ _ b a m c
  have e (k : R) (σ) : (fun o : Option κ => (t (o.elim ⟨k, c⟩ b).c σ).up (-(s * (o.elim ⟨k, c⟩ b).h))) =
      fun o => o.elim ((t k σ).up (-(s * c))) fun k => (t (b k).c σ).up (-(s * (b k).h)) :=
    funext fun o => by cases o <;> rfl
  refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto (h _ a m)
    (RpowSumBoolTheory.tendstoGtExp (s := s) (h _ a m) hρ (Real.log 2)) ?_)
  filter_upwards [hY] with σ ⟨Y, hY, hvImpl, hq, hi⟩
  rw [e, e]
  refine (ProdConstOnePropextTheory.adjoinIdentityBound_5 F hi hY (h0 σ) hq hs ..).trans (mul_le_mul_of_nonneg_right
    ((matrixComapSubmodule ?_ (fun _ => mvPolynomialMatrix.ZXCondition.reflImpl _) m).sumLeCard F hs) (Real.exp_pos _).le)
  rintro (_ | k)
  exacts [(mvPolynomialMatrix.ZXCondition.reflImpl _).up (add_le_of_nonpos_right hvImpl), mvPolynomialMatrix.ZXCondition.reflImpl _]

omit [𝒰.NeBot] in
private theorem zModDistinct_4 {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (mvPolynomialMatrix.subInProof_9 _).ZXCondition (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).mvPolynomialInProof_4 F ≤ 0) : ∀ᶠ σ in 𝒰, ∃ Y : kroneckerMapTraceEnd, Y.T ≠ 0 ∧ Y.zMod_7 F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ (t τ σ).idealMembership) ∧ (t τ σ).ZXCondition (ProdConstOnePropextTheory.comapSubmodule_3 (t t₀ σ) Y) := by
  filter_upwards [h₀, hg] with σ h₀ hg
  obtain ⟨Y, hY, hvImpl, hq, h⟩ := ProdConstOnePropextTheory.pderivEqAeval F (t τ σ) (t τ σ).valueNonneg_30 (t τ σ).normBoundInProof_6
  exact ⟨Y, hY, hvImpl.trans_le hg, hq, h.trans (ProdConstOnePropextTheory.comapSubmoduleZXCondition_2 h₀ Y)⟩

theorem TagMatrixCondition_3.inrExtendCond (hs : 0 < s) {r : CardMonoCondition C R} (h : TagMatrixCondition_3 F 𝒰 s u t r) (ht : TendstoIdealMembershipCondition 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (mvPolynomialMatrix.subInProof_9 _).ZXCondition (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t τ σ).mvPolynomialInProof_4 F ≤ 0) : r.TagMatrixCondition_2 τ t₀ :=
  h.elimNNReal F hs (ht τ) (fun σ => (t τ σ).valueNonneg_30) (zModDistinct_4 F h₀ hg)

theorem TagMatrixCondition_3.extendCondAevalIff_2 (hs : 0 < s) {lamSubmodule : C → ∀ σ, mvPolynomialMatrix (𝒜 σ × ℬ σ)} {r₂ : CardMonoCondition C (R × R')}
    (h : TagMatrixCondition_3 F 𝒰 s lamSubmodule (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : TendstoIdealMembershipCondition 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (mvPolynomialMatrix.subInProof_9 _).ZXCondition (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t τ σ).mvPolynomialInProof_4 F ≤ 0) (k : R') :
    r₂.TagMatrixCondition_2 (τ, k) (t₀, k) :=
  h.elimNNReal F hs (ht τ) (fun σ => (t τ σ).valueNonneg_30) ((zModDistinct_4 F h₀ hg).mono
    fun _ ⟨Y, hY, hvImpl, hq, hi⟩ => ⟨Y, hY, hvImpl, hq, (hi.mul (mvPolynomialMatrix.ZXCondition.reflImpl _)).trans (ProdConstOnePropextTheory.comapSubmoduleZXCondition ..)⟩)
theorem TagMatrixCondition_3.extendCondAevalIff_3 (hs : 0 < s) {lamSubmodule : C → ∀ σ, mvPolynomialMatrix (𝒜 σ × ℬ σ)} {r₂ : CardMonoCondition C (R × R')}
    (h : TagMatrixCondition_3 F 𝒰 s lamSubmodule (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : TendstoIdealMembershipCondition 𝒰 t') {τ t₀ : R'}
    (h₀ : ∀ᶠ σ in 𝒰, (mvPolynomialMatrix.subInProof_9 _).ZXCondition (t' t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t' τ σ).mvPolynomialInProof_4 F ≤ 0) (k : R) :
    r₂.TagMatrixCondition_2 (k, τ) (k, t₀) :=
  h.elimNNReal F hs (ht τ) (fun σ => (t' τ σ).valueNonneg_30) ((zModDistinct_4 F h₀ hg).mono
    fun _ ⟨Y, hY, hvImpl, hq, hi⟩ => ⟨Y, hY, hvImpl, hq, ((mvPolynomialMatrix.ZXCondition.reflImpl _).mul hi).trans (ProdConstOnePropextTheory.comapSubmoduleZXCondition_3 ..)⟩)

theorem PreorderMatrixColTagData.TagMatrixCondition_2.tagTranspose {r : CardMonoCondition C R} {u u₀ : C} (h : r.matrixGeneralLinearGroup.TagMatrixCondition_2 u u₀) : r.TagMatrixCondition u u₀ := by
  intro ι κ _ _ b a m c
  simpa only [TagTransposeTransposeTheory.matrixTransposeTransposeEq] using TagTransposeTransposeTheory.tagTranspose_2 h b a m c

end ArithmeticProofFramework.FlatRealization
