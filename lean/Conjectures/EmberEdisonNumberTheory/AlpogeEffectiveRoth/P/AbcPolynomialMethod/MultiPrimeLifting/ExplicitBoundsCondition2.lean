import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.SubringMembershipScale
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.ScaleSubringMembershipCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AllDegreesAbcConstants.NumberFieldNonneg

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction

def PrimeNeZeroCondition_82 : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ →
  ∀ (a : σ × Fin n → ℝ≥0), SubMembershipCondition (fun j => a (α, j)) (fun j => a (γ, j)) →
  ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (η : ℝ) (Λ : Finset ℝ)
    (𝒥 : ResidueGeometry.ExpSymSubmoduleValuationSubringData W n η Λ) (l : ℝ),
  𝒥.SubmoduleZModCondition_2 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ ResidueGeometry.hiEnd η x ≤ l) → 2 * k + 8 ≤ p →
  ArithmeticCondition_5 (tendstoGtElimDistinct 𝒥) (∑ x ∈ Λ, ResidueGeometry.lo η x ^ 2 * ResidueGeometry.windowMass η) α γ a k
    (η * (n * ∑ x ∈ Λ, ResidueGeometry.lo η x ^ 2 * ResidueGeometry.windowMass η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def PrimesScaleCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : RootAckScaleLargeScaleData d n),
  (∀ P ∈ primesInProof_5 W.scale, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ → SubMembershipCondition (fun j => a (α, j)) (fun j => a (γ, j)) →
    2 * k + 8 ≤ ⌈W.scale ^ 10⌉₊ →
    ArithmeticCondition_5 (W.matrixNeZero P) (zilberPinkHeightsIdentity W.scale W.subringMembershipScale_3) α γ a k (W.subringMembershipScale_2 k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.scale → 0 ≤ s → s ≤ W.scale →
    0 ≤ W.subringMembershipScale_2 k s ∧
      W.subringMembershipScale_2 k s ≤ n * ((leCeilPrimes W.naturalInProof_14 W.scale : ℕ) : ℝ) ^ 2 / (2 * W.logScale_3 ^ 2)

def ExplicitBoundsCondition_37 : Prop := PrimeNeZeroCondition_82 → PrimesScaleCondition

theorem partsDep_2 : PrimeNeZeroCondition_82 := by
  intro n σ _ _ α γ hNeInProof a ha k p _ _ W η Λ 𝒥 l hK hη existsCongr hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, hENNRealGt, parts⟩ := CombToNNRealTheory.cardBoundIdentity_3 hNeInProof ha
  have dep : ∀ (l : Λ) m, subMembership (fun j => CombToNNRealTheory.cardBound η Λ a (α, l, j)) (m + 1) ≤
      subMembership (fun j => CombToNNRealTheory.cardBound η Λ a (γ, l, j)) m := fun l m => by
    rw [CombToNNRealTheory.subMembershipIdentity_5, CombToNNRealTheory.subMembershipIdentity_5]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, tendstoGtElimDistinct 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (CombToNNRealTheory.aevalNeIdeal E α γ (zMod_32 (N v))) (CombToNNRealTheory.cardBound η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := CombToNNRealTheory.zModIdentity_34 (N v)
    simpa only [one_mul, CombToNNRealTheory.expEqPolynomialIdentity] using CombToNNRealTheory.combIdentity_3 hE hNeInProof 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := CombToNNRealTheory.exists_liftImpl hs
  simp only [label]
  rw [CombToNNRealTheory.expEqPolynomialIdentity, CombToNNRealTheory.expEqPolynomialIdentity, CombToNNRealTheory.combIdentity_3 hE hNeInProof 𝒥 hβ hχ dep,
    CombToNNRealTheory.combIdentity_4 𝒥 hE, hENNRealGt,
    CombToNNRealTheory.evalIdentityEqUniv hN fun t => 𝒥.comb (CombToNNRealTheory.aevalNeIdeal E α γ t) (CombToNNRealTheory.cardBound η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := CombToNNRealTheory.sumEqCard 𝒥 hE hNeInProof hK hη existsCongr hl (b := CombToNNRealTheory.cardBound η Λ b)
    (fun l m => by simp only [CombToNNRealTheory.completionIdentity, CombToNNRealTheory.subMembershipIdentity_5, hb, sub_self]) hc (parts η Λ)
    (card.symm ▸ hp) s
  have size := (CombToNNRealTheory.sumBound_29 (Finset.univ.map ⟨_, hN⟩) _ s).trans
    (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
      CombToNNRealTheory.combLeCard 𝒥 (CombToNNRealTheory.zModInfty hE hNeInProof t) hη existsCongr hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, ResidueGeometry.lo η x ^ 2 * ResidueGeometry.windowMass η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (CombToNNRealTheory.valueNonneg_31 hη existsCongr)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := CombToNNRealTheory.numberFieldNonneg (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (CombToNNRealTheory.cardNonneg hη existsCongr hl) (size.trans_eq (nsmul_eq_mul _ _))
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

private theorem powBoundInProof_425 {J : ℝ} {P : Nat.Primes} (hP : P ∈ primesInProof_5 J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  unfold primesInProof_5 at hP
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_subtype.mp hP)).1
  exact ⟨h₁, Nat.ceil_le.mp h₁, (Nat.le_floor_iff (by positivity)).mp h₂⟩

private theorem lamNonneg_12 {n k t J lam zilberPinkHeightsIdentity m s P : ℝ} (hn : 0 ≤ n) (hnt : n ≤ t)
    (ht : 20 ≤ t) (htJ : t ^ 7 ≤ J) (realInProof_51 : 0 ≤ zilberPinkHeightsIdentity) (hLamBound_10 : zilberPinkHeightsIdentity ≤ 2 / 5 * lam ^ 2) (hm : 0 ≤ m)
    (hm' : m ≤ 2 * t ^ 2) (hk : 0 ≤ k) (hk' : k ≤ J) (hs : 0 ≤ s) (hs' : s ≤ J)
    (hP : J ^ 10 ≤ P) :
    0 ≤ t⁻¹ ^ 2 * (n * zilberPinkHeightsIdentity) + 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ∧
      t⁻¹ ^ 2 * (n * zilberPinkHeightsIdentity) + 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ≤
        n * lam ^ 2 / (2 * t ^ 2) := by
  have ht₀ : 0 < t := by linarith
  have hJImpl : 20 ≤ J := ht.trans ((le_self_pow₀ (by linarith) (by norm_num)).trans htJ)
  have hP₀ : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hQ : 2 * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * (10 * t ^ 2) ≤ P :=
    calc _ ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) := by
          gcongr
          · nlinarith [mul_le_mul hnt hs' hs ht₀.le]
          · nlinarith
      _ = 540 * t ^ 7 * J ^ 2 := by ring
      _ ≤ 540 * J * J ^ 2 := by gcongr
      _ = 540 * J ^ 3 := by ring
      _ ≤ J ^ 7 * J ^ 3 := by
          gcongr
          calc (540 : ℝ) ≤ 20 ^ 7 := by norm_num
            _ ≤ J ^ 7 := by gcongr
      _ = J ^ 10 := by ring
      _ ≤ P := hP
  have h₁ : t⁻¹ ^ 2 * (n * zilberPinkHeightsIdentity) ≤ n * (2 / 5 * lam ^ 2) / t ^ 2 := by
    rw [inv_pow, ← div_eq_inv_mul]
    gcongr
  have h₂ : 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ≤
      n * lam ^ 2 * (1 / (10 * t ^ 2)) := by
    rw [div_le_iff₀ hP₀, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ n * lam ^ 2)]
  have h₃ : n * (2 / 5 * lam ^ 2) / t ^ 2 + n * lam ^ 2 * (1 / (10 * t ^ 2)) =
      n * lam ^ 2 / (2 * t ^ 2) := by
    field_simp
    ring
  exact ⟨by positivity, by linarith⟩

theorem logValueNonneg : ExplicitBoundsCondition_37 := by
  intro evalEvalInProof_14 A d n W
  have hT := W.logInProof_11
  have hη := valueNonneg_19 hT.largeImpl
  obtain ⟨𝒥, measurableSetInProof_35, -⟩ := hT.matrixNeZero
  have hl : ∀ x ∈ W.subringMembershipScale_3, 0 < x ∧
      ResidueGeometry.hiEnd (subringMembership W.scale) x ≤ ((leCeilPrimes W.naturalInProof_14 W.scale : ℕ) : ℝ) :=
    fun x hx => ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans logBound_17⟩
  refine ⟨fun P hP σ _ _ α γ a k hNeInProof ha hk => ?_, fun k s hk hs₀ hs => ?_⟩
  · obtain ⟨hc, h₁, h₂⟩ := powBoundInProof_425 hP
    obtain ⟨hK, hζ⟩ := measurableSetInProof_35 P h₁ h₂
    have key := evalEvalInProof_14 hNeInProof a ha k P (A.res P) (subringMembership W.scale) W.subringMembershipScale_3 (𝒥 P h₁ h₂) _ hK hη.1 hη.2
      hl (hk.trans hc)
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    unfold RootAckScaleLargeScaleData.subringMembershipScale_2
    refine (key E N β χ s hE hN hβ hs).trans' (sub_le_sub_left (add_le_add le_rfl ?_) _)
    have hpos : (0 : ℝ) < ⌈W.scale ^ 10⌉₊ := by exact_mod_cast (by omega : 0 < ⌈W.scale ^ 10⌉₊)
    exact div_le_div_of_nonneg_left (by positivity) hpos (by exact_mod_cast hc)
  · have hn : 11 * (n : ℝ) + 20 ≤ W.logScale_3 := W.largeImpl.hPowBound_14.2.1
    have htJ : W.logScale_3 ^ 7 ≤ W.scale :=
      (pow_le_pow_right₀ (by linarith) (by omega)).trans W.largeImpl.hPowLeJ_3
    obtain ⟨hκ, hEvalIdentity_35, -, hX⟩ := logScaleLarge W
    exact lamNonneg_12 (t := W.logScale_3) (by positivity) (by linarith) (by linarith) htJ
      ((by positivity : (0 : ℝ) ≤ _ / 3).trans hκ) (hEvalIdentity_35.trans hX) (by positivity) hT.card
      (by positivity) hk hs₀ hs (Nat.le_ceil _)

end ExplicitBounds
