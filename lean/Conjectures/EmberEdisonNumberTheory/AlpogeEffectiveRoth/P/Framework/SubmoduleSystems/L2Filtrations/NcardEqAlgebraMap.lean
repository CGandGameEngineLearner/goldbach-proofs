module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.OnePointPartialOrder
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace CofiniteLatticeTheory
open RealValuedLattice
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

theorem pullIdentity_14 (𝔟 : SaturatedFamily M) (f : ℕ) : (𝔟.pull Λ).at Λ (f + 1) = 𝔟.at Λ f := funext fun s => by
  rw [SaturatedFamily.at, SaturatedFamily.at, SaturatedFamily.pullIdentity_3 _ _ _ (valueNeZero_4 _), ← Frobenius.supportMonomialEq_2, Frobenius.addIdentity_84]

theorem existsReflStep {x : OnePoint K → M.Sub Unit} {f g : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ} (h : CondSuccCondition Λ x f 𝔟 ε)
    (hfg : f ≤ g) : ∃ 𝔠, CondSuccCondition Λ x g 𝔠 ε := by
  induction hfg with
  | refl => exact ⟨𝔟, h⟩
  | step _ ih =>
    obtain ⟨𝔠, hc⟩ := ih
    exact ⟨𝔠.pull Λ, (𝔠.pullIdentity_2 Λ).2.1.2 hc.1, fun s => (pullIdentity_14 𝔠 _).symm ▸ hc.2 s⟩

theorem existsHaLeMaxLeft (x y : submonoidEnd_2 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ f 𝔞 𝔟, CondSuccCondition Λ x.1 f 𝔞 ε ∧ CondSuccCondition Λ y.1 f 𝔟 ε := by
  obtain ⟨f, 𝔞, ha⟩ := x.2 ε hε
  obtain ⟨g, 𝔟, hb⟩ := y.2 ε hε
  obtain ⟨hHaSingleIdentity, ha'⟩ := existsReflStep ha (le_max_left f g)
  obtain ⟨limInProof_3, hb'⟩ := existsReflStep hb (le_max_right f g)
  exact ⟨_, hHaSingleIdentity, limInProof_3, ha', hb'⟩

theorem cofiniteEq (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) : val (𝔟.at Λ f s) = 𝔟.rank := 𝔟.tendstoNhdsUniqueEq (valueNeZero_4 _)

theorem aevalEqEval_2 (x : submonoidEnd_2 Λ M) (s : OnePoint K) : val (x.1 s) = x.finrankLeMinpoly := by
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨f, 𝔟, hb⟩ := x.2 _ (half_pos hε)
  have h₁ := abs_le.1 ((subBound _ _).trans (hb.2 s))
  have h₂ := abs_le.1 ((subBound _ _).trans (hb.2 OnePoint.infty))
  rw [cofiniteEq] at h₁ h₂
  rw [submonoidEnd_2.finrankLeMinpoly, ← FiniteMassSubmoduleSystem.subCardEq, abs_le]
  constructor <;> linarith

theorem halfPos {g : OnePoint K → M.Sub Unit} (h : ∀ ε > 0, ∃ c : submonoidEnd_2 Λ M, ∀ s, rankDistance (g s) (c.1 s) ≤ ε) :
    SubmonoidEndOnePointCondition Λ g := fun ε hε => by
  obtain ⟨c, hc⟩ := h _ (half_pos hε)
  obtain ⟨f, 𝔟, hb⟩ := c.2 _ (half_pos hε)
  exact ⟨f, 𝔟, hb.1, fun s => by linarith [relBound_4 (g s) (c.1 s) (𝔟.at Λ f s), hc s, hb.2 s]⟩

theorem existsSubmonoidEnd (c : ℕ → submonoidEnd_2 Λ M) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ m n s, rankDistance ((c m).1 s) ((c n).1 s) ≤ δ m + δ n) : ∃ b : submonoidEnd_2 Λ M, ∀ n s, rankDistance (b.1 s) ((c n).1 s) ≤ δ n := by
  have lim : ∀ s, ∃ b, Tendsto (fun n => rankDistance ((c n).1 s) b) atTop (𝓝 0) := fun s => existsLimSig _ fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hδ.eventually_lt_const (half_pos hε))
    exact ⟨k, fun m hm n hn => by linarith [h m n s, hk m hm, hk n hn]⟩
  choose b hb using lim
  have isOpenMemTarget : ∀ n s, rankDistance (b s) ((c n).1 s) ≤ δ n := fun n s => by
    refine ge_of_tendsto' (by simpa using ((hb s).add hδ).add_const (δ n)) fun m => ?_
    linarith [relBound_4 (b s) ((c m).1 s) ((c n).1 s), supCommInfCommEq (b s) ((c m).1 s), h m n s]
  refine ⟨⟨b, halfPos fun ε hε => ?_⟩, isOpenMemTarget⟩
  obtain ⟨n, hn⟩ := (hδ.eventually_lt_const hε).exists
  exact ⟨c n, fun s => (isOpenMemTarget n s).trans hn.le⟩

theorem addBound_31 {L : Type*} [Lattice L] [RealValuedLattice L] (a b a' b' : L) :
    rankDistance (a ⊓ a') (b ⊓ b') ≤ rankDistance a b + rankDistance a' b' := by
  linarith [addBound_35 a b a' b', valueNonneg_8 (a ⊔ a') (b ⊔ b')]

theorem addBound_39 {L : Type*} [Lattice L] [RealValuedLattice L] (a b a' b' : L) :
    rankDistance (a ⊔ a') (b ⊔ b') ≤ rankDistance a b + rankDistance a' b' := by
  linarith [addBound_35 a b a' b', valueNonneg_8 (a ⊓ a') (b ⊓ b')]

theorem tendstoCofinite_3 (f : ℕ) : Tendsto (Λ.down f) cofinite cofinite :=
  (Function.LeftInverse.injective (Λ.sIdentity_5 f)).tendsto_cofinite

variable [Infinite K]

theorem tendstoGtCofinite_4 {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree) (f : ℕ) :
    Tendsto (fun s => val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 (𝔞.degreeOfLeN 𝔟).rank) :=
  (SaturatedFamily.tendstoGt_2 ha hb).comp (tendstoCofinite_3 f)

theorem cBound_21 (x y : submonoidEnd_2 Λ M) {c : ℝ} (h : ∀ᶠ s in cofinite, c ≤ val (x.1 s ⊓ y.1 s))
    (s : OnePoint K) : c ≤ val (x.1 s ⊓ y.1 s) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := existsHaLeMaxLeft x y (ε := ε / 4) (by positivity)
  have isOpenMemTarget : ∀ t, |val (x.1 t ⊓ y.1 t) - val (𝔞.at Λ f t ⊓ 𝔟.at Λ f t)| ≤ ε / 2 := fun t => by
    linarith [subBound (x.1 t ⊓ y.1 t) (𝔞.at Λ f t ⊓ 𝔟.at Λ f t),
      addBound_31 (x.1 t) (𝔞.at Λ f t) (y.1 t) (𝔟.at Λ f t), ha.2 t, hb.2 t]
  have h₁ : c - ε / 2 ≤ (𝔞.degreeOfLeN 𝔟).rank :=
    ge_of_tendsto (tendstoGtCofinite_4 (Λ := Λ) ha.1 hb.1 f)
      (h.mono fun t ht => by linarith [(abs_le.1 (isOpenMemTarget t)).2])
  have h₂ : (𝔞.degreeOfLeN 𝔟).rank ≤ val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) := SaturatedFamily.leInfInfLeLeftLe_2 𝔞 𝔟 (valueNeZero_4 _)
  linarith [(abs_le.1 (isOpenMemTarget s)).1]

theorem relBound_64 (x y : submonoidEnd_2 Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, rel (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : rel (x.1 s) (y.1 s) ≤ ε := by
  simp only [rel, aevalEqEval_2, sub_le_comm] at h ⊢
  exact cBound_21 x y h s

theorem cBoundMonoLe (x y : submonoidEnd_2 Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, rankDistance (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : rankDistance (x.1 s) (y.1 s) ≤ ε := by
  simp only [addIdentity_27, aevalEqEval_2] at h ⊢
  linarith [cBound_21 x y (c := (x.finrankLeMinpoly + y.finrankLeMinpoly - ε) / 2) (h.mono fun t ht => by linarith) s]

theorem xLeY_3 {x y : submonoidEnd_2 Λ M} {δ : OnePoint K → ℝ} (hδ : Tendsto δ cofinite (𝓝 0))
    (h : ∀ s, rel (x.1 s) (y.1 s) ≤ δ s) : x ≤ y := fun s =>
  aLeB (le_of_forall_pos_le_add fun ε hε => (zero_add ε).symm ▸
    relBound_64 x y ((hδ.eventually_lt_const hε).mono fun t ht => (h t).trans ht.le) s)

theorem ncardEqAlgebraMap {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : submonoidEnd_2 Λ M, ∀ᶠ s in cofinite, rankDistance (c.1 s) (g s) ≤ ε) :
    ∃ c : submonoidEnd_2 Λ M, Tendsto (fun s => rankDistance (c.1 s) (g s)) cofinite (𝓝 0) := by
  choose c hc using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨b, hb⟩ := existsSubmonoidEnd c lim fun m n => cBoundMonoLe _ _ <| by
    filter_upwards [hc m, hc n] with s hm hn
    linarith [relBound_4 ((c m).1 s) (g s) ((c n).1 s), supCommInfCommEq (g s) ((c n).1 s)]
  refine ⟨b, tendsto_order.2 ⟨fun ε hε => .of_forall fun s => hε.trans_le (valueNonneg_8 _ _), fun ε hε => ?_⟩⟩
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const (half_pos hε)).exists
  filter_upwards [hc n] with s hs
  linarith [relBound_4 (b.1 s) ((c n).1 s) (g s), hb n s]

end CofiniteLatticeTheory
end BinaryForms
end ArithmeticProofFramework
