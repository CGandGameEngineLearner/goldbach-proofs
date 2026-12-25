module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas3
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Drop

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 ZeroNeTopSupMemTheory
namespace ClosedSubmoduleSystem
variable (T : ClosedSubmoduleSystem) {ι κ : Type} [Fintype ι] [Fintype κ]

def limUnderAtTop_2 (S : T.toSubmoduleSystem.Sub ι) (n : T.toSubmoduleSystem.Sub Unit) : ℝ :=
  limUnder atTop fun φ : ℝ => T.comapDistinct (n.pow ι ⊓ T.scale (-φ) S) S

def BoundedDegreeImpl (n : T.toSubmoduleSystem.Sub Unit) (φ : ℝ) : Prop := T.scale φ T.o ≤ n ∧ n ≤ T.scale (-φ) T.o

variable {T} {S S' : T.toSubmoduleSystem.Sub ι} {n n' : T.toSubmoduleSystem.Sub Unit}

theorem monotoneGtComapDistinct (hS : T.IsPure S) (hn : n ∈ T.L Unit) :
    Monotone fun φ : ℝ => T.comapDistinct (n.pow ι ⊓ T.scale (-φ) S) S := fun _ _ h =>
  comapDistinctBound_2 (inf_le_inf_left _ (subAddCancelSubNonnegLe (neg_le_neg h) hS.1)) (relDistinct_9 hS hn _)
    (relDistinct_8 hS inf_le_right)

theorem tendstoGtComapDistinct (hS : T.IsPure S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => T.comapDistinct (n.pow ι ⊓ T.scale (-φ) S) S) atTop (𝓝 (T.limUnderAtTop_2 S n)) := by
  refine tendsto_nhds_limUnder ⟨_, tendsto_atTop_ciSup (monotoneGtComapDistinct hS hn)
    ⟨(T.rel (n.pow ι) (T.o.pow ι)).toReal, ?_⟩⟩
  rintro _ ⟨φ, rfl⟩
  exact (monotoneGtComapDistinct hS hn (le_max_left φ 0)).trans (comapDistinctLeRel hS hn (le_max_right φ 0))

private theorem tendstoGtRel_18 (hS : T.IsPure S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => φ * T.localRank S - (T.rel (T.scale (-φ) S) (n.pow ι)).toReal) atTop (𝓝 (T.limUnderAtTop_2 S n)) :=
  (tendstoGtComapDistinct hS hn).congr (comapDistinctEqRel_3 hS hn)

theorem comapDistinctEqIntegralIdentity_2 (hS : T.IsPure S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    n.pow ι ⊔ T.scale (-φ) S ∈ T.L ι ∧ T.comapDistinct (n.pow ι ⊓ T.scale (-φ) S) S =
      T.toLatticeSystem.logIndex (n.pow ι) - T.toLatticeSystem.logIndex (n.pow ι ⊔ T.scale (-φ) S) + φ * T.localRank S := by
  have hL : n.pow ι ⊔ T.scale (-φ) S ∈ T.L ι :=
    (relIff ((T.C ι).sup_mem (comapLinearMap (T.L_le_C _ hn)) (T.scale_mem_C _ _ hS.1))).2
      (ne_top_of_le_ne_top (T.fin _ (subUnivIdentityMem hn)).2 (T.relBound _ le_sup_left))
  refine ⟨hL, ?_⟩
  rw [← comapDistinctEqIntegralIdentity (subUnivIdentityMem hn) hL, comapDistinctEqRel_2 le_sup_left, T.relIdentity_7, comapDistinctEqRel_3 hS hn]
  ring

theorem comapDistinctIdentity (hS : T.IsPure S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : n ≤ T.scale (-φ) T.o) :
    T.limUnderAtTop_2 S n = T.comapDistinct (n.pow ι ⊓ T.scale (-φ) S) S :=
  tendsto_nhds_unique (tendstoGtComapDistinct hS hn) <| tendsto_const_nhds.congr' <|
    (eventually_ge_atTop φ).mono fun _ hψ => by simp only [iocIdentity hS h hψ]

theorem comapDistinctBound (hS : T.IsPure S) (hn : n ∈ T.L Unit) {φ : ℝ} {X : T.toSubmoduleSystem.Sub ι} (h₁ : X ≤ n.pow ι)
    (h₂ : X ≤ T.scale (-φ) S) (hX : T.rel S X ≠ ∞) : T.comapDistinct X S ≤ T.limUnderAtTop_2 S n :=
  (comapDistinctBound_2 (le_inf h₁ h₂) hX (relDistinct_8 hS inf_le_right)).trans
    ((monotoneGtComapDistinct hS hn).ge_of_tendsto (tendstoGtComapDistinct hS hn) φ)

theorem valueEqZero_163 (hS : T.IsPure S) : T.limUnderAtTop_2 S T.o = 0 := by
  rw [comapDistinctIdentity hS submoduleSystemSubMem_2 (φ := 0) (by rw [neg_zero, sIdentity (T.L_le_C _ submoduleSystemSubMem_2)]), neg_zero, sIdentity hS.1,
    inf_eq_right.2 hS.2.1, comapDistinctEqZero]

theorem subEqZero_2 (hn : n ∈ T.L Unit) : T.limUnderAtTop_2 (⊥ : T.toSubmoduleSystem.Sub ι) n = 0 :=
  tendsto_nhds_unique (tendstoGtComapDistinct subEqZero_3.1 hn) <| by
    simpa only [subEqBot_4, inf_bot_eq, comapDistinctEqZero] using tendsto_const_nhds

theorem cardIdentity_6 (hn : n ∈ T.L Unit) : T.limUnderAtTop_2 (T.o.pow ι) n = Fintype.card ι * T.toLatticeSystem.logIndex n := by
  have hN : n.pow ι ∈ T.L ι := subUnivIdentityMem hn
  have hvol : T.toLatticeSystem.logIndex (n.pow ι) = Fintype.card ι * T.toLatticeSystem.logIndex n := by
    simp only [LatticeSystem.logIndex, T.relEqCard, ENNReal.toReal_mul, ENNReal.toReal_natCast, SubmoduleSystem.Sub.nIdentity]
    ring
  have htail : Tendsto (fun φ : ℝ => T.rel (n.pow ι) (T.scale (-φ) (T.o.pow ι))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ hN) (fun _ => zero_le)
      fun _ => le_self_add
  have hlim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htail).const_sub (T.toLatticeSystem.logIndex (n.pow ι))
  rw [ENNReal.toReal_zero, sub_zero] at hlim
  refine tendsto_nhds_unique (tendstoGtComapDistinct cardIdentity_5.1 hn) (hvol ▸ hlim.congr fun φ => ?_)
  have hCutEqMin : n.pow ι ⊓ T.scale (-φ) (T.o.pow ι) ∈ T.L ι := (T.L ι).inf_mem hN (hSTendstoMem _ (T.pow_mem ι))
  rw [comapDistinctEqIntegralIdentity hCutEqMin (T.pow_mem ι), LatticeSystem.integralIdentityEqZero, Function.comp, ← T.rel_inf, ← comapDistinctEqRel inf_le_left,
    comapDistinctEqIntegralIdentity hN hCutEqMin]
  ring

theorem addIdentity_30 (hS : T.IsPure S) (hn : n ∈ T.L Unit) (ϑ : ℝ) :
    T.limUnderAtTop_2 S (T.scale (-ϑ) n) = T.limUnderAtTop_2 S n + ϑ * T.localRank S := by
  have h := ((tendstoGtRel_18 hS hn).comp (tendsto_atTop_add_const_right _ (-ϑ) tendsto_id)).add_const (ϑ * T.localRank S)
  refine tendsto_nhds_unique (tendstoGtRel_18 hS (hSTendstoMem _ hn)) (h.congr fun φ => ?_)
  rw [← univIdentitySupIdentityEq _ (T.L_le_C _ hn), show -φ = -ϑ + -(φ + -ϑ) by ring, singleEqMul _ _ hS.1,
    relEqENNReal _ (T.scale_mem_C _ _ hS.1) (comapLinearMap (T.L_le_C _ hn))]
  simp only [Function.comp, id]
  ring

theorem directSumSubmodulesEqAdd_3 {S' : T.toSubmoduleSystem.Sub κ} (hS : T.IsPure S) (hS' : T.IsPure S') (hn : n ∈ T.L Unit) :
    T.limUnderAtTop_2 (S.directSum S') n = T.limUnderAtTop_2 S n + T.limUnderAtTop_2 S' n := by
  refine tendsto_nhds_unique (tendstoGtRel_18 (hS.directSumSubmodules hS').1 hn)
    (((tendstoGtRel_18 hS hn).add (tendstoGtRel_18 hS' hn)).congr fun φ => ?_)
  rw [(hS.directSumSubmodules hS').2, directSumSubmodulesIdentity_7 _ hS.1 hS'.1, SubmoduleSystem.Sub.directSumSubmodulesIdentity_2, T.relIdentity_13,
    ENNReal.toReal_add (relDistinct_14 hS hn _) (relDistinct_14 hS' hn _)]
  ring

theorem subLeCard_3 (hS : T.IsPure S) (hn : n ∈ T.L Unit) (hn' : n' ∈ T.L Unit) :
    T.limUnderAtTop_2 S n - T.limUnderAtTop_2 S n' ≤ Fintype.card ι * (T.rel n n').toReal := by
  refine le_of_tendsto' ((tendstoGtRel_18 hS hn).sub (tendstoGtRel_18 hS hn')) fun φ => ?_
  have h := ENNReal.toReal_le_add' (T.relBound_2 (T.scale (-φ) S) (n.pow ι) (n'.pow ι))
    (fun e => absurd e (relDistinct_14 hS hn _))
    (fun e => absurd e (relDistinct (comapLinearMap (T.L_le_C _ hn)) (subUnivIdentityMem hn')))
  rw [T.relEqCard, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  linarith

theorem subLeMul_2 (hS : T.IsPure S) (hS' : T.IsPure S') (h : S ≤ S') (hn : n ∈ T.L Unit) {φ : ℝ}
    (hb : T.BoundedDegreeImpl n φ) : |T.limUnderAtTop_2 S' n - T.limUnderAtTop_2 S n| ≤ φ * (T.localRank S' - T.localRank S) := by
  have hφ := valueNonneg_80 (hb.1.trans hb.2)
  have h₁ : (T.rel (T.scale (-φ) S) (n.pow ι)).toReal ≤ (T.rel (T.scale (-φ) S') (n.pow ι)).toReal :=
    ENNReal.toReal_mono (relDistinct_14 hS' hn _) (T.relBound_3 ((monotoneInProof _ hS.1 hS'.1).2 h) _)
  have h₂ := ENNReal.toReal_le_add (relLeENNReal_6 hS hS' h hφ hb.1) ENNReal.ofReal_ne_top
    (relDistinct_14 hS hn _)
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.2 (hSLe hS' h)))] at h₂
  rw [comapDistinctIdentity hS hn hb.2, comapDistinctIdentity hS' hn hb.2, comapDistinctEqRel_3 hS hn, comapDistinctEqRel_3 hS' hn, abs_le]
  constructor <;> linarith

theorem relLeS {S'' : T.toSubmoduleSystem.Sub ι} (hS : T.IsPure S) (hS' : T.IsPure S') (hS'' : T.IsPure S'') (h : S ⊔ S' ≤ S'')
    (hfin : T.rel S'' (S ⊔ S') ≠ ∞) (hn : n ∈ T.L Unit) :
    T.limUnderAtTop_2 S n + T.limUnderAtTop_2 S' n - (T.rel S'' (S ⊔ S')).toReal ≤ T.limUnderAtTop_2 S'' n + T.limUnderAtTop_2 (S ⊓ S') n := by
  refine le_of_tendsto_of_tendsto (((tendstoGtRel_18 hS hn).add (tendstoGtRel_18 hS' hn)).sub_const _)
    ((tendstoGtRel_18 hS'' hn).add (tendstoGtRel_18 (hS.degreeOfLeN hS') hn)) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hsup : S ⊔ S' ∈ T.C ι := (T.C ι).sup_mem hS.1 hS'.1
  have hfin' := relDistinct (T.scale_mem_C (-φ) _ hsup) (subUnivIdentityMem (ι := ι) hn)
  have h₁ := T.relBound_2 (T.scale (-φ) S'') (T.scale (-φ) (S ⊔ S')) (n.pow ι)
  rw [relEqENNReal _ hS''.1 hsup] at h₁
  have h₂ := T.relBound_19 (T.scale (-φ) S) (T.scale (-φ) S') (n.pow ι)
  rw [← supMemHSEq _ hS.1 hS'.1, ← infMemHSEq _ hS.1 hS'.1] at h₂
  have h₃ := ENNReal.toReal_le_add h₂ (relDistinct_14 hS hn _) (relDistinct_14 hS' hn _)
  rw [ENNReal.toReal_add hfin' (relDistinct_14 (hS.degreeOfLeN hS') hn _)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (addLeS hS hS' hS'' h) hφ
  have h₅ := ENNReal.toReal_le_add h₁ hfin hfin'
  simp only
  linarith

theorem submoduleSystemBound_2 (t : Matrix κ ι ℤ) {S' : T.toSubmoduleSystem.Sub κ} (hS : T.IsPure S) (hK : T.IsPure (S ⊓ SubmoduleSystem.Sub.comap t ⊥))
    (hS' : T.IsPure S') (h : S.map t ≤ S') (hfin : T.rel S' (S.map t) ≠ ∞) (hn : n ∈ T.L Unit) :
    T.limUnderAtTop_2 S n ≤ T.limUnderAtTop_2 (S ⊓ SubmoduleSystem.Sub.comap t ⊥) n + T.limUnderAtTop_2 S' n + (T.rel S' (S.map t)).toReal := by
  refine le_of_tendsto_of_tendsto (tendstoGtRel_18 hS hn)
    (((tendstoGtRel_18 hK hn).add (tendstoGtRel_18 hS' hn)).add_const _) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hmapImpl : S.map t ∈ T.C κ := T.map_mem_C t S hS.1
  have hfin' := relDistinct (T.scale_mem_C (-φ) _ hmapImpl) (subUnivIdentityMem (ι := κ) hn)
  have h₁ := T.relBound_2 (T.scale (-φ) S') (T.scale (-φ) (S.map t)) (n.pow κ)
  rw [relEqENNReal _ hS'.1 hmapImpl] at h₁
  have h₂ := T.relBound_37 t (T.scale (-φ) S) (SubmoduleSystem.Sub.arithmeticActionSumMemLe t n)
  rw [← mapMatrixEqUnits _ _ hS.1, ← subEqBot_4 (-φ), ← comapSubmoduleIdentity_8 _ _ hS.1 (T.bot_mem' κ)] at h₂
  have h₃ := ENNReal.toReal_mono (relDistinct_14 hS hn _) h₂
  rw [ENNReal.toReal_add hfin' (relDistinct_14 hK hn _)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (comapSubmoduleBound_3 t hS hK hS' h) hφ
  have h₅ := ENNReal.toReal_le_add h₁ hfin hfin'
  simp only
  linarith

theorem limUnderEqInfCommEq [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : T.IsPure S)
    (hn : n ∈ T.L Unit) : T.limUnderAtTop_2 (S.map t) n = T.limUnderAtTop_2 S n := by
  refine ((tendstoGtComapDistinct hS hn).congr fun φ => ?_).limUnder_eq
  rw [mapMatrixEqUnits _ _ hS.1, inf_comm (n.pow κ), ← SubmoduleSystem.Sub.comapSubmoduleIdentity_2, SubmoduleSystem.Sub.comapSubmoduleIdentity_16 h, comapDistinct, comapDistinct,
    T.relIdentity_10 h, T.relIdentity_10 h, inf_comm]

theorem tendstoIdentity_3 (x : T.toLatticeSystem.X) : ∃ tr : ℕ → T.toLatticeSystem.X,
    (∀ φ : ℕ, (tr φ).pt.1 = x.pt.1 ⊓ T.scale (-(φ : ℝ)) T.o ⊔ T.scale φ T.o) ∧ Tendsto tr atTop (𝓝 x) ∧
    Tendsto (fun φ => T.rel (tr φ).pt.1 x.pt.1 + T.rel x.pt.1 (tr φ).pt.1) atTop (𝓝 0) :=
  ⟨trunc x, truncIdentity_8 x, tendstoTrunc x, tendstoGtRel_6 x⟩

theorem mvPolynomialIdentity_10 (hn : n ∈ T.L Unit) {φ : ℝ} (hb : T.BoundedDegreeImpl n φ) : ∃ x : T.toLatticeSystem.X, x.pt.1 = n :=
  ⟨valuationIdentity_4 hn hb.1 hb.2, rfl⟩

theorem relLeDist_2 (x x' : T.toLatticeSystem.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := ZeroNeTopSupMemTheory.relLeDist_2 x x'

theorem distLeRel (x x' : T.toLatticeSystem.X) {φ : ℝ} (h : T.BoundedDegreeImpl x.pt.1 φ) (h' : T.BoundedDegreeImpl x'.pt.1 φ) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) :=
  onePointLeCard x x' h.1 h.2 h'.1 h'.2

end ClosedSubmoduleSystem
end ArithmeticProofFramework
