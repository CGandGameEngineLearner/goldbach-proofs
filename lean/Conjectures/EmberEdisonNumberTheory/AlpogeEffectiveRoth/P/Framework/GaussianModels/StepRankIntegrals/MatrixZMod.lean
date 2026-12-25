module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.RangeGtRel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RelIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.TendstoGtAtTop2

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.SubalgebraIsFractionRingCondition
open ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' B : T.Sub ι}

theorem toRealAddMem (φ : ℝ) : T.scale φ (T.o.pow ι) ∈ T.C ι := T.scale_mem_C φ _ hSSIdentityMem

theorem addIdentity_61 (s t : ℝ) : T.scale s (T.scale t (T.o.pow ι)) = T.scale (s + t) (T.o.pow ι) := (singleEqMul s t hSSIdentityMem).symm

theorem relEqENNReal_13 {φ : ℝ} (h : 0 ≤ φ) :
    T.rel (T.o.pow ι) (T.scale φ (T.o.pow ι)) = ENNReal.ofReal (φ * Fintype.card ι) := by
  rw [← relEqENNReal (-φ) hSSIdentityMem (toRealAddMem φ), addIdentity_61, neg_add_cancel, sIdentity hSSIdentityMem,
    T.scale_eq_shift_neg (-φ) ⟨_, T.pow_mem ι⟩, neg_neg]
  exact (T.pow_le_shift_and_rel_eq φ ι h).2

theorem relLeENNReal_7 (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel S (T.scale φ (T.o.pow ι)) ≤ ENNReal.ofReal (φ * Fintype.card ι) :=
  (T.relBound_3 ho _).trans (relEqENNReal_13 h).le

theorem relDistinct_2 (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) : T.rel S (T.scale φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (relLeENNReal_7 ho h)

theorem eNNRealIdentity_3 (ho : S ≤ T.o.pow ι) {φ : ℝ} (h : 0 ≤ φ) :
    ENNReal.ofReal (T.normLeN S φ) = T.rel S (T.scale φ (T.o.pow ι)) := ENNReal.ofReal_toReal (relDistinct_2 ho h)

theorem valueNonneg_34 (S : T.Sub ι) (φ : ℝ) : 0 ≤ T.normLeN S φ := ENNReal.toReal_nonneg

theorem eNNRealToRealMonoLe (ho : S' ≤ T.o.pow ι) (le : S ≤ S') {φ : ℝ} (h : 0 ≤ φ) : T.normLeN S φ ≤ T.normLeN S' φ :=
  ENNReal.toReal_mono (relDistinct_2 ho h) (T.relBound_3 le _)

theorem relIdentity_18 (le : B ≤ S) (φ : ℝ) :
    T.rel S (T.scale φ (T.o.pow ι)) = T.rel S (T.subInProof φ B) + T.rel B (T.scale φ (T.o.pow ι)) := by
  rw [← T.relIdentity S, T.rel_add (le_sup_right : _ ≤ T.subInProof φ B) (sup_le_sup_right le _), subInProof, T.relIdentity,
    sup_comm S, T.relIdentity_9 le_sup_right]

def evalEqZero_2 (S : T.Sub ι) (φ ϑ : ℝ) : ℝ≥0∞ := T.rel (S ⊓ T.scale φ (T.o.pow ι)) (T.scale (φ + ϑ) (T.o.pow ι))

theorem relIdentity_72 (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    T.rel S (T.scale (φ + ϑ) (T.o.pow ι)) = T.rel S (T.scale φ (T.o.pow ι)) + evalEqZero_2 S φ ϑ := by
  have le : T.scale (φ + ϑ) (T.o.pow ι) ≤ T.scale φ (T.o.pow ι) := subAddCancelSubNonnegLe (le_add_of_nonneg_right h) hSSIdentityMem
  rw [← T.rel_inf, T.rel_add (inf_le_inf_left S le) inf_le_left, T.rel_inf, evalEqZero_2]
  congr 1
  exact T.relIdentity_3 (by rw [← inf_assoc, inf_right_comm S _ S, inf_idem])

theorem eNNRealBound_29 (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : evalEqZero_2 S φ ϑ ≤ ENNReal.ofReal (ϑ * Fintype.card ι) := by
  refine (T.relBound_3 inf_le_right _).trans_eq ?_
  rw [← addIdentity_61, relEqENNReal φ hSSIdentityMem (toRealAddMem ϑ), relEqENNReal_13 h]

theorem neTopOfLeNeTopENNRealNe (S : T.Sub ι) (φ : ℝ) {ϑ : ℝ} (h : 0 ≤ ϑ) : evalEqZero_2 S φ ϑ ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eNNRealBound_29 S φ h)

theorem addEqToReal (ho : S ≤ T.o.pow ι) {φ ϑ : ℝ} (hφ : 0 ≤ φ) (hValuePos_4 : 0 ≤ ϑ) :
    T.normLeN S (φ + ϑ) - T.normLeN S φ = (evalEqZero_2 S φ ϑ).toReal := by
  rw [normLeN, relIdentity_72 S φ hValuePos_4, ENNReal.toReal_add (relDistinct_2 ho hφ) (neTopOfLeNeTopENNRealNe S φ hValuePos_4), normLeN,
    add_sub_cancel_left]

theorem addBound_363 (hS : S ∈ T.C ι) (φ ϑ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : evalEqZero_2 S φ ϑ ≤ evalEqZero_2 S (δ + φ) ϑ := by
  rw [evalEqZero_2, evalEqZero_2, ← relEqENNReal δ ((T.C ι).inf_mem hS (toRealAddMem φ)) (toRealAddMem _), infMemHSEq δ hS (toRealAddMem φ),
    addIdentity_61, addIdentity_61, add_assoc]
  exact T.relBound_3 (inf_le_inf_right _ (T.scale_le δ hδ S hS)) _

theorem subringIdentity_4 (hS : S ∈ T.C ι) (φ ϑ : ℝ) :
    evalEqZero_2 S φ ϑ = T.rel (T.o.pow ι ⊓ T.scale (-φ) S) (T.scale ϑ (T.o.pow ι)) := by
  have hφ := T.scale_mem_C (-φ) S hS
  rw [← relEqENNReal φ ((T.C ι).inf_mem hSSIdentityMem hφ) (toRealAddMem _), infMemHSEq φ hSSIdentityMem hφ, ← singleEqMul _ _ hS,
    add_neg_cancel, sIdentity hS, addIdentity_61, inf_comm, evalEqZero_2]

theorem continuousOnIci (ho : S ≤ T.o.pow ι) : ContinuousOn (T.normLeN S) (Set.Ici 0) := by
  refine (LipschitzOnWith.of_le_add_mul (Fintype.card ι) fun x hx y hy => ?_).continuousOn
  rcases le_total x y with h | h
  · have := addEqToReal ho hx (sub_nonneg.2 h)
    rw [add_sub_cancel] at this
    have h₁ : 0 ≤ ((Fintype.card ι : NNReal) : ℝ) * dist x y := by positivity
    linarith [ENNReal.toReal_nonneg (a := evalEqZero_2 S x (y - x))]
  · have := addEqToReal ho hy (sub_nonneg.2 h)
    have h₁ := ENNReal.toReal_le_of_le_ofReal (by positivity [sub_nonneg.2 h]) (eNNRealBound_29 S y (sub_nonneg.2 h))
    rw [add_sub_cancel] at this
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h), NNReal.coe_natCast]
    linarith

theorem convexOnIci (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : ConvexOn ℝ (Set.Ici 0) (T.normLeN S) := by
  refine convexOnIci_2 (continuousOnIci ho) fun c h h₀ hc => ?_
  have h₁ := addEqToReal ho hc h₀
  have h₂ := addEqToReal ho (show 0 ≤ c by linarith) h₀
  have h₃ := ENNReal.toReal_mono (neTopOfLeNeTopENNRealNe S _ h₀) (addBound_363 hS (c - h) h h₀)
  rw [add_sub_cancel] at h₃
  rw [sub_add_cancel] at h₁
  linarith

theorem tendstoGtAtTop_47 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => evalEqZero_2 S φ t) atTop (𝓝 (T.rel S (T.scale t S))) := by
  have lim := (tendstoGtRel_2 hS (T.scale_mem_C t S hS)).comp (tendsto_atTop_add_const_right atTop t tendsto_id)
  refine lim.congr' ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have e := relIdentity_18 (T.scale_le t ht S hS) (φ + t)
  rw [relIdentity_72 S φ ht, add_comm φ t, ← addIdentity_61, relEqENNReal t hS (toRealAddMem φ), add_comm] at e
  change T.rel (T.subInProof (φ + t) S) (T.subInProof (φ + t) (T.scale t S)) = evalEqZero_2 S φ t
  rw [(ENNReal.add_left_inj (relDistinct_2 ho hφ)).1 e, add_comm φ t, subInProof, sup_comm, subInProof,
    T.relIdentity_9 le_sup_right]

theorem relDistinct_27 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale t S) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_tendsto' (tendstoGtAtTop_47 hS ho ht) fun φ => eNNRealBound_29 S φ ht)

variable (T) in
def matrixZMod (S : T.Sub ι) : ℝ := (T.rel S (T.scale 1 S)).toReal

theorem matrixZModNonneg (S : T.Sub ι) : 0 ≤ matrixZMod T S := ENNReal.toReal_nonneg

theorem relEqENNReal_23 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale t S) = ENNReal.ofReal (t * matrixZMod T S) := by
  have lin := mulIdentity_277 (l := fun a => (T.rel S (T.scale a S)).toReal) (fun a b ha hb => ?_)
    (fun _ _ => ENNReal.toReal_nonneg) ht
  · rw [matrixZMod, ← lin, ENNReal.ofReal_toReal (relDistinct_27 hS ho ht)]
  · rw [← ENNReal.toReal_add (relDistinct_27 hS ho ha) (relDistinct_27 hS ho hb),
      T.rel_add (subAddCancelSubNonnegLe (le_add_of_nonneg_right hb) hS) (T.scale_le a ha S hS), singleEqMul a b hS,
      relEqENNReal a hS (T.scale_mem_C b S hS)]

theorem tendstoGtAtTop_60 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun φ => T.normLeN S (φ + t) - T.normLeN S φ) atTop (𝓝 (t * matrixZMod T S)) := by
  have lim := (ENNReal.tendsto_toReal (relDistinct_27 hS ho ht)).comp (tendstoGtAtTop_47 hS ho ht)
  rw [relEqENNReal_23 hS ho ht, ENNReal.toReal_ofReal (mul_nonneg ht (matrixZModNonneg S))] at lim
  exact lim.congr' ((eventually_ge_atTop 0).mono fun φ hφ => (addEqToReal ho hφ ht).symm)

theorem tendstoGtAtTop_43 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    Tendsto (fun φ => T.normLeN S φ / φ) atTop (𝓝 (matrixZMod T S)) := by
  refine tendstoGtAtTop_28 (convexOnIci hS ho) (valueNonneg_34 S) (fun φ hφ => ?_)
    (by simpa using tendstoGtAtTop_60 hS ho zero_le_one)
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hφ (matrixZModNonneg S)) ?_
  rw [← relEqENNReal_23 hS ho hφ]
  exact T.relBound S ((monotoneInProof φ hS hSSIdentityMem).2 ho)

theorem matrixZModBound (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (ho : S' ≤ T.o.pow ι) (le : S ≤ S') : matrixZMod T S ≤ matrixZMod T S' :=
  le_of_tendsto_of_tendsto (tendstoGtAtTop_43 hS (le.trans ho)) (tendstoGtAtTop_43 hS' ho)
    ((eventually_ge_atTop 0).mono fun _ hφ => div_le_div_of_nonneg_right (eNNRealToRealMonoLe ho le hφ) hφ)

theorem matrixZModIdentity_15 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι) :
    matrixZMod T (S ⊔ S') + matrixZMod T (S ⊓ S') = matrixZMod T S + matrixZMod T S' := by
  have e := T.relIdentity_5 (T.scale_le 1 zero_le_one S hS) (T.scale_le 1 zero_le_one S' hS')
  rw [← supMemHSEq 1 hS hS', ← infMemHSEq 1 hS hS'] at e
  rw [matrixZMod, matrixZMod, matrixZMod, matrixZMod, ← ENNReal.toReal_add (relDistinct_27 hS ho zero_le_one)
    (relDistinct_27 hS' ho' zero_le_one), e, ENNReal.toReal_add
    (relDistinct_27 ((T.C ι).sup_mem hS hS') (sup_le ho ho') zero_le_one)
    (relDistinct_27 ((T.C ι).inf_mem hS hS') (inf_le_left.trans ho) zero_le_one)]

theorem monoIdentityLe (g : Matrix κ ι ℤ) (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ :=
  (SubmoduleSystem.Sub.monoIdentity g ho).trans (SubmoduleSystem.Sub.arithmeticActionSumMemLe g _)

theorem submoduleSystemMembership_3 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : S ⊓ SubmoduleSystem.Sub.comap g ⊥ ∈ T.C ι :=
  T.inf_comap_mem_C g S hS ⊥ (T.bot_mem' κ)

theorem matrixZModIdentity_17 (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    matrixZMod T S = matrixZMod T (S.map g) + matrixZMod T (S ⊓ SubmoduleSystem.Sub.comap g ⊥) := by
  have e : T.rel (S ⊓ SubmoduleSystem.Sub.comap g ⊥) (T.scale 1 S) =
      T.rel (S ⊓ SubmoduleSystem.Sub.comap g ⊥) (T.scale 1 (S ⊓ SubmoduleSystem.Sub.comap g ⊥)) := by
    rw [comapSubmoduleIdentity_8 1 g hS (T.bot_mem' κ), subEqBot_4]
    exact T.relIdentity_3 (by rw [inf_comm (T.scale 1 S), ← inf_assoc, inf_right_idem])
  rw [matrixZMod, T.relIdentity_8 g (T.scale_le 1 zero_le_one S hS), e, ← mapMatrixEqUnits 1 g hS, ENNReal.toReal_add
    (relDistinct_27 (T.map_mem_C g S hS) (monoIdentityLe g ho) zero_le_one)
    (relDistinct_27 (submoduleSystemMembership_3 g hS) (inf_le_left.trans ho) zero_le_one), matrixZMod, matrixZMod]

theorem relIdentity_17 (h : T.IsPure S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale t (T.o.pow ι)) = T.rel S (T.scale t S) := by rw [← h.2.2 t ht, T.rel_inf]

theorem matrixZModIdentity_12 (h : T.IsPure S) : T.localRank S = matrixZMod T S := by rw [localRank, relIdentity_17 h zero_le_one, matrixZMod]

theorem relEqENNReal_6 (h : T.IsPure S) {t : ℝ} (ht : 0 ≤ t) :
    T.rel S (T.scale t S) = ENNReal.ofReal (t * T.localRank S) := by rw [relEqENNReal_23 h.1 h.2.1 ht, matrixZModIdentity_12 h]

end ArithmeticProofFramework.SubalgebraIsFractionRingCondition
