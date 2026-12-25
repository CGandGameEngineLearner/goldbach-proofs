import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.CardCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.SubmoduleSubfield

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.AtomDepTheory_2
open Arithmetic
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

variable [CardNatAbsCondition]

section depInProof_151
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem supIdentity_3 {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n} {x : ℝ} :
    DepZMODTheory.subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p n Q ∈ submoduleDep p (DepZMODTheory.depthInProof_3 ι κ φ n s)
        _ 1 x ↔ Q ∈ submoduleDep p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = DepZMODTheory.depthInProof_3 ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => depIffSupport.2 fun a ha => ?_, fun hQ => SigDepTheory.renameMemSubmoduleDep h (ω := 1) hQ⟩
  have inj : Function.Injective (DepZMODTheory.elimInr_45 (ι := ι) (κ := κ) (φ := φ) (s := s) n) :=
      fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (DepZMODTheory.elimInr_45 (κ := κ) (φ := φ) (s := s) n v).1.2 = (DepZMODTheory.elimInr_45 (κ := κ)
        (φ := φ) (s :=
        s) n w).1.2 :=
      congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := depIffSupport.1 hQ (Finsupp.mapDomain (DepZMODTheory.elimInr_45 n) a) (by
    rw [DepZMODTheory.subfieldInProof_20, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (SigDepTheory.finsuppIdentity_5 h 1 a).symm.trans_le this

private theorem memFilterMemUnivLe {i j : Fin s} (h : j ≤ i) (l : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s) : valuationLtOne_2
    (DepZMODTheory.univFilter_5 κ j) l ≤ valuationLtOne_2
    (DepZMODTheory.univFilter_5 κ i) l := by
  have sub : l ∈ DepZMODTheory.univFilter_5 (ι := ι) (φ := φ) κ j → l ∈ DepZMODTheory.univFilter_5 (ι := ι)
      (φ := φ) κ i := by
    simp only [DepZMODTheory.univFilter_5, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold valuationLtOne_2
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]

private theorem leInductionBaseLe_4 {N : ℝ} {y : DepZMODTheory.PointsImpl ι s (DepZMODTheory.constantTupleConstantFamily ι n s k) →
    DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s → ℤ}
    (x : ExplicitBoundsCarrier_5 ι φ s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) : DepZMODTheory.submoduleSubfield_28 p (DepZMODTheory.depthInProof_3 ι κ φ n s) N y (submodulePoints κ n x j)
        ≤ DepZMODTheory.submoduleSubfield_28 p (DepZMODTheory.depthInProof_3 ι κ φ n s) N y
        (submodulePoints_2 κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [submodulePoints_2, dif_pos j.2, DepZMODTheory.submoduleSubfieldIdentity_6]
    exact le_sup_right
  | succ i _ ih =>
    rw [submodulePoints_2]
    split_ifs
    · rw [DepZMODTheory.submoduleSubfieldIdentity_6]
      exact le_sup_of_le_left ih
    · exact ih
end depInProof_151


theorem hkOneLeCast_2 : ExplicitBoundsCondition_23 := by
  intro h1f mulNegOfNegOfPos_3 mulNegOfNegOfPos_2 mulNegOfNegOfPos_4 mulNegOfNegOfPos_5 mulNegOfNegOfPos_6 ι κ φ _ _ _ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 hAddLeL z ρ u g τ γ x p _ N y' hA hρ
      hu _ hN _ hy
  have dvdRflAlg := hAddLeL.le
  have hk : 1 ≤ k := by omega
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := DepZMODTheory.valuePos_159 (s := s) hk
  have hNBound_7 : 3 ≤ DepZMODTheory.explicitBounds_12 k s * N := hAddLeL.theta.trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have inlInr : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : DepZMODTheory.explicitBounds_28 k = k * k + k := by rw [DepZMODTheory.explicitBounds_28]; ring
  have hkkImpl : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨logDetGt, derivationAddSubmonoid⟩ := mulNegOfNegOfPos_2 ι κ φ n s k ρ u p ofNatCond hρ hu
  obtain ⟨r, hr⟩ : ∃ r : Pt p κ (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n),
    r = fun c => aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ c) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n,
    U = fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f := ⟨_, rfl⟩
  have hY := mulNegOfNegOfPos_4 h1f ι κ φ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg z ρ u p N y' hρ hy
  have hπ := mulNegOfNegOfPos_5 h1f ι κ φ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg z ρ u p N y' hu hy
  have hcp := mulNegOfNegOfPos_6 h1f ι κ φ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg z ρ u p N y' hy
  have hCutEqMin := mulNegOfNegOfPos_3 ι κ φ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg g τ γ x p N hA hN
  rw [← hr] at derivationAddSubmonoid hY ⊢
  rw [← hU]
  have hm : ∀ j, (DepZMODTheory.explicitBounds_51 k s (j + 1) N : ℝ) ≤ DepZMODTheory.explicitBounds_23 k s (j + 1) * N :=
      fun j =>
    Nat.floor_le (mul_pos (DepZMODTheory.addPos_10 hk j) inlInr).le
  have hprodImpl : ∀ (j : ℕ) (P : Fin (DepZMODTheory.explicitBounds_51 k s (j + 1) N) → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p)
      fun _ : ι => n),
      (∀ a, P a ∈ DepZMODTheory.submoduleSubfield_20 p n k r τ γ U j) →
      ∏ a, DepZMODTheory.subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p n (P a) ∈ submoduleDep p (DepZMODTheory.depthInProof_3
          ι κ φ n s) _ 1 (N / 4) :=
          fun j P hP => by
    rw [← map_prod, supIdentity_3]
    refine DepZMODTheory.depBound_6 ?_ (DepZMODTheory.powLeSubmoduleDep_2 (DepZMODTheory.submoduleDepBound_13 j) _ (prodMemPow
        hP))
    have h1 := mul_le_mul_of_nonneg_right (DepZMODTheory.mulBoundInProof_218 (s := s) hk (j + 1))
        inlInr.le
    have h2 := mul_le_mul (hm j) (show
        (k : ℝ) ≤ DepZMODTheory.explicitBounds_28 k
            by linarith) (by linarith) (mul_pos (DepZMODTheory.addPos_10 hk j) inlInr).le
    linarith
  have hI : submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k r ≤ submoduleDep p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine zMembership_22 (ev (ResidueGeometry.PrimeFieldClosure p)
        (fun _ : κ => n) r) fun a ha => DepZMODTheory.depBound_6 ?_
        (supIdentity_3.1 (derivationAddSubmonoid a))
    exact mul_le_mul_of_nonneg_left (depIffSupport.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (DepZMODTheory.explicitBounds_51 k s (i + 1) N) → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n, (∀ a,
          P a ∈ DepZMODTheory.submoduleSubfield_20 p n k r τ γ U i) →
      ∀ R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (DepZMODTheory.depthInProof_3 ι κ φ n s), R ∈ submoduleDep p _ _ (valuationLtOne_2
          (DepZMODTheory.univFilter_5 κ i)) (DepZMODTheory.explicitBounds_36 k s
          (i + 1) * N) →
        R ∈ submoduleDep p _ _ 1 (DepZMODTheory.iocInProof k s (i + 1) * N) →
        (∏ a, DepZMODTheory.subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ DepZMODTheory.submoduleSubfield_28
            p (DepZMODTheory.depthInProof_3 ι κ φ n s) N y'
            (submodulePoints κ n x i) from
    fun i P hP R h1 h2 => DepZMODTheory.submoduleSubfieldIffSubmoduleDep.1 (H _ i rfl P hP R h1 h2)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 hR2Impl
  subst hij
  have hs : 0 < s := i.pos
  have hNeInProof_2 := mul_le_mul_of_nonneg_right (DepZMODTheory.iocBound_7 hk hs (show (i : ℕ) + 1 ≤ s from i.2))
      inlInr.le
  have hValuePos_28 := mul_le_mul_of_nonneg_right (DepZMODTheory.iocBound_7 hk hs i.2.le) inlInr.le
  have hqm : DepZMODTheory.explicitBounds_28 k * DepZMODTheory.explicitBounds_51 k s (i + 1) N + DepZMODTheory.iocInProof k s (i + 1)
      * N ≤ DepZMODTheory.iocInProof k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (DepZMODTheory.valuePos_128 hk).le
    rw [DepZMODTheory.iocIdentity_18 i.2]
    linarith
  have hOT : (∏ a, DepZMODTheory.subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ submoduleDep_5 p
      (DepZMODTheory.depthInProof_3 ι κ φ n s)
      (ResidueGeometry.PrimeFieldClosure p) N :=
    SigDepTheory.qMemSubmoduleDep_3 (mulMemDep (hprodImpl i P hP) hR2Impl) (by linarith)
  refine DepZMODTheory.qMemSubmoduleSubfield_4 (DepZMODTheory.submoduleSubfieldIffSubmoduleDep.2 ⟨hOT, hCutEqMin i _ P (hm i)
      (fun a => (hP a).1) R hR1⟩) fun w hw => ?_
  obtain ⟨pl, hplImpl, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hplImpl
  obtain ⟨hDLeG, submonoidInProof⟩ := hA.1 i f (List.mem_filter.1 hf).2
  have matrixInProof_61 : g i f ≤ k := hDLeG ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have hOneLeCastIdentity : (1 : ℝ) ≤ g i f := Nat.one_le_cast.2 submonoidInProof
  have hCastLeIdentity : (g i f : ℝ) ≤ k := Nat.cast_le.2 matrixInProof_61
  show _ ∈ DepZMODTheory.submoduleSubfield_28 p (DepZMODTheory.depthInProof_3 ι κ φ n s) N y' (((submodulePoints_2 κ n x i ⊓
      submoduleArithmetic κ n i) ⊓ DepZMODTheory.submoduleArithmetic_2 κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (DepZMODTheory.maxInProof_20 k s (i + 1) (x.2.2.1 i
        f) + DepZMODTheory.explicitBounds_12 k s)))
  rw [DepZMODTheory.submoduleSubfieldIdentity_6, DepZMODTheory.submoduleSubfieldIdentity_6, DepZMODTheory.submoduleSubfieldIdentity_6, hDLeG]
  obtain ⟨Z₀, dependsOnInProof_13⟩ : ∃ Z₀, Z₀ = DepZMODTheory.submoduleSubfield_28 p (DepZMODTheory.depthInProof_3 ι κ φ n s) N y'
      (submodulePoints_2 κ n x i) ⊔ DepZMODTheory.submoduleSubfield_28 p
      (DepZMODTheory.depthInProof_3 ι κ φ n s) N y' (submoduleArithmetic κ n i) ⊔
    DepZMODTheory.submoduleSubfield_28 p (DepZMODTheory.depthInProof_3 ι κ φ n s) N y' (DepZMODTheory.submoduleArithmetic_2 κ n) ⊔
        DepZMODTheory.submoduleSubfield_28 p (DepZMODTheory.depthInProof_3 ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (DepZMODTheory.maxInProof_20 k s (i + 1) (g i f) +
          DepZMODTheory.explicitBounds_12 k s))) := ⟨_,
          rfl⟩
  have aevalIdentityAeval : DepZMODTheory.submoduleSubfield_28 p (DepZMODTheory.depthInProof_3 ι κ φ n s) N y' (submodulePoints_2 κ n x i) ≤ Z₀ :=
    dependsOnInProof_13 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have hLeSupOfLeLeftIdentity_2 : DepZMODTheory.submoduleSubfield_28 p (DepZMODTheory.depthInProof_3 ι κ φ n s) N y' (submoduleArithmetic κ n i) ≤ Z₀ := dependsOnInProof_13 ▸
      le_sup_of_le_left
      (le_sup_of_le_left le_sup_right)
  have hLeSupOfLeLeftIdentity : DepZMODTheory.submoduleSubfield_28 p (DepZMODTheory.depthInProof_3 ι κ φ n s) N y' (DepZMODTheory.submoduleArithmetic_2 κ n) ≤
      Z₀ := dependsOnInProof_13 ▸ le_sup_of_le_left le_sup_right
  have valueNonpos : DepZMODTheory.submoduleSubfield_28 p (DepZMODTheory.depthInProof_3 ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (DepZMODTheory.maxInProof_20 k s (i + 1)
          (g i f) + DepZMODTheory.explicitBounds_12 k s))) ≤ Z₀ := dependsOnInProof_13 ▸ le_sup_right
  rw [← dependsOnInProof_13]
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ DepZMODTheory.subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (DepZMODTheory.subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p
        n).toLinearMap),
        fun _ => Iff.rfl⟩
  rw [← map_prod, ← hZImpl]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * DepZMODTheory.explicitBounds_12 k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, DepZMODTheory.explicitBounds_51 k s (a + 1) N := ⟨_, rfl⟩
  have b1Impl : 3 * DepZMODTheory.explicitBounds_12 k s * N < b :=
      by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have b2Impl : (b : ℝ) ≤ 3 * DepZMODTheory.explicitBounds_12 k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * DepZMODTheory.explicitBounds_12 k s * N by positivity)]
  have hAddEqBy : (c : ℝ) ≤ 1 + 2 * DepZMODTheory.explicitBounds_23 k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (DepZMODTheory.rangeLeMul_6 hk i.2.le) inlInr.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : DepZMODTheory.explicitBounds_23 k s (i + 1) * N < DepZMODTheory.explicitBounds_51 k s (i + 1) N + 1 :=
      Nat.lt_floor_add_one _
  have s1 := DepZMODTheory.mulLeAdd_43 hk i.2
  have s2 := DepZMODTheory.mulLeAdd_35 hk i.2
  have hMulLeMulOfNonnegRightIdentity_7 := mul_le_mul_of_nonneg_right s1 inlInr.le
  have hMulLeMulOfNonnegRightIdentity_8 := mul_le_mul_of_nonneg_right s2 inlInr.le
  obtain ⟨E, hE⟩ : ∃ E, DepZMODTheory.explicitBounds_51 k s (i + 1) N = E + b + c := by
    have : b + c ≤ DepZMODTheory.explicitBounds_51 k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ DepZMODTheory.explicitBounds_51 k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨DepZMODTheory.explicitBounds_51 k s (i + 1) N - (b + c), by omega⟩
  have hEImpl : (DepZMODTheory.explicitBounds_51 k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have subalgebraInProof_4 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have b0Impl : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [hEImpl, hq] at hqm
  have hle : ((Submodule.span _
      {U i f} ⊔ submoduleInProof_15 p _ n k r ⊔ null p _ n k r τ γ U i) * submoduleDep p _ _ 1 k) ^
      DepZMODTheory.explicitBounds_51 k s (i + 1) N ≤ Z := by
    rw [hE]
    refine DepZMODTheory.sLeZ (y := k * k) ?_ hI ((DepZMODTheory.arithmeticLeSubmoduleDep i).trans
        (DepZMODTheory.depBound_6 hkkImpl)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact DepZMODTheory.depBound_6 (mul_le_mul_of_nonneg_right hCastLeIdentity
          (by linarith)) (powMemDep (supIdentity_3.1 (logDetGt i i.2 f)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((hZImpl _).2 ?_)
      have hg : DepZMODTheory.maxInProof_20 k s (i + 1) (g i f) = g i f * (DepZMODTheory.explicitBounds_23 k s
          (i + 1) - 2 * DepZMODTheory.explicitBounds_23 k s i - 4 * DepZMODTheory.explicitBounds_12 k s) - 4 *
              DepZMODTheory.explicitBounds_12 k s := by
        rw [DepZMODTheory.maxInProof_20, DepZMODTheory.explicitBounds_55, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤ DepZMODTheory.explicitBounds_23 k s
            (i + 1) - 2 * DepZMODTheory.explicitBounds_23 k s i - 4 * DepZMODTheory.explicitBounds_12 k s by linarith) hOneLeCastIdentity
        linarith
      have := DepZMODTheory.submoduleSubfieldIffSubmoduleDep.2 (hπ i f (DepZMODTheory.maxInProof_20 k s (i + 1) (g i f)) (g i f *
          E) _ _ (le_max_left _ _) (by
        have h1 : (DepZMODTheory.explicitBounds_23 k s (i + 1) - 2 * DepZMODTheory.explicitBounds_23 k s i - 4 *
            DepZMODTheory.explicitBounds_12 k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i f)
        rw [hg]; push_cast; linarith) (mulMemDep (supIdentity_3.2 hC) hR2Impl) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCastLeIdentity subalgebraInProof_4)
            (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [DepZMODTheory.submoduleSubfieldIdentity_6] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le hLeSupOfLeLeftIdentity_2 valueNonpos this
    · rw [submoduleInProof_15, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine zMembership_22 (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) r) (Z := Z.comap
          (LinearMap.mulRight _ C))
        fun a ha => (hZImpl _).2 ?_
      have h1 := depIffSupport_3.1 (DepZMODTheory.powLeSubmoduleDep inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (depIffSupport.1 (DepZMODTheory.powLeSubmoduleDep_2 inf_le_right b hB) a
          ha)
          (by linarith : (0 : ℝ) ≤ k)
      have := DepZMODTheory.submoduleSubfieldIffSubmoduleDep.2 (hY i a _ _
          (by linarith) (mulMemDep (supIdentity_3.2 hC) hR2Impl) (by push_cast; linarith))
      rw [DepZMODTheory.submoduleSubfieldIdentity_6] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le hLeSupOfLeLeftIdentity_2 hLeSupOfLeLeftIdentity this
    · rw [hc]
      refine DepZMODTheory.arithmeticLeZ
          (fun a => DepZMODTheory.explicitBounds_51 k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine powLeZ_2 (Z := Z.comap (LinearMap.mulRight _ C))
          (fun P' hP' => (hZImpl _).2 ?_) ha
      have hC' : C ∈ submoduleDep p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine DepZMODTheory.depBound_6 ?_ hC
        have := mul_le_mul_of_nonneg_left hkkImpl c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _
          (by omega) hC' (mulMemDep (hprodImpl j P' hP') hR2Impl) (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (DepZMODTheory.subfieldInProof_20 p n C),
          mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem
          fun J hJImpl => ?_)).1 (hLeSupOfLeLeftIdentity_2 (DepZMODTheory.submoduleSubfieldIffSubmoduleDep.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine aevalIdentityAeval (leInductionBaseLe_4 x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ submoduleDep p _ _ (valuationLtOne_2 (DepZMODTheory.univFilter_5 κ (⟨j, hjs⟩ : Fin s))) (DepZMODTheory.explicitBounds_36
          k s (i + 1) * N) :=
          depIffSupport.2 fun a ha =>
          (supportIdentitySumLeSumLe (memFilterMemUnivLe (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans
              (depIffSupport.1 hR1 a ha)
        refine DepZMODTheory.depBound_6 ?_ (mulMemDep ((hS J hJImpl).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (DepZMODTheory.addBound_317 hk (show j + 1 < i + 1
            by omega) i.2) inlInr.le
        show _ ≤ DepZMODTheory.explicitBounds_36 k s (j + 1) * N
        linarith
      · refine DepZMODTheory.depBound_6 ?_ (mulMemDep (hS J hJImpl).2.1 hR2Impl)
        have := mul_le_mul_of_nonneg_right (DepZMODTheory.iocBound_6 hk (show j + 1 ≤ i from hj)
            i.2.le) inlInr.le
        show _ ≤ DepZMODTheory.iocInProof k s (j + 1) * N
        linarith
  exact hle (prodMemPow fun a => (Submodule.mem_iInf _).1 (hP a).2 f)

end ExplicitBounds.AtomDepTheory_2
