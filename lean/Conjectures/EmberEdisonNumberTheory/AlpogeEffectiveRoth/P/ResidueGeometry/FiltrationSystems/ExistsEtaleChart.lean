module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.IsBigOCompTendsto

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace ArithmeticProofFramework.Ultralimits.OfDiscreteFiniteIcoTheory
open ResidueGeometry (coordIndex coordVar)

theorem coordGt_3 {π : Type} [Fintype π] [DecidableEq π] (q : π → ℕ) [∀ p, NeZero (q p)] (hq : ∀ p, 2 ≤ q p)
    (idx : π ↪ ℕ) : IsUniformLocal fun ω p => coordVar (q p) (idx p) ω := by
  have h₁ : ∀ p, IsUniformLocal (coordVar (q p) (idx p)) := fun p =>
    (ResidueGeometry.iffCardSubmoduleIndep.1 (ResidueGeometry.coordGt (hq p) (σ := Unit) ⟨fun _ => idx p, fun _ _ _ => rfl⟩)).1 ()
  refine ResidueGeometry.iffCardSubmoduleIndep.2 ⟨h₁, fun p => (h₁ p).1, fun c => ?_⟩
  have hinj : Function.Injective fun p => coordIndex (q p) (idx p) := fun p p' h => idx.injective (congrArg Prod.snd h)
  have hind : iIndepFun (fun (n : MixedAlphabetIndex) (ω : MixedSampleSpace) => ω n) productUniformMeasure :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h := (hind.precomp hinj).measure_inter_preimage_eq_mul Finset.univ
    (sets := fun p => {a | ((a : ℕ) : ZMod (q p)) = c p}) fun _ _ => MeasurableSet.of_discrete
  simp only [eventProbability, measureReal_def, ← ENNReal.toReal_prod]
  refine congrArg ENNReal.toReal (Eq.trans (congrArg productUniformMeasure ?_) h)
  ext ω
  simp [coordVar]

theorem measureIdentity_16 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {E : MixedSampleSpace → ∀ α, ZMod (q α)} (h : IsUniformLocal E) :
    productUniformMeasure.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun α => measureInProof_6 (q α) := by
  have := fun α => isProbabilityMeasureMeasure (u := q α) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, map_measureReal_apply (measurableInProof l) MeasurableSet.of_discrete]
  have hc : ∀ α, (Set.Ico (0 : ℤ) (q α)).ncard = q α := fun α => by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset]
    simp
  simp only [← measureReal_def, uniformOnEqNcard_2 (Set.finite_Ico _ _), hc]
  by_cases hinImpl : ∀ α, c α ∈ Set.Ico (0 : ℤ) (q α)
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod (q α))} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun α => ⟨fun h' => by rw [← h', Int.cast_natCast, ZMod.natCast_zmod_val], fun h' => ?_⟩
      rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (hinImpl α).1 (hinImpl α).2]
    rw [e]
    refine (h.2 _).trans ?_
    simp [hinImpl]
  · obtain ⟨α, hα⟩ := not_forall.1 hinImpl
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty, Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα])]

variable {κ σ ι : Type} [Fintype κ] [Fintype σ] [DecidableEq ι] (detEqFromCols : σ → ι) (c : κ → ι) {Q : κ → ℕ}

theorem flatLeCard (hQ : ∀ b, 2 ≤ Q b) (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ F : MixedSampleSpace → σ → ℤ, Loc F ∧ (productUniformMeasure.map F = Measure.pi fun α => measureInProof_6 (∏ b with c b = detEqFromCols α, Q b : ℕ)) ∧
      ∀ b α, detEqFromCols α = c b → ∀ ω ω' : MixedSampleSpace, ω (coordIndex (Q b) (idx (b, α))) = ω' (coordIndex (Q b) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b] := by
  classical
  have e : ∀ α, ∏ b with c b = detEqFromCols α, Q b = ∏ b : {b // c b = detEqFromCols α}, Q b := fun α =>
    Finset.prod_subtype _ (by simp) _
  simp only [e]
  have : ∀ b, NeZero (Q b) := fun b => ⟨by have := hQ b; omega⟩
  have : ∀ α, NeZero (∏ b : {b // c b = detEqFromCols α}, Q b) := fun α => ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let evalLeN := fun α => ZMod.prodEquivPi (fun b : {b // c b = detEqFromCols α} => Q b) fun b b' h => hc (Subtype.coe_ne_coe.2 h)
  let comapFiniteIndex : (Σ α, {b // c b = detEqFromCols α}) ↪ ℕ := ⟨fun p => idx (p.2, p.1), by
    rintro ⟨α, b, hb⟩ ⟨α', b', hb'⟩ h
    obtain ⟨rfl, rfl⟩ : b = b' ∧ α = α' := Prod.ext_iff.1 (idx.injective h)
    rfl⟩
  have hE := (coordGt_3 (fun p : Σ α, {b // c b = detEqFromCols α} => Q p.2) (fun p => hQ _) comapFiniteIndex).comp (ResidueGeometry.uniqueApplySymmApply
    ((Equiv.piCurry fun α (b : {b // c b = detEqFromCols α}) => ZMod (Q b)).trans
      (Equiv.piCongrRight fun α => (evalLeN α).symm.toEquiv)))
  refine ⟨_, hE.1.comp fun x α => ((x α).val : ℤ), measureIdentity_16 hE, fun b α hb ω ω' h => ?_⟩
  have hrootsInProof_9 : ∀ x, (((ZMod.val x : ℕ) : ℤ) : ZMod (Q b)) = evalLeN α x ⟨b, hb.symm⟩ := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_val]
    exact ((ZMod.prodEquivPi_apply (fun b : {b // c b = detEqFromCols α} => Q b) _ x ⟨b, hb.symm⟩).trans
      (ZMod.castHom_apply _)).symm
  have key : ∀ ω : MixedSampleSpace, ((((evalLeN α).symm fun b => coordVar (Q b) (idx (b, α)) ω).val : ℤ) : ZMod (Q b)) =
      coordVar (Q b) (idx (b, α)) ω := fun ω => by
    have := congrFun ((evalLeN α).apply_symm_apply fun b => coordVar (Q b) (idx (b, α)) ω) ⟨b, hb.symm⟩
    exact (hrootsInProof_9 _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [coordVar, h]

theorem exists_etaleChart {Z : σ → MixedSampleSpace → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b, 2 ≤ Q b)
    (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ g : subgroupEquiv, ∀ b α, detEqFromCols α = c b → ∀ h : subgroupEquiv,
      (∀ ω, (g⁻¹ * h * g : subgroupEquiv).1 ω (coordIndex (Q b) (idx (b, α))) = ω (coordIndex (Q b) (idx (b, α)))) →
      productUniformMeasure.real {ω | ¬ Z α ω ≡ moveVar h (Z α) ω [ZMOD Q b]} ≤
        2 * fderivEqAdd (productUniformMeasure.map fun ω α => Z α ω % (∏ b with c b = detEqFromCols α, Q b : ℕ))
          (Measure.pi fun α => measureInProof_6 (∏ b with c b = detEqFromCols α, Q b : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := flatLeCard detEqFromCols c hQ hc idx
  have locInProof_68 : Loc fun ω α => Z α ω % (∏ b with c b = detEqFromCols α, Q b : ℕ) :=
    (ResidueGeometry.Loc.productSubmodules l).comp fun x α => x α % (∏ b with c b = detEqFromCols α, Q b : ℕ)
  obtain ⟨g, hg⟩ := realBound_2 lF locInProof_68
  rw [hF, absSubCommMeasureEq] at hg
  refine ⟨g, fun b α hb h hh => ?_⟩
  set supportLeLog : MixedSampleSpace → Prop := fun ω => moveVar g F ω ≠ fun α => Z α ω % (∏ b with c b = detEqFromCols α, Q b : ℕ) with hUnivGtGood
  have hLocIdentity_21 : Loc supportLeLog := ((lF.locInProof g).evalEqZero locInProof_68).comp fun v => v.1 ≠ v.2
  have hgood : ∀ ω, ¬ supportLeLog ω → F (g.1.symm ω) α ≡ Z α ω [ZMOD Q b] := fun ω hω => by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    refine (Int.mod_modEq _ _).of_dvd (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ ?_))
    simp [hb]
  have hsub : {ω | ¬ Z α ω ≡ moveVar h (Z α) ω [ZMOD Q b]} ⊆ {ω | supportLeLog ω} ∪ {ω | moveVar h supportLeLog ω} := fun ω hω => by
    by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    refine hω ((hgood ω h₁).symm.trans ((hres b α hb _ _ ?_).trans (hgood _ h₂)))
    rw [← hh (g.1.symm (h.1.symm ω))]
    simp [Equiv.Perm.inv_def]
  have homogeneousComponentMemMove : productUniformMeasure.real {ω | moveVar h supportLeLog ω} = productUniformMeasure.real {ω | supportLeLog ω} := ResidueGeometry.locIdentity_2 h hLocIdentity_21
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [homogeneousComponentMemMove, two_mul]
  exact add_le_add hg hg

end ArithmeticProofFramework.Ultralimits.OfDiscreteFiniteIcoTheory
