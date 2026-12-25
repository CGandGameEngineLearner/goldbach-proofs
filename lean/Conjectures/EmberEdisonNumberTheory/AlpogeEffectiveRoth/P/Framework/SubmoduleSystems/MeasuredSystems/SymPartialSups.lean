module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.OverValuationCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.Ultralimit

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.UltrafilterLeNhdsLimTheory
universe u
variable {R : Type} [CommRing R] {I : Type} (𝒰 : Ultrafilter I) (M : I → MeasuredSubmoduleSystem.{u} R)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem tendstoLimUnder (f : I → ℝ≥0∞) : Tendsto f 𝒰 (𝓝 (limUnder (𝒰 : Filter I) f)) :=
  tendsto_nhds_limUnder ⟨_, (𝒰.map f).le_nhds_lim⟩

def limUnderFilter (A B : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Sub ι) : ℝ≥0∞ :=
  limUnder (𝒰 : Filter I) fun i => (M i).rel (SubmoduleSystem.subInProof_52 A i) (SubmoduleSystem.subInProof_52 B i)

theorem tendstoGtRel_9 (S T : ∀ i, (M i).toSubmoduleSystem.Sub ι) :
    Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (limUnderFilter 𝒰 M (SubmoduleSystem.productSubmodulesSub S) (SubmoduleSystem.productSubmodulesSub T))) := by
  rw [limUnderFilter, SubmoduleSystem.sIdentity_10, SubmoduleSystem.sIdentity_10]
  exact tendstoLimUnder 𝒰 _

theorem submoduleSystemGt_6 : SubmoduleSystemRelSubRelMapData_2 (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem) (limUnderFilter 𝒰 M) where
  relEqZero {ι _ A B} h := by
    obtain ⟨S, rfl⟩ := SubmoduleSystem.bijectiveSub.2 A
    obtain ⟨T, rfl⟩ := SubmoduleSystem.bijectiveSub.2 B
    refine tendsto_nhds_unique (tendstoGtRel_9 𝒰 M S T) ?_
    simp only [fun i => (M i).rel_eq_zero_of_le (SubmoduleSystem.iffSubIffSub.1 h i), tendsto_const_nhds]
  hRelIdentity {ι _} A B := by
    obtain ⟨S, rfl⟩ := SubmoduleSystem.bijectiveSub.2 A
    obtain ⟨T, rfl⟩ := SubmoduleSystem.bijectiveSub.2 B
    rw [← SubmoduleSystem.mapInfSubEq]
    refine tendsto_nhds_unique (tendstoGtRel_9 𝒰 M S (S ⊓ T)) ?_
    simpa only [Pi.inf_apply, MeasuredSubmoduleSystem.rel_inf] using tendstoGtRel_9 𝒰 M S T
  rel_add {ι _ A B C} h h' := by
    obtain ⟨S, rfl⟩ := SubmoduleSystem.bijectiveSub.2 A
    obtain ⟨T, rfl⟩ := SubmoduleSystem.bijectiveSub.2 B
    obtain ⟨V, rfl⟩ := SubmoduleSystem.bijectiveSub.2 C
    refine tendsto_nhds_unique (tendstoGtRel_9 𝒰 M S V) ?_
    simpa only [fun i => (M i).rel_add (SubmoduleSystem.iffSubIffSub.1 h i) (SubmoduleSystem.iffSubIffSub.1 h' i)] using
      (tendstoGtRel_9 𝒰 M S T).add (tendstoGtRel_9 𝒰 M T V)
  rel_map {ι κ _ _} t A B := by
    obtain ⟨S, rfl⟩ := SubmoduleSystem.bijectiveSub.2 A
    obtain ⟨T, rfl⟩ := SubmoduleSystem.bijectiveSub.2 B
    rw [← SubmoduleSystem.subTheoreGt, ← SubmoduleSystem.mapSupSubEq, ← SubmoduleSystem.comapSubmoduleIdentity_9]
    refine tendsto_nhds_unique (tendstoGtRel_9 𝒰 M _ T) ?_
    simpa only [Pi.sup_apply, MeasuredSubmoduleSystem.rel_map] using tendstoGtRel_9 𝒰 M S fun i => (T i).comap t

abbrev pre : MeasuredSubmoduleSystem.{u} R := MeasuredSubmoduleSystem.subringLinearMap (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem) (limUnderFilter 𝒰 M) (submoduleSystemGt_6 𝒰 M)

def sym (N : MeasuredSubmoduleSystem.{u} R) (A B : N.toSubmoduleSystem.Sub ι) : ℝ≥0∞ := N.rel A B + N.rel B A

theorem symBound_6 (N : MeasuredSubmoduleSystem.{u} R) (A B C : N.toSubmoduleSystem.Sub ι) : sym N A C ≤ sym N A B + sym N B C := by
  rw [sym, sym, sym, add_add_add_comm, add_comm (N.rel B A)]
  exact add_le_add (N.relBound_2 A B C) (N.relBound_2 C B A)

theorem tendstoGtSym_2 (S T : ∀ i, (M i).toSubmoduleSystem.Sub ι) :
    Tendsto (fun i => sym (M i) (S i) (T i)) 𝒰 (𝓝 (sym (pre 𝒰 M) (SubmoduleSystem.productSubmodulesSub S) (SubmoduleSystem.productSubmodulesSub T))) :=
  (tendstoGtRel_9 𝒰 M S T).add (tendstoGtRel_9 𝒰 M T S)

theorem symBound_4 {N : MeasuredSubmoduleSystem.{u} R} {T : ℕ → N.toSubmoduleSystem.Sub ι} {B : N.toSubmoduleSystem.Sub ι}
    (hB : Tendsto (fun n => sym N (T n) B) atTop (𝓝 0)) {j : ℕ} {δ : ℝ≥0∞}
    (h : ∀ n ≥ j, sym N (T j) (T n) ≤ δ) : sym N (T j) B ≤ δ := by
  refine ge_of_tendsto (x := atTop) (f := fun n => δ + sym N (T n) B) (by simpa using hB.const_add δ) ?_
  exact (eventually_ge_atTop j).mono fun n hn => (symBound_6 N _ _ _).trans (add_le_add (h n hn) le_rfl)

theorem symBound_5 {N : MeasuredSubmoduleSystem.{u} R} (T : ℕ → N.toSubmoduleSystem.Sub ι) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (m : ℕ∞) (hm : m = ⊤ → N.IsComplete) (h : ∀ n : ℕ, n < m → ∀ j ≤ n, sym N (T j) (T n) ≤ δ j) :
    ∃ B, ∀ j : ℕ, j < m → sym N (T j) B ≤ δ j := by
  induction m using ENat.recTopCoe with
  | top =>
    have tail : ∀ j, ∀ n ≥ j, sym N (T j) (T n) ≤ δ j := fun j n hn => h n (ENat.natCast_lt_top n) j hn
    obtain ⟨B, hB⟩ := (hm rfl).existsLimSig T fun ε hε => by
      obtain ⟨k, hk⟩ := (ENNReal.tendsto_atTop_zero.1 hδ) ε hε
      refine ⟨k, fun a ha b hb => ?_⟩
      rcases le_total a b with l | l
      · exact (le_self_add.trans (tail a b l)).trans (hk a ha)
      · exact (le_add_self.trans (tail b a l)).trans (hk b hb)
    exact ⟨B, fun j _ => symBound_4 hB (tail j)⟩
  | coe m =>
    refine ⟨T (m - 1), fun j hj => ?_⟩
    have hj' : j < m := by exact_mod_cast hj
    exact h (m - 1) (by exact_mod_cast (by omega : m - 1 < m)) j (by omega)

theorem symBound_3 (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).IsComplete)
    (S : ℕ → ∀ i, (M i).toSubmoduleSystem.Sub ι) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ n, ∀ j ≤ n, sym (pre 𝒰 M) (SubmoduleSystem.productSubmodulesSub (S j)) (SubmoduleSystem.productSubmodulesSub (S n)) < δ j) :
    ∃ B, ∀ j, sym (pre 𝒰 M) (SubmoduleSystem.productSubmodulesSub (S j)) B ≤ δ j := by
  obtain ⟨s, hs, hc⟩ := hc
  have isOpenMemTarget : ∀ n, ∀ᶠ i in (𝒰 : Filter I), ∀ j ≤ n, sym (M i) (S j i) (S n i) ≤ δ j := fun n =>
    (Set.finite_le_nat n).eventually_all.2 fun j hj =>
      ((tendstoGtSym_2 𝒰 M (S j) (S n)).eventually_lt_const (h n j hj)).mono fun _ => le_of_lt
  obtain ⟨m, hm, hp⟩ := existsFilter_3 𝒰 (fun n i => i ∈ s n ∧ ∀ j ≤ n, sym (M i) (S j i) (S n i) ≤ δ j)
    fun n => Eventually.and (hs n) (isOpenMemTarget n)
  choose B hB using fun i => symBound_5 (fun n => S n i) hδ (m i)
    (fun e => hc i fun n => (hp i n (e ▸ ENat.natCast_lt_top n)).1) fun n hn => (hp i n hn).2
  refine ⟨SubmoduleSystem.productSubmodulesSub B, fun j => le_of_tendsto (tendstoGtSym_2 𝒰 M (S j) B) ?_⟩
  exact (hm (j + 1)).mono fun i hi => hB i j (lt_of_lt_of_le (by exact_mod_cast j.lt_succ_self) hi)

theorem rangeBoundSym {N : MeasuredSubmoduleSystem.{u} R} {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0)) (pos : ∀ j, 0 < δ j)
    (h : ∀ ι [Fintype ι] (A : ℕ → N.toSubmoduleSystem.Sub ι), (∀ n, ∀ j ≤ n, sym N (A j) (A n) < δ j) →
      ∃ B, ∀ j, sym N (A j) B ≤ δ j) : N.IsComplete := by
  refine MeasuredSubmoduleSystem.cauchySeqTendstoConstNhds fun ι _ A hA => ?_
  have rangeBound_2 : ∀ j, ∃ k, ∀ a ≥ k, ∀ b ≥ k, sym N (A a) (A b) < δ j := fun j => by
    obtain ⟨ε, h₀, h₁⟩ := exists_between (pos j)
    obtain ⟨k, hk⟩ := hA (ε / 2) (ENNReal.half_pos h₀.ne')
    refine ⟨k, fun a ha b hb => lt_of_le_of_lt ?_ h₁⟩
    exact (add_le_add (hk a ha b hb) (hk b hb a ha)).trans_eq (ENNReal.add_halves ε)
  choose k₀ hk₀ using rangeBound_2
  have hPartialSupsEqLePartialSupsOfLe : ∀ {j n}, j ≤ n → k₀ j ≤ partialSups k₀ n := fun l => le_partialSups_of_le k₀ l
  obtain ⟨B, hB⟩ := h ι (fun n => A (partialSups k₀ n)) fun n j l => hk₀ j _ (hPartialSupsEqLePartialSupsOfLe le_rfl) _ (hPartialSupsEqLePartialSupsOfLe l)
  refine ⟨B, ENNReal.tendsto_atTop_zero.2 fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := ENNReal.tendsto_atTop_zero.1 hδ (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨k₀ j, fun n hn => (symBound_6 N _ (A (partialSups k₀ j)) B).trans ?_⟩
  refine le_trans (add_le_add (hk₀ j _ hn _ (hPartialSupsEqLePartialSupsOfLe le_rfl)).le (hB j)) ?_
  exact (add_le_add (hj j le_rfl) (hj j le_rfl)).trans_eq (ENNReal.add_halves ε)

theorem preInProof_4 (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).IsComplete) :
    (pre 𝒰 M).IsComplete := by
  refine rangeBoundSym ENNReal.tendsto_inv_nat_nhds_zero (fun j => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top j))
    fun ι _ A hA => ?_
  choose S hS using fun n => SubmoduleSystem.bijectiveSub.2 (A n)
  obtain rfl : A = fun n => SubmoduleSystem.productSubmodulesSub (S n) := funext fun n => (hS n).symm
  exact symBound_3 𝒰 M hc S ENNReal.tendsto_inv_nat_nhds_zero hA

theorem surjectiveEqRel (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).IsComplete) :
    ∃ (N : CompleteMeasuredSubmoduleSystem.{u} R) (φ : (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Hom N.toSubmoduleSystem), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toSubmoduleSystem.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (SubmoduleSystem.productSubmodulesSub S)) (φ.app ι (SubmoduleSystem.productSubmodulesSub T)))) := by
  obtain ⟨N, φ, hs, h⟩ := (pre 𝒰 M).surjectiveEqRel (preInProof_4 𝒰 M hc)
  exact ⟨N, φ, hs, fun ι _ S T => (h ι _ _).symm ▸ tendstoGtRel_9 𝒰 M S T⟩

end ArithmeticProofFramework.UltrafilterLeNhdsLimTheory
