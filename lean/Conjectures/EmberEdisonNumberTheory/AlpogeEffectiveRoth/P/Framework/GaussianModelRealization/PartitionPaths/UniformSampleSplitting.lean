module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.UniformDyadicSamples
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.BlockCopies
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.ElimInr
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.LogLePow

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {I I' J : Finset BinaryIndex} {j : ℕ}

def UniformDyadicSample.split (h : I ⊆ J) (h' : I' ⊆ J) (ω : UniformDyadicSample J j) : UniformDyadicSample I j × UniformDyadicSample I' j := (ω.restrict h, ω.restrict h')

theorem UniformDyadicSample.injectiveInProof_25 (h : I ⊆ J) (h' : I' ⊆ J) (hJImpl : J ⊆ I ∪ I') :
    Function.Injective (UniformDyadicSample.split h h' : UniformDyadicSample J j → _) := by
  intro ω ω' e
  refine Subtype.ext (funext fun i => funext fun n => ?_)
  rcases mem_union.1 (hJImpl n.2) with hn | hn
  · exact congrArg (fun η : UniformDyadicSample I j × UniformDyadicSample I' j => η.1.1 i ⟨n, hn⟩) e
  · exact congrArg (fun η : UniformDyadicSample I j × UniformDyadicSample I' j => η.2.1 i ⟨n, hn⟩) e

private theorem UniformDyadicSample.labIff {Y : SamplePartition BinaryIndex} {ω ω' : UniformDyadicSample I j} :
    ω.lab Y = ω'.lab Y ↔ ∀ i, Y (extendByZero I (ω.1 i)) (extendByZero I (ω'.1 i)) := by
  simp only [funext_iff, UniformDyadicSample.lab, idealInclusion, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact forall_congr' fun _ => ⟨fun h => (h _).2 (Y.refl _), fun h _ => ⟨Y.trans (Y.symm h), Y.trans h⟩⟩

theorem UniformDyadicSample.labIffFinrankBound (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : SamplePartition BinaryIndex} (hY : Y.IsSupportedOn I) (hY' : Y'.IsSupportedOn I') (ω ω' : UniformDyadicSample J j) :
    ω.lab (Y ⊓ Y') = ω'.lab (Y ⊓ Y') ↔
      (ω.restrict h).lab Y = (ω'.restrict h).lab Y ∧ (ω.restrict h').lab Y' = (ω'.restrict h').lab Y' := by
  rw [← UniformDyadicSample.labIffFinrankBound_2 h hY, ← UniformDyadicSample.labIffFinrankBound_2 h' hY']
  simp only [UniformDyadicSample.labIff]
  exact forall_and

private theorem univImage_17 (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : SamplePartition BinaryIndex} (hY : Y.IsSupportedOn I) (hY' : Y'.IsSupportedOn I') :
    #(univ.image (UniformDyadicSample.lab (Y ⊓ Y') : UniformDyadicSample J j → OnePointZModCondition J j)) ≤
      #(univ.image (UniformDyadicSample.lab Y : UniformDyadicSample I j → OnePointZModCondition I j)) *
        #(univ.image (UniformDyadicSample.lab Y' : UniformDyadicSample I' j → OnePointZModCondition I' j)) := by
  let pair (ω : UniformDyadicSample J j) := ((ω.restrict h).lab Y, (ω.restrict h').lab Y')
  have hfac : Function.FactorsThrough (UniformDyadicSample.lab (Y ⊓ Y')) pair := fun ω ω' e =>
    (UniformDyadicSample.labIffFinrankBound h h' hY hY' ω ω').2 (Prod.ext_iff.1 e)
  rw [← card_product]
  refine card_le_card_of_surjOn (Function.extend pair (UniformDyadicSample.lab (Y ⊓ Y')) fun _ _ => ∅) fun z hz => ?_
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hz
  exact ⟨pair ω, mem_coe.2 (mem_product.2 ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩),
    hfac.extend_apply _ ω⟩

private theorem univImage_18 (hj : #I ≤ j) (Y : SamplePartition BinaryIndex) :
    (0 : ℝ) < #(univ.image (UniformDyadicSample.lab Y : UniformDyadicSample I j → OnePointZModCondition I j)) :=
  have := UniformDyadicSample.nonempty_of_isPushforward hj
  Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _))

theorem subringLeLogUniv (I I' : Finset BinaryIndex) (hd : Disjoint I I') : ∃ C : ℝ, ∀ (j : ℕ), #(I ∪ I') ≤ j →
    ∀ Y Y' : SamplePartition BinaryIndex, Y.IsSupportedOn I → Y'.IsSupportedOn I' →
      logUniv_2 (Y ⊓ Y') (I ∪ I') j ≤ logUniv_2 Y I j + logUniv_2 Y' I' j ∧
      logUniv_2 Y I j + logUniv_2 Y' I' j ≤ logUniv_2 (Y ⊓ Y') (I ∪ I') j + C * (j + 1) := by
  obtain ⟨C, hC⟩ := elimInrBound I
  obtain ⟨C', hC'⟩ := elimInrBound I'
  obtain ⟨C'', hC''⟩ := elimInrBound (I ∪ I')
  refine ⟨C + C' + C'', fun j hj Y Y' hY hY' => ⟨?_, ?_⟩⟩
  · have hI := (card_le_card (subset_union_left (s₂ := I'))).trans hj
    have hI' := (card_le_card (subset_union_right (s₁ := I))).trans hj
    rw [logUniv_2, logUniv_2, logUniv_2, ← Real.log_mul (univImage_18 hI Y).ne' (univImage_18 hI' Y').ne', ← Nat.cast_mul]
    exact Real.log_le_log (univImage_18 hj _)
      (Nat.cast_le.2 (univImage_17 subset_union_left subset_union_right hY hY'))
  · have h₁ := (abs_le.1 (hC Y j ((card_le_card subset_union_left).trans hj))).2
    have h₂ := (abs_le.1 (hC' Y' j ((card_le_card subset_union_right).trans hj))).2
    have h₃ := (abs_le.1 (hC'' (Y ⊓ Y') j hj)).1
    rw [unionEqAdd_2 hd hY hY'] at h₃
    linarith

private theorem logUnivIdentity_2 : logUniv_2 (coordinatePartition I) I j = submoduleRatFunc I j := by
  have hinj : Function.Injective (UniformDyadicSample.lab (coordinatePartition I) : UniformDyadicSample I j → OnePointZModCondition I j) := fun ω ω' e =>
    Subtype.ext <| funext fun i => funext fun n => by
      simpa [extendByZero] using ElimCondition.valuationBoundIff.1 (UniformDyadicSample.labIff.1 e i) n n.2
  rw [logUniv_2, card_image_of_injective _ hinj, card_univ, submoduleRatFunc]

private theorem logUnivBound (hj : #I ≤ j) (Y : SamplePartition BinaryIndex) : logUniv_2 Y I j ≤ submoduleRatFunc I j :=
  Real.log_le_log (univImage_18 hj Y) (Nat.cast_le.2 card_image_le)

private theorem cardStrictBound_11 (hj : #I ≤ j) : (0 : ℝ) < Fintype.card (UniformDyadicSample I j) :=
  Nat.cast_pos.2 (Fintype.card_pos_iff.2 (UniformDyadicSample.nonempty_of_isPushforward hj))

private theorem cardBound_89 : Fintype.card (UniformDyadicSample I j) ≤ Fintype.card (MatrixAckData I) ^ 2 ^ j := by
  have := Fintype.card_le_of_injective (fun ω : UniformDyadicSample I j => ω.1) Subtype.val_injective
  rwa [Fintype.card_fun, Fintype.card_fin] at this

private theorem addLeCard_11 (hd : Disjoint I I') : ∃ c : ℕ, ∀ j : ℕ, #(I ∪ I') + 1 ≤ j →
    (Fintype.card (UniformDyadicSample I j) * Fintype.card (UniformDyadicSample I' j) : ℝ) ≤ (2 ^ j) ^ c * Fintype.card (UniformDyadicSample (I ∪ I') j) := by
  obtain ⟨C, hC⟩ := subringLeLogUniv I I' hd
  refine ⟨⌈4 * |C|⌉₊, fun j hj => ?_⟩
  have hJImpl : #(I ∪ I') ≤ j := by omega
  have hI := cardStrictBound_11 ((card_le_card subset_union_left).trans hJImpl)
  have hI' := cardStrictBound_11 ((card_le_card subset_union_right).trans hJImpl)
  have h := (hC j hJImpl (coordinatePartition I) (coordinatePartition I') le_rfl le_rfl).2
  rw [logUnivIdentity_2, logUnivIdentity_2] at h
  have hconst : C * (j + 1) ≤ ⌈4 * |C|⌉₊ * (j * Real.log 2) := by
    have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.2 (by omega)
    have differentiableOnEqExp : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc C * (j + 1) ≤ |C| * (j + j) := by gcongr; exact le_abs_self C
      _ = 4 * |C| * (j * (1 / 2)) := by ring
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  rw [← Real.log_le_log_iff (mul_pos hI hI') (mul_pos (by positivity) (cardStrictBound_11 hJImpl)),
    Real.log_mul hI.ne' hI'.ne', Real.log_mul (by positivity) (cardStrictBound_11 hJImpl).ne', Real.log_pow, Real.log_pow]
  exact h.trans ((add_le_add (logUnivBound hJImpl _) hconst).trans_eq (add_comm _ _))

open Classical in
theorem equivLtCard (h : I ⊆ J) (h' : I' ⊆ J) (hd : Disjoint I I') (hJImpl : J ⊆ I ∪ I') :
    ∃ C : ℕ, ∀ j : ℕ, #J + 1 ≤ j → ∃ (m lo hi : ℕ) (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))),
      0 < lo ∧ m ≤ (2 ^ j) ^ C ∧
      (1 - 1 / 2 ^ j : ℝ) * m * Fintype.card (UniformDyadicSample J j) ≤
        lo * (Fintype.card (UniformDyadicSample I j) * Fintype.card (UniformDyadicSample I' j)) ∧
      (hi : ℝ) * (Fintype.card (UniformDyadicSample I j) * Fintype.card (UniformDyadicSample I' j)) ≤
        (1 + 1 / 2 ^ j : ℝ) * m * Fintype.card (UniformDyadicSample J j) ∧
      ∀ (a : UniformDyadicSample I j) (a' : UniformDyadicSample I' j),
        #{c | ∃ ω : UniformDyadicSample J j, ((g c).1 • ω.restrict h, (g c).2 • ω.restrict h') = (a, a')} ∈ Set.Icc lo hi := by
  obtain rfl : J = I ∪ I' := hJImpl.antisymm (union_subset h h')
  obtain ⟨c, hc⟩ := addLeCard_11 hd
  let D := Fintype.card (MatrixAckData I) * Fintype.card (MatrixAckData I')
  refine ⟨c + D + 5, fun j hj => ?_⟩
  have hDisjointIdentity : #(I ∪ I') ≤ j := by omega
  have hk : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
  set N : ℝ := Fintype.card (UniformDyadicSample I j) * Fintype.card (UniformDyadicSample I' j) with hN
  have inlInr : 0 < N :=
    mul_pos (cardStrictBound_11 ((card_le_card h).trans hDisjointIdentity)) (cardStrictBound_11 ((card_le_card h').trans hDisjointIdentity))
  have transcendentalZMod : N ≤ (D : ℝ) ^ 2 ^ j := by
    rw [hN, Nat.cast_mul, mul_pow]
    exact_mod_cast Nat.mul_le_mul cardBound_89 cardBound_89
  let p : ℝ := Fintype.card (UniformDyadicSample (I ∪ I') j) / N
  have hp0 : 0 < p := div_pos (cardStrictBound_11 hDisjointIdentity) inlInr
  have coprimeCard : p * N = Fintype.card (UniformDyadicSample (I ∪ I') j) := div_mul_cancel₀ _ inlInr.ne'
  have helimInProof : 1 ≤ ((2 ^ j : ℕ) : ℝ) ^ c * p := by
    rw [← mul_div_assoc, one_le_div inlInr, Nat.cast_pow, Nat.cast_two]
    exact hc j hj
  have hε : (0 : ℝ) < 1 / 2 ^ j := by positivity
  have hε' : (1 / 2 ^ j : ℝ) < 1 := (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega))
  have hm := ExistsSmulEqAbsExpSubOneSubIdLeTheory.logLePow_23 hk inlInr transcendentalZMod helimInProof
  set m := (2 ^ j) ^ (c + D + 5)
  have hm0 : (0 : ℝ) < m := by positivity
  rw [Nat.cast_pow 2 j, Nat.cast_two] at hm
  obtain ⟨g, hg⟩ := ExistsSmulEqAbsExpSubOneSubIdLeTheory.iccMembership_5 (Equiv.Perm (Fin (2 ^ j)))
    (S := univ.map ⟨UniformDyadicSample.split h h', UniformDyadicSample.injectiveInProof_25 h h' hJImpl⟩) (p := p) (by rw [card_map, card_univ, coprimeCard])
    hε hε'.le hm
  refine ⟨m, ⌈(1 - 1 / 2 ^ j) * (m * p)⌉₊, ⌊(1 + 1 / 2 ^ j) * (m * p)⌋₊, g,
    Nat.ceil_pos.2 (mul_pos (sub_pos.2 hε') (mul_pos hm0 hp0)), le_rfl, ?_, ?_, fun a a' => ?_⟩
  · rw [← coprimeCard, ← mul_assoc _ p, mul_assoc _ (m : ℝ) p]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) inlInr.le
  · rw [← coprimeCard, ← mul_assoc _ p, mul_assoc _ (m : ℝ) p]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) inlInr.le
  · convert hg (a, a') using 4
    simp [UniformDyadicSample.split]

end ArithmeticProofFramework.FlatRealization
