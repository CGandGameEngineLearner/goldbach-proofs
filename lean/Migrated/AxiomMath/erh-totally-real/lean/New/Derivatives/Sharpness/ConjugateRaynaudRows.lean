import New.Derivatives.Sharpness.FirstExitRows
import New.Derivatives.Field.HalfIdealStar

/-! # A common Frobenius indexing for the two prime kernels of a first exit -/

noncomputable section
open NumberField New
open ERH.VacuumDescent.CubicalFibreModel (reducedCMEmbedding)
open scoped Classical

namespace ERH

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k)
  {s p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- Count the occupied row with a specified initial residue embedding. The
reference need not belong to the CM type, so the complementary prime can
be indexed from the conjugate of the same initial embedding. -/
theorem card_reducedCMEmbedding_at_reference (hq : ¬p ∣ P.q₁ s) (hd : p ≠ P.d)
    (disc : ¬(p : ℤ) ∣ discr k) (σ : P.E s →+* ℂ) (n : ℕ) :
    (Finset.univ.filter fun l : P.Φ s ↦ ∀ a : 𝓞 (P.E s),
      reducedCMEmbedding p (Φ l) a = reducedCMEmbedding p σ a ^ p ^ n).card =
      if (cmFieldWord (P.E s) p).mark ((cmFieldWord (P.E s) p).g^[n] σ) then 1 else 0 := by
  let ρ := (cmFieldWord (P.E s) p).g^[n] σ
  have row (l : P.Φ s) : (∀ a : 𝓞 (P.E s), reducedCMEmbedding p (Φ l) a =
      reducedCMEmbedding p σ a ^ p ^ n) ↔ Φ l = ρ := by
    refine ⟨fun h ↦ eq_of_reducedCMEmbedding_eq P hq disc hd (fun a ↦
      (h a).trans (reducedCMEmbedding_cmFieldWord_g_iterate σ n a).symm),fun h a ↦ ?_⟩
    rw [h]
    exact reducedCMEmbedding_cmFieldWord_g_iterate σ n a
  by_cases mark : (cmFieldWord (P.E s) p).mark ρ
  · rw [ite_eq_left mark]
    change ρ = Φ (InfinitePlace.mk ρ) at mark
    refine Finset.card_eq_one.2 ⟨InfinitePlace.mk ρ,Finset.ext fun l ↦ ?_⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,row]
    exact ⟨fun h ↦ (PlaceEmbedding.mk_Φ l).symm.trans (congrArg InfinitePlace.mk h),
      fun h ↦ h ▸ mark.symm⟩
  · rw [ite_eq_right mark]
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun l _ h ↦ mark ?_)
    rw [← (row l).mp h]
    exact ((cmFieldWord_markEquiv (P.E s) p).symm l).2

/-- With the conjugate initial embedding, the opposite row is occupied at
the exit index itself, without a shift of the row numbers. -/
theorem card_reducedCMEmbedding_conjugate_eq_exit (hq : ¬p ∣ P.q₁ s) (hd : p ≠ P.d)
    (disc : ¬(p : ℤ) ∣ discr k) (τ : P.Φ s) (n : ℕ) :
    (Finset.univ.filter fun l : P.Φ s ↦ ∀ a : 𝓞 (P.E s), reducedCMEmbedding p (Φ l) a =
      reducedCMEmbedding p ((cmFieldWord (P.E s) p).c (Φ τ)) a ^ p ^ n).card =
        if n ∈ P.frobExitSet s p τ then 1 else 0 := by
  let W := cmFieldWord (P.E s) p
  rw [card_reducedCMEmbedding_at_reference P hq hd disc]
  change (if W.mark (W.g^[n] (W.c (Φ τ))) then 1 else 0) = _
  rw [← W.comm.iterate_right n (Φ τ),W.cm,← cmFieldWord_exitTimes_eq_frobExitSet P hq disc hd τ]
  have marked : W.mark (Φ τ) := ((cmFieldWord_markEquiv (P.E s) p).symm τ).2
  have occ : n ∈ W.exitTimes ((cmFieldWord_markEquiv (P.E s) p).symm τ) ↔
      ¬W.mark (W.g^[n] (Φ τ)) := by
    change (0 < n ∧ ¬W.mark (W.g^[n] (Φ τ))) ↔ _
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · simp [marked]
    · simp [pos]
  by_cases m : ¬W.mark (W.g^[n] (Φ τ))
  · rw [ite_eq_left m,ite_eq_left (occ.mpr m)]
  · rw [ite_eq_right m,ite_eq_right (mt occ.mp m)]

/-- The length read from the Raynaud algebra is a period of the same
geometric Frobenius orbit that enters the first-exit radius. -/
theorem cmFieldWord_period_of_residue_card (hq : ¬p ∣ P.q₁ s) (hd : p ≠ P.d)
    (disc : ¬(p : ℤ) ∣ discr k) (σ : P.E s →+* ℂ) {r : ℕ}
    (size : Fintype.card (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp σ)).asIdeal) = p ^ r) :
    Function.IsPeriodicPt (cmFieldWord (P.E s) p).g r σ := by
  apply eq_of_reducedCMEmbedding_eq P hq disc hd
  intro a
  rw [reducedCMEmbedding_cmFieldWord_g_iterate, ← size]
  let q := Ideal.Quotient.mk (placeOfEmb (ιₚ.comp σ)).asIdeal a
  let f := VacuumDescent.CubicalFibreModel.cmPrimeResidue p σ
  exact (map_pow f q _).symm.trans (congrArg f (FiniteField.pow_card q))

/-- At an exit of distance `e`, the tangent column of the chosen partner is
in row `e % r` of the conjugate kernel. -/
theorem reducedCMEmbedding_partner_conjugate_mod (hq : ¬p ∣ P.q₁ s) (hd : p ≠ P.d)
    (disc : ¬(p : ℤ) ∣ discr k) (τ : P.Φ s) {e r : ℕ} (exit : e ∈ P.frobExitSet s p τ)
    (size : Fintype.card (𝓞 (P.E s) ⧸
      (placeOfEmb (ιₚ.comp ((cmFieldWord (P.E s) p).c (Φ τ)))).asIdeal) = p ^ r)
    (a : 𝓞 (P.E s)) :
    reducedCMEmbedding p (Φ (P.partner s p e τ)) a =
      reducedCMEmbedding p ((cmFieldWord (P.E s) p).c (Φ τ)) a ^ p ^ (e % r) := by
  let σ := (cmFieldWord (P.E s) p).c (Φ τ)
  have per := cmFieldWord_period_of_residue_card P hq hd disc σ size
  rw [← reducedCMEmbedding_cmFieldWord_g_iterate σ (e % r) a, per.iterate_mod_apply e,
    reducedCMEmbedding_cmFieldWord_g_iterate, reducedCMEmbedding_partner P hq disc hd τ exit]
  rw [show reducedCMEmbedding p σ a = reducedCMEmbedding p (Φ τ) (star a) from
    reducedCMEmbedding_cmFieldWord_c (Φ τ) a]

/-- The partner's prime and the conjugate reference prime agree. -/
theorem placeOfEmb_partner_eq_conjugate_reference (hq : ¬p ∣ P.q₁ s) (hd : p ≠ P.d)
    (disc : ¬(p : ℤ) ∣ discr k) (τ : P.Φ s) {e : ℕ} (exit : e ∈ P.frobExitSet s p τ) :
    placeOfEmb (ιₚ.comp (Φ (P.partner s p e τ))) =
      placeOfEmb (ιₚ.comp ((cmFieldWord (P.E s) p).c (Φ τ))) := by
  rw [placeOfEmb_partner_of_mem_frobExitSet P hq disc hd τ exit]
  have eq : (cmFieldWord (P.E s) p).c (Φ τ) = (Φ τ).comp (starRingEnd (P.E s)) := by
    ext x
    exact (map_star_complex (Φ τ) x).symm
  rw [eq,← RingHom.comp_assoc,placeOfEmb_comp_star]

omit [PadicPlace p] in
/-- Both kernels have the same cycle length. The isomorphism of residue
fields comes from complex conjugation on the original integral order. -/
theorem raynaud_cycle_length_eq_of_conjugate {w w' : FinPlace (P.E s)} (hw : w' = star w)
    {r r' : ℕ} (h : Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal) = p ^ r)
    (h' : Fintype.card (𝓞 (P.E s) ⧸ w'.asIdeal) = p ^ r') : r = r' := by
  subst w'
  apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
  change p ^ r = p ^ r'
  rw [← h,← h']
  let e := starRingAut (R := 𝓞 (P.E s))
  have eq : w.asIdeal.map e.toRingHom = (star w).asIdeal := by
    change w.asIdeal.map (starRingEnd _) = _
    rw [map_star_eq_comap_star]
    rfl
  exact Fintype.card_congr (Ideal.quotientEquiv _ _ e eq.symm).toEquiv

/-- Use the residue degree at the original mark as a single cycle length
for its kernel and the kernel above every opposite exit. -/
theorem raynaud_length_eq_marked_inertiaDeg (hq : ¬p ∣ P.q₁ s) (hd : p ≠ P.d)
    (disc : ¬(p : ℤ) ∣ discr k) (τ : P.Φ s)
    (partner : Option {e : ℕ // e ∈ P.frobExitSet s p τ}) {r : ℕ} :
    let v := placeOfEmb (ιₚ.comp (Φ τ))
    let σ := partner.elim (Φ τ) fun _ ↦ (cmFieldWord (P.E s) p).c (Φ τ)
    Fintype.card (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp σ)).asIdeal) = p ^ r →
      r = v.asIdeal.inertiaDeg ℤ := by
  intro v σ size
  have orig : Fintype.card (𝓞 (P.E s) ⧸ v.asIdeal) = p ^ v.asIdeal.inertiaDeg ℤ := by
    rw [← v.q_eq_pow_inertiaDeg (natCast_mem_placeOfEmb _), FinPlace.q,
      Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  cases partner with
  | none => exact Nat.pow_right_injective (Fact.out : p.Prime).two_le (size.symm.trans orig)
  | some exit =>
    have conj : placeOfEmb (ιₚ.comp σ) = star v :=
      (placeOfEmb_partner_eq_conjugate_reference P hq hd disc τ exit.property).symm.trans
        (placeOfEmb_partner_of_mem_frobExitSet P hq disc hd τ exit.property)
    exact (raynaud_cycle_length_eq_of_conjugate P conj orig size).symm

end ERH
