import New.Derivatives.Divisibility.PatternCountObjects

/-! # Unramified row exponents at the auxiliary prime -/

noncomputable section

open New NumberField MvPowerSeries WithPiTopology Finset
open scoped Classical

namespace ERH.AuxPrimeMarked

/-- Relabel an exponent on the local marked coordinates by the row names of the block. -/
private theorem rename_varietySum_equiv {p : ℕ} [Fact p.Prime] {M R : Type} [Fintype M] [Fintype R]
    (v : M ≃ R) (ptn : M → ℕ → M) (l : M → ℕ → ℕ → valRingCp p) :
    rename v (varietySum ptn l) = varietySum (fun r e ↦ v (ptn (v.symm r) e)) (fun r ↦ l (v.symm r)) := by
  rw [varietySum, map_sum, varietySum]
  refine Fintype.sum_equiv v _ _ fun r ↦ ?_
  let Z (i : M) := (X (v i) : MvPowerSeries R (valRingCp p))
  have hZ : ∀ i, constantCoeff (Z i) = 0 := fun i ↦ constantCoeff_X _
  have hsubst : HasSubst Z := hasSubst_of_constantCoeff_zero hZ
  have h := (hasSum_varietyLabelSum ptn l r).map (substAlgHom hsubst)
    (by simpa only [coe_substAlgHom] using continuous_subst_of_constantCoeff_eq_zero hZ)
  simp only [Function.comp_def, coe_substAlgHom, subst_smul hsubst, subst_pow hsubst,
    subst_mul hsubst, subst_X hsubst] at h
  rw [rename_eq_subst]
  refine h.unique ((hasSum_varietyLabelSum (fun y e ↦ v (ptn (v.symm y) e)) (fun y ↦ l (v.symm y)) (v r)).congr_fun ?_)
  intro x
  simp [Z]

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) [PadicPlace P.d] {R : Type} [Fintype R]

/-- A local marked Frobenius word in the physical CM embeddings, its Cartier recurrence and
the finite model of its exponent modulo the residue characteristic. -/
structure UnramifiedRowChart (place : R → P.Φ s) (Ξ : MvPowerSeries R (valRingCp P.d)) where
  Emb : Type
  [finiteEmb : Fintype Emb]
  word : NativeCMWord Emb
  name : word.Mark ≃ R
  reading : Emb → (P.E s →+* ℂ)
  frobenius : ∀ y, reading (word.g y) = (cmFieldWord (P.E s) P.d).g (reading y)
  conjugation : ∀ y, reading (word.c y) = (cmFieldWord (P.E s) P.d).c (reading y)
  mark : ∀ y, word.mark y ↔ (cmFieldWord (P.E s) P.d).mark (reading y)
  place_reading : ∀ y : word.Mark, reading y.val = Φ (place (name y))
  Y : Emb → MvPowerSeries word.Mark (valRingCp P.d)
  center : ∀ y, (P.d : valRingCp P.d) ∣ constantCoeff (Y y)
  recurrence : ∀ y, C (P.d : valRingCp P.d) ∣ Y (word.g y) -
    ((if h : word.mark (word.g y) then X (⟨word.g y, h⟩ : word.Mark) else 0) + (Y y) ^ P.d)
  terms : ℕ
  src : Fin terms → Emb
  exp : Fin terms → ℕ
  a : Fin terms → valRingCp P.d
  a' : Fin terms → valRingCp P.d
  model : C (P.d : valRingCp P.d) ∣ rename name.symm Ξ - ∑ i,
    let A := Y (src i) ^ P.d ^ exp i * Y (word.c (word.g^[exp i] (src i)))
    C (a i) * A + C (a' i) * A ^ P.d

attribute [instance] UnramifiedRowChart.finiteEmb

variable {P s} {place : R → P.Φ s} {Ξ : MvPowerSeries R (valRingCp P.d)}

omit [Fintype R] in
/-- All exits and partners of the local word can be read at the physical marks from the
one-step embedding comparisons, even though the prime ramifies elsewhere in the CM field. -/
theorem UnramifiedRowChart.exit_partner (A : UnramifiedRowChart P s place Ξ)
    (hunit : ∀ r, ‖ιₚ (Φ (place r) (P.rE s))‖ = 1) (y : A.word.Mark) {e : ℕ} (he : e ∈ A.word.exitTimes y) :
    e ∈ P.frobExitSet s P.d (place (A.name y)) ∧
      place (A.name (A.word.partner e y)) = P.partner s P.d e (place (A.name y)) := by
  let W := cmFieldWord (P.E s) P.d
  let j (r : A.word.Mark) : W.Mark := ⟨A.reading r.val, (A.mark r.val).1 r.property⟩
  have hj (r : A.word.Mark) : j r = (cmFieldWord_markEquiv (P.E s) P.d).symm (place (A.name r)) :=
    Subtype.ext (A.place_reading r)
  have hiter : A.reading (A.word.g^[e] y.val) = W.g^[e] (A.reading y.val) :=
    Function.Semiconj.iterate_right A.frobenius e y.val
  have heW : e ∈ W.exitTimes (j y) := ⟨he.1, by
    change ¬W.mark (W.g^[e] (A.reading y.val))
    rw [← hiter, ← A.mark]
    exact he.2⟩
  have hcop := P.d_prime.coprime_iff_not_dvd.mp (P.coprime_q₁_d s).symm
  have hexit : e ∈ P.frobExitSet s P.d (place (A.name y)) := by
    rw [← cmFieldWord_exitTimes_eq_frobExitSet_of_unit P hcop (not_dvd_discr_of_not_dvd_q₁ P hcop)
      (place (A.name y)) (hunit _), ← hj]
    exact heW
  refine ⟨hexit, ?_⟩
  have hp : j (A.word.partner e y) = W.partner e (j y) := Subtype.ext <| by
    change A.reading (A.word.partner e y).val = _
    rw [A.word.partner_val_of_mem_exitTimes he, W.partner_val_of_mem_exitTimes heW,
      A.conjugation, hiter]
  rw [hj, hj] at hp
  have h := congrArg (cmFieldWord_markEquiv (P.E s) P.d) hp
  rw [Equiv.apply_symm_apply] at h
  exact h.trans (cmFieldWord_partner_eq_partner_of_unit P _ (hunit _) hexit)

/-- The raw recurrence determines the local coefficients modulo `P.d` with the exits and
partners of the physical line. The same row identification transports the series and its labels. -/
theorem UnramifiedRowChart.localCoefficients (A : UnramifiedRowChart P s place Ξ)
    (hunit : ∀ r, ‖ιₚ (Φ (place r) (P.rE s))‖ = 1) :
    ∃ (ptn : R → ℕ → R) (l : R → ℕ → ℕ → valRingCp P.d),
      (∀ r e j, l r e j ≠ 0 → e ∈ P.frobExitSet s P.d (place r) ∧ place (ptn r e) = P.partner s P.d e (place r)) ∧
      C (P.d : valRingCp P.d) ∣ Ξ - varietySum ptn l := by
  obtain ⟨l, hs, hd⟩ := exists_varietySum_of_marked_recurrence A.word A.Y A.center A.recurrence
    univ A.src A.exp A.a A.a' (rename A.name.symm Ξ) A.model
  refine ⟨fun r e ↦ A.name (A.word.partner e (A.name.symm r)), fun r ↦ l (A.name.symm r), ?_, ?_⟩
  · intro r e j hn
    have he : e ∈ A.word.exitTimes (A.name.symm r) := by_contra fun h ↦ hn (hs _ _ _ h)
    simpa only [Equiv.apply_symm_apply] using A.exit_partner hunit (A.name.symm r) he
  · obtain ⟨Z, hZ⟩ := hd
    refine ⟨rename A.name Z, ?_⟩
    have h := congrArg (rename A.name) hZ
    simpa only [map_sub, map_mul, rename_C, rename_rename, Equiv.self_comp_symm,
      rename_id, AlgHom.id_apply, rename_varietySum_equiv] using h

end ERH.AuxPrimeMarked
