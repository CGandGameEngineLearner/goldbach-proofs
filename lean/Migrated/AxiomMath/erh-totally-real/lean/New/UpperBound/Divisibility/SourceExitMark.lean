import New.UpperBound.Divisibility.MarkedPrimes

/-!
# Marking the positive long-row exits of Frobenius

An exit from an a-place to an a-place joins two conjugate induced primes. At an
exceptional prime they are distinct. Orienting just these pairs gives a mark
that pays for every long-row collision used in the chain estimate.
-/

namespace New.Data

open Finset

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} (D : Data P) (p : ℕ) [Fact p.Prime] [PadicPlace p]

/-- A mark hits the source or the target of every positive long-row exit.
The set of allowed exponents is read at the source. -/
def HitsSourceExits (Λ : Finset (FinPlace D.E)) : Prop :=
  ∀ τ ∈ D.aPlaces, ∀ e ∈ P.frobExitSet D.towerExp p τ, 0 < e →
    P.partner D.towerExp p e τ ∈ D.aPlaces →
    D.inducedPlace τ ∈ Λ ∨ D.inducedPlace (P.partner D.towerExp p e τ) ∈ Λ

variable {D p} {Λ : Finset (FinPlace D.E)}

/-- Only sources with a positive exit to another long row contribute a prime.
Each such exit contributes the lesser of its two conjugate endpoints for a
fixed total order. All exits in the same prime pair make the same choice. -/
theorem exists_isMarked_hitsSourceExits (D : Data P) (hp_lt : (p : ℝ) < D.x₁)
    (hex : D.IsExceptional p) :
    ∃ Λ : Finset (FinPlace D.E), D.IsMarked Λ ∧ D.HitsSourceExits p Λ := by
  classical
  obtain ⟨(_ : LinearOrder (FinPlace D.E)), _⟩ := exists_wellFoundedLT (FinPlace D.E)
  let active := D.aPlaces.filter fun τ ↦ ∃ e ∈ P.frobExitSet D.towerExp p τ,
    0 < e ∧ P.partner D.towerExp p e τ ∈ D.aPlaces
  let orient (τ : D.Φ) := min (D.inducedPlace τ) (star (D.inducedPlace τ))
  let Λ := active.image orient
  have hne (τ : D.Φ) : D.inducedPlace τ ≠ star (D.inducedPlace τ) :=
    (hex.star_ne (D.p_mem_inducedPlace τ)).symm
  have hlt {l : FinPlace D.E} (hl : l ∈ Λ) : l < star l := by
    obtain ⟨τ, _, rfl⟩ := mem_image.mp hl
    rcases lt_or_gt_of_ne (hne τ) with h | h
    · simpa only [orient, min_eq_left h.le] using h
    · simpa only [orient, min_eq_right h.le, star_star] using h
  refine ⟨Λ, ⟨fun l hl hstar ↦ ?_, hex, ?_, ⟨hp_lt, hex.not_splitsCompletely⟩⟩, ?_⟩
  · exact (hlt hl).asymm (by simpa only [star_star] using hlt hstar)
  · intro l hl
    obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hl
    obtain ⟨hτA, e, he, _, htA⟩ := mem_filter.mp hτ
    rcases lt_or_gt_of_ne (hne τ) with h | h
    · exact ⟨τ, hτA, (min_eq_left h.le).symm⟩
    · exact ⟨_, htA, (D.inducedPlace_partner_of_isConjugatePartner τ he).trans
        (min_eq_right h.le).symm⟩
  · intro τ hτA e he hepos htA
    have hm : orient τ ∈ Λ :=
      mem_image_of_mem orient (mem_filter.mpr ⟨hτA, e, he, hepos, htA⟩)
    rcases lt_or_gt_of_ne (hne τ) with h | h
    · exact Or.inl (by simpa only [orient, min_eq_left h.le] using hm)
    · right
      rw [D.inducedPlace_partner_of_isConjugatePartner τ he]
      simpa only [orient, min_eq_right h.le] using hm

/-- The native weighted collision sum vanishes for any per-place rates
supported on the source exit sets. This holds term by term, including when
the rates vanish at some allowed exits. -/
theorem HitsSourceExits.collisionSumOnWeight_eq_zero (h : D.HitsSourceExits p Λ)
    {wt : D.Φ → ℕ → ℝ} (hw : ∀ τ e, wt τ e ≠ 0 → e ∈ P.frobExitSet D.towerExp p τ)
    (a : ℝ) :
    collisionSumOnWeight p (P.partner D.towerExp p) wt D.aPlaces a (placesInducing Λ) = 0 := by
  classical
  unfold collisionSumOnWeight
  apply sum_eq_zero
  intro τ hτ
  rw [tsum_congr (g := fun _ ↦ 0) ?_, tsum_zero]
  intro e
  split_ifs with he
  · suffices wt τ e = 0 by rw [this, zero_mul]
    by_contra hne
    obtain ⟨hs, hns⟩ := mem_sdiff.mp hτ
    obtain ⟨ht, hnt⟩ := mem_sdiff.mp he.2
    rcases h τ hs e (hw τ e hne) he.1 ht with hsrc | htgt
    · exact hns (mem_filter.mpr ⟨mem_univ _, hsrc⟩)
    · exact hnt (mem_filter.mpr ⟨mem_univ _, htgt⟩)
  · rfl

/-- Compatibility with full marks. -/
theorem IsFullMark.hitsSourceExits (h : D.IsFullMark Λ) : D.HitsSourceExits p Λ := by
  intro τ hτ e he _ _
  rw [D.inducedPlace_partner_of_isConjugatePartner τ he]
  exact h.mem_or_star_mem τ hτ

end New.Data
