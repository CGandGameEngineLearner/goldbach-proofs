import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Module.Archimedean
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.FiniteType
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book011
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book015
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book016
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book017
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book018
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book019
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book026
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book028

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.OrbitTransfer
section
/-!
# Transferring Cartier frames along an orbit

Suppose motions take a valuation `m` to `μ` and contract for `g`. Given
a frame adapted to `μ` and `g`, we construct a frame adapted to `m` and
`g`. Uniform bounds on the degrees of words attaining the orbit values
give a finite choice of frames valid across an entire family.

The original frame supplies a matrix of derivatives whose determinant
attains a valuation bound. We conjugate the derivations through the
motions and extract coefficients of the determinant. This yields a matrix
attaining the bound already at `m`. Its determinant and a conductor
for p-th roots give the denominator of the new frame.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius OAI.RingTheory.Dimension

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous

open Finset PowerSeries FormalMotion CartierFrame

variable {k K Γ : Type*} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-! ## Transporting derivations -/

namespace FormalMotion

variable (σ : FormalMotion A)


/-- Apply a derivation coefficientwise to the substitution. -/
def pushDerivation (δ : (AbsoluteDerivation (RingHom.id K))) : AbsoluteDerivation σ.series.toRingHom where
  toFun f := PowerSeries.mk (fun i => δ (σ.taylor i f))
  map_add' f g := by
    ext i
    simp
  leibniz' f g := by
    ext i
    simp only [coeff_mk, map_add, coeff_mul, taylor_mul, map_sum, AbsoluteDerivation.leibniz,
      RingHom.id_apply, sum_add_distrib]
    rfl

lemma pushDerivation_coeff (δ : (AbsoluteDerivation (RingHom.id K))) (f : K) (i : ℕ) : coeff i (σ.pushDerivation δ f) = δ (σ.taylor i f) :=
  coeff_mk i (fun j => δ (σ.taylor j f))

/-- Constant coefficient. -/
def pullDerivation (d : AbsoluteDerivation σ.series.toRingHom) : AbsoluteDerivation (RingHom.id K) :=
  AbsoluteDerivation.congr (RingHom.ext σ.initial) (AbsoluteDerivation.postcomp constantCoeff _ d)

lemma pullDerivation_apply (d : AbsoluteDerivation σ.series.toRingHom) (f : K) : σ.pullDerivation d f = coeff 0 (d f) :=
  (coeff_zero_eq_constantCoeff_apply _).symm

lemma exists_tailDerivation (d : AbsoluteDerivation σ.series.toRingHom) :
    ∃ d' : AbsoluteDerivation σ.series.toRingHom, ∀ f, X * d' f = d f - σ.pushDerivation (σ.pullDerivation d) f := by
  let r : AbsoluteDerivation σ.series.toRingHom := d - σ.pushDerivation (σ.pullDerivation d)
  have (f : K) : X ∣ r f := by
    rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply]
    simp only [r, AbsoluteDerivation.sub_apply, map_sub, pushDerivation_coeff, taylor_zero,
      pullDerivation_apply, sub_self]
  choose d' h using this
  refine ⟨⟨d', ?_, ?_⟩, fun f => (h f).symm⟩
  · intro f g
    apply X_mul_cancel
    rw [← h, mul_add, ← h, ← h, map_add]
  · intro f g
    apply X_mul_cancel
    rw [← h, mul_add, mul_left_comm X, ← h, ← mul_assoc, ← h, AbsoluteDerivation.leibniz]

variable (δ : AbsoluteDerivation (RingHom.id K))

/-- Residual series of derivations: start at `σ ∘ δ`; recursively read
the constant derivation, subtract its push, and divide by `X`. -/
def residualDerivation : ℕ → AbsoluteDerivation σ.series.toRingHom :=
  Nat.rec (motive := fun _ => AbsoluteDerivation σ.series.toRingHom) (AbsoluteDerivation.postcomp σ.series.toRingHom (RingHom.id K) δ)
    (fun _ d => (σ.exists_tailDerivation d).choose)

/-- Coefficient derivations for `δ` conjugated through `σ`. -/
def conjugateDerivation (n : ℕ) : AbsoluteDerivation (RingHom.id K) := σ.pullDerivation (σ.residualDerivation δ n)

lemma residualDerivation_succ (n : ℕ) (f : K) :
    X * σ.residualDerivation δ (n + 1) f =
      σ.residualDerivation δ n f - σ.pushDerivation (σ.conjugateDerivation δ n) f :=
  (σ.exists_tailDerivation _).choose_spec f

lemma series_derivation (f : K) (n : ℕ) :
    σ.series (δ f) =
      (∑ a : Fin n, X ^ a.val * σ.pushDerivation (σ.conjugateDerivation δ a.val) f)
        + X ^ n * σ.residualDerivation δ n f := by
  induction n with
  | zero =>
    rw [sum_of_isEmpty, zero_add, pow_zero, one_mul]
    rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last, add_assoc, pow_succ, mul_assoc,
      residualDerivation_succ, ← mul_add, add_sub_cancel]
    exact ih

lemma coeff_residualDerivation_succ (n j : ℕ) (f : K) :
    coeff j (σ.residualDerivation δ (n + 1) f) =
      coeff (j + 1) (σ.residualDerivation δ n f)
        - coeff 0 (σ.residualDerivation δ n (σ.taylor (j + 1) f)) := by
  rw [← coeff_succ_X_mul, residualDerivation_succ, map_sub, pushDerivation_coeff, conjugateDerivation,
    pullDerivation_apply]

lemma conjugateDerivation_mem (h : ∀ ⦃f⦄, f ∈ A → δ f ∈ A) (n : ℕ) {f : K} (hf : f ∈ A) :
    σ.conjugateDerivation δ n f ∈ A := by
  rw [conjugateDerivation, pullDerivation_apply]
  generalize 0 = j
  induction n generalizing j f with
  | zero => exact σ.preserves _ (h hf)
  | succ n ih =>
    rw [coeff_residualDerivation_succ]
    exact sub_mem (ih hf _) (ih (σ.taylor_mem _ hf) _)

lemma conjugateDerivation_bound {c e : Γ} {g : LogValuation K Γ} (hσ : σ.Contracts g c)
    (hδ : ∀ f, g (δ f) + ↑e ≤ g f) (n : ℕ) (f : K) :
    g (σ.conjugateDerivation δ n f) + ↑(e + n • c) ≤ g f := by
  suffices ∀ j, g (coeff j (σ.residualDerivation δ n f)) + ↑(e + (n + j) • c) ≤ g f by
    rw [conjugateDerivation, pullDerivation_apply]
    exact this 0
  induction n generalizing f with
  | zero =>
    intro j
    rw [zero_add, add_comm e, WithBot.coe_add, ← add_assoc]
    exact (add_le_add (hσ j (δ f)) le_rfl).trans (hδ f)
  | succ n ih =>
    intro j
    rw [coeff_residualDerivation_succ, add_assoc, add_comm 1]
    refine (add_le_add (g.map_sub ..) le_rfl).trans ?_
    rw [← max_add_add_right]
    refine max_le (ih ..) ?_
    rw [add_nsmul, ← add_assoc, WithBot.coe_add, ← add_assoc]
    exact (add_le_add (ih _ 0) le_rfl).trans (hσ _ _)

end FormalMotion

namespace CartierFrame

/-! ## Conductors -/

variable {ι : Type*}

/-- Conductor element for the extension by p-roots (inside K). -/
def IsConductor (A : Subalgebra k K) (e : K) : Prop :=
  ∀ ⦃f⦄, f ^ ringChar k ∈ A → e * f ∈ A

lemma IsConductor.mem {e : K} (he : IsConductor A e) : e ∈ A := by
  simpa using he (f := 1) (by simp)

section Conductors

variable [Fact (ringChar k).Prime] [CharP K (ringChar k)]

lemma IsConductor.taylor {e : K} (he : IsConductor A e) (σ : FormalMotion A) (n : ℕ) :
    IsConductor A (σ.taylor n e) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hf
    have h := σ.taylor_mem n (he hf)
    rw [σ.taylor_mul, ← sum_erase_add _ _ (show (n, 0) ∈ antidiagonal n from by simp),
      σ.taylor_zero] at h
    refine (A.toSubring.toAddSubgroup.add_mem_cancel_left ?_).mp h
    apply sum_mem
    rintro ⟨i, j⟩ hij
    simp at hij
    apply ih i (by omega)
    rw [← FormalMotion.taylor_char_pow_mul]
    exact σ.taylor_mem _ hf

lemma IsConductor.word {e : K} (he : IsConductor A e) (s : ι → FormalMotion A) (w : Word ι) :
    IsConductor A (w.taylor s e) := by
  induction w using Word.recPre with
  | nil => exact he
  | pre i j w hj ih =>
    rw [Word.taylor_pre]
    exact ih.taylor _ _

lemma isConductor_of_weightedValue_ge (F : CartierFrame A) {m g : LogValuation K Γ} {s : ι → FormalMotion A}
    {c : ι → Γ}
    {w : Word ι} (hle : m.LeOn A g) (hc : ∀ i, (s i).Contracts g (c i))
    (hit : g F.denominator ≤ w.weightedValue s m c F.denominator) :
    IsConductor A (w.taylor s F.denominator) ∧ w.taylor s F.denominator ≠ 0 ∧
      m (w.taylor s F.denominator) = g (w.taylor s F.denominator) := by
  refine ⟨IsConductor.word (fun _ => F.mul_mem_of_pow_mem) .., ?_, ?_⟩
  · rw [Ne, ← w.weightedValue_eq_bot_iff s m c]
    exact ne_bot_of_le_ne_bot (g.ne_bot F.denominator_ne_zero) hit
  · refine (hle (w.taylor_mem s F.denominator_mem)).antisymm ?_
    exact WithBot.le_of_add_le_add_right WithBot.coe_ne_bot
      ((w.weightedValue_le_of_contracts hc F.denominator).trans hit)

end Conductors

/-! ## Transporting the determinant -/


/-- Coefficient expansion: transform the rows by Taylor coefficients,
and the columns by conjugated derivations. -/
lemma taylor_jacobianDet (σ : FormalMotion A) (n : ℕ)
    (δ : (Fin (ENat.toNat (enatTrdeg k K))) → AbsoluteDerivation (RingHom.id K)) (y : (Fin (ENat.toNat (enatTrdeg k K))) → K) :
    σ.taylor n (jacobianDet δ y) =
      ∑ a : (Fin (ENat.toNat (enatTrdeg k K))) → Fin (n + 1) with (∑ j, (a j : ℕ)) ≤ n,
        ∑ b ∈ finsuppAntidiag univ (n - ∑ j, (a j : ℕ)),
          jacobianDet (fun j => σ.conjugateDerivation (δ j) (a j)) (fun i => σ.taylor (b i) (y i)) := by
  rw [taylor_apply, jacobianDet, AlgHom.map_det, OAI.RingTheory.PowerSeries.coeff_det_split
    (fun a i j => σ.pushDerivation (σ.conjugateDerivation (δ j) a.val) (y i))]
  · simp only [pushDerivation_coeff, jacobianDet]
  · intro i j t ht
    change coeff t (σ.series (δ j (y i))) = _
    rw [series_derivation _ _ _ (n + 1), map_add, coeff_X_pow_mul', ite_eq_right (by omega), add_zero]

lemma le_coe_sub {x : WithBot Γ} {a b : Γ} : x ≤ ↑(a - b) ↔ x + ↑b ≤ ↑a := by
  rw [← WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := b)),
    ← WithBot.coe_add, sub_add_cancel]

lemma coe_sub_le {x : WithBot Γ} {a b : Γ} : ↑(a - b) ≤ x ↔ ↑a ≤ x + ↑b := by
  rw [← WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := b)),
    ← WithBot.coe_add, sub_add_cancel]

lemma exists_high_term {s : ι → FormalMotion A} {w : Word ι} {m : LogValuation K Γ}
    {c : ι → Γ}
    {α : Type*} {T : Finset α} {f : α → K} {B : Γ}
    (h : ↑B ≤ w.weightedValue s m c (∑ a ∈ T, f a)) :
    ∃ a ∈ T, ↑B ≤ w.weightedValue s m c (f a) := by
  simp only [Word.weightedValue, ← coe_sub_le, map_sum] at h ⊢
  by_contra! bad
  exact (m.map_sum_lt WithBot.coe_ne_bot bad).not_ge h

variable [Fact (ringChar k).Prime] [CharP K (ringChar k)]

/-- If a word coefficient attains the determinant bound, extract a frame.
`e` will be an auxiliary exact conductor; `r` bounds the functions, and
`d` the derivations (cost convention, so subtracted in the determinant). -/
lemma exists_frames_of_determinant_bound (F : CartierFrame A) (s : ι → FormalMotion A) (e : K) (w : Word ι)
    (δ : (Fin (ENat.toNat (enatTrdeg k K))) → AbsoluteDerivation (RingHom.id K)) (y : (Fin (ENat.toNat (enatTrdeg k K))) → K)
    (hδ : ∀ j, ∀ ⦃f⦄, f ∈ A → δ j f ∈ A) (hy : ∀ i, y i ∈ A) :
    ∃ S : Finset (CartierFrame A), ∀ (m g : LogValuation K Γ) (c : ι → Γ) (r d : (Fin (ENat.toNat (enatTrdeg k K))) → Γ),
      m.LeOn A g → (∀ i, (s i).Contracts g (c i)) →
      (IsConductor A e ∧ e ≠ 0 ∧ m e = g e) →
      (∀ i, g (y i) ≤ ↑(r i)) →
      (∀ j f, g (δ j f) + ↑(d j) ≤ g f) →
      ↑((∑ i, r i) - ∑ j, d j) ≤ w.weightedValue s m c (jacobianDet δ y) →
      ∃ F' ∈ S, CartierFrame.IsAdaptedPair F' m g := by
  classical
  induction w using Word.recPost generalizing δ y with
  | nil =>
    by_cases hok : IsConductor A e ∧ e ≠ 0 ∧ jacobianDet δ y ≠ 0
    · obtain ⟨he, he0, hdet⟩ := hok
      have hb := isPBasis_of_jacobianDet_ne_zero F.basis hdet
      have hmem := jacobianDet_mem hy hδ
      let F' : CartierFrame A :=
        { coord := y
          denominator := e * jacobianDet δ y ^ (Fintype.card (Fin (ENat.toNat (enatTrdeg k K))) * ((ringChar k) - 1))
          coord_mem := hy
          denominator_mem := mul_mem he.mem (pow_mem hmem _)
          denominator_ne_zero := mul_ne_zero he0 (pow_ne_zero _ hdet)
          basis := hb
          isDenominator := isDenominator_of_jacobianDet hb hy hδ he }
      refine ⟨{F'}, ?_⟩
      intro m g c r d hle _ heq hr hd hit
      rw [Word.weightedValue_nil] at hit
      have hex := (hle hmem).antisymm ((jacobianDet_le hr hd).trans hit)
      refine ⟨F', mem_singleton_self _, ⟨(logVolumeBound_zero_iff hb).mp ?_, ?_⟩⟩
      · apply logVolumeBound_of_jacobianDet hb hr hd
        rw [sub_zero, ← hex]
        exact hit
      · simp only [F', LogValuation.map_mul, LogValuation.map_pow, heq.2.2, hex]
    · refine ⟨∅, ?_⟩
      intro m g c r d _ _ he _ _ hit
      rw [Word.weightedValue_nil] at hit
      exact (hok ⟨he.1, he.2.1, m.ne_bot_iff.mp (ne_bot_of_le_ne_bot WithBot.coe_ne_bot hit)⟩).elim
  | post w l n _ ih =>
    let δ' (a : (Fin (ENat.toNat (enatTrdeg k K))) → Fin (n + 1)) (j : (Fin (ENat.toNat (enatTrdeg k K)))) := (s l).conjugateDerivation (δ j) (a j)
    let y' (b : (Fin (ENat.toNat (enatTrdeg k K))) →₀ ℕ) (i : (Fin (ENat.toNat (enatTrdeg k K)))) := (s l).taylor (b i) (y i)
    choose S hS using fun a b => ih (δ' a) (y' b)
      (fun j _ => (s l).conjugateDerivation_mem _ (hδ j) _)
      (fun i => (s l).taylor_mem _ (hy i))
    refine ⟨univ.biUnion (fun a =>
      (finsuppAntidiag univ (n - ∑ j, (a j : ℕ))).biUnion (S a)), ?_⟩
    intro m g c r d hle hc he hr hd hit
    -- The term on the expanded determinant forces a term on one summand.
    rw [Word.weightedValue_post, taylor_jacobianDet, ← coe_sub_le] at hit
    obtain ⟨a, ha, hit⟩ := exists_high_term hit
    obtain ⟨b, hb, hit⟩ := exists_high_term hit
    -- The exponent of the extracted component is the total loss of orders.
    let r' i := r i - b i • c l
    let d' j := d j + (a j : ℕ) • c l
    have htotal : (∑ i, r' i) - (∑ j, d' j) = (∑ i, r i) - (∑ j, d j) - n • c l := by
      unfold r' d'
      rw [sum_sub_distrib, sum_add_distrib, ← sum_smul, ← sum_smul, ← sub_sub,
        sub_right_comm (∑ i, r i), sub_sub _ (_ • c l), ← add_nsmul,
        (mem_finsuppAntidiag.mp hb).1, Nat.sub_add_cancel (mem_filter.mp ha).2]
    rw [← htotal] at hit
    obtain ⟨F', hmem, works⟩ := hS a b m g c r' d' hle hc he
      (fun i => le_coe_sub.mpr ((hc l _ _).trans (hr i)))
      (fun j => (s l).conjugateDerivation_bound _ (hc l) (hd j) _) hit
    exact ⟨F', mem_biUnion.mpr ⟨a, mem_univ a, mem_biUnion.mpr ⟨b, hb, hmem⟩⟩, works⟩

/-! ## Transfer -/

lemma exists_frames_of_finite_words (F : CartierFrame A) (s : ι → FormalMotion A)
    (L : K → Finset (Word ι)) :
    ∃ S : Finset (CartierFrame A), ∀ ⦃m μ g : LogValuation K Γ⦄ ⦃c : ι → Γ⦄,
      m.LeOn A g → F.IsAdaptedPair μ g → (∀ i, (s i).Contracts g (c i)) →
      (∀ f ∈ A, ∃ w ∈ L f, μ f ≤ Word.weightedValue w s m c f) →
      ∃ F' ∈ S, CartierFrame.IsAdaptedPair F' m g := by
  classical
  let q := F.denominator ^ (ringChar k)
  let δ j := q • F.basis.partialDerivative j
  have hδ : ∀ j, ∀ ⦃f⦄, f ∈ A → δ j f ∈ A :=
    fun j _ => F.isDenominator.pow_mul_partialDerivative_mem F.coord_mem j
  have hdet : jacobianDet δ F.coord = q ^ Fintype.card (Fin (ENat.toNat (enatTrdeg k K))) := by
    have : (Matrix.of fun i j => δ j (F.coord i)) = Matrix.diagonal (fun _ => q) := by
      ext i j
      simp [δ, IsPBasis.partialDerivative_x, Matrix.diagonal_apply]
    rw [jacobianDet, this, Matrix.det_diagonal, prod_const, card_univ]
  have hmem : jacobianDet δ F.coord ∈ A := hdet ▸ pow_mem (pow_mem F.denominator_mem _) _
  -- For each pair of words on which we might hit the denominator
  -- and the determinant respectively, propagate to obtain frames.
  choose S hS using fun v w : Word ι =>
    exists_frames_of_determinant_bound (Γ := Γ) F s (v.taylor s F.denominator) w δ F.coord hδ F.coord_mem
  refine ⟨(L F.denominator).biUnion fun v => (L (jacobianDet δ F.coord)).biUnion (S v), ?_⟩
  intro m μ g c hle hF hc hit
  obtain ⟨v, hv, he⟩ := hit _ F.denominator_mem
  obtain ⟨w, hw, hΔ⟩ := hit _ hmem
  rw [hF.denominator_eq] at he
  let r i := g.value (F.coord i)
  let d j := r j - g.value q
  have hq := g.eq_value (show q ≠ 0 from pow_ne_zero _ F.denominator_ne_zero)
  have hd (j : (Fin (ENat.toNat (enatTrdeg k K)))) (f : K) : g (δ j f) + ↑(d j) ≤ g f := by
    rw [show δ j f = q * F.basis.partialDerivative j f from rfl, g.map_mul, hq, add_comm _ (g _), add_assoc, ← WithBot.coe_add, add_sub_cancel,
      ← g.eq_value (F.coord_ne_zero j)]
    exact hF.orthogonal.partialDerivative_le F.basis j f
  have hvol : ↑((∑ i, r i) - ∑ j, d j) = μ (jacobianDet δ F.coord) := by
    have hμq : μ q = g q := by simp [q, LogValuation.map_pow, hF.denominator_eq]
    unfold d
    rw [hdet, μ.map_pow, hμq, hq, sum_sub_distrib, sub_sub_cancel, sum_const,
      card_univ, WithBot.coe_nsmul]
  obtain ⟨F', hs, works⟩ := hS v w m g c r d hle hc (isConductor_of_weightedValue_ge F hle hc he)
    (fun i => g.le_value _) hd (hvol.le.trans hΔ)
  exact ⟨F', mem_biUnion.mpr ⟨v, hv, mem_biUnion.mpr ⟨w, hw, hs⟩⟩, works⟩

section

/-- Suppose the value `μ f` of each ring element is attained or exceeded
by a word of degree at most `L f` starting at `m`. One finite set of frames
suffices to transfer adaptation from `(μ, g)` to `(m, g)` for every such
triple of valuations for which `g` dominates `m` on the ring and all the
motions contract at `g`. -/
theorem exists_frames_of_degree_bound [Finite ι] (F : CartierFrame A) (s : ι → FormalMotion A)
    (L : K → ℕ) :
    ∃ S : Finset (CartierFrame A), ∀ ⦃m μ g : LogValuation K Γ⦄ ⦃c : ι → Γ⦄,
      m.LeOn A g → F.IsAdaptedPair μ g → (∀ i, (s i).Contracts g (c i)) →
      (∀ f ∈ A, ∃ w : Word ι, w.degree ≤ L f ∧ μ f ≤ w.weightedValue s m c f) →
      ∃ F' ∈ S, CartierFrame.IsAdaptedPair F' m g := by
  simpa using F.exists_frames_of_finite_words (Γ := Γ) s (fun f => (Word.finite_degree_le (L f)).toFinset)

/-- An orthogonal frame for the orbit valuation gives a frame adapted to the
initial and orbit valuations. -/
theorem exists_adaptedPair_of_isOrbit [IsFractionRing A K]
    {s : ι → FormalMotion A} {m μ : LogValuation K Γ} {c : ι → Γ} {F : CartierFrame A}
    (h : IsOrbit s m c μ) (hF : F.Orthogonal μ) :
    ∃ F' : CartierFrame A, F'.IsAdaptedPair m μ := by
  choose! w hw using fun (f : K) (hf : f ∈ A) => (h hf).exists_eq
  obtain ⟨S, hS⟩ := F.exists_frames_of_finite_words (Γ := Γ) s (fun f => {w f})
  obtain ⟨F', -, works⟩ := hS h.leOn ⟨hF, rfl⟩ h.contracts (fun f hf =>
    ⟨w f, mem_singleton_self _, (hw f hf).ge⟩)
  exact ⟨F', works⟩

/-- Transfer a finite covering family of adapted frames along an orbit family. -/
theorem exists_finite_adaptedPairs_of_orbitOn [Finite ι] {X : Type*} {s : Set X}
    {σ : ι → FormalMotion A}
    {m μ g : X → LogValuation K Γ} {c : X → ι → Γ} (h : OrbitOn s σ m c μ)
    (le : ∀ ⦃x⦄, x ∈ s → (μ x).LeOn A (g x))
    (contracts : ∀ ⦃x⦄, x ∈ s → ∀ i, (σ i).Contracts (g x) (c x i))
    (frames : ∃ Z : Set (CartierFrame A), Z.Finite ∧ ∀ x ∈ s,
      ∃ F ∈ Z, CartierFrame.IsAdaptedPair F (μ x) (g x)) :
    ∃ Z : Set (CartierFrame A), Z.Finite ∧ ∀ x ∈ s, ∃ F ∈ Z, CartierFrame.IsAdaptedPair F (m x) (g x) := by
  obtain ⟨Z, hZ, atlas⟩ := frames
  choose! L hL using fun (f : K) (hf : f ∈ A) => h.attains hf
  choose S hS using fun F : CartierFrame A => F.exists_frames_of_degree_bound (Γ := Γ) σ L
  refine ⟨⋃ F ∈ Z, (S F : Set (CartierFrame A)), hZ.biUnion (fun F _ => (S F).finite_toSet), ?_⟩
  intro x hx
  obtain ⟨F, hF, works⟩ := atlas x hx
  have hit (f : K) (hf : f ∈ A) : ∃ w : Word ι,
      w.degree ≤ L f ∧ μ x f ≤ w.weightedValue σ (m x) (c x) f := by
    obtain ⟨w, hd, hw⟩ := hL f hf x hx
    exact ⟨w, hd, hw.ge⟩
  obtain ⟨F', hmem, works'⟩ := hS F ((h.leOn hx).trans (le hx)) works (contracts hx) hit
  exact ⟨F', Set.mem_iUnion₂.mpr ⟨F, hF, hmem⟩, works'⟩

end

end CartierFrame

end OAI.AlgebraicGeometry.Resolution.Simultaneous
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.OrbitTransfer


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff.Stabilization
section
/-!
# Uniform cutoff for orbit maxima

A motion word fits a window if its letters occur in order in that list of slots.
Adding a slot can shrink the common kernel of the coefficient maps for the
window. Word shortening then gives a tensor on which the valuation
increases to its maximum among all windows up to a given length.

By `OAI.RingTheory.LogValuation.chain_length_le_trdeg`, the transcendence
degree bounds the number of such increases. A stable window then bounds
all words. The fixed-window estimate gives uniform bounds on the degree
attaining each maximum. This reduces simultaneous attainment to finitely
many inequalities on an enlarged set of marks (`uniform_cutoff`).
-/

open OAI.RingTheory

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff

open FormalMotion

noncomputable section

open Filter

universe u v
variable {k K S ι X : Type u} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

namespace Stabilization

/-! ## Word lengths and finiteness -/

def windows (H : ℕ) : Set (List ι) := {W | W.length ≤ H}

lemma finite_windows [Finite ι] (H : ℕ) : (windows (ι := ι) H).Finite := by
  induction H with
  | zero => simp [windows]
  | succ H ih =>
    refine ((Set.finite_univ.image2 List.cons ih).insert ([] : List ι)).subset ?_
    rintro (_ | ⟨i, W⟩) h
    · exact Set.mem_insert _ _
    · exact .inr ⟨i, trivial, W, Nat.le_of_succ_le_succ h, rfl⟩

lemma length_le {W : List ι} {w} (h : FitsWindow W w) : w.length ≤ W.length := by
  induction h with
  | nil => exact le_rfl
  | post _ i j ih =>
    cases j with
    | zero => simpa using ih.trans (Nat.le_succ _)
    | succ _ => rw [Word.length_post _ _ (Nat.succ_pos _)]; exact Nat.succ_le_succ ih

lemma exists_window_length_eq (w : Word ι) : ∃ W, FitsWindow W w ∧ W.length = w.length := by
  induction w using Word.recPost with
  | nil => exact ⟨_, .nil, rfl⟩
  | post w i j hj ih =>
    obtain ⟨W, h, h'⟩ := ih
    exact ⟨_, h.post i j, by rw [Word.length_post _ _ hj, List.length_cons, h']⟩

lemma nil_or_pre (w : Word ι) : w = .nil ∨ ∃ i j, ∃ (v : Word ι), 0 < j ∧ w = v.pre i j := by
  induction w using Word.recPre with
  | nil => exact .inl rfl
  | pre => exact .inr ⟨_, _, _, by assumption, rfl⟩

/-! ## Persistent chains -/

section
variable [CommRing S] {targets targets' : Set (LogValuation S Γ)}
  {v v' : LogValuation S Γ} {n : ℕ}

/-- A chain of length `n` ending at `v`. At each step some value strictly increases
and the new value is at least that given by any valuation in `targets`. -/
def HasPersistentChain (targets : Set (LogValuation S Γ)) (n : ℕ) (v : LogValuation S Γ) : Prop :=
  ∃ g : ℕ → LogValuation S Γ, g n = v ∧ ∀ i < n,
    g i ≤ g (i + 1) ∧ ∃ t, g i t < g (i + 1) t ∧ ∀ u ∈ targets, u t ≤ g (i + 1) t

lemma hasPersistentChain_zero : HasPersistentChain targets 0 v :=
  ⟨fun _ => v, rfl, by simp⟩

lemma HasPersistentChain.step (h : HasPersistentChain targets n v) (le : v ≤ v')
    (sub : targets' ⊆ targets) (step : ∃ t, v t < v' t ∧ ∀ u ∈ targets', u t ≤ v' t) :
    HasPersistentChain targets' (n + 1) v' := by
  obtain ⟨g, rfl, hg⟩ := h
  refine ⟨Function.update g (n + 1) v', Function.update_self .., fun i hi => ?_⟩
  rw [Function.update_of_ne hi.ne]
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
  · rw [Function.update_of_ne (Nat.succ_lt_succ h).ne]
    obtain ⟨hle, t, ht, hmax⟩ := hg i h
    exact ⟨hle, t, ht, fun u hu => hmax u (sub hu)⟩
  · rw [Function.update_self]
    exact ⟨le, step⟩

lemma HasPersistentChain.bound [Algebra K S]
    (h : HasPersistentChain targets n v)
    (hv : v ∈ targets) {R : Type u} [CommRing R] [Algebra K R]
    (ψ : S →ₐ[K] R) (hψ : ∀ t, ψ t = 0 → v t = ⊥) :
    (n : Cardinal) ≤ Algebra.trdeg K R := by
  obtain ⟨g, rfl, hg⟩ := h
  refine LogValuation.chain_length_le_trdeg n g (fun i hi => (hg i hi).1) (fun i hi => ?_) ψ hψ
  obtain ⟨t, ht, hmax⟩ := (hg i hi).2
  have up : ∀ j, i + 1 ≤ j → j ≤ n → g (i + 1) ≤ g j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => (ih (Nat.le_of_succ_le hj)).trans (hg j hj).1
  exact ⟨t, ht, (up n hi le_rfl t).antisymm (hmax _ hv)⟩

end

/-! ## Bounding all words by a short window

First, a pointwise criterion. We assume a condition that a new slot
can achieve a lasting gain if some new slot would shrink the kernel.
-/

section

variable (σ : ι → FormalMotion A) (m : LogValuation K Γ) (c : ι → Γ)
  (ν : List ι → LogValuation (RelativeTensor A) Γ) (H : ℕ)

def HasWindowMaximaUpTo : Prop :=
  ∀ W ∈ windows H, IsWindowMaximum σ m c W (ν W)

/-- A kernel drop upon adding one slot. -/
def KernelDrop (W : List ι) : Prop :=
  ∃ (t : RelativeTensor A), (∀ w, FitsWindow W w → coeff σ w t = 0) ∧
  ∃ i w, FitsWindow (i :: W) w ∧ coeff σ w t ≠ 0

/-- Adding one slot to `W` strictly increases the value of a tensor to its
maximum among windows of length at most `H`. -/
def HasMaximalGain (W : List ι) : Prop :=
  ∃ i t, ν W t < ν (i :: W) t ∧ ∀ U ∈ windows H, ν U t ≤ ν (i :: W) t

variable {σ m c ν H}

lemma HasWindowMaximaUpTo.le_cons (h : HasWindowMaximaUpTo σ m c ν H) {W : List ι}
    (hw : W.length < H) (i : ι) : ν W ≤ ν (i :: W) := by
  intro t
  obtain ⟨w, hw', e⟩ := (h W hw.le).attains t
  exact e ▸ (h (i :: W) hw).weightedValue_le t (hw'.cons i)

/-- A longest window with persistent increases is stable under adding a slot. -/
lemma exists_stable_window [Finite ι]
    (hpoly : ∀ i, (σ i).IsAlgebraic) (h : HasWindowMaximaUpTo σ m c ν H)
    (hH : Algebra.trdeg K (RelativeTensor A) < H)
    (hgain : ∀ W : List ι, W.length < H → KernelDrop σ W → HasMaximalGain ν H W) :
    ∃ W : List ι, W.length < H ∧ ∀ i, ν (i :: W) ≤ ν W := by
  let Z := ν '' windows H
  obtain ⟨W, ⟨hw, p⟩, hmax⟩ := Set.exists_max_image
    {W ∈ windows H | HasPersistentChain Z W.length (ν W)} List.length
    ((finite_windows H).sep _) ⟨[], Nat.zero_le _, hasPersistentChain_zero⟩
  -- The chain length bound on the relative tensor product makes the inequality strict.
  have short : W.length < H := by
    have hh := p.bound ⟨W, hw, rfl⟩ (AlgHom.id K (RelativeTensor A)) (by
      intro t ht
      change t = 0 at ht
      simp [ht])
    exact_mod_cast hh.trans_lt hH
  -- A strict decrease of the kernel would extend the chain.
  have nogap : ¬KernelDrop σ W := by
    intro hg
    obtain ⟨i, t, lt, best⟩ := hgain W short hg
    refine Nat.not_succ_le_self _ (hmax (i :: W) ⟨short, ?_⟩)
    apply p.step (h.le_cons short i) (Set.Subset.refl Z)
    exact ⟨t, lt, by rintro _ ⟨U, hU, rfl⟩; exact best U hU⟩
  -- Since kernels cannot drop, algebraicity on W precludes further steps.
  obtain ⟨R, _, _, ψ, hR, hψ⟩ := exists_window_realization σ hpoly W
  refine ⟨W, short, fun i t => ?_⟩
  by_contra! lt
  have sub : {ν (i :: W)} ⊆ Z := Set.singleton_subset_iff.mpr ⟨_, short, rfl⟩
  have p' := p.step (h.le_cons short i) sub ⟨t, lt, by simp⟩
  have hh := p'.bound rfl ψ (by
    intro f hf
    obtain ⟨w, hw', e⟩ := (h (i :: W) short).attains f
    rw [← e, weightedValue_eq_bot_iff]
    by_contra ne
    exact nogap ⟨f, hψ f hf, i, w, hw', ne⟩)
  exact Nat.not_succ_le_self W.length (by exact_mod_cast hh.trans hR)

/-- A stable window bounds all words. -/
lemma bounds_all (h : HasWindowMaximaUpTo σ m c ν H) {W : List ι}
    (hw : W.length < H) (stable : ∀ i, ν (i :: W) ≤ ν W)
    (w : Word ι) (t : RelativeTensor A) : weightedValue σ m c w t ≤ ν W t := by
  induction w using Word.recPost generalizing t with
  | nil => exact (h W hw.le).weightedValue_le t (fitsWindow_nil _)
  | post w i j _ ih =>
    obtain ⟨v, hv, e⟩ := (h W hw.le).attains (taylorRight σ (.single i j) t)
    apply le_trans _ (((h (i :: W) hw).weightedValue_le t (hv.post i j)).trans (stable i t))
    rw [weightedValue_post, weightedValue_post, e]
    exact add_le_add (ih _) le_rfl

end

/-! ## Witnesses of strict increase -/

/-- We have a short word attaining some strict improvement on W, dominating
all words up to a longer horizon. Acting on the right tensor factor with a suffix
gives a strict increase after adding just one slot. -/
lemma hasMaximalGain_of_word {σ : ι → FormalMotion A} {m : LogValuation K Γ} {c : ι → Γ}
    {ν : List ι → LogValuation (RelativeTensor A) Γ} {H : ℕ} (h : HasWindowMaximaUpTo σ m c ν H)
    {W : List ι} (hw : W.length < H)
    (t : RelativeTensor A) (w : Word ι) (lt : ν W t < weightedValue σ m c w t)
    (best : ∀ v : Word ι, v.length ≤ H + w.length →
      weightedValue σ m c v t ≤ weightedValue σ m c w t) :
    HasMaximalGain ν H W := by
  let S := {u | ∃ v, FitsWindow W v ∧ weightedValue σ m c w t ≤ weightedValue σ m c (v ++ u) t}
  have hin : w ∈ S := ⟨.nil, fitsWindow_nil W, by simp⟩
  obtain ⟨u, ⟨v, hv, b⟩, min⟩ :=
    (wellFounded_lt.onFun (f := Word.length)).has_min S ⟨_, hin⟩
  change ∀ u' ∈ S, ¬ u'.length < u.length at min
  rcases nil_or_pre u with rfl | ⟨i, j, u', hj, rfl⟩
  · rw [Word.append_nil] at b
    exact ((lt.trans_le (b.trans ((h W hw.le).weightedValue_le _ hv))).false).elim
  rw [Word.pre, ← Word.append_assoc, ← Word.post, weightedValue_append] at b
  replace b := b.trans (add_le_add ((h (i :: W) hw).weightedValue_le _ (hv.post i j)) le_rfl)
  refine ⟨i, taylorRight σ u' t, ?_, ?_⟩
  · by_contra! hn
    obtain ⟨s, hs, e⟩ := (h W hw.le).attains (taylorRight σ u' t)
    exact min u' ⟨s, hs, by rw [weightedValue_append, e]; exact b.trans (add_le_add hn le_rfl)⟩
      (by rw [Word.length_pre _ _ hj]; omega)
  · intro U hU
    obtain ⟨s, hs, e⟩ := (h U hU).attains (taylorRight σ u' t)
    have hl := best (s ++ u') (by
      have le := le_of_not_gt (min _ hin)
      rw [Word.length_pre _ _ hj] at le
      rw [Word.length_append]
      exact Nat.add_le_add ((length_le hs).trans hU) (Nat.le_of_succ_le le))
    rw [weightedValue_append, e] at hl
    exact (WithBot.add_le_add_iff_right WithBot.coe_ne_bot).mp (hl.trans b)

section

variable [Finite ι]
  {σ : ι → FormalMotion A} {m : X → LogValuation K Γ} {c : X → ι → Γ} {l : Filter X}

variable (l σ m c) in
/-- Eventually all windows of a given length attain maxima, with uniform bounds on
the degrees needed to evaluate each tensor. -/
def EventuallyHasWindowMaxima (ν : X → List ι → LogValuation (RelativeTensor A) Γ) : Prop :=
  ∀ H, ∃ B : RelativeTensor A → ℕ, ∀ᶠ x in l,
    HasWindowMaximaUpTo σ (m x) (c x) (ν x) H ∧
    ∀ W ∈ windows H, ∀ t, ∃ w, FitsWindow W w ∧ w.degree ≤ B t ∧
      weightedValue σ (m x) (c x) w t = ν x W t

variable (l σ m c) in
def EventuallyContracts : Prop :=
  ∀ i j f, ∀ᶠ x in l, m x ((σ i).taylor j f) + ↑(j • c x i) ≤ m x f

lemma eventually_hasMaximalGain (hc : EventuallyContracts σ m c l)
    {ν} (hb : EventuallyHasWindowMaxima σ m c l ν) {H : ℕ} {W : List ι} (hw : W.length < H)
    (gap : KernelDrop σ W) :
    ∀ᶠ x in l, HasMaximalGain (ν x) H W := by
  obtain ⟨t, zero, i, u, fit, nz⟩ := gap
  obtain ⟨N, short⟩ := exists_length_bound l σ m c hc t
  obtain ⟨B, hB⟩ := hb (H + N)
  -- Only finitely many uses of shortening.
  filter_upwards [hB, (Word.finite_degree_le (B t)).eventually_all.mpr
    (fun w _ => short w)] with x hx reduce
  -- Maximize through horizon H + N.
  obtain ⟨U, hU, max⟩ := Set.exists_max_image (windows (H + N))
    (fun V => ν x V t) (finite_windows _) ⟨[], Nat.zero_le _⟩
  obtain ⟨w, -, bw, e⟩ := hx.2 U hU t
  obtain ⟨v, bv, b⟩ := reduce w bw
  rw [e] at b
  have valid : HasWindowMaximaUpTo σ (m x) (c x) (ν x) H :=
    fun V hV => hx.1 V (Nat.le_trans hV (Nat.le_add_right ..))
  refine hasMaximalGain_of_word valid hw t v ?_ ?_
  · obtain ⟨p, hp, e⟩ := (valid W hw.le).attains t
    rw [← e, (weightedValue_eq_bot_iff ..).mpr (zero p hp)]
    refine lt_of_lt_of_le ?_ (((valid (i :: W) hw).weightedValue_le t fit).trans
      ((max _ (Nat.le_trans hw (Nat.le_add_right ..))).trans b))
    exact bot_lt_iff_ne_bot.mpr ((weightedValue_eq_bot_iff ..).not.mpr nz)
  · intro p hp
    obtain ⟨V, hp', hV⟩ := exists_window_length_eq p
    have ok : V ∈ windows (H + N) := hV.le.trans (hp.trans (Nat.add_le_add_left bv H))
    exact ((hx.1 V ok).weightedValue_le t hp').trans ((max V ok).trans b)

lemma exists_tensor_cutoff [Algebra.FiniteType k A]
    (hc : EventuallyContracts σ m c l) {ν} (hb : EventuallyHasWindowMaxima σ m c l ν)
    (hpoly : ∀ i, (σ i).IsAlgebraic) :
    ∃ B : RelativeTensor A → ℕ, ∀ᶠ x in l, ∀ t, ∃ v : Word ι, v.degree ≤ B t ∧
      ∀ w, weightedValue σ (m x) (c x) w t ≤ weightedValue σ (m x) (c x) v t := by
  obtain ⟨n, e⟩ :=
    Cardinal.lt_aleph0.mp (trdeg_lt_aleph0_of_finiteType (R := K) (S := RelativeTensor A))
  have hH : Algebra.trdeg K (RelativeTensor A) < ↑(n + 1) := by
    rw [e]; exact_mod_cast Nat.lt_succ_self _
  have eventually_gain := (((finite_windows n).sep (KernelDrop σ)).eventually_all
    (p := fun W x => HasMaximalGain (ν x) (n + 1) W)).mpr
    (fun _ h => eventually_hasMaximalGain hc hb (Nat.lt_succ_of_le h.1) h.2)
  obtain ⟨B, hB⟩ := hb (n + 1)
  refine ⟨B, ?_⟩
  filter_upwards [hB, eventually_gain] with x h g
  obtain ⟨W, hw, stable⟩ := exists_stable_window hpoly h.1 hH
    (fun W hw gap => g W ⟨Nat.le_of_lt_succ hw, gap⟩)
  intro t
  obtain ⟨v, -, b, e⟩ := h.2 W hw.le t
  exact ⟨v, b, fun w => e.symm ▸ bounds_all h.1 hw stable w t⟩

end

/-! ## Using just finite tests -/

section

variable (s : Set X) (σ : ι → FormalMotion A) (m : X → LogValuation K Γ) (c : X → ι → Γ)

/-- The filter generated by families passing finite tests on an arbitrary
finite set of marks in the coordinate ring. -/
def testFilter : Filter X where
  sets := {t | ∃ M D, M.Finite ∧ M ⊆ (A : Set K) ∧
    ∀ x ∈ s, RespectsMarks σ (m x) (c x) M D → x ∈ t}
  univ_sets := ⟨∅, 0, Set.finite_empty, Set.empty_subset _, by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨M, D, f, a, h⟩ sub
    exact ⟨M, D, f, a, fun x hx p => sub (h x hx p)⟩
  inter_sets := by
    rintro _ _ ⟨M, D, f, a, h⟩ ⟨N, E, g, b, j⟩
    exact ⟨M ∪ N, max D E, f.union g, Set.union_subset a b, fun x hx p =>
      ⟨h x hx (p.mono Set.subset_union_left (le_max_left ..)),
       j x hx (p.mono Set.subset_union_right (le_max_right ..))⟩⟩

variable [IsFractionRing A K]

lemma eventuallyContracts_testFilter : EventuallyContracts σ m c (testFilter s σ m c) := by
  intro i d x
  -- Test on numerator and denominator.
  obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj (nonZeroDivisors A) x
  let y := algebraMap A K (b : A)
  have nz : y ≠ 0 := (IsLocalization.map_units K b).ne_zero
  have ha : x * y ∈ A := by
    change x * y = a at e
    rw [e]
    exact a.property
  refine ⟨{x * y, y}, d, by simp,
    Set.insert_subset ha (Set.singleton_subset_iff.mpr b.val.property),
    fun r _ p => ?_⟩
  let ok (f : K) (j : ℕ) := m r ((σ i).taylor j f) + ↑(j • c r i) ≤ m r f
  have hy (f) (hf : f ∈ ({x * y, y} : Set K)) (j) (hj : j ≤ d) : ok f j := by
    simpa [Word.weightedValue, ok] using p f hf (.single i j) (by simpa)
  suffices ∀ j ≤ d, ok x j from this d le_rfl
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    apply (WithBot.add_le_add_iff_right ((m r).ne_bot nz)).mp
    rcases (σ i).coeff_via_denominator (m r) (c r i) x y j with e | ⟨i', j', sum, pos, b⟩
    · rw [e, ← (m r).map_mul]
      exact hy _ (by simp) j hj
    · exact b.trans (add_le_add (ih i' (by omega) (by omega))
        (hy y (by simp) j' (by omega)))

lemma eventually_hasWindowMaxima [Finite ι] (L : Set K)
    (hf : L.Finite) (hA : L ⊆ (A : Set K))
    (cutoff : ∀ i, (σ i).HasCutoff s m (fun x => c x i) L) :
    ∃ ν, EventuallyHasWindowMaxima σ m c (testFilter s σ m c) ν := by
  choose D ν hν cut using exists_window_maximum s σ m c L hf hA cutoff
  choose B cut using cut
  refine ⟨fun x W => ν W x, fun H => ?_⟩
  obtain ⟨d, hd⟩ := ((finite_windows H).image D).bddAbove
  have existsB (t) := ((finite_windows H).image (B · t)).bddAbove
  choose B' hB using existsB
  refine ⟨B', L, d, hf, hA, fun x hx p => ?_⟩
  have pass (W) (hw : W ∈ windows H) := p.mono (Set.Subset.refl _) (hd ⟨W, hw, rfl⟩)
  refine ⟨fun W hw => hν W x hx (pass W hw), fun W hw t => ?_⟩
  obtain ⟨w, fit, b, e⟩ := cut W t x hx (pass W hw)
  exact ⟨w, fit, b.trans (hB t ⟨W, hw, rfl⟩), e⟩

end

end Stabilization

open Stabilization TensorProduct

/-- Algebraic motions with individual cutoffs possess joint orbit maxima after
testing all words up to one finite degree on an enlarged set of marks. The
resulting orbit valuations agree with the initial valuations on these marks. -/
theorem uniform_cutoff [Algebra.FiniteType k A] [IsFractionRing A K] [Finite ι]
    (s : Set X) (σ : ι → FormalMotion A) (m : X → LogValuation K Γ) (c : X → ι → Γ)
    (L : Set K) (f : L.Finite) (a : L ⊆ (A : Set K))
    (algebraic : ∀ i, (σ i).IsAlgebraic)
    (hcutoff : ∀ i, (σ i).HasCutoff s m (fun x => c x i) L) :
    ∃ M D, L ⊆ M ∧ M.Finite ∧ M ⊆ (A : Set K) ∧
      let t := {x ∈ s | RespectsMarks σ (m x) (c x) M D}
      ∃ μ, OrbitOn t σ m c μ ∧ ∀ x ∈ t, Set.EqOn (m x) (μ x) M := by
  obtain ⟨ν, hν⟩ := eventually_hasWindowMaxima s σ m c L f a hcutoff
  obtain ⟨B, M', d, f', a', cut⟩ :=
    exists_tensor_cutoff (eventuallyContracts_testFilter s σ m c) hν algebraic
  -- Return those extra marks, also asking to test them up through attaining degrees.
  let M := L ∪ M'
  have fin : M.Finite := f.union f'
  have sub : M ⊆ (A : Set K) := Set.union_subset a a'
  let b : A → ℕ := fun g => B ((1 : K) ⊗ₜ[k] g)
  obtain ⟨D, bdd⟩ :=
    ((fin.preimage (f := fun g : A => (g : K)) Subtype.val_injective.injOn).image b).bddAbove
  let t := {x ∈ s | RespectsMarks σ (m x) (c x) M (max d D)}
  have hit (x) (hx : x ∈ t) (g : A) :
      ∃ v : Word ι, v.degree ≤ b g ∧
        ∀ w : Word ι, w.weightedValue σ (m x) (c x) g ≤ v.weightedValue σ (m x) (c x) g := by
    simpa only [weightedValue_tmul] using
      cut x hx.1 (hx.2.mono Set.subset_union_right (le_max_left ..)) ((1 : K) ⊗ₜ[k] g)
  have ho : OrbitOn t σ m c (fun x => orbit σ (m x) (c x)) := by
    apply orbitOn_of_cutoff
    intro g hg
    refine ⟨b ⟨g, hg⟩, fun x hx w => ?_⟩
    obtain ⟨v, hv, h⟩ := hit x hx ⟨g, hg⟩
    exact ⟨v, hv, h w⟩
  refine ⟨M, max d D, Set.subset_union_left, fin, sub, _, ho, ?_⟩
  intro x hx g hg
  apply (ho.leOn hx (sub hg)).antisymm
  obtain ⟨v, hv, h⟩ := hit x hx ⟨g, sub hg⟩
  obtain ⟨n, att⟩ := ho.attains (sub hg)
  obtain ⟨w, -, e⟩ := att x hx
  rw [← e]
  exact (h w).trans (hx.2 g hg v (hv.trans ((bdd ⟨_, hg, rfl⟩).trans (le_max_right ..))))

end

end OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff.Stabilization


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.Costs
section
/-!
# Pricing new motions

Here we extend the alphabet of contracting motions and pass to the joint orbit valuation,
preserving marks. All this runs in families. The new letters have cost caps; we discount them
by a **common** amount, chosen pointwise to be nonnegative and as small as possible under
the finite-word inequalities of `OrbitCutoff.uniform_cutoff`.

Indeed, each relevant inequality reads as a lower bound (`discountBound`) on the discount, so we take
a finite max. This ensures:

* If the discount is nonzero, some new letter acts nontrivially (achieves equality in
  contraction, at positive order, on some nonzero word coefficient of an (enlarged) mark).
* Common-maxima formulas for the caps give common-maxima formulas for the adjusted costs.

Both properties work with further refinements of the orbit valuation, when contracting
at the adjusted costs and preserving enough marks. The main result is `exists_adjustedCosts`.
-/

open OAI.RingTheory

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous

open FormalMotion OrbitCutoff

universe u

variable {k K ι X : Type u} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}

/-- Adjusted motion costs `d` preserving the marks `L` along the orbit `μ`. Only
motions selected by `p` can have their costs reduced. The extended marks `N` witness
equality at positive order if a reduction was necessary. -/
structure AdjustedCosts (p : ι → Prop) (σ : ι → FormalMotion A)
    (m : X → LogValuation K ValueField) (c : X → ι → ValueField) (L : Set K)
    (d : X → ι → ValueField) (μ : X → LogValuation K ValueField) (N : Set K) : Prop where
  cost_le : ∀ x i, d x i ≤ c x i
  cost_eq : ∀ x i, ¬ p i → d x i = c x i
  orbit : OrbitOn Set.univ σ m d μ
  eqOn_marks : ∀ x, Set.EqOn (m x) (μ x) L
  marks_mono : L ⊆ N
  marks_finite : N.Finite
  marks_subset : N ⊆ (A : Set K)
  progress : ∀ x v, (μ x).LeOn A v → Set.EqOn (μ x) v N →
    (∀ i, (σ i).Contracts v (d x i)) →
    d x = c x ∨ ∃ i, p i ∧ d x i < c x i ∧
      ∃ f ∈ N, f ≠ 0 ∧ ∃ j : ℕ, 0 < j ∧ v f ≤ v ((σ i).taylor j f) + ↑(j • d x i)
  commonMax : ∀ g : X → LogValuation K ValueField, (∀ x, Set.EqOn (μ x) (g x) N) →
    (∀ x i, (σ i).Contracts (g x) (d x i)) →
    ∀ P, (∀ i, CommonMax Set.univ P (entries A m) (entries A g) (fun x => c x i)) →
    ∀ i, CommonMax Set.univ P (entries A m) (entries A g) (fun x => d x i)

namespace CostAdjustment

noncomputable section
open scoped Classical

/-! ### How far to discount -/

variable (p : ι → Prop) (σ : ι → FormalMotion A) (m : LogValuation K ValueField)
variable (c : ι → ValueField) (M : Set K) (D : ℕ)

/-- Discount by `t` on new letters only. -/
def adjustedCost (t : ValueField) : ι → ValueField :=
  fun i => c i - if p i then t else 0

lemma adjustedCost_le {t} (ht : 0 ≤ t) (i) : adjustedCost p c t i ≤ c i :=
  sub_le_self _ (ite_nonneg ht le_rfl)

lemma adjustedCost_old (t) (i) (hi : ¬ p i) : adjustedCost p c t i = c i := by
  rw [adjustedCost, ite_eq_right hi, sub_zero]

/-- Test pairs: marked elements and short words. -/
def pairs : Set (K × Word ι) := M ×ˢ {w | w.degree ≤ D}

omit [Field K] in
lemma finite_pairs [Finite ι] (hM : M.Finite) : (pairs (ι := ι) M D).Finite :=
  hM.prod (Word.finite_degree_le D)

/-- The tests with nonzero coefficient whose word contains a new letter. -/
def active : Set (K × Word ι) :=
  {r ∈ pairs M D | 0 < r.2.degreeP p ∧ r.2.taylor σ r.1 ≠ 0}

lemma finite_active [Finite ι] (hM : M.Finite) : (active p σ M D).Finite :=
  (finite_pairs M D hM).sep _

/-- Discount amount at which an active test has equality. -/
def discountBound (f : K) (w : Word ι) : ValueField :=
  (m.value (w.taylor σ f) + w.cost c - m.value f) / w.degreeP p

lemma discountBound_le_iff {f : K} {w : Word ι} (hn : 0 < w.degreeP p)
    (hne : w.taylor σ f ≠ 0)
    (t : ValueField) :
    (discountBound p σ m c f w ≤ t ↔ w.weightedValue σ m (adjustedCost p c t) f ≤ m f) ∧
    (discountBound p σ m c f w = t ↔ w.weightedValue σ m (adjustedCost p c t) f = m f) := by
  have hn' : 0 < (w.degreeP p : ValueField) := Nat.cast_pos.mpr hn
  have hf : f ≠ 0 := fun h => hne (by rw [h, map_zero])
  rw [discountBound, w.weightedValue_eq_value σ m _ hne, m.eq_value hf, WithBot.coe_le_coe, WithBot.coe_eq_coe]
  unfold adjustedCost
  rw [Word.cost_sub, Word.cost_ite, ← add_sub_assoc, nsmul_eq_mul,
    div_le_iff₀ hn', div_eq_iff hn'.ne', mul_comm t,
    sub_le_iff_le_add', sub_le_iff_le_add, sub_eq_iff_eq_add', sub_eq_iff_eq_add]
  exact ⟨.rfl, .rfl⟩

/-- Discount satisfying the finite tests, with witness that it's sharp. -/
structure OptimalDiscount (t : ValueField) : Prop where
  nonneg : 0 ≤ t
  pass : RespectsMarks σ m (adjustedCost p c t) M D
  attained : t = 0 ∨ ∃ r ∈ active p σ M D, discountBound p σ m c r.1 r.2 = t

lemma exists_optimalDiscount [Finite ι] (hold : ∀ i, ¬ p i → (σ i).Contracts m (c i))
    (hM : M.Finite) : ∃ t, OptimalDiscount p σ m c M D t := by
  -- Take the largest of zero and all the active bids.
  obtain ⟨t, hatt, hmax⟩ := Set.exists_max_image _ (fun x : ValueField => x)
    (((finite_active p σ M D hM).image (fun r => discountBound p σ m c r.1 r.2)).insert 0)
    (Set.insert_nonempty ..)
  refine ⟨t, hmax _ (Set.mem_insert ..), ?_, hatt⟩
  intro f hf w hw
  by_cases hne : w.taylor σ f = 0
  · rw [(w.weightedValue_eq_bot_iff ..).mpr hne]
    exact bot_le
  by_cases hn : 0 < w.degreeP p
  · apply (discountBound_le_iff p σ m c hn hne t).1.mp
    exact hmax _ (.inr ⟨(f, w), ⟨⟨hf, hw⟩, hn, hne⟩, rfl⟩)
  -- Word of old letters: automatic.
  refine w.weightedValue_le_of_contractsOn (fun i hi => ?_) f
  have hi' : ¬ p i := fun hp => hn ((w.degreeP_pos p).mpr ⟨i, hi, hp⟩)
  rw [adjustedCost_old p c t i hi']
  exact hold i hi'

/-! ### Progress -/

variable {p σ m c M D} {t : ValueField}

/-- If a nonzero term has equality, every letter of the word acts nontrivially
on a suffix coefficient (we return its degree bound). -/
lemma move_of_mem {i : ι} {f : K} {w : Word ι}
    (hcon : ∀ a, (σ a).Contracts m (c a))
    (hi : i ∈ w) (hne : w.taylor σ f ≠ 0) (hle : m f ≤ w.weightedValue σ m c f) :
    ∃ u : Word ι, u.degree ≤ w.degree ∧ u.taylor σ f ≠ 0 ∧ ∃ j : ℕ, 0 < j ∧
      m (u.taylor σ f) ≤ m ((σ i).taylor j (u.taylor σ f)) + ↑(j • c i) := by
  induction w using Word.recPre with
  | nil => simp at hi
  | pre a j w hj ih =>
    rw [Word.pre, Word.weightedValue_append, Word.weightedValue_single] at hle
    have hn : w.taylor σ f ≠ 0 := fun h => hne (by rw [Word.taylor_pre, h, map_zero])
    have hdeg : w.degree ≤ (w.pre a j).degree := by simp
    rw [Word.mem_pre] at hi
    rcases hi with ⟨_, rfl⟩ | hi
    · refine ⟨w, hdeg, hn, j, hj, ?_⟩
      exact WithBot.le_of_add_le_add_right WithBot.coe_ne_bot
        ((w.weightedValue_le_of_contracts hcon f).trans hle)
    · obtain ⟨u, hu, hu'⟩ := ih hi hn (hle.trans (add_le_add (hcon a j _) le_rfl))
      exact ⟨u, hu.trans hdeg, hu'⟩

lemma OptimalDiscount.progress {N : Set K} {v : LogValuation K ValueField}
    (ht : OptimalDiscount p σ m c M D t)
    (hA : M ⊆ (A : Set K)) (hN : ∀ f ∈ M, ∀ w : Word ι, w.degree ≤ D → w.taylor σ f ∈ N)
    (hle : m.LeOn A v) (heq : Set.EqOn m v M)
    (hcon : ∀ i, (σ i).Contracts v (adjustedCost p c t i)) :
    adjustedCost p c t = c ∨ ∃ i, p i ∧ adjustedCost p c t i < c i ∧
      ∃ g ∈ N, g ≠ 0 ∧ ∃ j : ℕ, 0 < j ∧ v g ≤ v ((σ i).taylor j g) + ↑(j • adjustedCost p c t i) := by
  rcases ht.nonneg.eq_or_lt with he | hpos
  · left; ext; simp [adjustedCost, ← he]
  -- Take an active test with equality. It stays tight at v.
  obtain ⟨⟨f, w⟩, ⟨⟨hf, hw⟩, hn, hne⟩, hatt⟩ := ht.attained.resolve_left hpos.ne'
  have tight : v f ≤ w.weightedValue σ v (adjustedCost p c t) f := by
    rw [← heq hf, ← (discountBound_le_iff p σ m c hn hne t).2.mp hatt]
    exact add_le_add (hle (w.taylor_mem σ (hA hf))) le_rfl
  obtain ⟨i, hi, hp⟩ := (w.degreeP_pos p).mp hn
  obtain ⟨u, hu, hmove⟩ := move_of_mem hcon hi hne tight
  right
  exact ⟨i, hp, by simpa only [adjustedCost, ite_eq_left hp] using sub_lt_self (c i) hpos,
    _, hN f hf u (hu.trans hw), hmove⟩

/-! ### Billing -/

lemma adjustedCost_commonMax [Finite ι] {m g : X → LogValuation K ValueField}
    {c : X → ι → ValueField} {t : X → ValueField}
    (ht : ∀ x, OptimalDiscount p σ (m x) (c x) M D (t x))
    (hfin : M.Finite) (hA : M ⊆ (A : Set K))
    (heq : ∀ x, Set.EqOn (m x) (g x) M)
    (hcon : ∀ x i, (σ i).Contracts (g x) (adjustedCost p (c x) (t x) i))
    (P) (hc : ∀ i, CommonMax Set.univ P (entries A m) (entries A g) (fun x => c x i)) (i) :
    CommonMax Set.univ P (entries A m) (entries A g) (fun x => adjustedCost p (c x) (t x) i) := by
  suffices ht' : CommonMax Set.univ P (entries A m) (entries A g) t by
    unfold adjustedCost
    refine (hc i).sub ?_
    by_cases hp : p i
    · simp only [ite_eq_left hp]
      exact ht'
    · simp only [ite_eq_right hp]
      exact .zero
  -- Cover by zero and the active bids.
  let b (r : K × Word ι) (x) := discountBound p σ (m x) (c x) r.1 r.2
  refine TropicalBounds.of_cover_mem (F := id)
    (((finite_active p σ M D hfin).image b).insert (fun _ => 0)) ?_ ?_
  · rintro _ (rfl | ⟨⟨f, w⟩, ⟨⟨hf, _⟩, hn, hne⟩, rfl⟩)
    · exact TropicalBounds.zero.weaken_right fun x _ => (ht x).nonneg
    -- TropicalBounds the bid. Only a shared entry is subtracted (the mark).
    have he (x) : (m x).value f = (g x).value f := by
      unfold LogValuation.value
      rw [heq x hf]
    have cmf : CommonMax Set.univ P (entries A m) (entries A g) (fun x => (m x).value f) :=
      (TropicalBounds.entry (⟨f, hA hf⟩ : A)).weaken_right fun x _ => (he x).ge
    let a : A := ⟨w.taylor σ f, w.taylor_mem σ (hA hf)⟩
    refine ((((TropicalBounds.entry a).add (w.commonMax_cost hc)).sub cmf).div_natCast _).weaken_right ?_
    -- Evaluated at g, the same bid is ≤ t by contraction.
    intro x _
    rw [he x]
    exact (discountBound_le_iff p σ (g x) (c x) hn hne (t x)).1.mpr
      (w.weightedValue_le_of_contracts (hcon x) f)
  · intro x _
    rcases (ht x).attained with h | ⟨r, hr, h⟩
    · exact ⟨_, Set.mem_insert .., h.le⟩
    · exact ⟨_, .inr ⟨r, hr, rfl⟩, h.ge⟩

end

end CostAdjustment

open CostAdjustment

/-- Keeping old motions at full cost, price the new ones so the joint orbit respects
the marks. If prices had to drop we get a nontrivial-action witness. The prices allow
tropical bounds in terms of the original costs. -/
theorem exists_adjustedCosts [Algebra.FiniteType k A] [IsFractionRing A K] [Finite ι]
    (p : ι → Prop) (σ : ι → FormalMotion A)
    (m : X → LogValuation K ValueField) (c : X → ι → ValueField) (L : Set K)
    (hfin : L.Finite) (hA : L ⊆ (A : Set K))
    (hold : ∀ x i, ¬ p i → (σ i).Contracts (m x) (c x i))
    (hpoly : ∀ i, (σ i).IsAlgebraic)
    (hcert : ∀ i, (σ i).HasCutoff Set.univ m (fun x => c x i) L) :
    ∃ d μ N, AdjustedCosts p σ m c L d μ N := by
  -- Get uniform tests, with the discount amount a free parameter.
  let s := {z : X × ValueField | 0 ≤ z.2}
  let c' (z : X × ValueField) := adjustedCost p (c z.1) z.2
  have cert' (i) : (σ i).HasCutoff s (fun z => m z.1) (fun z => c' z i) L :=
    FormalMotion.HasCutoff.mono
      (FormalMotion.HasCutoff.pullback (g := Prod.fst) (hcert i) (fun _ _ => Set.mem_univ _))
      (fun _ _ => .refl) (fun _ _ => Set.eqOn_refl ..)
      (fun z hz => adjustedCost_le p (c z.1) hz i) (Set.Subset.refl L)
  obtain ⟨M, D, hLM, hmfin, hmA, ν, horbit, heq⟩ :=
    uniform_cutoff s σ (fun z => m z.1) c' L hfin hA hpoly cert'
  -- Specialize at the sharp discount.
  choose t ht using fun x => exists_optimalDiscount p σ (m x) (c x) M D (hold x) hmfin
  let d (x) := adjustedCost p (c x) (t x)
  let μ (x) := ν (x, t x)
  have orb : OrbitOn Set.univ σ m d μ :=
    horbit.pullback (g := fun x => (x, t x)) (fun x _ => ⟨(ht x).nonneg, (ht x).pass⟩)
  have eq (x) : Set.EqOn (m x) (μ x) M :=
    heq (x, t x) ⟨(ht x).nonneg, (ht x).pass⟩
  -- New marks: all short word coefficients.
  let N := (fun r => r.2.taylor σ r.1) '' pairs (ι := ι) M D
  have hN (f) (hf : f ∈ M) (w : Word ι) (hw : w.degree ≤ D) : w.taylor σ f ∈ N :=
    ⟨(f, w), ⟨hf, hw⟩, rfl⟩
  have hMN : M ⊆ N := fun f hf => hN f hf .nil (Nat.zero_le D)
  refine ⟨d, μ, N, {
    cost_le := fun x => adjustedCost_le p (c x) (ht x).nonneg
    cost_eq := fun x => adjustedCost_old p (c x) (t x)
    orbit := orb
    eqOn_marks := fun x => (eq x).mono hLM
    marks_mono := hLM.trans hMN
    marks_finite := (finite_pairs M D hmfin).image _
    marks_subset := ?_
    progress := fun x v hle hv => ?_
    commonMax := fun g hg => ?_
  }⟩
  · rintro _ ⟨⟨f, w⟩, ⟨hf, _⟩, rfl⟩
    exact w.taylor_mem σ (hmA hf)
  · exact (ht x).progress hmA hN ((orb.leOn (Set.mem_univ x)).trans hle)
      ((eq x).trans (hv.mono hMN))
  · exact adjustedCost_commonMax ht hmfin hmA fun x => (eq x).trans ((hg x).mono hMN)

end OAI.AlgebraicGeometry.Resolution.Simultaneous
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.Costs


-- >>> OAI.RingTheory.ValueField.Scale
section
/-!
# Coarsening values at a scale

We choose `aboveScale R` to remove variations of size O(R), `scaleCoefficient R` to read off a
real coefficient at positive scale R, and `atScale R` to remove variations
o(R) while retaining the real part. The projections need not be canonical.
For R = 0 both projections retain all information.
-/

noncomputable section

open ArchimedeanClass

namespace OAI.RingTheory.ValueField

variable {R x y : ValueField}

section

/-- Bounded with respect to the scale. -/
def BigO (R x : ValueField) : Prop := mk R ≤ mk x

/-- Infinitesimal with respect to the scale (only zero when scale is zero). -/
def SmallO (R x : ValueField) : Prop := mk R < mk x ∨ x = 0

theorem bigO_iff :
    BigO R x ↔ ∃ n : ℕ, |x| ≤ n • |R| := mk_le_mk

theorem smallO_iff (h : R ≠ 0) :
    SmallO R x ↔ ∀ n : ℕ, n • |x| < |R| := by
  rw [← mk_lt_mk]
  exact ⟨fun hx => hx.elim id (by rintro rfl; simpa [lt_top_iff_ne_top] using h), .inl⟩

private theorem exists_aboveScale (R : ValueField) :
    ∃ p : ValueField →ₗ[ℝ] ValueField, (∀ x, BigO R (x - p x)) ∧
      (∀ x, p x = 0 ↔ BigO R x) := by
  let S : Submodule ℝ ValueField :=
    { carrier := {x | BigO R x}
      zero_mem' := show mk R ≤ ⊤ from le_top
    , add_mem' := fun {x y} hx hy => show mk R ≤ mk (x + y) from
        le_trans (le_min hx hy) (min_le_mk_add _ _)
      smul_mem' := fun r x hx => le_trans (show mk R ≤ mk x from hx) (mk_le_mk_smul x r) }
  obtain ⟨q, hq⟩ := S.exists_isCompl
  exact ⟨q.projection _ hq.symm, Submodule.sub_projection_mem hq.symm,
    fun _ => Submodule.projection_apply_eq_zero_iff hq.symm⟩

private def aboveScaleLinear (R : ValueField) := (exists_aboveScale R).choose

private theorem aboveScaleLinear_mono (R : ValueField) : Monotone (aboveScaleLinear R) := by
  suffices h : ∀ x, 0 ≤ x → 0 ≤ aboveScaleLinear R x by
    intro a b hab
    simpa only [map_sub, sub_nonneg] using h _ (sub_nonneg.mpr hab)
  intro x hx
  by_contra! h
  have le : x ≤ x - aboveScaleLinear R x := by simpa using h.le
  have he : BigO R x :=
    le_trans ((exists_aboveScale R).choose_spec.1 x) (mk_antitoneOn hx (hx.trans le) le)
  exact h.ne (((exists_aboveScale R).choose_spec.2 x).mpr he)

/-- Remove values of size `O(R)`. -/
def aboveScale (R : ValueField) : ValueField →+o ValueField :=
  ⟨(aboveScaleLinear R).toAddMonoidHom, aboveScaleLinear_mono R⟩

theorem aboveScale_eq_zero : aboveScale R x = 0 ↔ BigO R x :=
  (exists_aboveScale R).choose_spec.2 x

theorem bigO_sub_aboveScale (R x : ValueField) : BigO R (x - aboveScale R x) :=
  (exists_aboveScale R).choose_spec.1 x

@[simp] theorem aboveScale_smul (R : ValueField) (r : ℝ) (x : ValueField) :
    aboveScale R (r • x) = r • aboveScale R x :=
  map_smul (aboveScaleLinear R) r x

@[simp] theorem aboveScale_aboveScale (R x : ValueField) :
    aboveScale R (aboveScale R x) = aboveScale R x := by
  have h := aboveScale_eq_zero.mpr (bigO_sub_aboveScale R x)
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

private def inc : ℝ →+*o ValueField :=
  ⟨algebraMap ℝ ValueField, algebraMap_mono _⟩

private theorem finite_residual (R x : ValueField) :
    0 ≤ mk ((x - aboveScale R x) / R) := by
  by_cases h : R = 0
  · simp [h]
  rw [← add_le_add_iff_left_of_ne_top (show mk R ≠ ⊤ by simpa),
    zero_add, ← mk_mul, div_mul_cancel₀ _ h]
  exact bigO_sub_aboveScale R x

/-- Real coefficient at scale `R`, extending standard part on `O(R)` in
units of `R` and zero on the chosen complement. -/
def scaleCoefficient (R : ValueField) : ValueField →ₗ[ℝ] ℝ where
  toFun x := stdPart ((x - aboveScale R x) / R)
  map_add' x y := by
    rw [map_add, add_sub_add_comm, add_div,
      stdPart_add (finite_residual _ _) (finite_residual _ _)]
  map_smul' r x := by
    rw [aboveScale_smul, ← smul_sub, Algebra.smul_def, mul_div_assoc]
    change stdPart (inc r * _) = r * _
    rw [stdPart_mul (mk_map_nonneg_of_archimedean _ _) (finite_residual _ _),
      stdPart_map_real]

private theorem scaleCoefficient_eq (R x : ValueField) :
    scaleCoefficient R x = stdPart ((x - aboveScale R x) / R) := rfl

@[simp] theorem aboveScale_self (R : ValueField) : aboveScale R R = 0 :=
  aboveScale_eq_zero.mpr (le_refl (mk R))

@[simp] theorem scaleCoefficient_self (h : R ≠ 0) : scaleCoefficient R R = 1 := by
  simp [scaleCoefficient_eq, h]

@[simp] theorem scaleCoefficient_zero_apply (x : ValueField) : scaleCoefficient 0 x = 0 := by
  simp [scaleCoefficient_eq]

@[simp] theorem scaleCoefficient_aboveScale (R x : ValueField) : scaleCoefficient R (aboveScale R x) = 0 := by
  simp [scaleCoefficient_eq]

theorem SmallO.bigO (h : SmallO R x) : BigO R x := by
  rcases h with h | rfl
  · exact h.le
  · exact le_top (α := ArchimedeanClass ValueField)

theorem smallO_iff_zero :
    SmallO R x ↔ aboveScale R x = 0 ∧ scaleCoefficient R x = 0 := by
  by_cases hb : aboveScale R x = 0
  · rw [scaleCoefficient_eq, stdPart_eq_zero, and_iff_right hb]
    have hf := finite_residual R x
    have hx := aboveScale_eq_zero.mp hb
    rw [hb, sub_zero] at hf ⊢
    by_cases h : R = 0
    · subst R
      have : x = 0 := by simpa [BigO] using hx
      simp [SmallO, this]
    rw [ne_comm, ← hf.lt_iff_ne,
      ← add_lt_add_iff_left_of_ne_top (show mk R ≠ ⊤ by simpa),
      zero_add, ← mk_mul, div_mul_cancel₀ _ h,
      smallO_iff h, mk_lt_mk]
  · exact iff_of_false (fun h => hb (aboveScale_eq_zero.mpr h.bigO)) (fun h => hb h.1)

private def atScaleFn (R : ValueField) : ValueField →+ ValueField where
  toFun x := aboveScale R x + scaleCoefficient R x • R
  map_zero' := by simp
  map_add' := by intros; rw [map_add, map_add, add_smul, add_add_add_comm]

private theorem aboveScale_atScaleFn (R x : ValueField) : aboveScale R (atScaleFn R x) = aboveScale R x := by
  simp [atScaleFn]

private theorem scaleCoefficient_atScaleFn (R x : ValueField) :
    scaleCoefficient R (atScaleFn R x) = scaleCoefficient R x := by
  by_cases h : R = 0
  · simp [h]
  simp [atScaleFn, scaleCoefficient_self h]

private theorem smallO_sub (R x : ValueField) : SmallO R (x - atScaleFn R x) := by
  rw [smallO_iff_zero]
  simp [aboveScale_atScaleFn, scaleCoefficient_atScaleFn]

private theorem atScaleFn_mono (R : ValueField) : Monotone (atScaleFn R) := by
  suffices h : ∀ x, 0 ≤ x → 0 ≤ atScaleFn R x by
    intro a b hab
    simpa only [map_sub, sub_nonneg] using h _ (sub_nonneg.mpr hab)
  intro x hx
  by_contra! h
  have le : x < x - atScaleFn R x := by simpa [lt_sub_iff_add_lt] using h
  have pos := hx.trans_lt le
  have hs := (smallO_sub R x).resolve_right pos.ne'
  obtain ⟨hb, hs⟩ := smallO_iff_zero.mp
    (Or.inl (hs.trans_le (mk_antitoneOn hx pos.le le.le)))
  simp [atScaleFn, hb, hs] at h

/-- Remove values of size `o(R)`. -/
def atScale (R : ValueField) : ValueField →+o ValueField :=
  ⟨atScaleFn R, atScaleFn_mono R⟩

theorem atScale_apply (R x : ValueField) :
    atScale R x = aboveScale R x + scaleCoefficient R x • R := by
  change atScaleFn R x = _
  simp [atScaleFn]

@[simp] theorem atScale_self (R : ValueField) : atScale R R = R := by
  by_cases h : R = 0
  · simp [h]
  simp [atScale_apply, h]

@[simp] theorem atScale_smul (R : ValueField) (r : ℝ) (x : ValueField) :
    atScale R (r • x) = r • atScale R x := by
  rw [atScale_apply, atScale_apply, aboveScale_smul, map_smul, smul_add, smul_assoc]

@[simp] theorem aboveScale_atScale (R x : ValueField) : aboveScale R (atScale R x) = aboveScale R x :=
  aboveScale_atScaleFn R x

@[simp] theorem scaleCoefficient_atScale (R x : ValueField) :
    scaleCoefficient R (atScale R x) = scaleCoefficient R x :=
  scaleCoefficient_atScaleFn R x

@[simp] theorem atScale_aboveScale (R x : ValueField) : atScale R (aboveScale R x) = aboveScale R x := by
  simp [atScale_apply]

@[simp] theorem atScale_atScale (R x : ValueField) : atScale R (atScale R x) = atScale R x := by
  rw [atScale_apply, aboveScale_atScale, scaleCoefficient_atScale]
  exact (atScale_apply ..).symm

theorem atScale_eq_zero : atScale R x = 0 ↔ SmallO R x := by
  rw [smallO_iff_zero]
  constructor
  · intro h
    simp [← aboveScale_atScale R x, ← scaleCoefficient_atScale R x, h]
  · rintro ⟨hb, hs⟩
    simp [atScale_apply, hb, hs]

theorem smallO_sub_atScale (R x : ValueField) : SmallO R (x - atScale R x) :=
  smallO_sub R x

theorem aboveScale_mono (R : ValueField) : Monotone (aboveScale R) := (aboveScale R).monotone'

theorem atScale_mono (R : ValueField) : Monotone (atScale R) := (atScale R).monotone'

/-- The projection `aboveScale` compares values modulo `O(R)`. -/
theorem aboveScale_le_iff (hR : 0 ≤ R) :
    aboveScale R x ≤ aboveScale R y ↔ ∃ n : ℕ, x ≤ y + n • R := by
  constructor
  · intro h
    rcases h.lt_or_eq with h | h
    · exact ⟨0, by simpa using ((aboveScale_mono R).reflect_lt h).le⟩
    · rw [← sub_eq_zero, ← map_sub, aboveScale_eq_zero, bigO_iff, abs_of_nonneg hR] at h
      obtain ⟨n, hn⟩ := h
      exact ⟨n, sub_le_iff_le_add'.mp ((le_abs_self _).trans hn)⟩
  · rintro ⟨n, hn⟩
    simpa only [map_add, map_nsmul, aboveScale_self, smul_zero, add_zero] using aboveScale_mono R hn

theorem aboveScale_lt_iff (hR : 0 ≤ R) :
    aboveScale R x < aboveScale R y ↔ ∀ n : ℕ, x + n • R < y := by
  simp [← not_le, aboveScale_le_iff hR]

theorem atScale_le_iff_scaleCoefficient (hR : 0 < R) (h : aboveScale R x = aboveScale R y) :
    atScale R x ≤ atScale R y ↔ scaleCoefficient R x ≤ scaleCoefficient R y := by
  rw [atScale_apply, atScale_apply, h, add_le_add_iff_left,
    smul_le_smul_iff_of_pos_right hR]

theorem atScale_lt_iff_scaleCoefficient (hR : 0 < R) (h : aboveScale R x = aboveScale R y) :
    atScale R x < atScale R y ↔ scaleCoefficient R x < scaleCoefficient R y := by
  rw [← not_le, atScale_le_iff_scaleCoefficient hR h.symm, not_le]

theorem atScale_lt_iff (hR : 0 < R) :
    atScale R x < atScale R y ↔ ∃ q : ℚ, 0 < q ∧ x + q • R < y := by
  constructor
  · intro h
    have hle : aboveScale R x ≤ aboveScale R y := by simpa using aboveScale_mono R h.le
    rcases hle.lt_or_eq with hb | hb
    · exact ⟨1, one_pos, by simpa using (aboveScale_lt_iff hR.le).mp hb 1⟩
    · obtain ⟨q, hq, hlt⟩ :=
        exists_rat_btwn (sub_pos.mpr ((atScale_lt_iff_scaleCoefficient hR hb).mp h))
      refine ⟨q, by exact_mod_cast hq, (atScale_mono R).reflect_lt ?_⟩
      rw [atScale_lt_iff_scaleCoefficient hR
        (by rw [map_add, map_rat_smul, aboveScale_self, smul_zero, add_zero, hb])]
      rw [map_add, map_rat_smul, scaleCoefficient_self hR.ne', Rat.smul_def, mul_one]
      exact lt_sub_iff_add_lt'.mp hlt
  · rintro ⟨q, hq, h⟩
    have h' := atScale_mono R h.le
    rw [map_add, map_rat_smul, atScale_self] at h'
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (smul_pos hq hR)) h'

theorem atScale_le_iff (hR : 0 < R) :
    atScale R x ≤ atScale R y ↔ ∀ q : ℚ, 0 < q → x ≤ y + q • R := by
  simp [← not_lt, atScale_lt_iff hR]

/-- Relative extended-real size. At positive scale, the signed value in
units of `R` modulo `o(R)`, reporting signed infinity when unbounded.
At zero scale, zero or signed infinity. -/
def relativeSize (R x : ValueField) : EReal :=
  if aboveScale R x = 0 then scaleCoefficient R x
  else if 0 < aboveScale R x then ⊤ else ⊥

theorem relativeSize_eq_coe (h : aboveScale R x = 0) :
    relativeSize R x = ↑(scaleCoefficient R x) := ite_eq_left h

theorem relativeSize_eq_top : relativeSize R x = ⊤ ↔ 0 < aboveScale R x := by
  by_cases h : aboveScale R x = 0 <;> simp [relativeSize, h]

theorem relativeSize_eq_bot : relativeSize R x = ⊥ ↔ aboveScale R x < 0 := by
  rcases lt_trichotomy (aboveScale R x) 0 with h | h | h
  · simp [relativeSize, h, h.ne, h.not_gt]
  · simp [relativeSize, h]
  · simp [relativeSize, h, h.ne', h.not_gt]

@[simp] theorem relativeSize_zero (R : ValueField) : relativeSize R 0 = 0 := by
  simp [relativeSize]

theorem relativeSize_smul_self (h : R ≠ 0) (r : ℝ) : relativeSize R (r • R) = r := by
  simp [relativeSize, h]

theorem relativeSize_qsmul_self (h : R ≠ 0) (q : ℚ) : relativeSize R (q • R) = ((q : ℝ) : EReal) := by
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact relativeSize_smul_self h _

theorem relativeSize_le_of_atScale_le (hR : 0 ≤ R) (h : atScale R x ≤ atScale R y) :
    relativeSize R x ≤ relativeSize R y := by
  have hb : aboveScale R x ≤ aboveScale R y := by simpa using aboveScale_mono R h
  rcases lt_or_ge (aboveScale R x) 0 with hn|hn
  · rw [relativeSize_eq_bot.mpr hn]; exact bot_le
  rcases lt_or_ge 0 (aboveScale R y) with hp|hp
  · rw [relativeSize_eq_top.mpr hp]; exact le_top
  rw [relativeSize_eq_coe ((hb.trans hp).antisymm hn),
    relativeSize_eq_coe (hp.antisymm (hn.trans hb)), EReal.coe_le_coe_iff]
  rcases hR.eq_or_lt with h0|h0
  · simp [← h0]
  exact (atScale_le_iff_scaleCoefficient h0 (hb.antisymm (hp.trans hn))).mp h

theorem relativeSize_mono (hR : 0 ≤ R) : Monotone (relativeSize R) :=
  fun _ _ h => relativeSize_le_of_atScale_le hR (atScale_mono R h)

theorem atScale_lt_iff_relativeSize_pos (hR : 0 ≤ R) :
    atScale R x < atScale R y ↔ 0 < relativeSize R (y - x) := by
  rw [← sub_pos, ← map_sub]
  generalize y - x = z
  constructor
  · intro h
    have hb : 0 ≤ aboveScale R z := by simpa using aboveScale_mono R h.le
    rcases hb.eq_or_lt with he|hp
    · rw [atScale_apply, ← he, zero_add] at h
      rw [relativeSize_eq_coe he.symm, EReal.coe_pos]
      exact lt_of_not_ge fun h' => h.not_ge (smul_nonpos_of_nonpos_of_nonneg h' hR)
    · simp [relativeSize_eq_top.mpr hp]
  · contrapose!
    intro h
    rw [← relativeSize_zero R]
    exact relativeSize_le_of_atScale_le hR (by simpa using h)

variable {a : EReal}

theorem relativeSize_lt_iff (hR : 0 < R) :
    relativeSize R x < a ↔ ∃ q : ℚ, ((q : ℝ) : EReal) < a ∧ x < q • R := by
  constructor
  · intro h
    obtain ⟨q, hq, ha⟩ := EReal.exists_rat_btwn_of_lt h
    rw [← relativeSize_qsmul_self hR.ne'] at hq
    exact ⟨q, ha, (relativeSize_mono hR.le).reflect_lt hq⟩
  · rintro ⟨q, ha, hq⟩
    rw [← relativeSize_qsmul_self hR.ne'] at ha
    exact (relativeSize_mono hR.le hq.le).trans_lt ha

theorem lt_relativeSize_iff (hR : 0 < R) :
    a < relativeSize R x ↔ ∃ q : ℚ, a < ((q : ℝ) : EReal) ∧ q • R < x := by
  constructor
  · intro h
    obtain ⟨q, ha, hq⟩ := EReal.exists_rat_btwn_of_lt h
    rw [← relativeSize_qsmul_self hR.ne'] at hq
    exact ⟨q, ha, (relativeSize_mono hR.le).reflect_lt hq⟩
  · rintro ⟨q, ha, hq⟩
    rw [← relativeSize_qsmul_self hR.ne'] at ha
    exact ha.trans_le (relativeSize_mono hR.le hq.le)

end

end OAI.RingTheory.ValueField
end
-- <<< OAI.RingTheory.ValueField.Scale


-- >>> OAI.RingTheory.LogValuation.FiniteRankInduction
section
/-!
# Induction principle on scales

For a valuation of finite rational rank, its last nontrivial scale survives quotienting
by smaller orders of magnitude. Collapsing that scale decreases the rational rank,
giving induction on the rank for properties preserved by coarsening.
-/

open OAI.RingTheory.Dimension
open OAI.RingTheory.Dimension.Submodule

section

namespace OAI.RingTheory.LogValuation
open Set ValueField

open ArchimedeanClass in
/-- Last scale for a nontrivial finite-rational-rank valuation. Modulo
little-o there is no change in the value order, but modulo big-O the
rational rank drops. -/
theorem exists_last_scale {K : Type*} [Field K] (v : LogValuation K ValueField)
    (h : v.rationalRank < ⊤) (hne : ¬ v.Trivial K) :
    ∃ R : ValueField, 0 < R ∧ InjOn (atScale R) v.valueGroup ∧
      ((v.map (atScale R)).map (aboveScale R)).rationalRank < v.rationalRank := by
  rw [v.trivial_iff_rationalRank_zero, ← v.enatRank_rationalSpan, Dimension.enatRank_zero_iff,
    not_subsingleton_iff_nontrivial] at hne
  have hfin : Dimension.enatRank ℚ v.rationalSpan < ⊤ := v.enatRank_rationalSpan.symm ▸ h
  -- Find x of smallest archimedean scale by minimizing dimension of O(x).
  let O (x : v.rationalSpan) :=
    LinearMap.ker (((aboveScale x).toAddMonoidHom.toRatLinearMap).domRestrict v.rationalSpan)
  have hO (x y : v.rationalSpan) : y ∈ O x ↔
      ArchimedeanClass.mk x.val ≤ ArchimedeanClass.mk y.val := aboveScale_eq_zero
  obtain ⟨x, hx, hx'⟩ :=
    (wellFounded_lt.onFun (f := fun x ↦ enatRank ℚ (O x))).has_min {x | x ≠ 0} (exists_ne 0)
  have hx0 : x.val ≠ 0 := fun h ↦ hx (Subtype.ext h)
  refine ⟨|x.val|, abs_pos.mpr hx0, ?_, ?_⟩
  · intro a ha b hb hab
    let y : v.rationalSpan :=
      ⟨a - b, v.rationalSpan.sub_mem (v.valueGroup_subset_rationalSpan ha)
        (v.valueGroup_subset_rationalSpan hb)⟩
    have hsmall : atScale |x.val| y.val = 0 := (map_sub _ a b).trans (sub_eq_zero.mpr hab)
    apply sub_eq_zero.mp
    change y.val = 0
    by_contra hy
    have hlt := (atScale_eq_zero.mp hsmall).resolve_right hy
    rw [mk_abs] at hlt
    have hle : O y ≤ O x := fun z hz ↦ (hO x z).mpr (hlt.le.trans ((hO y z).mp hz))
    have eqO : O y = O x :=
      Submodule.eq_of_le_of_enatRank_le hle
        (not_lt.mp (hx' y (fun h ↦ hy (congrArg Subtype.val h))))
        ((enatRank_le (O x)).trans_lt hfin)
    apply hlt.not_ge
    rw [← hO, eqO, hO]
  · rw [v.map_map, ← enatRank_rationalSpan, v.rationalSpan_map, ← v.enatRank_rationalSpan,
      ← LinearMap.range_domRestrict]
    by_contra! hle
    apply hx
    apply LinearMap.injective_of_enatRank_range _ hle hfin
    rw [map_zero]
    change aboveScale |x.val| (atScale |x.val| x.val) = 0
    rw [aboveScale_atScale, aboveScale_eq_zero, BigO, mk_abs]

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem isAbhyankar_of_trivial (v : LogValuation K ValueField) [v.Trivial k] (ht : v.Trivial K) :
    v.IsAbhyankar k := by
  apply v.isAbhyankar_of_le
  let f : K →ₐ[k] v.AssociatedGraded :=
    { algebraMap K v.AssociatedGraded with commutes' := fun _ => rfl }
  exact Dimension.enatTrdeg_le_of_injective f f.injective

/-- With a predicate stable under coarsening, show that it implies
Abhyankar by reducing to the case where there is a *last scale*
with the coarsening preceding it already Abhyankar. -/
theorem isAbhyankar_last_induction (P : LogValuation K ValueField → Prop)
    (hfinite : Dimension.enatTrdeg k K < ⊤)
    (map : ∀ v, P v → ∀ f : ValueField →+o ValueField, P (v.map f))
    (step : ∀ (v : LogValuation K ValueField) [v.Trivial k], P v →
      ∀ R : ValueField, 0 < R → (∀ f, atScale R (v.value f) = v.value f) →
        (v.map (aboveScale R)).IsAbhyankar k → v.IsAbhyankar k)
    (v : LogValuation K ValueField) :
    ∀ [v.Trivial k], P v → v.IsAbhyankar k := by
  induction v using (wellFounded_lt.onFun (f := rationalRank)).induction with
  | _ v ih =>
    intro _ h
    by_cases ht : v.Trivial K
    · exact isAbhyankar_of_trivial v ht
    obtain ⟨R, hR, hinj, hlt⟩ := exists_last_scale v (v.rationalRank_lt_top hfinite) ht
    have hs := map v h (atScale R)
    have hb := ih _ hlt (map _ hs (aboveScale R))
    have ha := step _ hs R hR (fun f => by rw [map_value, atScale_atScale]) hb
    exact (v.enatTrdeg_graded_map k hinj).symm.trans ha

end OAI.RingTheory.LogValuation
end
end
-- <<< OAI.RingTheory.LogValuation.FiniteRankInduction


-- >>> OAI.RingTheory.LogValuation.Refinement
section
/-!
# Refinement by a residue valuation

Let `v` take values modulo `o(R)`, and let `m` be its coarsening modulo `O(R)`.
The values of `v` on units for `m`, measured in units of `R`, induce a real
logarithmic valuation on the residue field of `m`.

Conversely, given a toric basis, we lift a residue valuation while keeping the
values of `v` on Laurent monomials. This determines the refinement everywhere
since the monomials and the units generate the multiplicative group.
-/

section

namespace OAI.RingTheory.LogValuation

section

variable {K ι : Type*} [Field K]

/-- `v` refines `m` with residual valuation `w` at scale `R`. -/
structure Refines (v m : LogValuation K ValueField) (R : ValueField)
    (w : LogValuation m.Residue ℝ) : Prop where
  scale_pos : 0 < R
  lt_of_coarse_lt : ∀ {x y : K}, m x < m y → v x < v y
  value_eq : ∀ {x : K}, m x = 0 → v.value x = w.value (m.residue x) • R

end

-- For a multiplicative norm, the ultrametric inequality follows once two
-- elements of strictly negative log norm cannot sum to one.
private theorem exists_of_additive_value {K Δ : Type*} [Field K] [AddCommGroup Δ] [LinearOrder Δ]
    [IsOrderedAddMonoid Δ] (s : K → Δ)
    (hmul : ∀ {x y}, x ≠ 0 → y ≠ 0 → s (x * y) = s x + s y)
    (hneg : ∀ {x y}, x ≠ 0 → y ≠ 0 → s x < 0 → s y < 0 → x + y = 1 → False) :
    ∃ v : LogValuation K Δ, ∀ x, x ≠ 0 → v.value x = s x := by
  classical
  let f (x : K) : WithBot Δ := if x = 0 then ⊥ else ↑(s x)
  suffices h : ∃ v : LogValuation K Δ, ⇑v = f by
    obtain ⟨v, hv⟩ := h
    exact ⟨v, fun x hx => v.value_eq (by simp [hv, f, hx])⟩
  refine ⟨⟨f, by simp [f], ?_, ?_, ?_⟩, rfl⟩
  · have h := hmul one_ne_zero one_ne_zero
    have h' : s 1 = 0 := by simpa using h.symm
    simp [f, h']
  · intro x y
    by_cases hx : x = 0
    · simp [f, hx]
    by_cases hy : y = 0
    · simp [f, hy]
    simp [f, hx, hy, hmul hx hy]
  · intro x y
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    by_cases hz : x + y = 0
    · simp [f, hz]
    simp only [f, ite_eq_right hx, ite_eq_right hy, ite_eq_right hz, le_max_iff, WithBot.coe_le_coe]
    by_contra! h
    have neg {a z} (ha : a ≠ 0) (hz : z ≠ 0) (h : s a < s z) : s (a / z) < 0 := by
      have e := hmul (div_ne_zero ha hz) hz
      rw [div_mul_cancel₀ _ hz] at e
      exact (add_lt_add_iff_right (s z)).mp (by rw [← e, zero_add]; exact h)
    exact hneg (div_ne_zero hx hz) (div_ne_zero hy hz)
      (neg hx hz h.1) (neg hy hz h.2) (by rw [← add_div, div_self hz])

variable {K : Type*} [Field K] {m v : LogValuation K ValueField} {R : ValueField}

private theorem lt_of_aboveScale_lt (hbig : ∀ x, ValueField.aboveScale R (v.value x) = m.value x) :
    ∀ {x y}, m x < m y → v x < v y := by
  have eq (x) : WithBot.map (ValueField.aboveScale R) (v x) = m x := by
    by_cases hx : x = 0
    · simp [hx]
    rw [m.eq_value hx, v.eq_value hx, WithBot.map_coe, hbig]
  intro x y h
  exact (ValueField.aboveScale_mono R).withBot_map.reflect_lt (by rwa [eq, eq])

/-- `v` induces a residual valuation at scale `R`. -/
theorem exists_residue_valuation (hR : 0 < R)
    (hbig : ∀ x, ValueField.aboveScale R (v.value x) = m.value x)
    (hsmall : ∀ x, ValueField.atScale R (v.value x) = v.value x) :
    ∃ w, v.Refines m R w := by
  -- Read `v` on arbitrary representatives, dividing by the scale.
  choose f hf using m.residue_surjective
  let s (y : m.Residue) := ValueField.scaleCoefficient R (v.value (f y))
  have s_eq {x} (hx : m x = 0) : s (m.residue x) = ValueField.scaleCoefficient R (v.value x) := by
    have hm : m (f (m.residue x)) = 0 := by
      rw [← m.residue_ne_zero_iff, hf]
      exact m.residue_ne_zero_iff.mpr hx
    unfold s
    apply congrArg
    refine LogValuation.value_eq_of_eq (v.map_eq_of_sub_lt (lt_of_aboveScale_lt hbig ?_))
    rw [hx]
    exact (m.residue_eq_iff hm.le hx.le).mp (hf _)
  have eq {x} (hx : m x = 0) : v.value x = s (m.residue x) • R := by
    rw [s_eq hx]
    exact (hsmall x).symm.trans (by
      rw [ValueField.atScale_apply, hbig, show m.value x = 0 from m.value_eq hx, zero_add])

  have mul : ∀ {a b}, a ≠ 0 → b ≠ 0 → s (a * b) = s a + s b := by
    intro a b ha hb
    obtain ⟨x, hx, rfl⟩ := m.exists_residue_ne ha
    obtain ⟨y, hy, rfl⟩ := m.exists_residue_ne hb
    have hxy : m (x * y) = 0 := by rw [m.map_mul, hx, hy, add_zero]
    rw [← m.residue_mul hx.le hy.le, s_eq hxy,
      v.value_mul (m.ne_zero_of_apply_eq_zero hx) (m.ne_zero_of_apply_eq_zero hy),
      s_eq hx, s_eq hy, map_add]
  have neg : ∀ {a b}, a ≠ 0 → b ≠ 0 → s a < 0 → s b < 0 → a + b = 1 → False := by
    have aux {x} (hx : m x = 0) (h : s (m.residue x) < 0) : v x < 0 := by
      rw [v.eq_value (m.ne_zero_of_apply_eq_zero hx), eq hx]
      exact WithBot.coe_lt_coe.mpr (smul_neg_of_neg_of_pos h hR)
    intro a b ha hb ha' hb' h
    obtain ⟨x, hx, rfl⟩ := m.exists_residue_ne ha
    obtain ⟨y, hy, rfl⟩ := m.exists_residue_ne hb
    have e : v (x + y) = v 1 := by
      apply v.map_eq_of_sub_lt
      apply lt_of_aboveScale_lt hbig
      rw [m.map_one, ← m.residue_eq_iff (m.map_add_le hx.le hy.le) m.map_one.le,
        m.residue_add hx.le hy.le, h, m.residue_one]
    exact (v.map_add_lt (aux hx ha') (aux hy hb')).ne (e.trans v.map_one)

  obtain ⟨w, hw⟩ := exists_of_additive_value s mul neg
  refine ⟨w, hR, lt_of_aboveScale_lt hbig, fun {x} hx => ?_⟩
  rw [hw _ (m.residue_ne_zero_iff.mpr hx)]
  exact eq hx

/-- Lift a residual valuation, keeping prescribed values of toric monomials. -/
theorem ToricBasis.exists_refinement {ι : Type*} [Fintype ι] {t : ι → K}
    (T : ToricBasis m t) (hR : 0 < R)
    (hbig : ∀ x, ValueField.aboveScale R (v.value x) = m.value x)
    (hsmall : ∀ x, ValueField.atScale R (v.value x) = v.value x)
    (w : LogValuation m.Residue ℝ) :
    ∃ g : LogValuation K ValueField, g.Refines m R w ∧
      (∀ x, ValueField.aboveScale R (g.value x) = m.value x) ∧
      (∀ x, ValueField.atScale R (g.value x) = g.value x) ∧
      ∀ x, v (T.monomial x) = g (T.monomial x) := by
  -- The only possible values: normalize by the marking monomial, then
  -- take residue and use `w` there.
  let s (x : K) :=
    v.value (T.monomial x) + w.value (m.residue (x / T.monomial x)) • R
  have s_eq {x} (hx : m x = 0) : s x = w.value (m.residue x) • R := by
    simp [s, T.monomial_of_val hx]
  have big (x) : ValueField.aboveScale R (s x) = m.value x := by
    simp [s, hbig, T.value_monomial]

  have mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → s (x * y) = s x + s y := by
    intro x y hx hy
    have hX := T.val_div_monomial hx
    have hY := T.val_div_monomial hy
    unfold s
    rw [T.monomial_mul hx hy, v.value_mul (T.monomial_ne_zero _) (T.monomial_ne_zero _),
      mul_div_mul_comm, m.residue_mul hX.le hY.le,
      w.value_mul (m.residue_ne_zero_iff.mpr hX) (m.residue_ne_zero_iff.mpr hY), add_smul, add_add_add_comm]
  have neg : ∀ {x y}, x ≠ 0 → y ≠ 0 → s x < 0 → s y < 0 → x + y = 1 → False := by
    have aux {x} (h : s x < 0) : m x ≤ 0 ∧ w (m.residue x) < 0 := by
      have h' := ValueField.aboveScale_mono R h.le
      rw [big, map_zero, m.value_nonpos_iff] at h'
      refine ⟨h', ?_⟩
      rcases h'.lt_or_eq with hx | hx
      · simp [m.residue_of_lt hx]
      · rw [s_eq hx] at h
        rw [w.eq_value (m.residue_ne_zero_iff.mpr hx)]
        apply WithBot.coe_lt_coe.mpr
        exact lt_of_not_ge fun hp => h.not_ge (smul_nonneg hp hR.le)
    intro x y _ _ hx hy h
    obtain ⟨hxm, hxw⟩ := aux hx
    obtain ⟨hym, hyw⟩ := aux hy
    exact (w.map_add_lt hxw hyw).ne (by
      rw [← m.residue_add hxm hym, h, m.residue_one, w.map_one])

  obtain ⟨g, hg⟩ := exists_of_additive_value s mul neg
  have geq (x) : g.value x = s x := by
    by_cases hx : x = 0
    · simp [hx, s, T.monomial_zero]
    exact hg _ hx
  have gbig (x) : ValueField.aboveScale R (g.value x) = m.value x := by rw [geq, big]
  refine ⟨g, ⟨hR, lt_of_aboveScale_lt gbig, ?_⟩, gbig, ?_, ?_⟩
  · intro x hx
    rw [geq, s_eq hx]
  · intro x
    simp [geq, s, hsmall]
  · intro x
    apply (v.value_eq_value_iff g _).mp
    simp [geq, s, T.monomial_monomial, T.monomial_ne_zero]

/-- Transfer triviality on a coefficient field through the refinement relation. -/
theorem Refines.trivial_iff {w : LogValuation m.Residue ℝ} (h : v.Refines m R w)
    (k : Type*) [Field k] [Algebra k K] [m.Trivial k] :
    v.Trivial k ↔ w.Trivial k := by
  have iff {c : k} (hc : c ≠ 0) :
      v (algebraMap k K c) = 0 ↔ w (algebraMap k m.Residue c) = 0 := by
    rw [v.eq_value ((map_ne_zero _).mpr hc), w.eq_value ((map_ne_zero _).mpr hc),
      h.value_eq (m.trivial hc), m.residue_algebraMap]
    simp [smul_eq_zero, h.scale_pos.ne']
  exact ⟨fun _ => ⟨fun _ hc => (iff hc).mp (v.trivial hc)⟩,
    fun _ => ⟨fun _ hc => (iff hc).mpr (w.trivial hc)⟩⟩

/-- Compare values of units in a refinement. -/
theorem Refines.le_add_iff_residue_le_add {w : LogValuation m.Residue ℝ}
    (H : v.Refines m R w) {f g : K}
    (hf : m f = 0) (hg : m g = 0) (C : ℝ) :
    v f ≤ v g + ↑(C • R) ↔ w (m.residue f) ≤ w (m.residue g) + ↑C := by
  rw [v.eq_value (m.ne_zero_of_apply_eq_zero hf), v.eq_value (m.ne_zero_of_apply_eq_zero hg),
    H.value_eq hf, H.value_eq hg,
    w.eq_value (m.residue_ne_zero_iff.mpr hf), w.eq_value (m.residue_ne_zero_iff.mpr hg),
    ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe, WithBot.coe_le_coe,
    ← add_smul, smul_le_smul_iff_of_pos_right H.scale_pos]

/-- A bound with margin `c` at scale `R` can be checked on residues when
the right-hand side is a unit for the coarsening. -/
theorem Refines.add_le_iff_residue_add_le {w : LogValuation m.Residue ℝ}
    (hv : v.Refines m R w) (big : v.map (ValueField.aboveScale R) = m)
    {a b : K} (ha : m a ≤ 0) (hb : m b = 0) (c : ℝ) :
    v a + ↑(c • R) ≤ v b ↔ w (m.residue a) + c ≤ w (m.residue b) := by
  rcases ha.lt_or_eq with h | h
  · refine iff_of_true ?_ (by simp [m.residue_of_lt h])
    refine ((ValueField.aboveScale_mono R).withBot_map.reflect_lt ?_).le
    rw [WithBot.map_add, WithBot.map_coe, ValueField.aboveScale_smul, ValueField.aboveScale_self,
      smul_zero, WithBot.coe_zero, add_zero, ← LogValuation.map_apply,
      ← LogValuation.map_apply, big, hb]
    exact h
  · rw [v.eq_value (m.ne_zero_of_apply_eq_zero h), v.eq_value (m.ne_zero_of_apply_eq_zero hb),
      hv.value_eq h, hv.value_eq hb, ← WithBot.coe_add,
      WithBot.coe_le_coe, ← add_smul, smul_le_smul_iff_of_pos_right hv.scale_pos,
      w.eq_value (m.residue_ne_zero_iff.mpr h), w.eq_value (m.residue_ne_zero_iff.mpr hb),
      ← WithBot.coe_add, WithBot.coe_le_coe]

end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.Refinement

-- >>> OAI.RingTheory.LogValuation.UnitLifts
section
/-!
# Orthogonality of a lifted p-basis

Let `t` realize a basis of the value group of `m`. Let `X` be unit lifts of a
p-basis `x` in the residue field. Divide a p-expansion in `(t, X)` by a dominant
term of the form `d^p t^a`. Comparing exponents modulo `p` shows that only terms
with toric exponents `a` survive reduction. Their sum is a p-expansion in `x`.

Consequently `(t, X)` is orthogonal for `m`. Orthogonality of `x` for a residue
valuation also gives orthogonality for the corresponding refinement. Conversely,
a distortion bound for the refined valuation descends to the residue field.
-/

open OAI.RingTheory.Frobenius

namespace OAI.RingTheory.LogValuation

/-- Unit lifts of a tuple in the residue field. -/
structure UnitLifts {K ι : Type*} [Field K]
    (m : LogValuation K ValueField) (x : ι → m.Residue) (X : ι → K) : Prop where
  val_eq_zero : ∀ i, m (X i) = 0
  residue_eq : ∀ i, m.residue (X i) = x i

variable {K ι α : Type*} [Field K] [Fintype ι] [Fintype α] {p : ℕ}
variable {m v : LogValuation K ValueField} {w : LogValuation m.Residue ℝ} {R : ValueField}
variable {t : ι → K} {X : α → K} {x : α → m.Residue}

private theorem val_div_le_div {f g h : K} (hh : h ≠ 0) :
    m (f / h) ≤ m (g / h) ↔ m f ≤ m g := by
  rw [div_eq_mul_inv, div_eq_mul_inv, m.map_mul, m.map_mul,
    WithBot.add_le_add_iff_right (m.ne_bot (inv_ne_zero hh))]

private noncomputable def basisTerm (t : ι → K) (d : K) (a : ι → Fin p) : K :=
  d ^ p * pMonomial t a

private theorem ToricBasis.pMonomial_ne_zero (T : ToricBasis m t) (a : ι → Fin p) :
    pMonomial t a ≠ 0 := by
  rw [pMonomial_eq]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (T.ne_zero i)

private theorem ToricBasis.basisTerm_ne_zero (T : ToricBasis m t) {d : K}
    (hd : d ≠ 0) (a : ι → Fin p) : basisTerm t d a ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hd) (T.pMonomial_ne_zero a)

private theorem ToricBasis.exponent_basisTerm_mod (T : ToricBasis m t)
    {d : K} {a : ι → Fin p} (hd : basisTerm t d a ≠ 0) (i : ι) :
    T.exponent (basisTerm t d a) i % (p : ℤ) = ↑(a i).val := by
  unfold basisTerm at hd ⊢
  rw [T.exponent_mul (left_ne_zero_of_mul hd) (right_ne_zero_of_mul hd), T.exponent_pow,
    pMonomial_eq, T.exponent_monomial (fun j => (a j).val), Pi.add_apply, Pi.smul_apply,
    nsmul_eq_mul, Int.mul_add_emod_self_left]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (a i).isLt)

private theorem basisTerm_sum_elim (t : ι → K) (X : α → K) (c : K)
    (a : ι → Fin p) (b : α → Fin p) :
    basisTerm (Sum.elim t X) c (Sum.elim a b) = basisTerm t c a * pMonomial X b := by
  rw [basisTerm, basisTerm, pMonomial_sum_elim, ← mul_assoc]

private theorem ToricBasis.basisTerm_div (T : ToricBasis m t) (X : α → K)
    (c d : K) (a : ι → Fin p) (b : α → Fin p) :
    basisTerm (Sum.elim t X) c (Sum.elim a b) / basisTerm t d a =
      pMonomial X b * (c / d) ^ p := by
  rw [basisTerm_sum_elim, mul_comm, mul_div_assoc, basisTerm, basisTerm,
    mul_div_mul_right _ _ (T.pMonomial_ne_zero a), div_pow]

namespace UnitLifts

private theorem val_pMonomial (L : UnitLifts m x X) (b : α → Fin p) :
    m (pMonomial X b) = 0 := by
  simp [pMonomial_eq, m.map_prod, L.val_eq_zero]

private theorem residue_pMonomial (L : UnitLifts m x X) (b : α → Fin p) :
    m.residue (pMonomial X b) = pMonomial x b := by
  rw [pMonomial_eq, pMonomial_eq, m.residue_prod]
  · simp only [m.residue_pow, L.residue_eq]
  intro i _
  simp [L.val_eq_zero]

private theorem residue_of_eq (L : UnitLifts m x X) (T : ToricBasis m t)
    (c d : K) (a : ι → Fin p) (b : α → Fin p) :
    m.residue (basisTerm (Sum.elim t X) c (Sum.elim a b) / basisTerm t d a) =
      m.residue (c / d) ^ p * pMonomial x b := by
  rw [T.basisTerm_div, m.residue_mul_of_eq_zero_left (L.val_pMonomial b), L.residue_pMonomial,
    m.residue_pow, mul_comm]

private theorem residue_of_ne (L : UnitLifts m x X) (T : ToricBasis m t)
    (c d : K) {a a' : ι → Fin p} (h : a' ≠ a) (b : α → Fin p) :
    m.residue (basisTerm (Sum.elim t X) c (Sum.elim a' b) / basisTerm t d a) = 0 := by
  rw [m.residue_eq_zero_iff, basisTerm_sum_elim, mul_comm, mul_div_assoc, m.map_mul,
    L.val_pMonomial, zero_add]
  intro hu
  obtain ⟨hc, hd⟩ := div_ne_zero_iff.mp (m.ne_zero_of_apply_eq_zero hu)
  have heq : m (basisTerm t c a') = m (basisTerm t d a) := by
    calc
      _ = m ((basisTerm t c a' / basisTerm t d a) * basisTerm t d a) := by rw [div_mul_cancel₀ _ hd]
      _ = _ := by rw [m.map_mul, hu, zero_add]
  refine h (funext fun i => Fin.ext (Int.ofNat_inj.mp ?_))
  rw [← T.exponent_basisTerm_mod hc, ← T.exponent_basisTerm_mod hd, T.exponent_congr heq]

variable (L : UnitLifts m x X) (T : ToricBasis m t) (hx : IsPBasis p x)

include L T hx

private theorem coeff_normalized (c : (ι ⊕ α → Fin p) → K)
    (a : ι → Fin p) (d : K)
    (h : ∀ e, m (basisTerm (Sum.elim t X) (c e) e / basisTerm t d a) ≤ 0)
    (b : α → Fin p) :
    hx.coeff (m.residue (pSum p (Sum.elim t X) c / basisTerm t d a)) b =
      m.residue (c (Sum.elim a b) / d) := by
  classical
  let f (e : ι ⊕ α → Fin p) := basisTerm (Sum.elim t X) (c e) e / basisTerm t d a
  have hsum : pSum p (Sum.elim t X) c / basisTerm t d a = ∑ e, f e := by
    simp only [f, div_eq_mul_inv, pSum_eq, basisTerm, Finset.sum_mul]
  refine congrFun ((hx.coeff_eq_iff _ (fun b => m.residue (c (Sum.elim a b) / d))).mpr ?_) b
  rw [hsum, m.residue_sum (fun e _ => h e)]
  calc
    ∑ e, m.residue (f e) = ∑ a', ∑ b', m.residue (f (Sum.elim a' b')) := by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _).symm
        _ _ (fun _ => rfl)).symm
    _ = ∑ b', m.residue (f (Sum.elim a b')) :=
      Finset.sum_eq_single_of_mem a (Finset.mem_univ _) fun _ _ ha =>
        Finset.sum_eq_zero fun _ _ => L.residue_of_ne T _ _ ha _
    _ = _ := by
      rw [pSum_eq]
      exact Finset.sum_congr rfl fun _ _ => L.residue_of_eq T _ _ _ _

variable [NeZero p]

-- Reduce p-orthogonality to normalized sums g whose residue has b-th
-- Cartier coefficient one. Handles coarse and refined valuations uniformly.
private theorem orthogonalPMonomials_of_coeff_eq_one
    (hc : ∀ {f g : K}, m f < m g → v f < v g)
    (h : ∀ {g : K} {b : α → Fin p}, m g = 0 → hx.coeff (m.residue g) b = 1 →
      v (pMonomial X b) ≤ v g) :
    v.OrthogonalPMonomials p (Sum.elim t X) := by
  intro c e
  -- Choose a largest term; its size is also maximal for m.
  let term (e) := basisTerm (Sum.elim t X) (c e) e
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => v (term i))
  apply (hi e).trans
  obtain ⟨a, b, rfl⟩ : ∃ a b, Sum.elim a b = i :=
    ⟨i ∘ Sum.inl, i ∘ Sum.inr, funext fun j => by cases j <;> rfl⟩
  let d := c (Sum.elim a b)
  by_cases hd : d = 0
  · change v (basisTerm _ d _) ≤ _
    rw [basisTerm, hd, zero_pow (NeZero.ne _), zero_mul, v.map_zero]
    exact bot_le
  -- After normalization, the chosen term becomes X^b.
  let z := basisTerm t d a
  have hz : z ≠ 0 := T.basisTerm_ne_zero hd a
  have hterm : term (Sum.elim a b) / z = pMonomial X b := by
    rw [show term (Sum.elim a b) / z = pMonomial X b * (d / d) ^ p from T.basisTerm_div ..,
      div_self hd, one_pow, mul_one]
  apply (val_div_le_div hz).mp
  rw [hterm]
  -- Compute a residue Cartier coefficient of the normalized sum.
  have hbound (j) : m (term j / z) ≤ 0 := calc
    _ ≤ m (term (Sum.elim a b) / z) :=
      (val_div_le_div hz).mpr (le_of_not_gt fun ht => (hi j).not_gt (hc ht))
    _ = 0 := by rw [hterm, L.val_pMonomial]
  let g := pSum p (Sum.elim t X) c / z
  have hg : hx.coeff (m.residue g) b = 1 := calc
    _ = m.residue (d / d) := L.coeff_normalized T hx c a d hbound b
    _ = 1 := by rw [div_self hd, m.residue_one]
  refine h (m.residue_ne_zero_iff.mp ?_) hg
  intro hzero
  rw [hzero, hx.coeff_zero, Pi.zero_apply] at hg
  exact zero_ne_one hg

/-- The tuple `(t,X)` is p-orthogonal at the coarse valuation. -/
theorem orthogonalPMonomials : m.OrthogonalPMonomials p (Sum.elim t X) :=
  L.orthogonalPMonomials_of_coeff_eq_one T hx (fun h => h)
    (fun hg _ => le_of_eq ((L.val_pMonomial _).trans hg.symm))

/-- The tuple `(t,X)` is p-independent. -/
theorem isPIndependent [IsFrobeniusExponent K p] : IsPIndependent p (Sum.elim t X) :=
  (L.orthogonalPMonomials T hx).independent (by
    rintro (i|i)
    · exact T.ne_zero i
    · exact m.ne_zero_of_apply_eq_zero (L.val_eq_zero i))

/-- p-orthogonality ascends from the residual valuation. -/
theorem orthogonalPMonomials_refinement (H : v.Refines m R w)
    (orth : w.OrthogonalPMonomials p x) :
    v.OrthogonalPMonomials p (Sum.elim t X) := by
  apply L.orthogonalPMonomials_of_coeff_eq_one T hx H.lt_of_coarse_lt
  intro g b hg hc
  have h := orth.coeff hx (m.residue g) b
  rw [hc, one_pow, one_mul, ← L.residue_pMonomial] at h
  have hi := H.le_add_iff_residue_le_add (L.val_pMonomial b) hg 0
  rw [zero_smul, WithBot.coe_zero, WithBot.coe_zero, add_zero, add_zero] at hi
  exact hi.mpr h

/-- The coefficient with zero toric exponent specializes to the corresponding
coefficient of the residue. -/
theorem residue_coeff (hX : IsPBasis p (Sum.elim t X)) {f : K} (hf : m f ≤ 0)
    (e : α → Fin p) :
    m (hX.coeff f (Sum.elim 0 e)) ≤ 0 ∧
      m.residue (hX.coeff f (Sum.elim 0 e)) = hx.coeff (m.residue f) e := by
  have h (j) := ((L.orthogonalPMonomials T hx).coeff hX f j).trans hf
  constructor
  · specialize h (Sum.elim 0 e)
    rwa [pMonomial_sum_elim, pMonomial_zero, one_mul, m.map_mul, L.val_pMonomial, add_zero,
      m.map_pow, nsmul_nonpos_iff (NeZero.ne _)] at h
  · have hz : basisTerm t 1 (0 : ι → Fin p) = 1 := by simp [basisTerm]
    have hres := L.coeff_normalized T hx (hX.coeff f) 0 1
      (fun j => by rw [hz, div_one]; exact h j) e
    rw [hz, hX.pSum_coeff, div_one, div_one] at hres
    exact hres.symm

/-- Bounded loss descends from the refined to the residual valuation. -/
theorem residue_coeff_le (H : v.Refines m R w) (hX : IsPBasis p (Sum.elim t X))
    {C : ℝ}
    (h : ∀ f e, v (hX.coeff f e ^ p * pMonomial (Sum.elim t X) e) ≤ v f + ↑(C • R))
    (f : m.Residue) (e : α → Fin p) :
    w (hx.coeff f e ^ p * pMonomial x e) ≤ w f + ↑C := by
  by_cases hf : f = 0
  · simp [hf, NeZero.ne]
  obtain ⟨g, hg, rfl⟩ := m.exists_residue_ne hf
  rw [← (L.residue_coeff T hx hX hg.le e).2, ← L.residue_pMonomial, ← m.residue_pow,
    mul_comm, ← m.residue_mul_of_eq_zero_left (L.val_pMonomial e), mul_comm]
  by_cases hu : m (hX.coeff g (Sum.elim 0 e) ^ p * pMonomial X e) = 0
  · apply (H.le_add_iff_residue_le_add hu hg C).mp
    simpa only [pMonomial_sum_elim, pMonomial_zero, one_mul] using h g (Sum.elim 0 e)
  · rw [m.residue_eq_zero_iff.mpr hu, w.map_zero]
    exact bot_le

end UnitLifts
end OAI.RingTheory.LogValuation
end
-- <<< OAI.RingTheory.LogValuation.UnitLifts


-- >>> OAI.AlgebraicGeometry.Resolution.Approximation.FiniteMotion
section
/-!
# From rank-one potency to finite motion approximation

At the first non-Abhyankar scale, the coarsening admits a toric basis. Adjoin unit
lifts of a residual p-basis to obtain an orthogonal p-basis for the coarsening.
The residual valuation fails the Abhyankar equality since residual orthogonality
would lift to the finer valuation. A distortion bound descends to the residue field.

Apply rank-one potency and specialization on the residue field. Lift the motion
coefficientwise on the lifted coordinates and fix the toric basis. Orthogonality
gives contraction for the coarsening, and equality on the residual p-basis identifies
the reduction of the lifted motion. Dividing tests by toric monomials reduces them
to units, where the estimates and the witness to noncontraction transfer directly.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius OAI.RingTheory.Dimension OAI.RingTheory.LogValuation

universe u

namespace OAI.AlgebraicGeometry.Resolution.Approximation

section

open PowerSeries Simultaneous

variable {K : Type u} [Field K] {m v : LogValuation K ValueField} {R : ValueField}
  {w : LogValuation m.Residue ℝ}

variable {k : Type u} [Field k] [Algebra k K]

/-- Reduction of a contracting motion to a motion on the residue field. -/
theorem exists_residue_motion {s : (FormalMotion (⊤ : Subalgebra k K))} (contract : ∀ j z, m (s.taylor j z) ≤ m z) :
    ∃ t : m.Residue →+* PowerSeries m.Residue, (∀ a, constantCoeff (t a) = a) ∧
      ∀ j z, m z ≤ 0 → m.residue (s.taylor j z) = coeff j (t (m.residue z)) := by
  have ineq {z : K} (hz : m z ≤ 0) (j) : m (s.taylor j z) ≤ 0 := (contract ..).trans hz
  choose l hl residue using m.exists_residue
  let t a := PowerSeries.mk fun j => m.residue (s.taylor j (l a))
  have val (j) (z) (hz : m z ≤ 0) : m.residue (s.taylor j z) = coeff j (t (m.residue z)) := by
    dsimp only [t]
    rw [coeff_mk, m.residue_eq_iff (ineq hz _) (ineq (hl _) _), ← map_sub]
    exact (contract ..).trans_lt ((m.residue_eq_iff hz (hl _)).mp (residue _).symm)
  refine ⟨{ toFun := t, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_, val⟩
  · ext j
    rw [← m.residue_one, ← val _ _ m.map_one.le, s.taylor_one, coeff_one]
    split <;> simp
  · intro a b
    obtain ⟨x, hx, rfl⟩ := m.exists_residue a
    obtain ⟨y, hy, rfl⟩ := m.exists_residue b
    have mul {z t : K} (hz : m z ≤ 0) (ht : m t ≤ 0) : m (z * t) ≤ 0 :=
      (m.map_mul ..).le.trans (add_nonpos hz ht)
    ext j
    rw [← m.residue_mul hx hy, ← val _ _ (mul hx hy), s.taylor_mul, coeff_mul, m.residue_sum]
    · refine Finset.sum_congr rfl fun _ _ => ?_
      rw [m.residue_mul (ineq hx _) (ineq hy _), val _ x hx, val _ y hy]
    · exact fun _ _ => mul (ineq hx _) (ineq hy _)
  · ext j
    rw [← m.residue_zero, ← val _ _ (by simp)]
    simp
  · intro a b
    obtain ⟨x, hx, rfl⟩ := m.exists_residue a
    obtain ⟨y, hy, rfl⟩ := m.exists_residue b
    ext j
    rw [← m.residue_add hx hy, ← val _ _ (m.map_add_le hx hy), map_add,
      m.residue_add (ineq hx _) (ineq hy _), val _ x hx, val _ y hy, map_add]
  · intro a
    change constantCoeff (t a) = a
    dsimp only [t]
    rw [← coeff_zero_eq_constantCoeff, coeff_mk, s.taylor_zero, residue]

variable {ι : Type} [Fintype ι] {n : ℕ} {t : ι → K} {x : Fin n → m.Residue} {Y : Fin n → K}

/-- Monomial normalizers are fixed if toric parameters are fixed. -/
theorem taylor_mul_monomial (T : ToricBasis m t) {s : (FormalMotion (⊤ : Subalgebra k K))}
    (fixed : ∀ i, s.series (t i) = C (t i)) (j : ℕ) (z f : K) :
    s.taylor j (z * T.monomial f) = s.taylor j z * T.monomial f := by
  have mm : s.series (T.monomial f) = C (T.monomial f) := by
    change T.monomial f ∈ s.series.toRingHom.eqLocusField C
    unfold ToricBasis.monomial
    exact prod_mem fun i _ => zpow_mem (fixed i) _
  rw [s.taylor_apply, map_mul, mm, coeff_mul_C, ← s.taylor_apply]

variable [Fact (ringChar k).Prime] [PerfectField k] [CharP K (ringChar k)]

/-- Lift a residual motion, retaining the degree bound on coordinates. -/
theorem lift_motion
    (T : ToricBasis m t) (hx : IsPBasis (ringChar k) x) (L : UnitLifts m x Y)
    (hy : IsPBasis (ringChar k) (Sum.elim t Y))
    {a : m.Residue →+* PowerSeries m.Residue} (base : ∀ z, constantCoeff (a z) = z)
    {d : ℕ} (cut : ∀ i j, d < j → coeff j (a (x i)) = 0) :
    ∃ s : (FormalMotion (⊤ : Subalgebra k K)), (∀ i j, d < j → s.taylor j (Sum.elim t Y i) = 0) ∧
      (∀ i, s.series (t i) = C (t i)) ∧ (∀ j z, m (s.taylor j z) ≤ m z) ∧
      ∀ j z, m z ≤ 0 → m.residue (s.taylor j z) = coeff j (a (m.residue z)) := by
  -- Prescribe the coefficients of the lifted parameters, then extend.
  have pick (i) (j : ℕ) :
      ∃ z, (j = 0 → z = Y i) ∧ m z ≤ 0 ∧ m.residue z = coeff j (a (x i)) ∧ (d < j → z = 0) := by
    by_cases h : j = 0
    · subst j
      exact ⟨Y i, fun _ => rfl, (L.val_eq_zero i).le, by simp [L.residue_eq, base], by simp⟩
    by_cases hd : d < j
    · exact ⟨0, by simp [cut i j hd, h]⟩
    obtain ⟨z, hz, hr⟩ := m.exists_residue (coeff j (a (x i)))
    exact ⟨z, by simp [h], hz, hr, by simp [hd]⟩
  choose b initialForm bounded residue small using pick
  let u := Sum.elim (fun i => C (t i)) (fun i => PowerSeries.mk (b i))
  have bu (i) : constantCoeff (u i) = Sum.elim t Y i := by
    cases i with
    | inl i => exact constantCoeff_C _
    | inr i =>
      simp only [u, Sum.elim_inr, ← coeff_zero_eq_constantCoeff, coeff_mk]
      exact initialForm i 0 rfl
  obtain ⟨g, bg, move⟩ := (hy.existsUnique_powerSeriesLift (RingHom.id K) u bu).exists
  have comm (c : k) : g (algebraMap k K c) = algebraMap k (PowerSeries K) c := by
    rw [powerSeries_apply_of_perfect (ringChar k), bg, PowerSeries.algebraMap_apply]
    rfl
  let s : FormalMotion (⊤ : Subalgebra k K) := ⟨⟨g, comm⟩, bg, fun _ _ _ => trivial⟩
  have fixed (i) : s.series (t i) = C (t i) := move (.inl i)
  have D (i j) : s.taylor j (Y i) = b i j := by
    rw [s.taylor_apply, show s.series (Y i) = PowerSeries.mk (b i) from move (.inr i), coeff_mk]
  have zero (i j) (hj : 0 < j) : s.taylor j (t i) = 0 := by
    rw [s.taylor_apply, fixed, coeff_C, ite_eq_right hj.ne']
  -- Coarse contraction by orthogonality.
  have ct : s.Contracts m 0 := by
    refine CartierFrame.contracts_of_orthogonalPMonomials hy (L.orthogonalPMonomials T hx) ?_
    rintro (i | i) j hj
    · simp [zero i j hj]
    · simpa [D, L.val_eq_zero] using bounded i j
  have ct' (j z) : m (s.taylor j z) ≤ m z := by simpa using ct j z
  refine ⟨s, ?_, fixed, ct', ?_⟩
  · rintro (i | i) j hj
    · exact zero i j (Nat.zero_le _ |>.trans_lt hj)
    · rw [Sum.elim_inr, D, small i j hj]
  -- The induced motion agrees with a on a (ringChar k)-basis, hence is a.
  obtain ⟨q, bq, eq⟩ := exists_residue_motion ct'
  have : q = a := hx.spanning.powerSeries_ext (by simp [bq, base]) fun i => by
    ext j
    have e := eq j _ (L.val_eq_zero i).le
    rwa [D, residue, L.residue_eq, eq_comm] at e
  exact this ▸ eq

variable [Algebra.EssFiniteType k K]

/-- Choose a residual (ringChar k)-basis, so that if the residual valuation were
Abhyankar then the basis would be orthogonal. -/
theorem exists_residue_basis (u : LogValuation K ℝ) [u.Trivial k] :
    ∃ x : Fin (enatTrdeg k K).toNat → K, IsPBasis (ringChar k) x ∧
      (u.IsAbhyankar k → u.OrthogonalPMonomials (ringChar k) x) := by
  by_cases h : u.IsAbhyankar k
  · have : IsFractionRing (⊤ : Subalgebra k K) K := IsFractionRing.of_field _ _ fun z =>
      ⟨⟨z, trivial⟩, ⟨1, trivial⟩, (div_one z).symm⟩
    obtain ⟨x, hx, ho, -⟩ :=
      h.exists_orthogonal_pBasis_of_essFiniteType (ringChar k) ⊤
    exact ⟨x, hx, fun _ => ho⟩
  · obtain ⟨x, hx⟩ := exists_isPBasis ((pRank_eq_enatTrdeg (ringChar k) k K).trans
      (ENat.natCast_toNat (enatTrdeg_lt_top k _).ne).symm)
    exact ⟨x, hx, fun h' => (h h').elim⟩

/-- Bounded (ringChar k)-basis distortion for a real valuation of positive transcendence
defect gives a motion violating contraction but passing any finite tests. -/
theorem hasMotionForFiniteTests_of_not_isAbhyankar
    (u : LogValuation K ℝ) [u.Trivial k]
    {x : Fin (enatTrdeg k K).toNat → K} (hx : IsPBasis (ringChar k) x)
    (bad : ¬ u.IsAbhyankar k)
    {D : ℝ} (loss : ∀ f e, u (hx.coeff f e ^ (ringChar k) * pMonomial x e) ≤ u f + D) :
    Specialization.HasMotionForFiniteTests u x := by
  let := u.toNormedField
  let := u.ultrametric
  have : (logNorm K).Trivial k := u.logNorm_eq_self.symm ▸ inferInstanceAs (u.Trivial k)
  have bad' : ¬ (logNorm K).IsAbhyankar k := by
    -- dependent instance
    have aux (v : LogValuation K ℝ) [v.Trivial k] (h : v = u) : ¬ v.IsAbhyankar k := by
      subst v
      exact bad
    exact aux _ u.logNorm_eq_self
  have lt : enatTrdeg k (logNorm K).AssociatedGraded < (enatTrdeg k K).toNat := by
    rw [ENat.natCast_toNat (enatTrdeg_lt_top k K).ne]
    exact lt_of_le_of_ne ((logNorm K).enatTrdeg_graded_le k) bad'
  have bound : PMonomialBound (ringChar k) x (Real.exp D) := by
    intro c e
    have h := loss (pSum (ringChar k) x c) e
    rw [hx.coeff_pSum, ← u.logNorm_eq_self, logNorm_le, expBot_add, expBot_logNorm, expBot_coe] at h
    rwa [mul_comm (Real.exp D)]
  have arc := hasPotentExtension_of_graded_trdeg_lt k K hx ⟨_, bound⟩ lt
  rw [← u.logNorm_eq_self]
  exact Specialization.hasMotionForFiniteTests_of_hasPotentExtension hx bound arc

omit [Algebra.EssFiniteType k K] in
/-- Convert residual tests and violation into the required finite
tests and violation upstairs. -/
theorem lift_finiteMotion (hv : v.Refines m R w) (big : v.map (ValueField.aboveScale R) = m)
    (T : ToricBasis m t) (hx : IsPBasis (ringChar k) x) (L : UnitLifts m x Y)
    (hy : IsPBasis (ringChar k) (Sum.elim t Y))
    (approx : Specialization.HasMotionForFiniteTests w x)
    (S : Set K) (hs : S.Finite) (N : ℝ) (J : ℕ → ℕ) :
    ∃ (s : (FormalMotion (⊤ : Subalgebra k K))) (c : ValueField) (d : ℕ),
      (∀ i j, d < j → s.taylor j (Sum.elim t Y i) = 0) ∧
      ¬ s.Contracts v c ∧
      ∀ f ∈ S, ∀ j ≤ J d,
        s.weight v c j f ≤ v f ∧ (d < j → s.weight v c j f + ↑(N • R) ≤ v f) := by
  -- Apply residual approximation to normalized residues.
  let r (f : K) := m.residue (f / T.monomial f)
  obtain ⟨a, c, d, base, cut, fail, test⟩ := approx _ (hs.image r) N J
  obtain ⟨s, poly, fixed, ct, residue⟩ := lift_motion T hx L hy base cut
  have cmp {z : K} (hz : m z = 0) (j : ℕ) (M : ℝ) :
      s.weight v (c • R) j z + ↑(M • R) ≤ v z ↔
      w (coeff j (a (m.residue z))) + ↑(j • c) + ↑M ≤ w (m.residue z) := by
    rw [FormalMotion.weight, add_assoc, ← WithBot.coe_add, ← smul_assoc, ← add_smul,
      hv.add_le_iff_residue_add_le big ((ct j z).trans hz.le) hz, residue j z hz.le,
      WithBot.coe_add, add_assoc]
  refine ⟨s, c • R, d, poly, ?_, ?_⟩
  · -- Lift a witness to failure of contraction.
    intro hc
    obtain ⟨y, j, lt⟩ := fail
    have ny : y ≠ 0 := by rintro rfl; simp at lt
    obtain ⟨z, hz, rfl⟩ := m.exists_residue_ne ny
    have lower : s.weight v (c • R) j z ≤ v z := hc j z
    exact lt.not_ge (by simpa using (cmp hz j 0).mp (by simpa using lower))
  · intro f hf j hj
    by_cases nf : f = 0
    · simp [nf]
    have trans (M : ℝ)
        (bound : w (coeff j (a (r f))) + ↑(j • c) + ↑M ≤ w (r f)) :
        s.weight v (c • R) j f + ↑(M • R) ≤ v f := by
      rw [FormalMotion.weight, ← div_mul_cancel₀ f (T.monomial_ne_zero f),
        taylor_mul_monomial T fixed, v.map_mul, v.map_mul, add_right_comm _ (v (T.monomial f)), add_right_comm _ (v (T.monomial f))]
      exact add_le_add ((cmp (T.val_div_monomial nf) j M).mpr bound) le_rfl
    obtain ⟨b, tail⟩ := test _ (Set.mem_image_of_mem r hf) j hj
    exact ⟨by simpa using trans 0 (by simpa using b), fun h => trans N (tail h)⟩

end

/-- At the first scale where the Abhyankar equality fails, choose a (ringChar k)-basis
orthogonal for the coarsening. If the distortion is bounded at this scale,
a motion can pass any prescribed finite contraction tests while failing to contract globally.
On the basis the motion is polynomial, with degree bound `d`. The finite tests
up to order `J d` allow an extra margin `N` at orders greater than `d`. -/
theorem exists_motion_of_not_isAbhyankar
    (k : Type u) [Field k] [PerfectField k] [Fact (ringChar k).Prime]
    (K : Type u) [Field K] [Algebra k K] [CharP K (ringChar k)] [Algebra.EssFiniteType k K]
    (v : LogValuation K ValueField) [v.Trivial k] (R : ValueField) (pos : 0 < R)
    (small : ∀ f, ValueField.atScale R (v.value f) = v.value f)
    (bad : ¬ v.IsAbhyankar k) (hm : (v.map (ValueField.aboveScale R)).IsAbhyankar k) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → K) (hx : IsPBasis (ringChar k) x),
      (v.map (ValueField.aboveScale R)).OrthogonalPMonomials (ringChar k) x ∧
      ∀ C : ℝ, (∀ f e, v (hx.coeff f e ^ ringChar k * pMonomial x e) ≤ v f + ↑(C • R)) →
      ∀ H : Set K, H.Finite → ∀ (N : ℝ) (J : ℕ → ℕ),
        ∃ (σ : Simultaneous.FormalMotion (⊤ : Subalgebra k K)) (c : ValueField) (d : ℕ),
          (∀ i j, d < j → σ.taylor j (x i) = 0) ∧
          ¬ σ.Contracts v c ∧
          ∀ f ∈ H, ∀ j ≤ J d,
            σ.weight v c j f ≤ v f ∧
            (d < j → σ.weight v c j f + ↑(N • R) ≤ v f) := by
  let m := v.map (ValueField.aboveScale R)
  change m.IsAbhyankar k at hm
  have := hm.essFiniteType_residue
  obtain ⟨w, hv⟩ : ∃ w, v.Refines m R w :=
    exists_residue_valuation pos (fun z => (v.map_value _ z).symm) small
  have : w.Trivial k := (hv.trivial_iff k).mp inferInstance
  -- Choose a toric tuple and lift a residual (ringChar k)-basis.
  obtain ⟨n, b, t, hn, ht⟩ := m.exists_basis_valueGroup_apply hm.fg_valueGroup
  have T := ToricBasis.of_basis b m.value_mem_valueGroup ht
  obtain ⟨x, hx, orth⟩ := exists_residue_basis (k := k) w
  choose Y val residue using fun i => m.exists_residue_ne (hx.ne_zero i)
  have L : UnitLifts m x Y := ⟨val, residue⟩
  have hy : IsPBasis (ringChar k) (Sum.elim t Y) := by
    refine (L.isPIndependent T hx).isPBasis ?_
    rw [pRank_eq_enatTrdeg _ k, Nat.card_sum, Nat.card_fin, Nat.card_fin, Nat.cast_add,
      ENat.natCast_toNat (enatTrdeg_lt_top k m.Residue).ne, ← hn,
      hm.rationalRank_add_enatTrdeg_residue]
  refine ⟨_, inferInstance, _, hy, L.orthogonalPMonomials T hx, fun D loss => ?_⟩
  -- The residual valuation is not Abhyankar.
  have bw : ¬ w.IsAbhyankar k := fun good =>
    bad ((L.orthogonalPMonomials_refinement T hx hv (orth good)).isAbhyankar k hy)
  have tests := hasMotionForFiniteTests_of_not_isAbhyankar w hx bw
    (L.residue_coeff_le T hx hv hy loss)
  exact lift_finiteMotion hv rfl T hx L hy tests

end OAI.AlgebraicGeometry.Resolution.Approximation
end
-- <<< OAI.AlgebraicGeometry.Resolution.Approximation.FiniteMotion


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion.Abhyankar
section
/-!
# Abhyankar equality from contraction at the first scale of defect

Let `v` contract every capped motion for a finite set of marked elements.
If a p-basis is orthogonal for a coarsening of `v`, each coordinate shift
admits a cap at full cost for the coarsening. For `v` itself the loss is
bounded in terms of the coarsening scale. This bounds the loss in Cartier
expansions in the basis.

If Abhyankar equality fails before coarsening, `Approximation.exists_motion_of_not_isAbhyankar`
supplies a noncontracting motion passing any prescribed finite tests. Applying the
finite-test criterion to this motion contradicts contraction at every cap.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius

universe u

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion

open FormalMotion CartierFrame

open ValueField

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable (A : Subalgebra k K) [Algebra.FiniteType k A] [IsFractionRing A K]
variable [Fact (ringChar k).Prime] [PerfectField k] [CharP K (ringChar k)]
variable {M : Set K} {ι : Type} [Fintype ι] {x : ι → K}

/-- Full-cost cap for a shift when there is no loss. -/
theorem exists_shift_of_orthogonal (hM : M.Finite) (v : LogValuation K ValueField) [v.Trivial k]
    (hx : IsPBasis (ringChar k) x) (hv : v.OrthogonalPMonomials (ringChar k) x) (i : ι) :
    ∃ (c : CappedMotion A M) (d : K), d ≠ 0 ∧ c.letter.IsShift x i d ∧
      v.value (x i) - v.value d ≤ c.cost v := by
  obtain ⟨σ, d, hd, shift⟩ := FormalMotion.exists_shift A hx i
  have nz : σ.taylor 1 (x i) ≠ 0 := shift.taylor_one_move ▸ hd
  have nz' : x i ≠ 0 := fun h => nz (by rw [h, map_zero])
  have con : σ.Contracts v (v.value (x i) - v.value d) := by
    apply contracts_shift_of_orthogonalPMonomials hx hv shift
    rw [v.eq_value hd, v.eq_value nz', ← WithBot.coe_add, add_sub_cancel]
  have cut a j (hj : 1 < j) : σ.taylor j (x a) = 0 := by
    by_cases he : a = i
    · rw [he, shift.taylor_move (zero_lt_one.trans hj), ite_eq_right hj.ne']
    · exact shift.taylor_fix he (zero_lt_one.trans hj)
  obtain ⟨_, _, _, build⟩ := exists_of_finite_tests A hx M hM v 0 le_rfl (by simpa using hv.coeff hx)
  obtain ⟨c, rfl, high⟩ :=
    build σ ⟨1, one_pos, x i, nz⟩ 1 (v.value (x i) - v.value d) cut
      (fun f _ j _ => ⟨con j f, fun _ => by rw [WithBot.coe_zero, add_zero]; exact con j f⟩)
  exact ⟨c, d, hd, shift, high⟩

private theorem bounded_loss (hM : M.Finite) (v : LogValuation K ValueField) [v.Trivial k]
    (hall : ∀ c : CappedMotion A M, c.letter.Contracts v (c.cost v))
    {R : ValueField} (hp : 0 < R)
    (hx : IsPBasis (ringChar k) x) (h : (v.map (aboveScale R)).OrthogonalPMonomials (ringChar k) x) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f e, v (hx.coeff f e ^ (ringChar k) * pMonomial x e) ≤ v f + ↑(C • R) := by
  classical
  choose c d hd shift high using exists_shift_of_orthogonal A hM _ hx h
  -- Pull the price bound back to v.
  simp only [LogValuation.map_value, ← map_sub, CappedMotion.cost_map, aboveScale_le_iff hp.le] at high
  choose n bound using high
  let N := Finset.univ.sup n
  have near i : v (x i) ≤ v (d i) + ↑((c i).cost v + N • R) := by
    apply (v.le_value (x i)).trans
    rw [v.eq_value (hd i), ← WithBot.coe_add, WithBot.coe_le_coe, ← sub_le_iff_le_add']
    exact (bound i).trans (add_le_add le_rfl
      (nsmul_le_nsmul_left hp.le (Finset.le_sup (Finset.mem_univ i))))
  have dis := logVolumeBound_of_shift hx shift (fun i => hall (c i)) near
  let C := (Fintype.card ι * ((ringChar k) - 1)) * (Fintype.card ι * N)
  refine ⟨(C : ℝ), Nat.cast_nonneg C, ?_⟩
  simpa only [Nat.cast_smul_eq_nsmul, C, mul_smul] using dis.cartierTerm_le

/-- If every capped motion contracts, Abhyankar equality for the coarsening
at scale `R` implies Abhyankar equality for the original valuation. -/
theorem isAbhyankar_of_coarsening
    (hM : M.Finite)
    (v : LogValuation K ValueField) [v.Trivial k]
    (hall : ∀ c : CappedMotion A M, c.letter.Contracts v (c.cost v))
    (R : ValueField) (hp : 0 < R) (fixed : ∀ f, atScale R (v.value f) = v.value f)
    (hbig : (v.map (aboveScale R)).IsAbhyankar k) :
    v.IsAbhyankar k := by
  by_contra bad
  have : Algebra.EssFiniteType A K :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors A)
  have := Algebra.EssFiniteType.comp k A K
  obtain ⟨ι, _, x, hx, orth, movement⟩ :=
    Approximation.exists_motion_of_not_isAbhyankar k K v R hp fixed bad hbig
  obtain ⟨C, hC, loss⟩ := bounded_loss A hM v hall hp hx orth
  obtain ⟨H, J, hH, build⟩ := exists_of_finite_tests A hx M hM v _ (smul_nonneg hC hp.le) loss
  obtain ⟨σ, c, d, cut, no, pass⟩ := movement C loss H hH C J
  -- Rescale to a letter preserving A without changing weights.
  obtain ⟨q, τ, hq, scale⟩ := FormalMotion.exists_rescaling A hx σ cut
  let a := c - v.value q
  have weight j f : τ.weight v a j f = σ.weight v c j f := by
    rw [FormalMotion.weight, FormalMotion.weight, scale, v.map_mul, v.map_pow, v.eq_value hq,
      ← WithBot.coe_nsmul, add_assoc, ← WithBot.coe_add, ← smul_add, add_sub_cancel]
  -- Derive contractivity; when there is an actual movement use the cap construction.
  apply no
  intro j f
  change σ.weight v c j f ≤ _
  rw [← weight]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  by_cases hz : τ.taylor j f = 0
  · simp [FormalMotion.weight, hz]
  obtain ⟨cap, rfl, high⟩ := build τ ⟨j, hj, f, hz⟩ d a
    (fun i j hj => by rw [scale, cut i j hj, zero_mul])
    (by simpa only [weight] using pass)
  exact (hall cap).mono high j f

end OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion.Abhyankar

