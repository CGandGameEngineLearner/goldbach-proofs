import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.Trace.Basic
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book001
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book002
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book004
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book005
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book011
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book012
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book013
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book018
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book019

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.FixedField
section
/-!
# Fixed fields of marked automorphisms

A finite group of marked automorphisms stable under Galois conjugation
determines a fixed field in the base. Embeddings over that fixed field are
exactly the restrictions of elements of the group.

For a finite separable extension whose conjugate embeddings are close to
the inclusion, a trace argument approximates high Frobenius powers uniformly
by elements of the smaller field. Closeness on that field then implies
closeness throughout the extension.

For a diagonally stable field with an orthonormal p-basis, the common fixed
field of countably many close embeddings is diagonally stable. This allows
an admissible basis to descend to the fixed field. Repeating the descent
gives a strictly descending chain as long as nontrivial embeddings exist.
-/

section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.RingTheory.Frobenius OAI.RingTheory
open OAI.Analysis.Nonarchimedean Unramified

namespace MarkedEmbedding

section Galois

variable {Z : Type*} [NormedField Z] {C D M : Subfield Z}

/-- Fixed field and embedding description in subfield language. -/
private theorem of_finite_group (J : Subgroup (M ≃+* M)) [Finite J] :
    ∃ (C : Subfield Z) (_ : Fact (C ≤ M)),
      (∀ x : M, (x : Z) ∈ C ↔ ∀ g ∈ J, g x = x) ∧
      FiniteDimensional C M ∧ Algebra.IsSeparable C M ∧
      ∀ τ : M →ₐ[C] Z, ∃ g ∈ J, ∀ x, τ x = g x := by
  let F := FixedPoints.subfield J M
  let C := F.map M.subtype
  have hCM : Fact (C ≤ M) := ⟨by rintro _ ⟨x, -, rfl⟩; exact x.prop⟩
  have mem (x : M) : (x : Z) ∈ C ↔ x ∈ F := by
    constructor
    · rintro ⟨y, hy, e⟩
      exact (show y = x from Subtype.ext e) ▸ hy
    · exact fun h => ⟨_, h, rfl⟩
  have fixed (x : M) : (x : Z) ∈ C ↔ ∀ g ∈ J, g x = x :=
    (mem x).trans ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h _ g.prop⟩
  have bot : (⊥ : IntermediateField C M).toSubfield = F := by
    refine SetLike.ext (fun x => ?_)
    rw [← mem]
    exact ⟨by rintro ⟨c, rfl⟩; exact c.prop, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have gal : IsGalois C M := by
    apply isGalois_iff_isGalois_bot.mp
    change IsGalois (⊥ : IntermediateField C M).toSubfield M
    rw [bot]
    exact IsGalois.of_fixed_field M J
  have card : Module.finrank C M = Nat.card J := by
    let := Fintype.ofFinite J
    rw [← IntermediateField.finrank_bot', Nat.card_eq_fintype_card]
    change Module.finrank (⊥ : IntermediateField C M).toSubfield M = _
    rw [bot]
    exact FixedPoints.finrank_eq_card J M
  have fin : FiniteDimensional C M := .of_finrank_pos (by rw [card]; exact Nat.card_pos)
  refine ⟨C, hCM, fixed, fin, gal.to_isSeparable, fun τ => ?_⟩
  let f (j : J) : M →ₐ[C] Z := {
    M.subtype.comp j.val.toRingHom with
    commutes' x := congrArg Subtype.val ((fixed _).mp x.prop _ j.prop)
  }
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (RingEquiv.ext fun x =>
    Subtype.ext (DFunLike.congr_fun h x))
  obtain ⟨j, rfl⟩ := (hi.bijective_of_nat_card_le ((card_algHom_le_finrank ..).trans_eq card)).2 τ
  exact ⟨j.val, j.prop, fun _ => rfl⟩

open scoped Pointwise in
/-- For a Galois-stable finite group, descend the fixed field. -/
theorem IsGaloisStable.exists_fixed_field [IsAlgClosed Z] [Fact (D ≤ M)]
    [FiniteDimensional D M] [IsGalois D M]
    {H : Subgroup (M ≃+* M)} [Finite H] (h : IsGaloisStable D H) :
    ∃ (C : Subfield Z) (_ : Fact (C ≤ D)),
      FiniteDimensional C D ∧ Algebra.IsSeparable C D ∧
      (∀ x : D, (x : Z) ∈ C ↔ ∀ g ∈ H, g (algebraMap D M x) = algebraMap D M x) ∧
      ∀ τ : D →ₐ[C] Z, ∃ g ∈ H, ∀ x, τ x = g (algebraMap D M x) := by
  let i : Gal(M/D) →* (M ≃+* M) := ⟨⟨AlgEquiv.toRingEquiv, rfl⟩, fun _ _ => rfl⟩
  let J := H ⊔ i.range
  have split : (J : Set (M ≃+* M)) = (H : Set (M ≃+* M)) * (i.range : Set (M ≃+* M)) :=
    Subgroup.coe_mul_of_right_le_normalizer_left _ _
      (Subgroup.le_normalizer_iff.mpr (by rintro _ ⟨γ, rfl⟩; exact h γ))
  have : Finite J := by
    change (J : Set (M ≃+* M)).Finite
    rw [split]
    exact (Set.toFinite _).mul (Set.finite_range _)
  have residue {g} (hg : g ∈ J) : ∃ f ∈ H, ∀ x, g (algebraMap D M x) = f (algebraMap D M x) := by
    obtain ⟨f, hf, _, ⟨γ, rfl⟩, rfl⟩ := split ▸ (show g ∈ (J : Set (M ≃+* M)) from hg)
    exact ⟨f, hf, fun x => congrArg f (γ.commutes x)⟩
  obtain ⟨C, hCM, fixed, fin, sep, emb⟩ := of_finite_group J
  have hCD : Fact (C ≤ D) := ⟨by
    intro x hx
    obtain ⟨y, e⟩ := (IsGalois.mem_bot_iff_fixed (F := D) _).mpr
      (fun γ => (fixed ⟨x, hCM.out hx⟩).mp hx (i γ) ((le_sup_right : i.range ≤ J) ⟨γ, rfl⟩))
    rw [← show (y : Z) = x from congrArg Subtype.val e]
    exact y.prop⟩
  refine ⟨C, hCD, FiniteDimensional.left C D M,
    .of_algHom C M (IsScalarTower.toAlgHom C D M), fun x => ?_, fun τ => ?_⟩
  · refine (fixed (algebraMap D M x)).trans ⟨fun e f hf => e f ((le_sup_left : H ≤ J) hf), ?_⟩
    intro e g hg
    obtain ⟨f, hf, eq⟩ := residue hg
    exact (eq x).trans (e f hf)
  · obtain ⟨u, rfl⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := M) τ
    obtain ⟨g, hg, e⟩ := emb u
    obtain ⟨f, hf, eq⟩ := residue hg
    exact ⟨f, hf, fun x => (e _).trans (congrArg Subtype.val (eq x))⟩

/-- For a finite separable extension of complete fields with all embeddings close to the inclusion,
closeness on the base field implies closeness on the extension.

To see this, approximate a sufficiently high Frobenius power by tracing with
a trace-one element; closeness of all conjugates gives the gain. -/
theorem ReflectsCloseness.of_embeddings [IsAlgClosed Z] [IsUltrametricDist Z]
    (p : ℕ) [Fact p.Prime] [CharP Z p]
    [h : Fact (C ≤ D)] [FiniteDimensional C D] [Algebra.IsSeparable C D]
    (iso : ∀ τ : D →+* Z, Isometry (τ.comp (algebraMap C D)) → Isometry τ)
    (hq : ∀ σ : D →ₐ[C] Z, IsClose σ.toRingHom) :
    ReflectsCloseness h.out := by
  intro τ hτ
  have nt := (iso τ hτ.isometry).norm_map_of_map_zero (map_zero τ)
  obtain ⟨d, hd, err⟩ := hτ
  obtain ⟨c, hc, e⟩ := IsClose.exists_uniform_bound hq
  obtain ⟨t, ht⟩ := Algebra.trace_surjective C D 1
  have hp : p.Prime := Fact.out
  have tend := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc.1.le hc.2).comp
    (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt)).const_mul ‖t‖
  obtain ⟨n, hn⟩ := (tend.eventually_lt_const ((mul_zero _).trans_lt hd.1)).exists
  let q := p ^ n
  change ‖t‖ * c ^ q < d at hn
  have cont : Continuous (fun b : ℝ => b ^ q) := continuous_id.pow q
  obtain ⟨b, hb, hb₀, hbq⟩ := ((eventually_gt_nhds (show (0 : ℝ) < 1 from one_pos)).and
    ((cont.tendsto 1).eventually_const_lt (hd.2.trans_eq (one_pow q).symm))).exists_lt
  refine ⟨b, ⟨hb₀, hb⟩, fun x => ?_⟩
  let y := Algebra.trace C D (t * x ^ q)
  have e₁ : ‖(x : Z) ^ q - (y : Z)‖ ≤ d * ‖x‖ ^ q := by
    have tr : (∑ σ : D →ₐ[C] Z, σ t) = 1 := by rw [← trace_eq_sum_embeddings, ht, map_one]
    change ‖_ - algebraMap C Z (Algebra.trace C D _)‖ ≤ _
    rw [← one_mul ((x : Z) ^ q), ← tr, Finset.sum_mul, trace_eq_sum_embeddings,
      ← Finset.sum_sub_distrib]
    refine Ultrametric.sum (mul_nonneg hd.1.le (pow_nonneg (norm_nonneg _) _)) (fun σ _ => ?_)
    rw [map_mul, ← mul_sub, map_pow, norm_mul]
    have ht' : ‖σ t‖ = ‖t‖ := (hq σ).norm t
    rw [ht', norm_sub_rev]
    nth_rw 1 [← sub_pow_char_pow]
    rw [norm_pow]
    calc
      _ ≤ ‖t‖ * (c * ‖x‖) ^ q := by gcongr; exact e σ x
      _ ≤ _ := by rw [mul_pow, ← mul_assoc]; gcongr
  have ny := Ultrametric.norm_eq_of_le (x := (y : Z)) (y := (x : Z) ^ q) (by
    rw [norm_sub_rev, norm_pow]; exact e₁) hd.2
  rw [norm_pow] at ny
  apply le_of_pow_le_pow_left₀ (show q ≠ 0 from pow_ne_zero _ hp.ne_zero)
    (mul_nonneg hb₀.le (norm_nonneg _))
  rw [mul_pow, ← norm_pow]
  rw [sub_pow_char_pow, ← map_pow]
  refine le_trans (b := d * ‖x‖ ^ q) ?_
    (mul_le_mul_of_nonneg_right hbq.le (pow_nonneg (norm_nonneg _) _))
  refine Ultrametric.trans (y := τ (algebraMap C D y)) ?_
    (Ultrametric.trans (y := (y : Z)) ?_ ((norm_sub_rev ..).trans_le e₁))
  · rw [← map_sub, nt]
    exact e₁
  · exact (err y).trans_eq (congrArg (d * ·) ny)

end Galois

/-!
## Diagonal stability of the fixed field

For a subfield stable under diagonalization with an orthonormal p-basis, a close
embedding commutes with diagonalization up to eventual equality. Strict displacement
bounds the error by a factor less than one. Expansion in the p-basis improves each
bound to its p-th power. Countable intersection then forces the error to vanish.

Thus simultaneous fixed fields of countably many such embeddings are again stable
under diagonalization.
-/

open Ultraproduct Filter
open scoped Topology


variable {p : ℕ} [Fact p.Prime]
  {Z : Type*} [NormedField Z] [IsUltrametricDist Z] [CharP Z p]
  {s : Saturation Z} {D : Subfield Z} {σ : D →+* Z}
  {ι : Type*} [Finite ι] {b : ι → D}

-- Contract the commutator error bound through a p-expansion.
private theorem error_sum
    (hb : IsOrthonormalPBasis p b) (hσ : IsClose σ)
    (a : (ι → Fin p) → D) (d : (ι → Fin p) → Z)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ e, ‖σ (a e) - d e‖ ≤ r * ‖a e‖) :
    ‖σ (pSum p b a) - pSum p (fun j => σ (b j)) d‖ ≤ r ^ p * ‖pSum p b a‖ := by
  rw [map_pSum, ← pSum_sub]
  refine norm_pSum_le (fun j => ((hσ.norm _).trans (hb.unit j)).le)
    (by positivity) fun e => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (h e) p).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_norm_pSum hb.unit hb.bound a e) (by positivity)

private theorem error_bound
    (h : s.DiagonalStable D) (hb : IsOrthonormalPBasis p b)
    {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hσ : ∀ x, ‖σ x - (x : Z)‖ ≤ c * ‖x‖) (k : ℕ)
    (x : ℕ → D) {y z : (ℕ → ℕ) → Z}
    (hy : s.IsDiagonal (fun n => x n) y) (hz : s.IsDiagonal (fun n => σ (x n)) z) :
    ∀ᶠ i in s.filter, ∀ hi : y i ∈ D, ‖σ ⟨_, hi⟩ - z i‖ ≤ c ^ p ^ k * ‖y i‖ := by
  have hq : IsClose σ := ⟨_, hc, hσ⟩
  induction k generalizing x y z with
  | zero =>
    filter_upwards [(hz.sub hy).norm, hy.norm] with i hd hy' hi
    rw [pow_zero, pow_one]
    refine Ultrametric.trans (hσ ⟨_, hi⟩) ?_
    rw [norm_sub_rev]
    exact le_of_tendsto_of_tendsto hd (hy'.const_mul c) (Eventually.of_forall fun _ => hσ _)
  | succ k ih =>
    -- Diagonalize the coefficients and their images.
    let a n := hb.pBasis.coeff (x n)
    obtain ⟨r, hr⟩ := hy.bounded
    have ha e : EventuallyNormBounded (Filter.hyperfilter ℕ) (fun n => (a n e : Z)) :=
      Saturation.DiagonalStable.bounded_of_pow (hr.mono fun n hn => (hb.coeff_bound _ _).trans hn)
    have ha' e : EventuallyNormBounded (Filter.hyperfilter ℕ) (fun n => σ (a n e)) := by
      obtain ⟨u, hu⟩ := ha e
      exact ⟨u, hu.mono fun n hn => (hq.norm _).trans_le hn⟩
    choose v hv using fun e => s.exists_diagonal (ha e)
    choose w hw using fun e => s.exists_diagonal (ha' e)
    -- Get simultaneous expansions, use IH componentwise.
    have hy' := Saturation.IsDiagonal.pSum_const (fun j => (b j : Z)) (a := fun n e => a n e)
      (d := fun i e => v e i) hv
    have hz' := Saturation.IsDiagonal.pSum_const (fun j => σ (b j)) (a := fun n e => σ (a n e))
      (d := fun i e => w e i) hw
    have he (f : D →+* Z) (n) :
        f (x n) = pSum p (fun j => f (b j)) (fun e => f (a n e)) := by
      rw [← map_pSum, show pSum p b (a n) = x n from hb.pBasis.pSum_coeff _]
    filter_upwards [
      hy.eq hy' (Eventually.of_forall (he D.subtype)),
      hz.eq hz' (Eventually.of_forall (he σ)),
      eventually_all.mpr fun e =>
        h (hv e) (Eventually.of_forall fun n => (a n e).property),
      eventually_all.mpr fun e => ih (fun n => a n e) (hv e) (hw e)]
      with i hyi hzi hvi ih' hi
    let d e : D := ⟨_, hvi e⟩
    have hsum : D.subtype (pSum p b d) = y i := (map_pSum ..).trans hyi.symm
    change _ ≤ _ * ‖(⟨_, hi⟩ : D)‖
    rw [show (⟨_, hi⟩ : D) = _ from Subtype.ext hsum.symm, hzi, pow_succ p, pow_mul]
    exact error_sum hb hq d _ (pow_nonneg hc.1.le _) (fun e => ih' e _)

/-- Close embeddings commute with diagonalization up to eventual equality. -/
theorem IsClose.map_diagonal
    (h : s.DiagonalStable D) (hb : IsOrthonormalPBasis p b) (hσ : IsClose σ)
    (x : ℕ → D) {y z : (ℕ → ℕ) → Z}
    (hy : s.IsDiagonal (fun n => x n) y) (hz : s.IsDiagonal (fun n => σ (x n)) z) :
    ∀ᶠ i in s.filter, ∀ hi : y i ∈ D, σ ⟨_, hi⟩ = z i := by
  obtain ⟨c, hc, hσ⟩ := hσ
  filter_upwards [eventually_countable_forall.mpr fun k => error_bound h hb hc hσ k x hy hz]
    with i hi hi'
  have ht : Tendsto (fun k : ℕ => c ^ p ^ k * ‖y i‖) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hc.1.le hc.2).comp
        (tendsto_pow_atTop_atTop_of_one_lt (Fact.out : 1 < p))).mul_const ‖y i‖
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto ht (Eventually.of_forall fun k => hi k hi')))

/-- The common fixed field of countably many close embeddings of a diagonally
stable field with an orthonormal p-basis is itself diagonally stable. -/
theorem diagonalStable_fixedField (h : s.DiagonalStable D) (hb : IsOrthonormalPBasis p b)
    {J : Type*} [Countable J] {f : J → D →+* Z} (hf : ∀ j, IsClose (f j))
    {C : Subfield Z} (hle : C ≤ D)
    (hC : ∀ x : D, (x : Z) ∈ C ↔ ∀ j, f j x = x) :
    s.DiagonalStable C := by
  refine Saturation.DiagonalStable.mk fun x y hy => ?_
  let a n := Subfield.inclusion hle (x n)
  have hy' (j) : s.IsDiagonal (fun n => f j (a n)) y := by
    exact (funext fun n => ((hC (a n)).mp (x n).property j).symm) ▸ hy
  filter_upwards [
    h hy (Eventually.of_forall fun n => (a n).property),
    eventually_countable_forall.mpr fun j => IsClose.map_diagonal h hb (hf j) a hy (hy' j)]
    with i hi hi' using (hC ⟨_, hi⟩).mpr fun j => hi' j hi

end MarkedEmbedding

/-!
## Descending chains of fixed fields

An admissible basis descends to the fixed field of a finite Galois-stable
subgroup of the marked automorphisms. A nontrivial marked embedding then
allows descent to a strictly smaller field.
-/

namespace DefectField

open OAI.LinearAlgebra MarkedEmbedding

universe u

variable {p n m : ℕ} {Z : Type u} [NormedField Z] {C D M : Subfield Z}

/-- A finite separable extension of a subfield that reflects closeness of embeddings. -/
def ReflectingExtension (C D : Subfield Z) : Prop :=
  ∃ h : Fact (C ≤ D), FiniteDimensional C D ∧ Algebra.IsSeparable C D ∧ ReflectsCloseness h.out

namespace ReflectingExtension

theorem refl (D : Subfield Z) : ReflectingExtension D D := by
  have : Fact (D ≤ D) := ⟨le_rfl⟩
  exact ⟨this, (IsLevel.refl D).finite,
    (IsLevel.refl D).galois.to_isSeparable, ReflectsCloseness.refl _⟩

theorem trans (h : ReflectingExtension C D) (h' : ReflectingExtension D M) : ReflectingExtension C M := by
  obtain ⟨l, _, _, q⟩ := h
  obtain ⟨l', _, _, q'⟩ := h'
  have : Fact (C ≤ M) := ⟨l.out.trans l'.out⟩
  exact ⟨this, .trans C D M, .trans C D M, q.trans q'⟩

end ReflectingExtension

variable [IsUltrametricDist Z] [IsAlgClosed Z]

private theorem exists_common_level [CompleteSpace D] {S : Set (D →+* Z)} (hs : S.Finite)
    (h : ∀ σ ∈ S, InLevel D σ) :
    ∃ (M : Subfield Z) (_ : Fact (D ≤ M)), IsLevel D M ∧ ∀ σ ∈ S, ∀ x, σ x ∈ M := by
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    have : Fact (D ≤ D) := ⟨le_rfl⟩
    exact ⟨D, this, IsLevel.refl _, by simp⟩
  | @insert σ S _ _ ih =>
    obtain ⟨M, _, hM, hm⟩ := ih (fun _ e => h _ (.inr e))
    obtain ⟨N, _, hN, hn⟩ := h σ (.inl rfl)
    obtain ⟨L, hl, hL, hm', hn'⟩ := hM.common hN
    refine ⟨L, hl, hL, ?_⟩
    rintro τ (rfl | e) x
    · exact hn' (hn x)
    · exact hm' (hm _ e x)

variable [Fact p.Prime] [CharP Z p] {s : DefectField p n Z} {ι : Type} [Finite ι] {X : ι → Z}

/-- Realize any finite set of compatible marked embeddings in a finite Galois-stable
group whose restrictions all remain compatible. -/
theorem CompleteCoordinateBasis.exists_realizing_group (h : s.CompleteCoordinateBasis X D)
    (g : Unitriangular m D)
    {S : Set (D →+* Z)} (hs : S.Finite)
    (hc : ∀ σ ∈ S, MarkedEmbedding (s.coordinateRing X) σ ∧
      ‖Unitriangular.map σ g / Unitriangular.map D.subtype g‖ ≤ 1) :
    ∃ (M : Subfield Z) (_ : Fact (D ≤ M)) (H : Subgroup (M ≃+* M)),
      IsLevel D M ∧ Finite H ∧ IsGaloisStable D H ∧
        H ≤ automorphisms (s.coordinateRing X) M ∧
      (∀ f ∈ H, ‖Unitriangular.map
        (restrictAutomorphism D f) g / Unitriangular.map D.subtype g‖ ≤ 1) ∧
      S ⊆ restrictAutomorphism (M := M) D '' H := by
  have := h.sphericallyComplete
  obtain ⟨M, hle, hM, hm⟩ := exists_common_level hs (fun _ e => (hc _ e).1.level)
  obtain ⟨z, hz⟩ := h.exists_orthonormalPBasis
  have := hM.complete
  have := hM.finite
  have lift (σ : S) : ∃ f ∈ automorphisms (s.coordinateRing X) M, restrictAutomorphism D f =
      σ.val := by
    have hd := (hc _ σ.prop).1
    obtain ⟨f, q, e⟩ := hd.close.extend hle.out (hm _ σ.prop) hz.pBasis hz.bound
      (hM.isPBasis hz.pBasis) (hM.pMonomialBound hz.bound)
    exact ⟨f, ⟨q, fun x hx => Subtype.ext ((e ⟨x, h.coordinateRing_le hx⟩).trans (hd.fixed _ hx))⟩,
      RingHom.ext e⟩
  have := hs.to_subtype
  choose f hd e using lift
  obtain ⟨H, hle', fin, gal, le, gap⟩ :=
    automorphisms.exists_finite_galoisStable h.coordinateRing_le hM.isometry (hM.isPBasis h.pBasis)
    (s.mem_coordinateRing X) (Set.finite_range f) (Set.forall_mem_range.mpr hd) g
    (Set.forall_mem_range.mpr fun σ => by rw [e]; exact (hc _ σ.prop).2)
  exact ⟨M, hle, H, hM, fin, gal, le, gap,
    fun σ hs => ⟨_, hle' ⟨_, rfl⟩, e ⟨σ, hs⟩⟩⟩

variable [CompleteSpace Z]

/-- The basis descends to the fixed field. The embeddings over that field
are precisely the restrictions of the group elements. -/
theorem AdmissibleBasis.exists_fixed_field (h : s.AdmissibleBasis X D)
    [Fact (D ≤ M)] (hm : IsLevel D M)
    {H : Subgroup (M ≃+* M)} [Finite H] (hg : IsGaloisStable D H)
    (hd : H ≤ automorphisms (s.coordinateRing X) M) :
    ∃ (C : Subfield Z) (hc : Fact (C ≤ D)),
      FiniteDimensional C D ∧ Algebra.IsSeparable C D ∧ ReflectsCloseness hc.out ∧
      s.AdmissibleBasis X C ∧
      ∀ σ : D →+* Z, (∀ x : C, σ (algebraMap C D x) = x) ↔
        σ ∈ restrictAutomorphism (M := M) D '' H := by
  have := hm.finite
  have := hm.galois
  obtain ⟨C, hc, fin, sep, mem, emb⟩ := hg.exists_fixed_field
  have fixed (x : D) : (x : Z) ∈ C ↔ ∀ f : H, restrictAutomorphism D f.val x = x :=
    (mem x).trans ⟨fun a f => congrArg Subtype.val (a _ f.prop),
      fun a f hf => Subtype.ext (a ⟨f, hf⟩)⟩
  have markedEmbedding (f : H) := automorphisms.restrict (hd f.prop) hm
  obtain ⟨z, hz⟩ := h.exists_orthonormalPBasis
  have hC := h.of_finite_extension
    (diagonalStable_fixedField h.diagonalStable hz (fun f => (markedEmbedding f).close) hc.out fixed)
    (fun x hx => (fixed ⟨x, h.coordinateRing_le hx⟩).mpr fun f => (markedEmbedding f).fixed _ hx)
  have := hC.sphericallyComplete
  have factors (τ : D →ₐ[C] Z) : τ.toRingHom ∈ restrictAutomorphism (M := M) D '' H := by
    obtain ⟨f, hf, he⟩ := emb τ
    exact ⟨f, hf, (RingHom.ext he).symm⟩
  refine ⟨C, hc, fin, sep, .of_embeddings p (isometry_of_isometry_comp C) (fun τ => ?_),
    hC, fun σ => ⟨fun e => factors ⟨σ, e⟩, ?_⟩⟩
  · obtain ⟨f, hf, e⟩ := factors τ
    exact e ▸ (markedEmbedding ⟨f, hf⟩).close
  · rintro ⟨f, hf, rfl⟩ x
    exact (fixed _).mp x.prop ⟨f, hf⟩

/-- Given a nontrivial marked embedding, pass to a proper subfield with the same admissible basis. -/
theorem AdmissibleBasis.exists_strict_subfield (h : s.AdmissibleBasis X D)
    (hne : ¬ IsRigid (s.coordinateRing X) D) :
    ∃ C < D, s.AdmissibleBasis X C ∧ ReflectingExtension C D := by
  unfold IsRigid at hne
  push Not at hne
  obtain ⟨σ, hd, hn⟩ := hne
  obtain ⟨M, _, H, hm, _, hg, hH, -, he⟩ :=
    h.exists_realizing_group (1 : Unitriangular 0 D) (Set.finite_singleton σ) (by simpa using hd)
  obtain ⟨C, hc, fin, sep, q, hC, emb⟩ := h.exists_fixed_field hm hg hH
  refine ⟨C, lt_of_le_not_ge hc.out fun le => hn (RingHom.ext fun x => ?_), hC, hc, fin, sep, q⟩
  exact (emb σ).mpr (he rfl) ⟨x, le x.prop⟩

/-- If every admissible basis has a nonidentity marked embedding, repeated passage
to the fixed field gives a strictly descending chain of subfields. -/
theorem AdmissibleBasis.exists_descending_chain (h : s.AdmissibleBasis X D)
    (hn : ∀ C, s.AdmissibleBasis X C → ¬ IsRigid (s.coordinateRing X) C) :
    ∃ C : ℕ → Subfield Z, StrictAnti C ∧
      (∀ i, s.AdmissibleBasis X (C i)) ∧ ∀ i, ReflectingExtension (C i) D := by
  let S := {C // s.AdmissibleBasis X C ∧ ReflectingExtension C D}
  have step (x : S) : ∃ y : S, y < x := by
    obtain ⟨y, hy, yc, yq⟩ := x.prop.1.exists_strict_subfield (hn _ x.prop.1)
    exact ⟨⟨y, yc, yq.trans x.prop.2⟩, hy⟩
  choose f hf using step
  let xs : ℕ → S := Nat.rec ⟨D, h, .refl D⟩ (fun _ => f)
  exact ⟨fun i => (xs i).val, strictAnti_nat_of_succ_lt (fun i => hf (xs i)),
    fun i => (xs i).prop.1, fun i => (xs i).prop.2⟩

end DefectField

end OAI.AlgebraicGeometry.Resolution.Arcs
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.FixedField


-- >>> OAI.RingTheory.Frobenius.NormedLift
section
/-!
# Contractive lifts of p-basis images

For a finite p-basis with distortion bound `a`, moving each image by a relative error
of at most `r` changes a contractive homomorphism by at most `a * r`, provided
`a ^ 2 * r < 1` and the target is complete. The perturbed map is unique in a
neighborhood of the original one. It preserves any contractive specialization
preserved on the basis.

For an orthogonal p-basis, the formal lift into a power series ring is contractive
into the bounded series ring whenever the prescribed basis images satisfy the
corresponding norm and constant coefficient bounds.
-/

section

namespace OAI.RingTheory.Frobenius

open OAI.Analysis.Nonarchimedean

variable {p : ℕ} [Fact p.Prime]
variable {ι E A : Type*} [Finite ι] [NormedField E] [CharP E p] {x : ι → E}
variable [NormedCommRing A] [IsUltrametricDist A]

section Distortion
variable {a r : ℝ}

/-- Local metric bound from control on p-basis images. -/
theorem IsPBasis.dist_le_of_near
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) {f g :ContractiveHom E A}
    (hnear : a * dist g f < 1) (hr : 0 ≤ r)
    (he : ∀ i, ‖g (x i) - f (x i)‖ ≤ r * ‖x i‖) :
    dist g f ≤ a * r := by
  rw [ContractiveHom.dist_le_iff (mul_nonneg (zero_le_one.trans ha.one_le) hr)]
  exact hx.perturb_lipschitz ha hnear hr (f := f.toRingHom) (g := g.toRingHom)
    f.norm_le (g.norm_sub_le f) he

/-- Uniqueness of near maps agreeing on a p-basis. -/
theorem IsPBasis.ext_of_near
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) {f g :ContractiveHom E A}
    (hnear : a * dist g f < 1) (he : ∀ i, g (x i) = f (x i)) :
    g = f := by
  simpa using hx.dist_le_of_near ha hnear (le_refl 0) (by simp [he])

variable [CompleteSpace A]

/-- Obtain an actual contractive map for a small change to p-basis images,
with metric bounds expressed in terms of the distortion. -/
theorem IsPBasis.exists_contractive_perturbation
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (f :ContractiveHom E A) (Y : ι → A)
    {r : ℝ} (hY : ∀ i, ‖Y i - f (x i)‖ ≤ r * ‖x i‖)
    (hr₀ : 0 ≤ r) (hr : a ^ 2 * r < 1) :
    ∃ g :ContractiveHom E A, (∀ i, g (x i) = Y i) ∧ dist g f ≤ a * r ∧
      a * dist g f < 1 ∧ dist g f < 1 := by
  obtain ⟨g, hg, he⟩ := hx.exists_perturbation ha hr₀ hr (f := f.toRingHom) f.norm_le hY
  have ha₀ := zero_le_one.trans ha.one_le
  have har₀ := mul_nonneg ha₀ hr₀
  rw [sq, mul_assoc] at hr
  have har := (le_mul_of_one_le_left har₀ ha.one_le).trans_lt hr
  have hgc (z) : ‖g z‖ ≤ ‖z‖ := by
    rw [← sub_add_cancel (g z) (f z)]
    exact Ultrametric.add ((hg z).trans (mul_le_of_le_one_left (norm_nonneg _) har.le))
      (f.norm_le z)
  let g' :ContractiveHom E A := ⟨g, hgc⟩
  have hd : dist g' f ≤ a * r := (ContractiveHom.dist_le_iff har₀).mpr hg
  exact ⟨g', he, hd, (mul_le_mul_of_nonneg_left hd ha₀).trans_lt hr, hd.trans_lt har⟩

/-- Existence preserving a specialization such as the constant-coefficient map. -/
theorem IsPBasis.exists_contractive_perturbation_over
    {A' : Type*} [NormedCommRing A'] [IsUltrametricDist A']
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (f :ContractiveHom E A) (Y : ι → A)
    {r : ℝ} (hY : ∀ i, ‖Y i - f (x i)‖ ≤ r * ‖x i‖)
    (hr₀ : 0 ≤ r) (hr : a ^ 2 * r < 1)
    (e :ContractiveHom A A') (he : ∀ i, e (Y i) = e (f (x i))) :
    ∃ g :ContractiveHom E A, (∀ z, e (g z) = e (f z)) ∧ (∀ i, g (x i) = Y i) ∧
      dist g f ≤ a * r ∧ a * dist g f < 1 ∧ dist g f < 1 := by
  obtain ⟨g, hg, hd, hd', hd''⟩ := hx.exists_contractive_perturbation ha f Y hY hr₀ hr
  have hne := mul_le_mul_of_nonneg_left (e.dist_postcomp_le g f) (zero_le_one.trans ha.one_le)
  have h := hx.ext_of_near ha (hne.trans_lt hd') (fun i => by simp [hg, he])
  exact ⟨g, fun z => DFunLike.congr_fun h z, hg, hd, hd', hd''⟩

end Distortion

/-- With orthogonal p-basis, arbitrary prescribed displacements strictly smaller
than the norms give a near map. -/
theorem IsPBasis.exists_contractive_perturbation_of_orthogonal [CompleteSpace A]
    (hx : IsPBasis p x) (ha : PMonomialBound p x 1)
    (f :ContractiveHom E A) (Y : ι → A) (hY : ∀ i, ‖Y i - f (x i)‖ < ‖x i‖) :
    ∃ g :ContractiveHom E A, (∀ i, g (x i) = Y i) ∧ dist g f < 1 := by
  open Filter Topology in
  have : ∀ᶠ r in 𝓝 (1 : ℝ), 0 < r ∧ ∀ i, ‖Y i - f (x i)‖ < r * ‖x i‖ :=
    (lt_mem_nhds zero_lt_one).and (eventually_all.mpr fun i =>
      (continuous_id'.mul continuous_const).continuousAt.eventually_const_lt
        (by change ‖Y i - f (x i)‖ < 1 * ‖x i‖; rw [one_mul]; exact hY i))
  obtain ⟨r, hr, hr₀, he⟩ := this.exists_lt
  obtain ⟨g, hg, -, -, hd⟩ :=
    hx.exists_contractive_perturbation ha f Y (fun i => (he i).le) hr₀.le (by simpa using hr)
  exact ⟨g, hg, hd⟩

open BoundedSeries

theorem IsPSpanning.boundedSeries_ext' {R : Type*} [CommRing R] [CharP R p] {x : ι → R}
    (hx : IsPSpanning p x) {f g : R →+* BoundedSeries A}
    (hc : ∀ z, constantCoeff (f z) = constantCoeff (g z))
    (he : ∀ i, f (x i) = g (x i)) : f = g := by
  have h : toPowerSeries.comp f = toPowerSeries.comp g :=
    hx.powerSeries_ext hc (fun i => congrArg toPowerSeries (he i))
  exact RingHom.ext fun z => toPowerSeries_injective (DFunLike.congr_fun h z)

theorem IsPSpanning.boundedSeries_ext {R : Type*} [SeminormedCommRing R] [CharP R p] {x : ι → R}
    (hx : IsPSpanning p x) {f g :ContractiveHom R (BoundedSeries A)}
    (hc : ∀ z, constantCoeff (f z) = constantCoeff (g z))
    (he : ∀ i, f (x i) = g (x i)) : f = g := by
  have h : f.toRingHom = g.toRingHom := hx.boundedSeries_ext' hc he
  have ho := DFunLike.congr_fun h
  exact ContractiveHom.ext ho

/-- Arbitrary formal lifts changing p-basis as prescribed exist even contractively,
given orthogonality and bounds on p-basis images. -/
theorem IsPBasis.exists_boundedSeries (hx : IsPBasis p x) (ha : PMonomialBound p x 1)
    (f :ContractiveHom E A) (Y : ι → BoundedSeries A)
    (hc : ∀ i, constantCoeff (Y i) = f (x i)) (hY : ∀ i, ‖Y i‖ ≤ ‖x i‖) :
    ∃ g :ContractiveHom E (BoundedSeries A), (∀ z, constantCoeff (g z) = f z) ∧ ∀ i, g (x i) = Y i := by
  obtain ⟨g, hg, he⟩ :=
    (hx.existsUnique_powerSeriesLift f.toRingHom (fun i => toPowerSeries (Y i)) hc).exists
  have hc' (z) : ‖PowerSeries.constantCoeff (g z)‖ ≤ ‖z‖ := by
    rw [hg]
    exact f.norm_le z
  have hb (z) (n) : ‖PowerSeries.coeff n (g z)‖ ≤ ‖z‖ := by
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using hc' z
    simpa using hx.norm_coeff_le ha zero_le_one zero_le_one (by simp) hc' (by
      intro i m _
      rw [he, coeff_toPowerSeries, one_pow, mul_one, one_mul]
      exact (BoundedSeries.norm_coeff_le (Y i) m).trans (hY i)) z n hn
  exact ⟨mkHom g hb, hg, fun i => toPowerSeries_injective (he i)⟩

end OAI.RingTheory.Frobenius
end
-- <<< OAI.RingTheory.Frobenius.NormedLift


-- >>> OAI.RingTheory.PowerSeries.Substitution
section
/-!
# Substitution and translation of formal power series

A ring homomorphism from a power series ring is determined by its values on
constants and on the variable if the target is separated for the ideal
generated by the image of the variable. We use this to compute compositions
of substitution maps and to expand formal translations in two variables.
-/

section

noncomputable section
open PowerSeries

namespace OAI.RingTheory.PowerSeries

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-! ### Uniqueness -/

/-- The intersection of the powers of the principal ideal generated by `x` is zero. -/
def AdicallySeparated (x : R) : Prop := ∀ z, (∀ n : ℕ, x ^ n ∣ z) → z = 0

theorem adicallySeparated_zero : AdicallySeparated (0 : R) :=
  fun _ h => by simpa using h 1

theorem adicallySeparated_powerSeries {x : PowerSeries R} (h :
    AdicallySeparated (constantCoeff x)) : AdicallySeparated x := by
  have aux (n m : ℕ) (g : PowerSeries R) :
      constantCoeff x ^ (n - m) ∣ coeff m (x ^ n * g) := by
    induction n generalizing m with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, coeff_mul]
      apply Finset.dvd_sum
      rintro ⟨i, j⟩ hij
      simp only [Finset.mem_antidiagonal] at hij
      cases i with
      | zero =>
        rw [coeff_zero_eq_constantCoeff]
        apply dvd_trans (pow_dvd_pow _ (show n + 1 - m ≤ n - j + 1 by omega))
        rw [pow_succ']
        exact mul_dvd_mul_left _ (ih j)
      | succ i =>
        exact dvd_mul_of_dvd_right ((pow_dvd_pow _
          (show n + 1 - m ≤ n - j by omega)).trans (ih j)) _
  intro z hz
  ext m
  rw [map_zero]
  apply h
  intro n
  obtain ⟨g, rfl⟩ := hz (n + m)
  simpa using aux (n + m) m g

theorem adicallySeparated_of_constantCoeff {x : PowerSeries R} (h : constantCoeff x = 0) :
    AdicallySeparated x :=
  adicallySeparated_powerSeries (h.symm ▸ adicallySeparated_zero)

/-- In a ring where every element has the form `x * w + c a`, a map into an
`f x`-adically separated ring is determined by its values on `x` and the digits `c a`. -/
theorem hom_ext_of_adic_expansion {ι : Type*} (x : S) (c : ι → S)
    (hs : ∀ z, ∃ w a, z = x * w + c a)
    {f g : S →+* T} (h : AdicallySeparated (f x))
    (hc : ∀ a, f (c a) = g (c a))
    (hx : f x = g x) :
    f = g := by
  apply RingHom.ext
  intro z
  refine sub_eq_zero.mp (h _ fun n => ?_)
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    obtain ⟨w, a, rfl⟩ := hs z
    rw [map_add, map_add, map_mul, map_mul, ← hx, hc, add_sub_add_right_eq_sub, ← mul_sub,
      pow_succ']
    exact mul_dvd_mul_left _ (ih w)

theorem hom_ext_adicallySeparated {f g : PowerSeries R →+* S}
    (h : AdicallySeparated (f X)) (hc : ∀ a, f (C a) = g (C a)) (hx : f X = g X) :
    f = g :=
  hom_ext_of_adic_expansion _ _ (fun z => ⟨_, _, eq_X_mul_shift_add_const z⟩) h hc hx

theorem hom_ext_of_constantCoeff {f g : PowerSeries R →+* PowerSeries S}
    (h : constantCoeff (f X) = 0)
    (hc : ∀ a, f (C a) = g (C a))
    (hx : f X = g X) :
    f = g :=
  hom_ext_adicallySeparated (adicallySeparated_of_constantCoeff h) hc hx

theorem hom_ext_of_constantCoeff₂ {f g : PowerSeries R →+* PowerSeries (PowerSeries S)}
    (h : constantCoeff (constantCoeff (f X)) = 0)
    (hc : ∀ a, f (C a) = g (C a))
    (hx : f X = g X) :
    f = g :=
  hom_ext_adicallySeparated (adicallySeparated_powerSeries
    (adicallySeparated_of_constantCoeff h)) hc hx

theorem hom_ext_of_X_eq_zero {f g : PowerSeries R →+* S}
    (h : f X = 0) (hc : ∀ a, f (C a) = g (C a)) (hx : f X = g X) :
    f = g :=
  hom_ext_adicallySeparated (h.symm ▸ adicallySeparated_zero) hc hx

/-! ### Substitution with a change of coefficients -/

open WithPiTopology in
theorem exists_reparam₂ (φ : R →+* PowerSeries S) (x : PowerSeries S)
    (hx : constantCoeff x = 0) :
    ∃ f : PowerSeries R →+* PowerSeries S, (∀ a, f (C a) = φ a) ∧ f X = x := by
  let : UniformSpace R := ⊥
  let : UniformSpace S := ⊥
  let : DiscreteUniformity R := ⟨rfl⟩
  let : DiscreteUniformity S := ⟨rfl⟩
  have hx' : HasEval x := (HasSubst.of_constantCoeff_zero' hx).hasEval
  refine ⟨eval₂Hom (show Continuous φ from continuous_of_discreteTopology) hx', ?_⟩
  simp [coe_eval₂Hom]

open Classical in
/-- Apply `φ` to coefficients and substitute `x` for the variable. When the constant
term of `x` is nonzero, use zero as the argument of substitution. -/
def reparam₂ (φ : R →+* PowerSeries S) (x : PowerSeries S) :
    PowerSeries R →+* PowerSeries S :=
  if h : constantCoeff x = 0 then (exists_reparam₂ φ x h).choose
  else φ.comp constantCoeff

@[simp] theorem reparam₂_C (φ : R →+* PowerSeries S) (x) (a) :
    reparam₂ φ x (C a) = φ a := by
  unfold reparam₂
  split
  next h => exact (exists_reparam₂ φ x h).choose_spec.1 a
  · simp

theorem reparam₂_X (φ : R →+* PowerSeries S) {x} (hx : constantCoeff x = 0) :
    reparam₂ φ x X = x := by
  rw [reparam₂, dite_eq_left hx]
  exact (exists_reparam₂ φ x hx).choose_spec.2

theorem constantCoeff_reparam₂_X (φ : R →+* PowerSeries S) (x) :
    constantCoeff (reparam₂ φ x X) = 0 := by
  by_cases h : constantCoeff x = 0
  · rw [reparam₂_X _ h, h]
  simp [reparam₂, h]

@[simp] theorem constantCoeff_reparam₂ (φ : R →+* PowerSeries S) (x) (f) :
    constantCoeff (reparam₂ φ x f) = constantCoeff (φ (constantCoeff f)) := by
  have : constantCoeff.comp (reparam₂ φ x) = (constantCoeff.comp φ).comp constantCoeff := by
    apply hom_ext_of_X_eq_zero <;> simp [constantCoeff_reparam₂_X]
  exact DFunLike.congr_fun this f

theorem coeff_reparam₂ (φ : R →+* PowerSeries S) {x} (hx : constantCoeff x = 0)
    (f) (n) :
    coeff n (reparam₂ φ x f) =
      ∑ i ∈ Finset.range (n + 1), coeff n (φ (coeff i f) * x ^ i) := by
  have h : X ^ (n + 1) ∣
      f - ∑ i ∈ Finset.range (n + 1), C (coeff i f) * X ^ i := by
    rw [X_pow_dvd_iff]
    intro m hm
    simp [coeff_X_pow, hm]
  have d := map_dvd (reparam₂ φ x) h
  rw [map_pow, reparam₂_X _ hx] at d
  have e := X_pow_dvd_iff.mp
    ((pow_dvd_pow_of_dvd (X_dvd_iff.mpr hx) _).trans d) n (Nat.lt_succ_self n)
  simpa [reparam₂_X _ hx, sub_eq_zero] using e

/-- Substitution by x, which should have zero constant term. -/
def reparam (x : PowerSeries R) : PowerSeries R →+* PowerSeries R :=
  reparam₂ C x

@[simp] theorem reparam_C (x : PowerSeries R) (a) : reparam x (C a) = C a :=
  reparam₂_C ..

theorem reparam_X {x : PowerSeries R} (hx : constantCoeff x = 0) : reparam x X = x :=
  reparam₂_X _ hx

@[simp] theorem constantCoeff_reparam (x f : PowerSeries R) :
    constantCoeff (reparam x f) = constantCoeff f := by simp [reparam]

theorem coeff_reparam {x : PowerSeries R} (hx : constantCoeff x = 0) (f) (n) :
    coeff n (reparam x f) =
      ∑ i ∈ Finset.range (n + 1), coeff i f * coeff n (x ^ i) := by
  simp [reparam, coeff_reparam₂ _ hx]

@[simp] theorem reparam_id :
    reparam (X : PowerSeries R) = RingHom.id _ := by
  apply hom_ext_of_constantCoeff <;> simp [reparam_X]

@[simp] theorem constantCoeff_map_series (φ : R →+* S) (f) :
    constantCoeff (map φ f) = φ (constantCoeff f) := rfl

theorem map_reparam (φ : R →+* S) {x} (hx : constantCoeff x = 0) (f) :
    map φ (reparam x f) = reparam (map φ x) (map φ f) := by
  have hmx : constantCoeff (map φ x) = 0 := by simp [hx]
  have : (map φ).comp (reparam x) = (reparam (map φ x)).comp (map φ) := by
    apply hom_ext_of_constantCoeff <;> simp [reparam_X hx, reparam_X hmx, hx]
  exact DFunLike.congr_fun this f

theorem reparam_reparam (x : PowerSeries R) {y} (hy : constantCoeff y = 0) (f) :
    reparam x (reparam y f) = reparam (reparam x y) f := by
  have h : constantCoeff (reparam x y) = 0 := by simp [hy]
  have : (reparam x).comp (reparam y) = reparam (reparam x y) := by
    apply hom_ext_of_constantCoeff <;> simp [reparam_X hy, reparam_X h, hy]
  exact DFunLike.congr_fun this f

theorem reparam_eq_subst {x : PowerSeries R} (hx : constantCoeff x = 0) (f) :
    reparam x f = subst x f := by
  let hs := HasSubst.of_constantCoeff_zero' hx
  rw [← coe_substAlgHom hs]
  have : reparam x = (substAlgHom hs).toRingHom := by
    apply hom_ext_of_constantCoeff
    · simp
    · intro a
      rw [reparam_C]
      change C a = (substAlgHom hs) (C a)
      rw [coe_substAlgHom, subst_C]
      rfl
    · rw [reparam_X hx]; exact (substAlgHom_X hs).symm
  exact DFunLike.congr_fun this f

theorem reparam_coe {x : PowerSeries R} (hx : constantCoeff x = 0) (p : Polynomial R) :
    reparam x ↑p = Polynomial.aeval x p := by
  rw [reparam_eq_subst hx]
  exact subst_coe (HasSubst.of_constantCoeff_zero' hx) p

open Classical in
/-- The compositional inverse for series with zero constant term and invertible linear term. -/
def compInverse (x : PowerSeries R) : PowerSeries R :=
  if h : IsUnit (coeff 1 x) then substInvOfIsUnit x h else 0

@[simp] theorem constantCoeff_compInverse (x : PowerSeries R) :
    constantCoeff (compInverse x) = 0 := by
  unfold compInverse; split <;> simp

section
variable {x : PowerSeries R} (hx : constantCoeff x = 0) (hu : IsUnit (coeff 1 x))
include hx hu

theorem reparam_compInverse_left : reparam x (compInverse x) = X := by
  rw [reparam_eq_subst hx, compInverse, dite_eq_left hu]
  exact subst_substInvOfIsUnit_left x hx hu

theorem reparam_compInverse_right : reparam (compInverse x) x = X := by
  rw [reparam_eq_subst (constantCoeff_compInverse _), compInverse, dite_eq_left hu]
  exact subst_substInvOfIsUnit_right x hx hu

theorem reparam_compInverse_leftInverse : Function.LeftInverse (reparam (compInverse x)) (reparam x) := by
  intro f
  rw [reparam_reparam _ hx, reparam_compInverse_right hx hu, reparam_id, RingHom.id_apply]

theorem reparam_compInverse_rightInverse : Function.RightInverse (reparam (compInverse x)) (reparam x) := by
  intro f
  rw [reparam_reparam _ (constantCoeff_compInverse _), reparam_compInverse_left hx hu, reparam_id, RingHom.id_apply]

theorem reparam_injective : Function.Injective (reparam x) :=
  (reparam_compInverse_leftInverse hx hu).injective

theorem eq_compInverse_of_reparam_left {y} (h : reparam x y = X) : y = compInverse x :=
  reparam_injective hx hu (h.trans (reparam_compInverse_left hx hu).symm)

theorem eq_compInverse_of_reparam_right {y} (hy : constantCoeff y = 0)
    (h : reparam y x = X) : y = compInverse x := by
  simpa [reparam_compInverse_left hx hu, reparam_X hy, h] using reparam_reparam y hx (compInverse x)

theorem map_compInverse (φ : R →+* S) : map φ (compInverse x) = compInverse (map φ x) := by
  apply eq_compInverse_of_reparam_left
  · simp [hx]
  · rw [coeff_map]; exact hu.map φ
  · rw [← map_reparam φ hx, reparam_compInverse_left hx hu, map_X]

end

/-! ### Translation -/

open WithPiTopology in
theorem exists_translate :
    ∃ f : PowerSeries R →+* PowerSeries (PowerSeries R),
      (∀ a, f (C a) = C (C a)) ∧ f X = X + C X := by
  let : UniformSpace R := ⊥
  let : DiscreteUniformity R := ⟨rfl⟩
  have h : Continuous (C.comp C : R →+* PowerSeries (PowerSeries R)) :=
    continuous_of_discreteTopology
  refine ⟨eval₂Hom h (HasEval.add HasEval.X (HasEval.map continuous_C HasEval.X)), ?_⟩
  simp [coe_eval₂Hom]

/-- t ↦ T + S, with outer variable T and inner variable S. -/
def translate : PowerSeries R →+* PowerSeries (PowerSeries R) :=
  exists_translate.choose

@[simp] theorem translate_C (a : R) : translate (C a) = C (C a) :=
  exists_translate.choose_spec.1 a

@[simp] theorem translate_X : translate (X : PowerSeries R) = X + C X :=
  exists_translate.choose_spec.2

@[simp] theorem constantCoeff_translate (f : PowerSeries R) :
    constantCoeff (translate f) = f := by
  have : constantCoeff.comp translate = RingHom.id (PowerSeries R) := by
    apply hom_ext_of_constantCoeff <;> simp
  exact DFunLike.congr_fun this f

@[simp] theorem map_constantCoeff_translate (f : PowerSeries R) :
    map constantCoeff (translate f) = f := by
  have : (map constantCoeff).comp translate = RingHom.id (PowerSeries R) := by
    apply hom_ext_of_constantCoeff <;> simp
  exact DFunLike.congr_fun this f

theorem map_translate (φ : R →+* S) (f : PowerSeries R) :
    map (map φ) (translate f) = translate (map φ f) := by
  have : (map (map φ)).comp translate = translate.comp (map φ) := by
    apply hom_ext_of_constantCoeff₂ <;> simp
  exact DFunLike.congr_fun this f

theorem coeff_coeff_translate (f : PowerSeries R) (i j : ℕ) :
    coeff j (coeff i (translate f)) = (i + j).choose i * coeff (i + j) f := by
  induction i generalizing j f with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ i ih =>
    induction j generalizing f with
    | zero =>
      rw [coeff_zero_eq_constantCoeff, ← coeff_map, map_constantCoeff_translate]
      simp
    | succ j jh =>
      obtain ⟨g, a, rfl⟩ : ∃ g a, f = X * g + C a := ⟨_, _, eq_X_mul_shift_add_const f⟩
      rw [map_add, map_mul, translate_X, translate_C, add_mul]
      simp only [Nat.add_succ, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_C,
        Nat.succ_ne_zero, ↓reduceIte, add_zero]
      rw [ih, jh, show i + j.succ = i + 1 + j by omega, Nat.choose, Nat.cast_add, add_mul]

/-! ### Expansion and Frobenius -/

theorem reparam_X_pow {q : ℕ} (hq : q ≠ 0) (f : PowerSeries R) :
    reparam (X ^ q) f = expand q hq f :=
  (reparam_eq_subst (by simp [hq]) f).trans (expand_apply q hq f).symm

theorem coeff_reparam_X_pow {q : ℕ} (hq : q ≠ 0) (f : PowerSeries R) (m : ℕ) :
    coeff m (reparam (X ^ q) f) = if q ∣ m then coeff (m / q) f else 0 := by
  rw [reparam_X_pow hq, coeff_expand]

theorem reparam_X_pow_injective {q : ℕ} (hq : q ≠ 0) :
    Function.Injective (reparam (X ^ q : PowerSeries R)) := by
  intro f g h
  rw [reparam_X_pow hq, reparam_X_pow hq] at h
  exact ext fun n => by simpa using congrArg (coeff (q * n)) h

instance (p : ℕ) [CharP R p] : CharP (PowerSeries R) p := by
  constructor
  intro n
  rw [← map_natCast (C (R := R)), map_eq_zero_iff _ C_injective, CharP.cast_eq_zero_iff R p]

variable (p : ℕ) [Fact p.Prime] [CharP R p]

theorem reparam_map_iterateFrobenius (n : ℕ) (f : PowerSeries R) :
    reparam (X ^ (p ^ n)) (map (iterateFrobenius R p n) f) = f ^ (p ^ n) := by
  have hp : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have : (reparam (X ^ (p ^ n))).comp (map (iterateFrobenius R p n)) =
      iterateFrobenius (PowerSeries R) p n := by
    have hx := reparam_X (x := (X : PowerSeries R) ^ (p ^ n)) (by simp [zero_pow hp])
    apply hom_ext_of_constantCoeff <;> simp [iterateFrobenius_def, hx, zero_pow hp]
  exact DFunLike.congr_fun this f

end OAI.RingTheory.PowerSeries
end
-- <<< OAI.RingTheory.PowerSeries.Substitution

-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.Oscillation
section
/-!
# Oscillation along a Frobenius tower

For a motion in bounded power series, the maximum norm of its coefficients
in degrees `1, …, pⁿ − 1` defines an oscillation `Fₙ`. The proof uses only
the ultrametric bounds and Frobenius scaling of these functions.

Suppose the motion fixes all but one coordinate and has nontrivial reduction.
Then `Fₙ` vanishes on the nth field of the tower. From some stage onward,
a uniform bound on oscillation also bounds the distance to the intersection
of the fields (`Oscillation.exists_approximation_stage`).

* Choose the least offset `d` at which some integral element `a` of a stage
  `m` has `Fₘ₊d(a) = 1`. Its residue is missing from the next stage.
  Successive p-th powers give such witnesses at every later stage.
* Each witness generates the unit ball over the next unit ball.
  Consequently at stage `j ≥ m` every witness has full oscillation at
  index `j + d`, whereas integral elements have oscillation bounded by
  `Fₘ₊d₋₁(a) < 1` at the preceding index.
* Subtracting a best approximation in the next stage and rescaling the
  difference gives a witness. Its full oscillation bounds the approximation
  error. Iteration and saturation give an approximation in the intersection.

For a translated coordinate `x` the oscillation is constant from index one.
`Oscillation.exists_residueWitness` then gives a witness by rescaling
`x ^ (p ^ m)` and subtracting a center in the intersection.
-/

open OAI.RingTheory.Frobenius OAI.RingTheory

section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.Analysis.Nonarchimedean Reduction

variable {Z : Type*} [NormedField Z]

/-- A sequence of norm bounds for the displacement of elements of `D`.
The bounds increase with the truncation order and satisfy ultrametric sum and
product estimates. Frobenius shifts the index by one and raises the bound to
the p-th power. -/
structure Oscillation (p : ℕ) (D : Subfield Z) where
  value : ℕ → Z → ℝ
  nonneg (n x) : 0 ≤ value n x
  le_norm (n x) : value n x ≤ ‖x‖
  mono {m n} (h : m ≤ n) (x) : value m x ≤ value n x
  sub (n) {x y} : x ∈ D → y ∈ D → value n (x - y) ≤ max (value n x) (value n y)
  mul (n) {x y} : x ∈ D → y ∈ D → value n (x * y) ≤ max (value n x * ‖y‖) (‖x‖ * value n y)
  frobenius (n) {x} : x ∈ D → value (n + 1) (x ^ p) = value n x ^ p
  base (x) : value 0 x = 0

namespace Oscillation
variable {p : ℕ} [Fact p.Prime] {D : Subfield Z} (o : Oscillation p D)

private theorem one (n) : o.value n 1 = 0 := by
  induction n with
  | zero => exact o.base _
  | succ n ih => simpa [ih, NeZero.ne p] using o.frobenius n D.one_mem

private def ring (o : Oscillation p D) (n : ℕ) (S : Subring Z) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ S, r * ‖x‖ ≤ r) : Subring Z :=
  let P x := x ∈ D ∧ x ∈ S ∧ o.value n x ≤ r
  have zero : P 0 := ⟨D.zero_mem, S.zero_mem, (o.le_norm _ _).trans (by simpa)⟩
  have sub {x y} (hx : P x) (hy : P y) : P (x - y) :=
    ⟨D.sub_mem hx.1 hy.1, S.sub_mem hx.2.1 hy.2.1, (o.sub n hx.1 hy.1).trans (max_le hx.2.2 hy.2.2)⟩
  have neg {x} (hx : P x) : P (-x) := by simpa using sub zero hx
  { carrier := {x | P x}
    zero_mem' := zero
    one_mem' := ⟨D.one_mem, S.one_mem, (o.one _).le.trans hr⟩
    neg_mem' := neg
  , add_mem' := fun hx hy => by simpa using sub hx (neg hy)
    mul_mem' := fun hx hy => ⟨D.mul_mem hx.1 hy.1, S.mul_mem hx.2.1 hy.2.1,
      (o.mul n hx.1 hy.1).trans (max_le
        ((mul_le_mul_of_nonneg_right hx.2.2 (norm_nonneg _)).trans (h _ hy.2.1))
        ((mul_le_mul_of_nonneg_left hy.2.2 (norm_nonneg _)).trans
          ((mul_comm ..).le.trans (h _ hx.2.1))))⟩ }

omit [Fact p.Prime] in
theorem residueWitness_of_gap (n) (E : Subfield Z) (le : E ≤ D)
    (h : ∀ a ∈ E, ‖a‖ ≤ 1 → o.value n a < 1)
    {C : Subfield Z} {x : Z} (hle : C ≤ D) (hx : x ∈ C) (hx' : ‖x‖ ≤ 1) (hf : 1 ≤ o.value n x)
    [IsUltrametricDist Z] : ResidueWitness C E x := by
  refine ⟨hx, hx', fun a ha => ?_⟩
  rw [norm_sub_rev]
  by_contra! has
  have hf' := o.sub n (le ha) (D.sub_mem (le ha) (hle hx))
  rw [sub_sub_cancel] at hf'
  exact (hf.trans hf').not_gt (max_lt (h a ha (Ultrametric.norm_le has.le hx'))
    ((o.le_norm _ _).trans_lt has))

end Oscillation

variable [IsUltrametricDist Z]

namespace Oscillation
variable {p : ℕ} {D : Subfield Z} (o : Oscillation p D)
variable {C E : Subfield Z}

private theorem exists_near_of_residueWitness [SphericallyComplete E]
    (he : E ≤ C) (hc : C ≤ D)
    (K : Subfield Z) (hk : K ≤ E) [AllRadii K]
    (s : Set ℕ) (hf : ∀ n ∈ s, ∀ c ∈ K, o.value n c = 0)
    {x : Z} (hx : x ∈ C) {r : ℝ} (hr : 0 ≤ r)
    (hm : ∀ n ∈ s, o.value n x ≤ r)
    (hs : ∀ n ∈ s, ∀ y ∈ E, ‖y‖ ≤ ‖x‖ → o.value n y ≤ r)
    (hp : ∀ z, ResidueWitness C E z → ∀ b : ℝ, 0 ≤ b → (∀ n ∈ s, o.value n z ≤ b) → 1 ≤ b) :
    ∃ y ∈ E, ‖x - y‖ ≤ r := by
  obtain ⟨a, ha⟩ := SphericallyComplete.exists_best_approximation
    (show Isometry (fun y : E => (y : Z)) from isometry_subtype_coe) x
  simp only [dist_eq_norm_sub] at ha
  have ha' : ‖x - a‖ ≤ ‖x‖ := by simpa using ha 0
  refine ⟨a, a.property, ?_⟩
  by_contra! hdist
  have hpos := hr.trans_lt hdist
  obtain ⟨⟨c, hc'⟩, hn⟩ := AllRadii.exists_norm_eq (R := K) _ hpos
  change ‖c‖ = _ at hn
  rw [← hn] at hpos hdist
  refine ((div_lt_one hpos).mpr hdist).not_ge
    (hp ((x - a) / c) ⟨C.div_mem (C.sub_mem hx (he a.property)) (he (hk hc')),
      ?_, ?_⟩ _ (div_nonneg hr hpos.le) ?_)
  · rw [norm_div, ← hn, div_self hpos.ne']
  · intro b hb
    rw [div_sub' (norm_pos_iff.mp hpos), norm_div, le_div_iff₀ hpos,
      one_mul, sub_sub, hn]
    exact ha ⟨_, E.add_mem a.property (E.mul_mem (hk hc') hb)⟩
  · intro n hns
    have hmn := (o.sub n (hc hx) (hc (he a.property))).trans
      (max_le (hm n hns)
        (hs n hns _ a.property (by simpa using Ultrametric.sub le_rfl ha')))
    rw [div_eq_mul_inv]
    apply (o.mul n (D.sub_mem (hc hx) (hc (he a.property)))
      (hc (he (hk (K.inv_mem hc'))))).trans
    rw [norm_inv, hf n hns _ (K.inv_mem hc'), mul_zero, div_eq_mul_inv]
    exact max_le (mul_le_mul_of_nonneg_right hmn (inv_nonneg.mpr hpos.le))
      (mul_nonneg hr (inv_nonneg.mpr hpos.le))

end Oscillation

namespace Oscillation
variable {p : ℕ} [Fact p.Prime]
variable {ι : Type*} [Finite ι] {A : ℕ → Subfield Z} {y : ι → Z}
variable (o : Oscillation p (A 0)) (l : FrobeniusTower p y A)
include l

omit [IsUltrametricDist Z] in
theorem vanishes (hy : ∀ n i, o.value n (y i) = 0) (n) :
    ∀ x ∈ A n, o.value n x = 0 := by
  induction n with
  | zero => exact fun _ _ => o.base _
  | succ n ih =>
    let R := o.ring (n + 1) ⊤ le_rfl (by simp)
    have h : (A (n + 1)).toSubring ≤ R :=
      (l.step n).le_subring
        (fun i => ⟨(l.step 0).mem i, trivial, (hy _ _).le⟩)
        (fun x hx => by
          have hx' := l.antitone (Nat.zero_le n) hx
          exact ⟨(A 0).pow_mem hx' _, trivial, by
            rw [o.frobenius n hx', ih x hx, zero_pow (NeZero.ne p)]⟩)
    exact fun _ hx => le_antisymm (h hx).2.2 (o.nonneg _ _)

variable [CharP Z p]

private theorem via {j n : ℕ} {z : Z} (t : ResidueWitness (A j) (A (j + 1)) z)
    {r : ℝ} (hz : o.value n z ≤ r) (h : ∀ x ∈ A (j + 1), ‖x‖ ≤ 1 → o.value n x ≤ r) :
    ∀ x ∈ A j, ‖x‖ ≤ 1 → o.value n x ≤ r := by
  have hr := (o.nonneg _ _).trans hz
  let R := o.ring n (UnitBall.subring Z) hr fun _ hx => mul_le_of_le_one_right hr hx
  have hR := (l.step j).unitBall_subset (R := R) t
    ⟨l.antitone (Nat.zero_le _) t.mem, t.norm_le_one, hz⟩
    (fun _ hx hx' => ⟨l.antitone (Nat.zero_le _) hx, hx', h _ hx hx'⟩)
  exact fun x hx hx' => (hR x hx hx').2.2

/-- After some stage, peaks propagate, and they are detected exactly at
a given offset; one level lower we have a uniform strict bound. -/
private theorem detect (hy : ∀ n i, o.value n (y i) = 0)
    (h : ∃ n x, x ∈ A 0 ∧ ‖x‖ ≤ 1 ∧ 1 ≤ o.value n x) :
    ∃ (m e : ℕ) (r : ℝ), 0 ≤ r ∧ r < 1 ∧ ∀ j ≥ m,
      (∃ z, ResidueWitness (A j) (A (j + 1)) z ∧ ResidueWitness (A (j + 1)) (A (j + 2)) (z ^ p)) ∧
      (∀ z, ResidueWitness (A j) (A (j + 1)) z → 1 ≤ o.value (e + j + 1) z) ∧
      (∀ x ∈ A j, ‖x‖ ≤ 1 → o.value (e + j) x ≤ r) := by
  classical
  let moves (d j : ℕ) (x : Z) := x ∈ A j ∧ ‖x‖ ≤ 1 ∧ 1 ≤ o.value (d + j) x
  have ex : ∃ d j x, moves d j x := h.elim fun d h => ⟨d, 0, h⟩
  obtain ⟨m, a, ha⟩ := Nat.find_spec ex
  have dpos : 0 < Nat.find ex := Nat.pos_of_ne_zero fun hd => ha.2.2.not_gt
    (by rw [hd, zero_add, o.vanishes l hy m a ha.1]; exact zero_lt_one)
  let e := Nat.find ex - 1
  have he : ∀ j, Nat.find ex + j = e + j + 1 := by intro; unfold e; omega
  have low (j) : ∀ x ∈ A j, ‖x‖ ≤ 1 → o.value (e + j) x < 1 :=
    fun x hx hx' => lt_of_not_ge fun hn => Nat.find_min ex
      (show e < Nat.find ex by unfold e; omega) ⟨j, x, hx, hx', hn⟩
  let r := o.value (e + m) a
  have hr : 0 ≤ r := o.nonneg _ _
  have hr' : r < 1 := low m a ha.1 ha.2.1
  let test (j : ℕ) (z : Z) := moves (Nat.find ex) j z ∧ o.value (e + j) z ≤ r
  have succ {j z} (t : test j z) : test (j + 1) (z ^ p) := by
    have hm := l.antitone (Nat.zero_le _) t.1.1
    refine ⟨⟨(l.step j).pow_mem t.1.1, by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) t.1.2.1,
      by rw [← add_assoc, o.frobenius _ hm]; exact one_le_pow₀ t.1.2.2⟩, ?_⟩
    rw [← add_assoc, o.frobenius _ hm]
    exact (pow_le_pow_left₀ (o.nonneg _ _) t.2 p).trans (pow_le_of_le_one hr hr'.le (NeZero.ne p))
  have peak {j z} (t : test j z) : ResidueWitness (A j) (A (j + 1)) z :=
    o.residueWitness_of_gap (e + j + 1) _ (l.antitone (Nat.zero_le _)) (low _) (l.antitone
        (Nat.zero_le _))
      t.1.1 t.1.2.1 ((he j) ▸ t.1.2.2)
  have testable j (hj : m ≤ j) : ∃ z, test j z := by
    induction j, hj using Nat.le_induction with
    | base => exact ⟨a, ha, le_rfl⟩
    | succ _ _ ih => obtain ⟨_, t⟩ := ih; exact ⟨_, succ t⟩
  -- Now strengthen the low bound to uniform r using these peaks.
  have hlow d (hd : d ≤ e) j (hj : m ≤ j) :
      ∀ x ∈ A j, ‖x‖ ≤ 1 → o.value (d + j) x ≤ r := by
    induction d generalizing j with
    | zero => exact fun x hx _ => by rw [zero_add, o.vanishes l hy j x hx]; exact hr
    | succ d ih =>
      obtain ⟨z, t⟩ := testable j hj
      apply o.via l (peak t) ((o.mono (Nat.add_le_add_right hd j) _).trans t.2)
      rw [Nat.succ_add]
      exact ih (Nat.le_of_succ_le hd) _ (Nat.le_succ_of_le hj)
  refine ⟨m, e, r, hr, hr', fun j hj => ?_⟩
  obtain ⟨x, t⟩ := testable j hj
  refine ⟨⟨_, peak t, peak (succ t)⟩, ?_, hlow _ le_rfl j hj⟩
  intro z hz
  have hm : 1 ≤ o.value (e + j + 1) x := (he j) ▸ t.1.2.2
  have hh : 1 ≤ max (o.value (e + j + 1) z) r :=
    hm.trans (o.via l hz (le_max_left _ _)
      (fun y h h' => le_max_of_le_right (hlow _ le_rfl _ (Nat.le_succ_of_le hj) y h h'))
      x t.1.1 t.1.2.1)
  exact (le_max_iff.mp hh).resolve_right hr'.not_ge

theorem exists_approximation_stage (hy : ∀ n i, o.value n (y i) = 0)
    (h : ∃ n x, x ∈ A 0 ∧ ‖x‖ ≤ 1 ∧ 1 ≤ o.value n x)
    {s : Saturation Z} (hA : ∀ j, s.DiagonalStable (A j))
    [AllRadii ↥(⨅ j, A j)] :
    ∃ m : ℕ,
      (∀ j ≥ m, ∃ z, ResidueWitness (A j) (A (j + 1)) z ∧ ResidueWitness (A (j + 1)) (A (j + 2)) (z ^ p)) ∧
      ∀ x ∈ A m, ∀ r, 0 ≤ r → (∀ n, o.value n x ≤ r) →
        ∃ a ∈ ⨅ j, A j, ‖x - a‖ ≤ r := by
  obtain ⟨m, e, r, hr, hr', hd⟩ := o.detect l hy h
  refine ⟨m, fun j hj => (hd j hj).1, fun x hx r' hr'₀ hF => ?_⟩
  let B := ⨅ j, A j
  have hB n : ∀ a ∈ B, o.value n a = 0 :=
    fun a ha => o.vanishes l hy n a (iInf_le A n ha)
  have := (Saturation.DiagonalStable.iInf hA).sphericallyComplete
  refine o.exists_near_of_residueWitness (iInf_le A m) (l.antitone (Nat.zero_le _)) B le_rfl Set.univ
    (fun n _ => hB n) hx hr'₀ (fun n _ => hF n)
    (fun n _ a ha _ => (hB n a ha).le.trans hr'₀) ?_
  intro z hz b _ hb
  by_contra! hlt
  let u := max b r
  have hu : 0 ≤ u := le_max_of_le_right hr
  have hu' : u < 1 := max_lt hlt hr'
  have hz₀ := l.antitone (Nat.zero_le _) hz.mem
  have ex (j) : ∃ a ∈ A j, ‖z - a‖ ≤ u := by
    induction j with
    | zero => exact ⟨z, hz₀, by simpa⟩
    | succ j ih =>
      obtain hj | hj := lt_or_ge j m
      · exact ⟨z, l.antitone hj hz.mem, by simpa⟩
      obtain ⟨a, ha, ha'⟩ := ih
      have ha₀ := l.antitone (Nat.zero_le _) ha
      have ha₁ : ‖a‖ ≤ 1 := by simpa using Ultrametric.sub hz.norm_le_one (ha'.trans hu'.le)
      have hm n : o.value n a ≤ u := by
        rw [← sub_sub_cancel z a]
        exact (o.sub n hz₀ ((A 0).sub_mem hz₀ ha₀)).trans
          (max_le (le_max_of_le_left (hb n trivial)) ((o.le_norm _ _).trans ha'))
      have := (hA (j + 1)).sphericallyComplete
      obtain ⟨c, hc, hc'⟩ := o.exists_near_of_residueWitness (l.step j).le (l.antitone (Nat.zero_le _)) B
        (iInf_le A _) {e + j + 1} (fun n _ => hB n) ha hu (fun n _ => hm n)
        (by
          rintro _ rfl z hz hz'
          exact le_max_of_le_right ((hd (j + 1) (Nat.le_succ_of_le hj)).2.2 z hz (hz'.trans ha₁)))
        (fun w hw _ _ hw' => ((hd j hj).2.1 w hw).trans (hw' _ rfl))
      exact ⟨c, hc, Ultrametric.trans ha' hc'⟩
  obtain ⟨a, ha, ha'⟩ := Saturation.DiagonalStable.exists_mem_iInf hA l.antitone ex
  exact (hz.one_le_norm_sub a ha).not_gt (ha'.trans_lt hu')

theorem exists_residueWitness (hy : ∀ n i, o.value n (y i) = 0)
    (h : ∃ n x, x ∈ A 0 ∧ ‖x‖ ≤ 1 ∧ 1 ≤ o.value n x)
    {s : Saturation Z} (hA : ∀ j, s.DiagonalStable (A j))
    {k : Subfield Z} [AllRadii k] (hk : k ≤ ⨅ j, A j)
    {x : Z} (hx : x ∈ A 0) {r : ℝ} (hr : 0 < r) (hf : ∀ n, o.value (n + 1) x = r) :
    ∃ m : ℕ,
      (∀ j ≥ m, ∃ z, ResidueWitness (A j) (A (j + 1)) z ∧ ResidueWitness (A (j + 1)) (A (j + 2)) (z ^ p)) ∧
      ∃ c ∈ k, c ≠ 0 ∧ ∃ a ∈ ⨅ j, A j, ResidueWitness (A m) (A (m + 1)) (x ^ p ^ m / c - a) := by
  have : AllRadii ↥(⨅ j, A j) := by
    constructor
    intro t ht
    obtain ⟨c, hc⟩ := AllRadii.exists_norm_eq (R := k) t ht
    exact ⟨Subfield.inclusion hk c, hc⟩
  obtain ⟨m, ht, hd⟩ := o.exists_approximation_stage l hy h hA
  have eq j n : o.value (n + 1 + j) (x ^ p ^ j) = r ^ p ^ j := by
    induction j with
    | zero => simpa using hf n
    | succ j ih => rw [pow_succ, pow_mul, ← add_assoc, o.frobenius _ ((A 0).pow_mem hx _), ih, pow_mul]
  obtain ⟨⟨c, hc⟩, cn⟩ := AllRadii.exists_norm_eq (R := k) _ (pow_pos hr (p ^ m))
  change ‖c‖ = _ at cn
  have cp : 0 < ‖c‖ := cn.symm ▸ pow_pos hr _
  have cne := norm_pos_iff.mp cp
  obtain ⟨a, ha, ha'⟩ := hd _ (l.pow_mem hx m) _ cp.le fun n =>
    (o.mono (show n ≤ n + 1 + m by omega) _).trans ((eq _ _).trans cn.symm).le
  refine ⟨m, ht, c, hc, cne, a / c, div_mem ha (hk hc), ?_⟩
  rw [div_sub_div_same]
  refine ⟨(A m).div_mem ((A m).sub_mem (l.pow_mem hx m) (iInf_le A m ha)) (iInf_le A m (hk hc)),
    by rw [norm_div]; exact (div_le_one cp).mpr ha', fun u hu => ?_⟩
  rw [div_sub' cne, sub_sub, norm_div, le_div_iff₀ cp, one_mul, cn, ← eq m 0, zero_add, add_comm 1 m]
  let v := a + c * u
  have hv : v ∈ A (m + 1) := (A _).add_mem (iInf_le A _ ha) ((A _).mul_mem (iInf_le A _ (hk hc)) hu)
  have hv₀ := l.antitone (Nat.zero_le _) hv
  have h := o.sub (m + 1) hv₀ ((A 0).sub_mem hv₀ ((A 0).pow_mem hx (p ^ m)))
  rw [sub_sub_cancel, o.vanishes l hy _ _ hv, max_eq_right (o.nonneg _ _)] at h
  exact h.trans ((o.le_norm _ _).trans (norm_sub_rev ..).le)

end Oscillation

/-! ## Oscillation from bounded power series -/

open BoundedSeries

variable {p : ℕ} [Fact p.Prime] [CharP Z p] {D : Subfield Z}

/-- The maximum of the norms of the coefficients at orders strictly between
zero and `p ^ n` is an oscillation. On an affine shift it detects the slope. -/
theorem exists_oscillation (τ :ContractiveHom D (BoundedSeries D)) :
    ∃ o : Oscillation p D, (∀ n (x : D) i, 0 < i → i < p ^ n → ‖coeff i (τ x)‖ ≤ o.value n x) ∧
      ∀ x a c : D, τ x = C a + C c * X → ∀ n, o.value (n + 1) x = ‖c‖ := by
  classical
  let g (x : Z) (i : ℕ) := if h : 0 < i ∧ x ∈ D then ‖coeff i (τ ⟨x, h.2⟩)‖ else 0
  choose w hw using fun (n : ℕ) x => Finite.exists_max (fun i : Fin (p ^ n) => g x i)
  let F n x := g x (w n x)
  have lower (n) (x : D) i (hi : 0 < i) (hi' : i < p ^ n) :
      ‖coeff i (τ x)‖ ≤ F n x :=
    le_trans (by change _ ≤ g x i; rw [show g _ _ = _ from dite_eq_left ⟨hi, x.property⟩])
      (hw n x ⟨i, hi'⟩)
  have casesF {n x} : F n x = 0 ∨ ∃ i, 0 < i ∧ i < p ^ n ∧
      ∃ h : x ∈ D, F n x = ‖coeff i (τ ⟨x, h⟩)‖ := by
    unfold F g
    split
    next h => exact .inr ⟨_, h.1, (w n x).isLt, h.2, rfl⟩
    next => exact .inl rfl
  have nn n x : 0 ≤ F n x := by unfold F g; split; exacts [norm_nonneg _, le_rfl]
  have sm (x : D) i : ‖coeff i (τ x)‖ ≤ ‖(x : Z)‖ :=
    (norm_coeff_le ..).trans (τ.norm_le x)
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hp' := hp.trans' Nat.zero_lt_one
  have upper {n} (x : D) {r} (hr : 0 ≤ r)
      (h : ∀ i, 0 < i → i < p ^ n → ‖coeff i (τ x)‖ ≤ r) : F n x ≤ r := by
    rcases @casesF n x with e | ⟨i, hi, hi', _, e⟩
    · exact e.le.trans hr
    · exact e.le.trans (h i hi hi')
  refine ⟨⟨F, nn, ?_, ?_, ?_, ?_, ?_, ?_⟩, lower, ?_⟩
  · intro n x
    rcases @casesF n x with e | ⟨_, -, -, _, e⟩
    · exact e.le.trans (norm_nonneg _)
    · exact e.le.trans (sm _ _)
  · intro m n h x
    exact hw n x ⟨_, (w m x).isLt.trans_le (pow_le_pow_right₀ hp.le h)⟩
  · intro n x y hx hy
    refine upper (⟨x, hx⟩ - ⟨y, hy⟩) (le_max_of_le_left (nn ..)) ?_
    intro i hi hi'
    rw [map_sub, map_sub]
    exact Ultrametric.sub (le_max_of_le_left (lower _ _ i hi hi')) (le_max_of_le_right (lower _ _ i hi hi'))
  · intro n x y hx hy
    have hp := mul_nonneg (nn n x) (norm_nonneg y)
    refine upper (⟨x, hx⟩ * ⟨y, hy⟩) (le_max_of_le_left hp) ?_
    intro i hi hi'
    rw [map_mul, coeff_mul]
    refine Ultrametric.sum (le_max_of_le_left hp) ?_
    rintro ⟨j, k⟩ hjk
    replace hjk : j + k = i := Finset.mem_antidiagonal.mp hjk
    rcases j with _|j
    · exact le_max_of_le_right (Ultrametric.mul (sm _ _) (lower n _ k (by omega) (by omega)))
    · exact le_max_of_le_left (Ultrametric.mul (lower n _ (j + 1) (Nat.succ_pos _) (by omega)) (sm _ _))
  · intro n x hx
    let y : D := ⟨x, hx⟩
    have powc i : coeff i (τ (y ^ p)) =
        if p ∣ i then coeff (i / p) (τ y) ^ p else 0 := by
      rw [map_pow, ← coeff_toPowerSeries, map_pow]
      simpa only [pow_one, coeff_toPowerSeries] using
        OAI.RingTheory.PowerSeries.coeff_char_pow_iterate p 1 i (toPowerSeries (τ y))
    apply le_antisymm
    · have hr := pow_nonneg (nn n x) p
      refine upper (y ^ p) hr ?_
      intro i hi hi'
      rw [powc]; split
      next hd =>
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (lower n y _
          (Nat.div_pos (Nat.le_of_dvd hi hd) hp')
          ((Nat.div_lt_iff_lt_mul hp').mpr (by rwa [← pow_succ]))) p
      next => rwa [norm_zero]
    · rcases @casesF n x with e | ⟨i, hi, hi', _, e⟩
      · rw [e, zero_pow hp'.ne']; exact nn ..
      · have h := lower (n + 1) (y ^ p) (p * i) (Nat.mul_pos hp' hi)
          (by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left hi' hp')
        rw [powc, ite_eq_left (dvd_mul_right ..), Nat.mul_div_cancel_left _ hp', norm_pow] at h
        rw [e]; exact h
  · intro x
    rcases @casesF 0 x with e | ⟨i, hi, hi', _⟩
    · exact e
    · rw [pow_zero] at hi'; omega
  · intro x a c h n
    change F (n + 1) x = _
    have eq i (hi : 0 < i) : coeff i (τ x) = if i = 1 then c else 0 := by
      rw [h, map_add, coeff_C, ite_eq_right hi.ne', zero_add, coeff_C_mul, coeff_X]
      split
      · exact mul_one _
      · exact mul_zero _
    apply le_antisymm
    · refine upper x (norm_nonneg _) fun i hi _ => ?_
      rw [eq i hi]
      split
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    · have h := lower (n + 1) x 1 Nat.one_pos (one_lt_pow₀ hp (Nat.succ_ne_zero _))
      rwa [eq 1 Nat.one_pos, ite_eq_left rfl] at h

end OAI.AlgebraicGeometry.Resolution.Arcs
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.Oscillation


-- >>> OAI.RingTheory.PowerSeries.Polynomial
section
/-!
# Polynomial power series

The image of the polynomial ring consists of the series whose coefficients eventually
vanish. We characterize this subring by its generators and bound degrees under products and
substitution. Substituting a positive power of the variable reflects
polynomiality.
-/

section

noncomputable section
open PowerSeries

namespace OAI.RingTheory.PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S]

/-! ### Polynomial series -/

/-- The image of the polynomial ring in the power series ring. -/
def polynomialSubring : Subring (PowerSeries R) :=
  Polynomial.coeToPowerSeries.ringHom.range

/-- A series represented by a polynomial, equivalently a series of finite support. -/
def IsPolynomial (f : PowerSeries R) : Prop := ∃ p : Polynomial R, (p : PowerSeries R) = f

theorem mem_polynomialSubring {f : PowerSeries R} : f ∈ polynomialSubring ↔ IsPolynomial f := .rfl

theorem isPolynomial_iff {f : PowerSeries R} :
    IsPolynomial f ↔ ∃ p : Polynomial R, (p : PowerSeries R) = f := .rfl

theorem isPolynomial_coe (p : Polynomial R) : IsPolynomial (p : PowerSeries R) := ⟨p, rfl⟩

theorem isPolynomial_C (a : R) : IsPolynomial (C a) := ⟨_, Polynomial.coe_C _⟩

theorem isPolynomial_X : IsPolynomial (X : PowerSeries R) := ⟨_, Polynomial.coe_X⟩

theorem IsPolynomial.add {f g : PowerSeries R} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (f + g) :=
  polynomialSubring.add_mem hf hg

theorem IsPolynomial.mul {f g : PowerSeries R} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (f * g) :=
  polynomialSubring.mul_mem hf hg

theorem IsPolynomial.sub {f g : PowerSeries R} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (f - g) :=
  polynomialSubring.sub_mem hf hg

theorem IsPolynomial.neg {f : PowerSeries R} (hf : IsPolynomial f) :
    IsPolynomial (-f) :=
  polynomialSubring.neg_mem hf

theorem IsPolynomial.pow {f : PowerSeries R} (hf : IsPolynomial f) (n : ℕ) :
    IsPolynomial (f ^ n) :=
  polynomialSubring.pow_mem hf n

theorem IsPolynomial.zero : IsPolynomial (0 : PowerSeries R) :=
  polynomialSubring.zero_mem

theorem IsPolynomial.one : IsPolynomial (1 : PowerSeries R) :=
  polynomialSubring.one_mem

theorem isPolynomial_iff_coeff {f : PowerSeries R} :
    IsPolynomial f ↔ ∃ n : ℕ, ∀ m ≥ n, coeff m f = 0 := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.natDegree + 1, fun _ h =>
      (Polynomial.coeff_coe ..).trans (Polynomial.coeff_eq_zero_of_natDegree_lt h)⟩
  · rintro ⟨n, h⟩
    refine ⟨trunc n f, ext fun m => ?_⟩
    rw [Polynomial.coeff_coe, coeff_trunc]
    exact ite_eq_left_iff.mpr (fun hm => (h m (le_of_not_gt hm)).symm)

theorem isPolynomial_iff_eventually {f : PowerSeries R} :
    IsPolynomial f ↔ ∀ᶠ n in Filter.atTop, coeff n f = 0 :=
  isPolynomial_iff_coeff.trans Filter.eventually_atTop.symm

theorem polynomialSubring_le {A : Subring (PowerSeries R)}
    (hC : ∀ a, C a ∈ A) (hX : X ∈ A) : polynomialSubring ≤ A := by
  intro f hf
  obtain ⟨p, rfl⟩ := mem_polynomialSubring.mp hf
  clear hf
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.coe_add]; exact A.add_mem hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X]
    exact A.mul_mem (hC _) (A.pow_mem hX _)

theorem IsPolynomial.apply {f : PowerSeries R} (hf : IsPolynomial f)
    (φ : PowerSeries R →+* PowerSeries S) (hC : ∀ a, IsPolynomial (φ (C a)))
    (hX : IsPolynomial (φ X)) :
    IsPolynomial (φ f) :=
  polynomialSubring_le (A := polynomialSubring.comap φ) hC hX hf

theorem IsPolynomial.map {f : PowerSeries R} (hf : IsPolynomial f) (φ : R →+* S) :
    IsPolynomial (map φ f) :=
  hf.apply _ (by simpa only [map_C] using (fun a => isPolynomial_C (φ a)))
    (by rw [map_X]; exact isPolynomial_X)

theorem isPolynomial_map_iff {φ : R →+* S} (hφ : Function.Injective φ) (f) :
    IsPolynomial (map φ f) ↔ IsPolynomial f := by
  simp [isPolynomial_iff_coeff, coeff_map, map_eq_zero_iff _ hφ]

theorem IsPolynomial.reparam {f x : PowerSeries R} (hf : IsPolynomial f)
    (hx : constantCoeff x = 0) (hp : IsPolynomial x) : IsPolynomial (reparam x f) :=
  hf.apply _ (by simp [isPolynomial_C]) (by rwa [reparam_X hx])

theorem IsPolynomial.translate {f : PowerSeries R} (hf : IsPolynomial f) :
    IsPolynomial (translate f) :=
  hf.apply _ (by simp [isPolynomial_C])
    (by rw [translate_X]; exact isPolynomial_X.add (isPolynomial_C _))

theorem isPolynomial_reparam_X_pow {q : ℕ} (hq : q ≠ 0) (f : PowerSeries R) :
    IsPolynomial (reparam (X ^ q) f) ↔ IsPolynomial f := by
  constructor
  · rw [isPolynomial_iff_coeff, isPolynomial_iff_coeff, reparam_X_pow hq]
    rintro ⟨n, h⟩
    refine ⟨n, fun m hm => ?_⟩
    rw [← coeff_expand_mul q hq]
    exact h _ (hm.trans (Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hq)))
  · intro h
    exact h.reparam (by simp [hq]) (isPolynomial_X.pow q)

/-! ### Polynomial degree bounds -/

/-- All coefficients above degree `d` vanish. -/
def HasDegreeLE (f : R⟦X⟧) (d : ℕ) : Prop :=
  ∀ i : ℕ, d < i → coeff i f = 0

variable {f g : R⟦X⟧} {d e : ℕ}

theorem hasDegreeLE_coe {p : Polynomial R} : HasDegreeLE (p : R⟦X⟧) d ↔ p.natDegree ≤ d := by
  simp only [HasDegreeLE, Polynomial.coeff_coe, Polynomial.natDegree_le_iff_coeff_eq_zero]

namespace HasDegreeLE

theorem isPolynomial (h : HasDegreeLE f d) : IsPolynomial f :=
  isPolynomial_iff_coeff.mpr ⟨d + 1, h⟩

theorem exists_polynomial (h : HasDegreeLE f d) : ∃ p : Polynomial R, p.natDegree ≤ d ∧ ↑p = f := by
  obtain ⟨p, rfl⟩ := h.isPolynomial
  exact ⟨p, hasDegreeLE_coe.mp h, rfl⟩

theorem mono (h : HasDegreeLE f d) (hle : d ≤ e) : HasDegreeLE f e :=
  fun i hi => h i (lt_of_le_of_lt hle hi)

theorem zero : HasDegreeLE (0 : R⟦X⟧) d :=
  fun _ _ => map_zero _

theorem add (hf : HasDegreeLE f d) (hg : HasDegreeLE g d) : HasDegreeLE (f + g) d :=
  fun i h => by rw [map_add, hf i h, hg i h, add_zero]

theorem sub (hf : HasDegreeLE f d) (hg : HasDegreeLE g d) : HasDegreeLE (f - g) d :=
  fun i h => by rw [map_sub, hf i h, hg i h, sub_zero]

theorem sum {ι : Type*} {s : Finset ι} {v : ι → R⟦X⟧}
    (h : ∀ i ∈ s, HasDegreeLE (v i) d) : HasDegreeLE (∑ i ∈ s, v i) d :=
  fun _ hi => by rw [map_sum]; exact Finset.sum_eq_zero fun i hi' => h i hi' _ hi

theorem one : HasDegreeLE (1 : R⟦X⟧) d :=
  fun _ h => by rw [coeff_one, ite_eq_right (by omega)]

theorem mul (hf : HasDegreeLE f d) (hg : HasDegreeLE g e) : HasDegreeLE (f * g) (d + e) := by
  obtain ⟨a, ha, rfl⟩ := hf.exists_polynomial
  obtain ⟨b, hb, rfl⟩ := hg.exists_polynomial
  rw [← Polynomial.coe_mul, hasDegreeLE_coe]
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add ha hb)

theorem pow (hf : HasDegreeLE f d) (n : ℕ) : HasDegreeLE (f ^ n) (d * n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih =>
      rw [pow_succ, Nat.mul_succ]
      exact ih.mul hf

theorem map (hf : HasDegreeLE f d) (φ : R →+* S) : HasDegreeLE (map φ f) d :=
  fun i h => by rw [coeff_map, hf i h, map_zero]

theorem reparam (hf : HasDegreeLE f d) (h₀ : constantCoeff g = 0) (hg : HasDegreeLE g e) :
    HasDegreeLE (reparam g f) (d * e) := by
  intro i hi
  rw [coeff_reparam h₀]
  apply Finset.sum_eq_zero
  intro j _
  rcases le_or_gt j d with h | h
  · rw [hg.pow j i, mul_zero]
    rw [Nat.mul_comm e j]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h) hi
  · rw [hf j h, zero_mul]

theorem C (a : R) : HasDegreeLE (C a) d :=
  fun i h => by rw [coeff_C, ite_eq_right (by omega)]

theorem X : HasDegreeLE (X : R⟦X⟧) 1 :=
  fun i h => by rw [coeff_X, ite_eq_right (by omega)]

end HasDegreeLE

theorem IsPolynomial.exists_hasDegreeLE (hf : IsPolynomial f) : ∃ d, HasDegreeLE f d := by
  obtain ⟨p, rfl⟩ := hf
  exact ⟨_, hasDegreeLE_coe.mpr le_rfl⟩

theorem exists_hasDegreeLE {ι : Type*} [Finite ι] {v : ι → R⟦X⟧} (h : ∀ i, IsPolynomial (v i)) :
    ∃ d, ∀ i, HasDegreeLE (v i) d := by
  cases nonempty_fintype ι
  choose d hd using fun i => (h i).exists_hasDegreeLE
  exact ⟨Finset.univ.sup d, fun i => (hd i).mono (Finset.le_sup (Finset.mem_univ i))⟩

end OAI.RingTheory.PowerSeries
end
-- <<< OAI.RingTheory.PowerSeries.Polynomial

-- >>> OAI.Analysis.Nonarchimedean.BoundedSeries.Substitution
section
/-!
# Substitution in bounded power series

A series in the unit ball with zero constant term defines a contractive
substitution. If its linear coefficient has a contractive inverse, the formal
composition inverse is bounded as well. Translation by a second variable gives
a homomorphism to iterated bounded series.
-/

section

noncomputable section

open OAI.RingTheory
namespace OAI.Analysis.Nonarchimedean.BoundedSeries

variable {R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

/-! ### Properties of substitution -/

theorem coeff_X_pow (i j : ℕ) :
    coeff i ((X : BoundedSeries R)^j) = if i = j then 1 else 0 := by
  rw [← coeff_toPowerSeries, map_pow, toPowerSeries_X, PowerSeries.coeff_X_pow]

theorem coeff_succ_X_mul (n : ℕ) (f : BoundedSeries R) :
    coeff (n+1) (X * f) = coeff n f := by
  rw [← coeff_toPowerSeries, map_mul, toPowerSeries_X, PowerSeries.coeff_succ_X_mul]; rfl

/-- Remove the constant term and divide by the formal variable. -/
def tail (f : BoundedSeries R) : BoundedSeries R :=
  ofCoeff (fun n => coeff (n+1) f) ⟨_, fun _ => norm_coeff_le ..⟩

@[simp] theorem coeff_tail (f : BoundedSeries R) (n) : coeff n (tail f) = coeff (n+1) f :=
  coeff_ofCoeff ..

theorem tail_norm_le (f : BoundedSeries R) : ‖tail f‖ ≤ ‖f‖ :=
  norm_le_iff.mpr (by simp only [coeff_tail]; exact fun _ => norm_coeff_le ..)

theorem eq_X_mul_tail_add_C (f : BoundedSeries R) :
    f = X * tail f + C (constantCoeff f) := by
  apply toPowerSeries_injective
  simpa [tail] using PowerSeries.eq_X_mul_shift_add_const (toPowerSeries f)

/-! ### Uniqueness -/

theorem adicallySeparated {x : BoundedSeries R} (h : PowerSeries.AdicallySeparated (constantCoeff x)) :
    PowerSeries.AdicallySeparated x := by
  intro z hz
  apply toPowerSeries_injective
  rw [map_zero]
  apply PowerSeries.adicallySeparated_powerSeries (x := toPowerSeries x) h
  exact fun n => by simpa using map_dvd toPowerSeries (hz n)

theorem adicallySeparated_of_constantCoeff {x : BoundedSeries R} (h : constantCoeff x = 0) :
    PowerSeries.AdicallySeparated x :=
  adicallySeparated (h.symm ▸ PowerSeries.adicallySeparated_zero)

theorem ringHom_ext_adicallySeparated {A : Type*} [CommRing A] {f g : BoundedSeries R →+* A}
    (h : PowerSeries.AdicallySeparated (f X))
    (hc : ∀ a, f (C a) = g (C a)) (hx : f X = g X) :
    f = g :=
  PowerSeries.hom_ext_of_adic_expansion _ _ (fun z => ⟨_, _, eq_X_mul_tail_add_C z⟩) h hc hx

theorem ringHom_ext_of_constantCoeff {f g : BoundedSeries R →+* BoundedSeries S}
    (h : constantCoeff (f X) = 0)
    (hc : ∀ a, f (C a) = g (C a)) (hx : f X = g X) :
    f = g :=
  ringHom_ext_adicallySeparated (adicallySeparated_of_constantCoeff h) hc hx

theorem ringHom_ext_of_constantCoeff₂ {f g : BoundedSeries R →+* BoundedSeries (BoundedSeries S)}
    (h : constantCoeff (constantCoeff (f X)) = 0)
    (hc : ∀ a, f (C a) = g (C a)) (hx : f X = g X) :
    f = g :=
  ringHom_ext_adicallySeparated (adicallySeparated (adicallySeparated_of_constantCoeff h)) hc hx

theorem hom_ext_of_constantCoeff {f g :ContractiveHom (BoundedSeries R) (BoundedSeries S)}
    (h : constantCoeff (f X) = 0)
    (hc : ∀ a, f (C a) = g (C a)) (hx : f X = g X) :
    f = g := by
  have : f.toRingHom = g.toRingHom := ringHom_ext_of_constantCoeff h hc hx
  apply ContractiveHom.ext; intro x; change f.toRingHom x = g.toRingHom x; rw [this]

theorem hom_ext_of_constantCoeff₂ {f g :ContractiveHom (BoundedSeries R) (BoundedSeries (BoundedSeries S))}
    (h : constantCoeff (constantCoeff (f X)) = 0)
    (hc : ∀ a, f (C a) = g (C a)) (hx : f X = g X) :
    f = g := by
  have : f.toRingHom = g.toRingHom := ringHom_ext_of_constantCoeff₂ h hc hx
  apply ContractiveHom.ext; intro x; change f.toRingHom x = g.toRingHom x; rw [this]

/-! ### Reparametrization -/

omit [IsUltrametricDist S] in
private theorem norm_mul_pow_le {y : S} (hy : ‖y‖ ≤ 1) (a : S) (i : ℕ) :
    ‖a*y^i‖ ≤ ‖a‖ := by
  induction i with
  | zero => simp
  | succ _ ih =>
    rw [pow_succ, ← mul_assoc]
    exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans ih)

open Classical in
/-- Substitute x (with zero constant term and norm at most 1),
mapping coefficients by φ. On invalid input uses zero as the new variable. -/
def reparam₂ (φ :ContractiveHom R (BoundedSeries S)) (x : BoundedSeries S) :
ContractiveHom (BoundedSeries R) (BoundedSeries S) :=
  if hx : constantCoeff x = 0 ∧ ‖x‖ ≤ 1 then
    mkHom ((PowerSeries.reparam₂ (toPowerSeries.comp φ.toRingHom)
      (toPowerSeries x)).comp toPowerSeries) (by
      intro f n
      rw [RingHom.comp_apply, PowerSeries.coeff_reparam₂ _ (show
        PowerSeries.constantCoeff (toPowerSeries x) = 0 from hx.1)]
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      intro i _
      rw [coeff_toPowerSeries, RingHom.comp_apply, ← map_pow, ← map_mul, coeff_toPowerSeries]
      exact (norm_coeff_le ..).trans ((norm_mul_pow_le hx.2 _ i).trans
        ((φ.norm_le _).trans (norm_coeff_le ..))))
  else φ.comp constantCoeff

@[simp] theorem reparam₂_C (φ :ContractiveHom R (BoundedSeries S)) (x) (a) :
    reparam₂ φ x (C a) = φ a := by
  apply toPowerSeries_injective
  unfold reparam₂
  split <;> simp

theorem toPowerSeries_reparam₂ (φ :ContractiveHom R (BoundedSeries S)) {x}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (f) :
    toPowerSeries (reparam₂ φ x f) =
      PowerSeries.reparam₂ (toPowerSeries.comp φ.toRingHom) (toPowerSeries x) (toPowerSeries f) := by
  rw [reparam₂, dite_eq_left ⟨hx,hx'⟩]; rfl

theorem reparam₂_X (φ :ContractiveHom R (BoundedSeries S)) {x}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) :
    reparam₂ φ x X = x := by
  apply toPowerSeries_injective
  rw [toPowerSeries_reparam₂ φ hx hx', toPowerSeries_X, PowerSeries.reparam₂_X]
  exact hx

theorem coeff_reparam₂ (φ :ContractiveHom R (BoundedSeries S)) {x}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (f) (n) :
    coeff n (reparam₂ φ x f) =
      ∑ i ∈ Finset.range (n+1), coeff n (φ (coeff i f) * x^i) := by
  rw [← coeff_toPowerSeries, toPowerSeries_reparam₂ φ hx hx', PowerSeries.coeff_reparam₂]
  · simp only [RingHom.comp_apply, ← map_pow toPowerSeries, ← map_mul toPowerSeries,
      coeff_toPowerSeries]
    rfl
  · exact hx

@[simp] theorem constantCoeff_reparam₂ (φ :ContractiveHom R (BoundedSeries S)) (x) (f) :
    constantCoeff (reparam₂ φ x f) = constantCoeff (φ (constantCoeff f)) := by
  rw [← constantCoeff_toPowerSeries]
  unfold reparam₂
  split <;> simp

/-- Substitute `x` for the variable, using zero if `x` is inadmissible. -/
def reparam (x : BoundedSeries R) :ContractiveHom (BoundedSeries R) (BoundedSeries R) :=
  reparam₂ C x

@[simp] theorem reparam_C (x : BoundedSeries R) (a) : reparam x (C a) = C a :=
  reparam₂_C ..

theorem reparam_X {x : BoundedSeries R} (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) :
    reparam x X = x :=
  reparam₂_X _ hx hx'

@[simp] theorem constantCoeff_reparam (x f : BoundedSeries R) :
    constantCoeff (reparam x f) = constantCoeff f := by simp [reparam]

theorem toPowerSeries_reparam {x : BoundedSeries R}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (f) :
    toPowerSeries (reparam x f) = PowerSeries.reparam (toPowerSeries x) (toPowerSeries f) :=
  toPowerSeries_reparam₂ C hx hx' f

theorem coeff_reparam {x : BoundedSeries R}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (f) (n) :
    coeff n (reparam x f) =
      ∑ i ∈ Finset.range (n+1), coeff i f * coeff n (x^i) := by
  simp [reparam, coeff_reparam₂ _ hx hx']

@[simp] theorem reparam_id [NormOneLeOne R] :
    reparam (X : BoundedSeries R) = ContractiveHom.id _ := by
  apply hom_ext_of_constantCoeff <;> simp [reparam_X, norm_X_le]

theorem map_reparam (φ :ContractiveHom R S) {x}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (f) :
    map φ (reparam x f) = reparam (map φ x) (map φ f) := by
  have hmx : constantCoeff (map φ x) = 0 := by simp [hx]
  have : (map φ).comp (reparam x) = (reparam (map φ x)).comp (map φ) := by
    apply hom_ext_of_constantCoeff <;>
      simp [reparam_X hx hx', reparam_X hmx (((map φ).norm_le _).trans hx'), hx]
  exact DFunLike.congr_fun this f

theorem reparam_reparam (x : BoundedSeries R) {y}
    (hy : constantCoeff y = 0) (hy' : ‖y‖ ≤ 1) (f) :
    reparam x (reparam y f) = reparam (reparam x y) f := by
  have h : constantCoeff (reparam x y) = 0 := by simp [hy]
  have : (reparam x).comp (reparam y) = reparam (reparam x y) := by
    apply hom_ext_of_constantCoeff <;>
      simp [reparam_X hy hy', reparam_X h (((reparam x).norm_le _).trans hy'), hy]
  exact DFunLike.congr_fun this f

theorem toPowerSeries_reparam_X_pow [NormOneLeOne R] {q : ℕ} (hq : q ≠ 0) (f : BoundedSeries R) :
    toPowerSeries (reparam (X^q) f) = PowerSeries.expand q hq (toPowerSeries f) := by
  rw [toPowerSeries_reparam, map_pow, toPowerSeries_X, PowerSeries.reparam_X_pow hq]
  · simp [hq]
  · exact (norm_pow_le' _ (Nat.pos_of_ne_zero hq)).trans
      (pow_le_one₀ (norm_nonneg _) norm_X_le)

theorem coeff_reparam_X_pow [NormOneLeOne R] {q : ℕ} (hq : q ≠ 0) (f : BoundedSeries R) (m : ℕ) :
    coeff m (reparam (X^q) f) = if q ∣ m then coeff (m/q) f else 0 := by
  rw [← coeff_toPowerSeries, toPowerSeries_reparam_X_pow hq, PowerSeries.coeff_expand,
    coeff_toPowerSeries]

theorem norm_reparam_X_pow [NormOneLeOne R] {q : ℕ} (hq : q ≠ 0) (f : BoundedSeries R) :
    ‖reparam (X^q) f‖ = ‖f‖ := by
  refine le_antisymm ((reparam _).norm_le _) (norm_le_iff.mpr fun n => ?_)
  simpa [coeff_reparam_X_pow hq, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq)] using
    norm_coeff_le (reparam (X^q) f) (q*n)

/-! ### Invertible substitutions -/

structure IsReversible (x : BoundedSeries R) : Prop where
  constantCoeff_eq : constantCoeff x = 0
  norm_le : ‖x‖ ≤ 1
  linear : ∃ y : R, ‖y‖ ≤ 1 ∧ coeff 1 x * y = 1

theorem isReversible_of_norm {K : Type*} [NormedField K] [IsUltrametricDist K] {x : BoundedSeries K}
    (hx : constantCoeff x = 0) (hx' : ‖x‖ ≤ 1) (hu : ‖coeff 1 x‖ = 1) : IsReversible x :=
  ⟨hx, hx', (coeff 1 x)⁻¹, by simp [hu],
    mul_inv_cancel₀ (norm_pos_iff.mp (hu.symm ▸ one_pos))⟩

theorem IsReversible.isUnit {x : BoundedSeries R} (h : IsReversible x) : IsUnit (coeff 1 x) := by
  obtain ⟨y,_,hy⟩ := h.linear
  exact .of_mul_eq_one y hy

theorem IsReversible.map {x : BoundedSeries R} (h : IsReversible x) (φ :ContractiveHom R S) :
    IsReversible (map φ x) := by
  obtain ⟨y,hy,hxy⟩ := h.linear
  exact ⟨by simp [h.constantCoeff_eq], ((BoundedSeries.map φ).norm_le _).trans h.norm_le, φ y,
    (φ.norm_le _).trans hy, by simp [← map_mul, hxy]⟩

section
variable [NormOneLeOne R]

open Classical in
/-- Compositional inverse (when the linear coefficient is an invertible ball element). -/
def compInverse (x : BoundedSeries R) : BoundedSeries R :=
  if h : IsReversible x then
    (ballEquiv.symm (PowerSeries.compInverse (ballEquiv ⟨x,h.norm_le⟩))).val
  else 0

theorem norm_compInverse_le (x : BoundedSeries R) : ‖compInverse x‖ ≤ 1 := by
  unfold compInverse
  split
  · exact UnitBall.norm_le _
  simp

@[simp] theorem constantCoeff_compInverse (x : BoundedSeries R) :
    constantCoeff (compInverse x) = 0 := by
  rw [← constantCoeff_toPowerSeries]
  unfold compInverse
  split <;> simp

variable {x : BoundedSeries R} (h : IsReversible x)
include h

theorem toPowerSeries_compInverse : toPowerSeries (compInverse x) = PowerSeries.compInverse
    (toPowerSeries x) := by
  rw [compInverse, dite_eq_left h, toPowerSeries_ballEquiv_symm, PowerSeries.map_compInverse]
  · rfl
  · exact UnitBall.ext h.constantCoeff_eq
  · obtain ⟨y,hy,hxy⟩ := h.linear
    exact IsUnit.of_mul_eq_one ⟨y,hy⟩ (UnitBall.ext hxy)

theorem reparam_compInverse_left : reparam x (compInverse x) = X := by
  apply toPowerSeries_injective
  rw [toPowerSeries_reparam h.constantCoeff_eq h.norm_le, toPowerSeries_compInverse h]
  exact PowerSeries.reparam_compInverse_left (x := toPowerSeries x) h.constantCoeff_eq h.isUnit

theorem reparam_compInverse_right : reparam (compInverse x) x = X := by
  apply toPowerSeries_injective
  rw [toPowerSeries_reparam (constantCoeff_compInverse _) (norm_compInverse_le _),
    toPowerSeries_compInverse h]
  exact PowerSeries.reparam_compInverse_right (x := toPowerSeries x) h.constantCoeff_eq h.isUnit

theorem reparam_compInverse_leftInverse :
    Function.LeftInverse (reparam (compInverse x)) (reparam x) := by
  intro f
  rw [reparam_reparam _ h.constantCoeff_eq h.norm_le, reparam_compInverse_right h, reparam_id]
  rfl

theorem reparam_compInverse_rightInverse :
    Function.RightInverse (reparam (compInverse x)) (reparam x) := by
  intro f
  rw [reparam_reparam _ (constantCoeff_compInverse _) (norm_compInverse_le _),
    reparam_compInverse_left h, reparam_id]
  rfl

theorem norm_reparam (f) : ‖reparam x f‖ = ‖f‖ := by
  apply le_antisymm ((reparam _).norm_le _)
  simpa only [reparam_compInverse_leftInverse h f] using (reparam (compInverse x)).norm_le (reparam x f)

theorem map_compInverse [NormOneLeOne S] (φ :ContractiveHom R S) :
    map φ (compInverse x) = compInverse (map φ x) := by
  apply (reparam_compInverse_leftInverse (h.map φ)).injective
  rw [← map_reparam φ h.constantCoeff_eq h.norm_le, reparam_compInverse_left h,
    reparam_compInverse_left (h.map φ), map_X]

end

/-! ### Translation -/

/-- Forget the norm bounds on both variables of an iterated series. -/
def toPowerSeries₂ :
    BoundedSeries (BoundedSeries R) →+* PowerSeries (PowerSeries R) :=
  (PowerSeries.map toPowerSeries).comp toPowerSeries

@[simp] theorem coeff_toPowerSeries₂ (i) (f : BoundedSeries (BoundedSeries R)) :
    PowerSeries.coeff i (toPowerSeries₂ f) = toPowerSeries (coeff i f) := rfl

theorem toPowerSeries₂_injective :
    Function.Injective (toPowerSeries₂ (R := R)) := by
  intro x y h
  exact ext fun i => toPowerSeries_injective
    (show PowerSeries.coeff i (toPowerSeries₂ x) = _ from congrArg _ h)

@[simp] theorem toPowerSeries₂_C (a : BoundedSeries R) :
    toPowerSeries₂ (C a) = PowerSeries.C (toPowerSeries a) := by simp [toPowerSeries₂]

@[simp] theorem toPowerSeries₂_X :
    toPowerSeries₂ (R := R) X = PowerSeries.X := by simp [toPowerSeries₂]

theorem lift_translate :
    ∃ φ :ContractiveHom (BoundedSeries R) (BoundedSeries (BoundedSeries R)), ∀ f,
      toPowerSeries₂ (φ f) = PowerSeries.translate (toPowerSeries f) := by
  have (f : BoundedSeries R) :
      ∃ g, toPowerSeries₂ g = PowerSeries.translate (toPowerSeries f) ∧ ‖g‖ ≤ ‖f‖ := by
    let s i := PowerSeries.coeff i (PowerSeries.translate (toPowerSeries f))
    have hs i j : ‖PowerSeries.coeff j (s i)‖ ≤ ‖f‖ := by
      rw [PowerSeries.coeff_coeff_translate, ← nsmul_eq_mul, coeff_toPowerSeries]
      exact (IsUltrametricDist.norm_nsmul_le ..).trans (norm_coeff_le ..)
    let a i := ofPowerSeries (s i) ⟨_, hs i⟩
    have ha i : ‖a i‖ ≤ ‖f‖ := norm_le_iff.mpr (hs i)
    refine ⟨ofCoeff a ⟨_,ha⟩, PowerSeries.ext fun i => ?_, norm_le_iff.mpr fun i => ?_⟩
    · rw [coeff_toPowerSeries₂, coeff_ofCoeff]; rfl
    · rw [coeff_ofCoeff]; exact ha i
  choose g hg hn using this
  refine ⟨{ toFun := g
            norm_le' := hn
            map_one' := ?_
            map_zero' := ?_
            map_add' := fun _ _ => ?_
            map_mul' := fun _ _ => ?_ }, hg⟩
  all_goals apply toPowerSeries₂_injective; simp [hg]

/-- Send `f(X)` to `f(X + Y)` as an iterated series. -/
def translate :ContractiveHom (BoundedSeries R) (BoundedSeries (BoundedSeries R)) :=
  lift_translate.choose

@[simp] theorem toPowerSeries₂_translate (f : BoundedSeries R) :
    toPowerSeries₂ (translate f) = PowerSeries.translate (toPowerSeries f) :=
  lift_translate.choose_spec f

theorem coeff_coeff_translate (f : BoundedSeries R) (i j : ℕ) :
    coeff j (coeff i (translate f)) = (i+j).choose i * coeff (i+j) f := by
  rw [← coeff_toPowerSeries, ← coeff_toPowerSeries₂, toPowerSeries₂_translate,
    PowerSeries.coeff_coeff_translate, coeff_toPowerSeries]

@[simp] theorem translate_C (a : R) : translate (C a) = C (C a) := by
  apply toPowerSeries₂_injective; simp

@[simp] theorem translate_X : translate (X : BoundedSeries R) = X + C X := by
  apply toPowerSeries₂_injective; simp

@[simp] theorem constantCoeff_translate (f : BoundedSeries R) :
    constantCoeff (translate f) = f := by
  have : constantCoeff.comp translate = ContractiveHom.id (BoundedSeries R) := by
    apply hom_ext_of_constantCoeff <;> simp
  exact DFunLike.congr_fun this f

@[simp] theorem map_constantCoeff_translate (f : BoundedSeries R) :
    map constantCoeff (translate f) = f := by
  have : (map constantCoeff).comp translate = ContractiveHom.id (BoundedSeries R) := by
    apply hom_ext_of_constantCoeff <;> simp
  exact DFunLike.congr_fun this f

theorem map_translate (φ :ContractiveHom R S) (f : BoundedSeries R) :
    map (map φ) (translate f) = translate (map φ f) := by
  have : (map (map φ)).comp translate = translate.comp (map φ) := by
    apply hom_ext_of_constantCoeff₂ <;> simp
  exact DFunLike.congr_fun this f

@[simp] theorem norm_translate (f : BoundedSeries R) : ‖translate f‖ = ‖f‖ :=
  le_antisymm (translate.norm_le _) (by simpa using constantCoeff.norm_le (translate f))

end OAI.Analysis.Nonarchimedean.BoundedSeries
end
-- <<< OAI.Analysis.Nonarchimedean.BoundedSeries.Substitution


-- >>> OAI.Analysis.Nonarchimedean.BoundedSeries.Extension
section
/-!
# Extending coefficient maps that take values in series

A contractive homomorphism from the coefficient ring to bounded series extends
uniquely while fixing the variable. Extension preserves distances between maps.
If the constant term of the original map is the identity, its extension is an
isometric automorphism. We construct the inverse recursively by stripping off
successive coefficients.
-/

section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.BoundedSeries

variable {R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

open OAI.RingTheory
open Filter
open scoped Topology

/-! ### Extension and distance -/

/-- Extend a map on coefficients to bounded power series, fixing `X`. -/
def extend [NormOneLeOne S] (φ :ContractiveHom R (BoundedSeries S)) :
ContractiveHom (BoundedSeries R) (BoundedSeries S) :=
  reparam₂ φ X

section

variable [NormOneLeOne S] (φ ψ :ContractiveHom R (BoundedSeries S))

@[simp] theorem extend_C (a) : extend φ (C a) = φ a := reparam₂_C ..

@[simp] theorem extend_X : extend φ X = X :=
  reparam₂_X φ constantCoeff_X norm_X_le

@[simp] theorem constantCoeff_extend (f) :
    constantCoeff (extend φ f) = constantCoeff (φ (constantCoeff f)) :=
  constantCoeff_reparam₂ ..

@[simp] theorem extend_comp_C : (extend φ).comp C = φ :=
  ContractiveHom.ext (extend_C φ)

theorem extend_comp_C_of_X (F :ContractiveHom (BoundedSeries R) (BoundedSeries S)) (h : F X = X) :
    extend (F.comp C) = F := by
  apply hom_ext_of_constantCoeff <;> simp [h]

theorem coeff_extend (f) (n) :
    coeff n (extend φ f) =
      ∑ i ∈ Finset.range (n+1), coeff n (φ (coeff i f) * X^i) :=
  coeff_reparam₂ _ constantCoeff_X norm_X_le f n

theorem norm_X_pow_le (n : ℕ) : ‖(X : BoundedSeries S)^n‖ ≤ 1 := by
  cases n with
  | zero => rw [pow_zero]; exact norm_one_le
  | succ n =>
    exact (norm_pow_le' _ (Nat.succ_pos n)).trans (pow_le_one₀ (norm_nonneg _) norm_X_le)

@[simp] theorem dist_extend : dist (extend φ) (extend ψ) = dist φ ψ := by
  apply le_antisymm
  · refine (ContractiveHom.dist_le_iff dist_nonneg).mpr fun f => norm_le_iff.mpr fun n => ?_
    rw [map_sub, coeff_extend, coeff_extend, ← Finset.sum_sub_distrib]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i _
    rw [← map_sub, ← sub_mul]
    refine (norm_coeff_le ..).trans ((norm_mul_le ..).trans ?_)
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_X_pow_le i)).trans
      ((φ.norm_sub_le ψ _).trans (mul_le_mul_of_nonneg_left (norm_coeff_le ..) dist_nonneg))
  · simpa using ContractiveHom.dist_precomp_le C (extend φ) (extend ψ)

theorem dist_eq_comp_C {F G :ContractiveHom (BoundedSeries R) (BoundedSeries S)}
    (hf : F X = X) (hg : G X = X) :
    dist F G = dist (F.comp C) (G.comp C) := by
  rw [← dist_extend (F.comp C), extend_comp_C_of_X _ hf, extend_comp_C_of_X _ hg]

end

@[simp] theorem extend_id [NormOneLeOne R] :
    extend C = ContractiveHom.id (BoundedSeries R) := by
  apply hom_ext_of_constantCoeff <;> simp

/-! ### Inverting based endomorphisms -/

section Inverse

variable (φ :ContractiveHom R (BoundedSeries R))

private def step (f : BoundedSeries R) : BoundedSeries R :=
  tail (f - φ (constantCoeff f))

private theorem norm_iter_step (n) (f) : ‖(step φ)^[n] f‖ ≤ ‖f‖ := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine (ih (step φ f)).trans ((tail_norm_le _).trans ?_)
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le le_rfl (by rw [norm_neg]; exact (φ.norm_le _).trans (constantCoeff.norm_le _)))

private def solve (f : BoundedSeries R) : BoundedSeries R :=
  ofCoeff (fun n => constantCoeff ((step φ)^[n] f))
    ⟨_, fun n => (constantCoeff.norm_le _).trans (norm_iter_step φ n f)⟩

private theorem coeff_solve (f) (n) :
    coeff n (solve φ f) = constantCoeff ((step φ)^[n] f) :=
  coeff_ofCoeff ..

private theorem norm_solve_le (f) : ‖solve φ f‖ ≤ ‖f‖ := by
  refine norm_le_iff.mpr fun n => ?_
  rw [coeff_solve]
  exact (constantCoeff.norm_le _).trans (norm_iter_step φ n f)

private theorem constantCoeff_solve (f) : constantCoeff (solve φ f) = constantCoeff f := by
  rw [← coeff_zero_eq, coeff_solve]; rfl

private theorem tail_solve (f) : tail (solve φ f) = solve φ (step φ f) :=
  ext (by simp [coeff_solve, Function.iterate_succ_apply])

variable [NormOneLeOne R] (h : ∀ a, constantCoeff (φ a) = a)
include h

private theorem step_extend (f) :
    step φ (extend φ f) = extend φ (tail f) := by
  rw [step, constantCoeff_extend, h]
  have : extend φ f - φ (constantCoeff f) = X * extend φ (tail f) := by
    nth_rw 1 [eq_X_mul_tail_add_C f]
    rw [map_add, map_mul, extend_C, extend_X, add_sub_cancel_right]
  rw [this]
  exact ext (by simp [coeff_succ_X_mul])

private theorem solve_extend (f) : solve φ (extend φ f) = f := by
  apply ext
  intro n
  induction n generalizing f with
  | zero => simp [coeff_zero_eq, constantCoeff_solve, h]
  | succ n ih =>
    rw [← coeff_tail, tail_solve, step_extend φ h, ih, coeff_tail]

private theorem extend_solve (f) : extend φ (solve φ f) = f := by
  apply ext
  intro n
  induction n generalizing f with
  | zero => simp [coeff_zero_eq, constantCoeff_solve, h]
  | succ n ih =>
    rw [eq_X_mul_tail_add_C (solve φ f), tail_solve, constantCoeff_solve,
      map_add, map_mul, extend_X, extend_C,
      map_add, coeff_succ_X_mul, ih, step, coeff_tail, map_sub, sub_add_cancel]

theorem bijective_extend : Function.Bijective (extend φ) :=
  ⟨Function.LeftInverse.injective (solve_extend φ h),
    Function.RightInverse.surjective (extend_solve φ h)⟩

theorem norm_extend (f) : ‖extend φ f‖ = ‖f‖ := by
  apply le_antisymm ((extend φ).norm_le _)
  simpa only [solve_extend φ h] using norm_solve_le φ (extend φ f)

theorem isometry_extend : Isometry (extend φ) :=
  (AddMonoidHomClass.isometry_iff_norm _).mpr (norm_extend φ h)

/-- A based map extends to an isometric automorphism. -/
def extendEquiv (h : ∀ a, constantCoeff (φ a) = a) :IsometricRingEquiv (BoundedSeries R) (BoundedSeries R) :=
  .ofBijective (extend φ) (bijective_extend φ h) (isometry_extend φ h)

@[simp] theorem extendEquiv_apply (f) : extendEquiv φ h f = extend φ f := rfl

@[simp] theorem extendEquiv_hom : (extendEquiv φ h).hom = extend φ := rfl

end Inverse

theorem exists_inverse_of_based [NormOneLeOne R] (F :ContractiveHom (BoundedSeries R) (BoundedSeries R))
    (h : ∀ a, constantCoeff (F (C a)) = a) (hx : F X = X) :
    ∃ G :ContractiveHom (BoundedSeries R) (BoundedSeries R), Function.LeftInverse G F ∧ Function.RightInverse G F := by
  let e := extendEquiv (F.comp C) h
  have he : e.hom = F := extend_comp_C_of_X F hx
  use e.symm.hom
  rw [← he]
  exact ⟨e.symm_apply_apply, e.apply_symm_apply⟩

end OAI.Analysis.Nonarchimedean.BoundedSeries
end
-- <<< OAI.Analysis.Nonarchimedean.BoundedSeries.Extension

