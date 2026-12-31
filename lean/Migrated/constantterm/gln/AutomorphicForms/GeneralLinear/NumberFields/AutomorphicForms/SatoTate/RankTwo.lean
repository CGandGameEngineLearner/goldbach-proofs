-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.CompactGroupLaw
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.IrreducibleCovers

open NumberField Filter Matrix ComplexConjugate MeasureTheory
open ModelCorollaries.Statement (HasMean Rep Corresponds mat mat_inv mat_apply)
open FiniteCoverTheory.Statement (satake HasExponents)
open GaussianFoundations.Statement (Hecke)
open Automorphic (IsChar)
open SteinbergRankThree.Full.Input (Mean)

noncomputable section
namespace GeneralLinearForms.Link.ST

variable {K : Type} [Field K] [NumberField K] {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow}
  {N : GaussianFoundations.Integers.Cover Θ Z} (Λ : LanglandsGroupTheory.Labels N K) (ι : QuaternionForms.WeilReal →ₜ* Z)

namespace RankTwo

theorem scalar_iff {U : unitaryGroup (Fin 2) ℂ} {p q z : ℂ} (e : U.1.trace = FiniteCoverTheory.Forms.unitaryExpCharacter p z + FiniteCoverTheory.Forms.unitaryExpCharacter q z) :
    Scalar U.1 ↔ FiniteCoverTheory.Forms.unitaryExpCharacter p z = FiniteCoverTheory.Forms.unitaryExpCharacter q z := by
  have one (p : ℂ) : FiniteCoverTheory.Forms.unitaryExpCharacter p z * conj (FiniteCoverTheory.Forms.unitaryExpCharacter p z) = 1 := by
    rw [FiniteCoverTheory.Forms.unitaryExpCharacter, ← Complex.exp_conj, ← Complex.exp_add]; simp
  rw [scalar_iff_traceNormSq_eq, traceNormSq, e, map_add]
  constructor
  · intro k
    have : (FiniteCoverTheory.Forms.unitaryExpCharacter p z - FiniteCoverTheory.Forms.unitaryExpCharacter q z) * conj (FiniteCoverTheory.Forms.unitaryExpCharacter p z - FiniteCoverTheory.Forms.unitaryExpCharacter q z) = 0 := by
      rw [map_sub]; push_cast at k; linear_combination 2 * one p + 2 * one q - k
    rw [Complex.mul_conj'] at this
    exact sub_eq_zero.1 (by simpa using this)
  · intro k
    rw [k]; push_cast; linear_combination 4 * one q

variable {Λ}

theorem isTwist (two : St_two Λ) {ρ σ : Rep Λ.group 2} {α β} (k : Corresponds Λ ρ α) (l : Corresponds Λ σ β) {η} (t : TwistBy ρ σ η) :
    ∃ ψ : Hecke K, IsTwist α β ψ ∧ ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → η u = ψ.χ v.asIdeal := by
  obtain ⟨ψ, e⟩ := two.1 η t.1
  refine ⟨ψ, ?_, e⟩
  filter_upwards [k, l, e] with v ⟨⟨u, fr⟩, k⟩ l e
  rw [← k u fr, ← l.2 u fr, ← e u fr, t.2]

theorem no_twist (two : St_two Λ) {ρ : Rep Λ.group 2} {α} (k : Corresponds Λ ρ α) (n : ¬SelfTwist α) (η) (t : TwistBy ρ ρ η) : η = 1 := by
  obtain ⟨ψ, tw, e⟩ := isTwist two k k t
  have one : ∀ᶠ v : NumberFieldPrime K in cofinite, ψ.χ v.asIdeal = 1 := by
    by_contra f
    exact n ⟨ψ, not_eventually.1 f, tw⟩
  exact funext (ModelCorollaries.Statement.chebotarev t.1 Automorphic.isChar_one ((e.and one).mono fun v e u fr => (e.1 u fr).trans e.2))

end RankTwo

theorem delta_nonScalar (h : LanglandsGroupTheory.Equipped L) (a : LanglandsGroupTheory.IsAbsolute N)
    (i : FiniteCoverTheory.IsInfinite N ι) {f : RankTwoForms.Statement.Eigenform K}
    (s t : (K →+* ℂ) → ℂ) (exps : ∀ τ, HasExponents f.φ τ (s τ) (t τ))
    {ρ : Rep Λ.group 2} (k : Corresponds Λ ρ (satake f)) (ne : s ≠ t) :
    ∃ g z, ¬Scalar (ρ (FiniteCoverTheory.Forms.atCoset Λ ι g (FiniteCoverTheory.Forms.unitExp z))).1 := by
  obtain ⟨label, e⟩ := FiniteCoverTheory.Forms.parameters Λ i fun χ => ((FiniteCoverTheory.Join.represents_character h Θ χ).absolute a).2 Λ
  replace e := e f s t exps ρ (k.mono fun _ => And.right)
  by_contra! scalar
  have w (g : Z) (z : ℂ) := (RankTwo.scalar_iff (e g z)).1 (scalar g z)
  apply ne
  funext τ
  obtain ⟨c, rfl⟩ := label.surjective τ
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  have := FiniteCoverTheory.Forms.eq_of_waves (ν := {-s (label g)}) (ν' := {-t (label g)}) fun z => by simpa [FiniteCoverTheory.Forms.waves] using w g z
  simpa using this

end GeneralLinearForms.Link.ST
