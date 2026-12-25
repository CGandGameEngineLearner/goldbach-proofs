import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ShaAvJetsComplete.M01JetCore
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.NumberTheory.NumberField.ProductFormula

/-!
Extension of archimedean and p-adic embeddings and cardinality of Cp.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/RankCircuits/EC/Extend.lean
-/

noncomputable section
namespace Conjectures.Bsd.ShaAvJetsComplete
open Conjectures.Bsd.ShaAvCoarseV1
open NumberField Module Filter Real Polynomial
open scoped BigOperators

namespace Ext

open Cardinal

private lemma dense_le {X Y : Type} [MetricSpace Y] {f : X → Y}
    (hf : DenseRange f) (h : #X ≤ 𝔠) : #Y ≤ 𝔠 := by
  choose s hs using show ∀ y, ∃ s : ℕ → X, Tendsto (f ∘ s) atTop (nhds y) from by
    intro y
    obtain ⟨t, tin, ht⟩ := mem_closure_iff_seq_limit.mp (hf y)
    choose s hs using tin
    exact ⟨s, by rwa [show f ∘ s = t from funext hs]⟩
  have hi : Function.Injective s :=
    fun y z e => tendsto_nhds_unique (hs y) (e.symm ▸ hs z)
  refine (mk_le_of_injective hi).trans ?_
  rw [mk_arrow, lift_id, lift_id, mk_nat]
  exact (power_le_power_right h).trans continuum_power_aleph0.le

lemma mk_Cp (p : Nat.Primes) : #(Cp p) = 𝔠 := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  refine le_antisymm (dense_le (X := PadicAlgCl p.val)
    UniformSpace.Completion.denseRange_coe ?_)
    (continuum_le_cardinal_of_nontriviallyNormedField _)
  exact (Algebra.IsAlgebraic.cardinalMk_le_max (Padic p.val) _).trans (max_le
    (dense_le (Padic.denseRange_ratCast p.val)
      (mk_le_aleph0.trans aleph0_lt_continuum.le)) aleph0_lt_continuum.le)

lemma extend_pair_inj {K L M : Type} [CommRing K] [Nontrivial K] [Countable K]
    [Field L] [IsAlgClosed L] [Field M] [IsAlgClosed M]
    (i : K →+* L) (j : K →+* M)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hL : #L = 𝔠) (hM : #M = 𝔠) :
    ∃ g : L ≃+* M, ∀ x, g (i x) = j x := by
  letI := i.toAlgebra
  letI := j.toAlgebra
  letI := (faithfulSMul_iff_algebraMap_injective K L).mpr hi
  letI := (faithfulSMul_iff_algebraMap_injective K M).mpr hj
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K M
  obtain ⟨e⟩ : Nonempty (s ≃ t) := by
    apply Cardinal.eq.mp
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
        _ hs mk_le_aleph0 (by rw [hL]; exact aleph0_lt_continuum),
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
        _ ht mk_le_aleph0 (by rw [hM]; exact aleph0_lt_continuum), hL, hM]
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let a := hs.1.aevalEquiv.symm.trans
    ((MvPolynomial.renameEquiv _ e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv _ _ a.toRingEquiv, fun x => ?_⟩
  have c := RingHom.congr_fun (IsAlgClosure.equivOfEquiv_comp_algebraMap L M a.toRingEquiv)
    (algebraMap K _ x)
  exact c.trans (congrArg Subtype.val (a.commutes x))

lemma extend_pair {K : Type} [Field K] [Countable K] (i j : K →+* ℂ) :
    ∃ g : ℂ ≃+* ℂ, ∀ x, g (i x) = j x :=
  extend_pair_inj i j i.injective j.injective mk_complex mk_complex

lemma extend_pair_Cp {K : Type} [Field K] [Countable K] {p : Nat.Primes}
    (i : K →+* ℂ) (j : K →+* Cp p) :
    ∃ g : ℂ ≃+* Cp p, ∀ x, g (i x) = j x :=
  extend_pair_inj i j i.injective j.injective mk_complex (mk_Cp p)

end Ext

end Conjectures.Bsd.ShaAvJetsComplete
