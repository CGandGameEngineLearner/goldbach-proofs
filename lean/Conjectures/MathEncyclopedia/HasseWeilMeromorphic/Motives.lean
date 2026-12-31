import Conjectures.MathEncyclopedia.HasseWeilMeromorphic.Induction
import Conjectures.MathEncyclopedia.HasseWeilMeromorphic.Arithmetic
import GaussianModel.FiniteCovers.Assembly.StageGroups
import GaussianModel.LanglandsGroup.AutomorphicForms.Motives.FrobeniusConjugates
-- SPDX-License-Identifier: Apache-2.0

/-! Match the Frobenius factors of a pure motive with the finite-cover labels.
The phase projection makes the resulting representation trivial on the
real subgroup. Thus the usual unitary induction applies without any shift.
-/
noncomputable section
namespace HWContinuation
open Filter GaussianFoundations GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives (Qbar GalQ)
open Systems LanglandsGroupTheory FiniteCoverTheory
open Maass.Legs (primesAbove eventually_primesAbove)
open ModelCorollaries.Statement (Corresponds Rep exists_corresponds)
open Automorphic.Curve (real_mem)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}
  {D : Stage L Z} {k : IntermediateField ℚ Qbar} [NumberField k]
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {S : PureFamily k ι}
  {Λ : Labels D.E.toCover k}

def localRoots (k : IntermediateField ℚ Qbar) [NumberField k] (χ : GalQ → ℂ)
    (v : Ideles.Place k) : Multiset ℂ := normalized χ (normOf v) (frobAt v).1

def restrictGroup (b : D.FrobeniusCompatibleLabels (RingEquiv.refl k) Λ) :
    Λ.group →ₜ* Packets.pre D.T k.fixingSubgroup :=
  ⟨Λ.group.subtype.codRestrict _ fun z => (b.mem_iff _).1 z.2,
    continuous_subtype_val.subtype_mk _⟩

theorem phase_trivial (b : D.FrobeniusCompatibleLabels (RingEquiv.refl k) Λ) (t : ℝ) :
    Packets.colour D.T k (restrictGroup b ⟨_, real_mem Λ.isOpen t⟩) = 1 := by
  apply Subtype.ext
  change Z.phase (Z.real t) = 1
  rw [Z.phase_apply, Z.pos_real, Z.real_neg, inv_mul_cancel]

theorem root_match (b : D.FrobeniusCompatibleLabels (RingEquiv.refl k) Λ)
    {U : Motive S.val ι} {π} (r : D.T.Realises U 1 π) {α}
    (h : Corresponds Λ ((π.comp (Packets.colour D.T k)).comp (restrictGroup b)) α) :
    ∀ᶠ v in cofinite, α v = localRoots k U.char v := by
  refine eventually_primesAbove.1 ?_
  filter_upwards [b.frob, Motivic.eventually_matches U D.T r, eventually_primesAbove.2 h,
    eventually_primesAbove.2 S.val.eventually_goodAt] with p hf m chr good v hv
  obtain ⟨z, u, v', σ, cls, eu, hfr, ev, f, iu⟩ := hf v hv
  have e : v' = v := IsDedekindDomain.HeightOneSpectrum.ext (ev.trans (by ext; rfl))
  subst v'
  obtain ⟨u', eu', roots⟩ := (m z cls).2 (primeDegree v) σ (by rw [← eu]; exact iu)
  have equ : restrictGroup b u = u' := Subtype.ext (eu.trans eu'.symm)
  obtain ⟨q, gq, mq⟩ := good v hv
  have g := (gq.isGood ι).of_mem (S.val.isChar ι) U.char_mem
  have eq : primeOf v = q := (Ideals.natCast_mem (k := k) gq.1).1 mq
  rw [← eq] at g
  have es : eigen U.char σ.1 = eigen U.char (frobAt v).1 :=
    eigen_congr (g.frobAt_pow U.isMotive.isChar.mem_classes f (Ideals.isFrobAt_frobAt v))
  rw [← (chr v hv).2 _ hfr, localRoots, normalized, ← es]
  change ((π.comp (Packets.colour D.T k)) (restrictGroup b u)).1.charpoly.roots =
    (eigen (char U.ρ) σ.1).map _
  rw [equ, roots, eigen_char, show normOf v = _ from pnorm_eq_pow hv]
  simp [Real.sqrt_eq_rpow]

variable [Integers.Large L]

theorem of_realised (A : OverRationals (frob D.E.toCover))
    (b : D.FrobeniusCompatibleLabels (RingEquiv.refl k) Λ)
    {U : Motive S.val ι} {π} (r : D.T.Realises U 1 π) :
    Continues (packet (localRoots k U.char)) := by
  obtain ⟨α, h⟩ := exists_corresponds (Λ := Λ)
    ((π.comp (Packets.colour D.T k)).comp (restrictGroup b))
  refine packet_congr (induction A h ?_) (root_match (S := S) b r h)
  intro t
  change π (Packets.colour D.T k (restrictGroup b ⟨_, real_mem Λ.isOpen t⟩)) = 1
  rw [phase_trivial, map_one]

theorem of_motive (A : OverRationals (frob D.E.toCover))
    (b : D.FrobeniusCompatibleLabels (RingEquiv.refl k) Λ)
    (S : PureFamily k ι) (U : Motive S.val ι) :
    Continues (packet (localRoots k U.char)) := by
  obtain ⟨_, M, packets⟩ := D.ground.finally_packets
  obtain ⟨w, π, h⟩ := (packets _ D.E (IsAbsolute.le D.absolute M)).theorems.one U
  have e := weight S h.weight
  subst w
  exact of_realised (S := S) A b h

end HWContinuation
