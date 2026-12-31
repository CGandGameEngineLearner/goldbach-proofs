-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Moduli.Invariant.FlowAction
import GaussianModel.Foundations.Moduli.Invariant.Points
import GaussianModel.Foundations.Moduli.Tangent

noncomputable section
namespace GaussianFoundations.Moduli.SmoothCurve
open Lin.Sub Filter Topology Galois Set Tripod Integers
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] (c : SmoothCurve L) (c' : SmoothCurve L')
  [Tripod.Theory] [Converges]

variable {c c'} in
theorem SameTangent.isTangent {Ω : Lin} [Tensor Ω] [Complete Ω] {x : c.Valued Ω} {x' : c'.Valued Ω} {A} (h : c.SameTangent c' 1 x x')
    (m : Moved c x) (m' : Moved c' x') (a : c.IsTangent x A) : c'.IsTangent x' A := by
  obtain ⟨l, a⟩ := m.isTangent_iff.1 a
  simp only [sameTangent_iff_same, Rough.rescale_one] at h
  exact m'.isTangent_iff.2 ⟨l, Same.trans (Tripod.hasPackings x) m'.cauchy m.cauchy (cauchy_truncate A) h.symm a⟩

theorem type_shift {Ω : Lin} [Tensor Ω] [Complete Ω] {x : c.Valued Ω} (m : Moved c x) (ξ) :
    c.tangentType (c.shift ξ x) = (c.tangentType x).rescale (inv_pos.2 (Real.exp_pos ξ)) := ((m.sameTangent_shift ξ).symm (Real.exp_pos ξ)).type_eq _

theorem rigid [Regularity c] (h : c.moduli = c.field) : c.Rigid := by
  intro ι _ X a ε e
  by_contra! n
  obtain ⟨I, 𝒰, _, ℓ, generic⟩ := c.exists_generic_shifts c
  choose K _ _ x x' const r r' f f' same far using fun i => n (max (ℓ i) 1)
  obtain ⟨ξ, g, g'⟩ := generic (x := x) (x' := x') (fun i => (f i).mono (le_max_left ..)) fun i => (f' i).mono (le_max_left ..)
  obtain ⟨Ω, _, _, Λ, _⟩ := Nullstellensatz.exists_fUltra 𝒰 K
  have m i : Moved c (x i) := ⟨r i, max (ℓ i) 1, by positivity, f i⟩
  have m' i : Moved c (x' i) := ⟨r' i, max (ℓ i) 1, by positivity, f' i⟩
  replace same i : c.tangentType (c.shift (ξ i) (x i)) = c.tangentType (c.shift (ξ i) (x' i)) := by
    rw [c.type_shift (m i), c.type_shift (m' i), (same i).type_eq_one]
  have s : c.tangentType (c.limit Λ fun i => c.shift (ξ i) (x i)) = c.tangentType (c.limit Λ fun i => c.shift (ξ i) (x' i)) := by
    ext α _ p Y; obtain ⟨Y, y, rfl⟩ := Λ.surjective Y
    exact tendsto_nhds_unique (c.tendsto_tangentType Λ (fun i => (m i).shift (ξ i)) (.embed (g.sameType Λ).emb) p y)
      (by simpa only [same] using c.tendsto_tangentType Λ (fun i => (m' i).shift (ξ i)) (.embed (g'.sameType Λ).emb) p y)
  have t := c.takes (g.sameType Λ).emb; have t' := c.takes (g'.sameType Λ).emb
  rw [SameType.embed_emb] at t t'; rw [s] at t
  have eq := (agree_apply.1 (t.agree t' c.packings_field (k := c.consts) (fun _ _ C (k : c.C C) => agree_apply.2 ⟨and_self_iff.2 (c.alg_of_const k), by
    simp only [SameType.emb_apply, limit_apply, shift_apply, c.tr_const k, const _ C k]⟩) (h.ge a))).2
  rw [SameType.emb_apply, SameType.emb_apply, limit_apply, limit_apply, Λ.lim_eq_iff (c.supported_values _ a) (c.supported_values _ a)] at eq
  obtain ⟨i, l⟩ := (eq.eventually_le_const e).exists
  exact (far i (ξ i)).not_ge l

namespace IsModuli
variable {c} {M : SubField L} (h : c.IsModuli M)
include h

theorem flow {ι : Type} [Finite ι] (ξ) {X : L.Sub ι} : M X → M (c.flow ξ X) := c.isModuli_iff.1 h ▸ c.moduli_flow ξ

end IsModuli
end GaussianFoundations.Moduli.SmoothCurve
