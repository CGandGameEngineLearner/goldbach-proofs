import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.Spots

namespace SelOrder
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open IntegralOrbit (Place)
open scoped NNReal Pointwise
namespace Places
variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
  {M H J : IntermediateField K (L K)} [NumberField M] [NumberField H] [NumberField J]
  [Normal K H] [Normal K J] {m q D : ℕ} {β : H}
variable {v : Place K}

variable {F : Type} [Field F] [NumberField F] [Algebra K F]
def close (w : Place F) (n : ℕ) (x y : F) := w.valuation F ((x-y)/n) ≤ 1

lemma crt (hD : D ≠ 0) (hm : m ≠ 0) (f : S F D → 𝓞 F) :
    ∃ a : 𝓞 F, ∀ w : S F D, close w.val m a (f w) := by
  letI := finiteS F hD
  let n (w : S F D) := (Associates.mk w.val.asIdeal).count
    (Associates.mk (Ideal.span {(m:𝓞 F)})).factors
  let I (w : S F D) := w.val.asIdeal ^ n w
  have hI : Pairwise (Function.onFun IsCoprime I) := by
    intro w u h
    exact (Ideal.isCoprime_of_isMaximal (I:=w.val.asIdeal) (J:=u.val.asIdeal)
      (fun e => h (Subtype.ext (HeightOneSpectrum.ext e)))).pow
  obtain ⟨a,ha⟩ := Ideal.exists_forall_sub_mem_ideal hI f
  refine ⟨a,fun w => ?_⟩
  have h : (m:𝓞 F) ≠ 0 := by exact_mod_cast hm
  have hv : w.val.intValuation (a-f w) ≤ w.val.intValuation m := by
    rw [w.val.intValuation_if_neg h]
    exact (w.val.intValuation_le_pow_iff_mem _ _).mpr (ha w)
  rw [← HeightOneSpectrum.valuation_of_algebraMap (K:=F),
    ← HeightOneSpectrum.valuation_of_algebraMap (K:=F)] at hv
  change w.val.valuation F (algebraMap (𝓞 F) F (a - f w)) ≤
    w.val.valuation F (algebraMap (𝓞 F) F m) at hv
  rw [map_sub,map_natCast] at hv
  rw [close,map_div₀,div_le_one₀ ((w.val.valuation F).pos_iff.mpr (by exact_mod_cast hm))]
  exact hv

lemma integral (x : F) (h : ∀ w : Place F, w.valuation F x ≤ 1) : IsIntegral ℤ x := by
  obtain ⟨y,rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F x h
  exact y.property

lemma divided {x : F} (hx : IsIntegral ℤ x)
    (h : ∀ w : S F D, w.val.valuation F (x/D) ≤ 1) : IsIntegral ℤ (x/D) := by
  apply integral;intro w
  by_cases g : (D:𝓞 F) ∈ w.asIdeal
  · exact h ⟨w,g⟩
  have he := w.valuation_eq_one_iff_notMem (K:=F) |>.mpr g
  rw [map_natCast] at he
  rw [map_div₀,he,div_one]
  exact bounded _ hx

lemma move_le (σ : GalH K F) (w : S F D) (x : F) :
    (push σ w).val.valuation F (σ x) ≤ 1 ↔ w.val.valuation F x ≤ 1 := by
  apply le_iff (v:=((push σ w).val.valuation F).comap σ.toAlgHom.toRingHom)
  ext y
  rw [← w.val.valuation_lt_one_iff_mem (K:=F)]
  change (push σ w).val.valuation F (algebraMap (𝓞 F) F (σ • y)) < 1 ↔ _
  rw [HeightOneSpectrum.valuation_lt_one_iff_mem,push_ideal,
    Ideal.smul_mem_pointwise_smul_iff,HeightOneSpectrum.valuation_lt_one_iff_mem]

lemma close.move {w : S F D} {x y : F} (h : close w.val m x y) (σ : GalH K F) :
    close (push σ w).val m (σ x) (σ y) := by
  have t := (move_le σ w _).mpr h
  rw [map_div₀,map_sub,map_natCast] at t
  exact t
end Places

end
end SelOrder
