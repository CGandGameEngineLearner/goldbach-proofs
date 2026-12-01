import New.Colmez.LocalSchwartz
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.Trace.Basic

/-!
# The product formula for the local additive characters

For a totally real number field `K` the local characters `ψ_w = localAddChar K w` at the finite
places and `ψ_v(t) = e^{-2πi σ_v(t)}` at the real places satisfy `∏_v ψ_v(t) = 1` for `t ∈ K`
(`prod_localAddChar_mul_real`): the finite part is `ψ_f(t) = e^{2πi Tr_{K/ℚ} t}`
(`ψf_algebraMap_eq_prod`, `New.ψf_coe`), and `Tr_{K/ℚ} t = ∑_v σ_v(t)`
(`trace_eq_sum_realEmb`).

This is the input for the invariance of theta series under the rational unipotent subgroup
(Yuan–Zhang §6.1: `θ(g, u, φ)` is invariant under `SL₂(F)` for `u ∈ F^×`).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain Complex

variable (K : Type*) [Field K] [NumberField K]

/-- `ψ_f(t) = ∏_{w ∈ F} ψ_w(t)` for `t ∈ K` and a finite set `F` of finite places outside of
which `t` is integral. -/
theorem ψf_algebraMap_eq_prod (t : K) (F : Finset (FinPlace K))
    (hF : ∀ w, w ∉ F → Valued.v (algebraMap K (LocField w) t) ≤ 1) :
    ψf K (algebraMap K (𝔸f K) t) = ∏ w ∈ F, localAddChar K w (algebraMap K (LocField w) t) := by
  classical
  set y : 𝔸f K := ∑ w ∈ F, singleAdele w (algebraMap K (LocField w) t) with hy
  have hmem : algebraMap K (𝔸f K) t - y ∈ Ô K := by
    refine mem_Ô.2 fun u ↦ ?_
    have h1 : (algebraMap K (𝔸f K) t - y) u =
        algebraMap K (LocField u) t - ∑ w ∈ F, singleAdele w (algebraMap K (LocField w) t) u := by
      rw [← evalAt_apply, map_sub, hy, map_sum]
      rfl
    rw [h1]
    by_cases hu : u ∈ F
    · rw [Finset.sum_eq_single u (fun w _ hw ↦ singleAdele_of_ne (Ne.symm hw) _)
        (fun h ↦ absurd hu h), singleAdele_same, sub_self, map_zero]
      exact zero_le_one
    · rw [Finset.sum_eq_zero fun w hw ↦ singleAdele_of_ne (fun h ↦ hu (by rw [h]; exact hw)) _, sub_zero]
      exact hF u hu
  have h2 : algebraMap K (𝔸f K) t = (algebraMap K (𝔸f K) t - y) + y := by ring
  have hsum : ∀ G : Finset (FinPlace K),
      ψf K (∑ w ∈ G, singleAdele w (algebraMap K (LocField w) t)) =
        ∏ w ∈ G, localAddChar K w (algebraMap K (LocField w) t) := by
    intro G
    induction G using Finset.induction_on with
    | empty => simp [AddChar.map_zero_eq_one]
    | insert a G ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
      rfl
  rw [h2, AddChar.map_add_eq_mul, ψf_eq_one_of_mem hmem, one_mul, hy, hsum]

variable [NumberField.IsTotallyReal K]

/-- The real embedding of a totally real field at an infinite place. -/
def realEmb (v : InfinitePlace K) : K →+* ℝ :=
  InfinitePlace.embedding_of_isReal (NumberField.IsTotallyReal.isReal v)

omit [NumberField K] in
lemma realEmb_coe (v : InfinitePlace K) (x : K) : ((realEmb K v x : ℝ) : ℂ) = v.embedding x :=
  InfinitePlace.embedding_of_isReal_apply _ x

/-- The trace of a totally real field is the sum of the real embeddings. -/
theorem trace_eq_sum_realEmb (x : K) :
    ((Algebra.trace ℚ K x : ℚ) : ℝ) = ∑ v : InfinitePlace K, realEmb K v x := by
  let embEquiv : InfinitePlace K ≃ (K →+* ℂ) :=
    { toFun := InfinitePlace.embedding
      invFun := InfinitePlace.mk
      left_inv := fun σ ↦ InfinitePlace.mk_embedding σ
      right_inv := fun φ ↦ InfinitePlace.embedding_mk_eq_of_isReal
        (NumberField.IsTotallyReal.complexEmbedding_isReal φ) }
  have h_sum : ((Algebra.trace ℚ K x : ℚ) : ℂ) = ∑ φ : K →+* ℂ, φ x :=
    (trace_eq_sum_embeddings ℂ).trans
      ((RingHom.equivRatAlgHom K ℂ).sum_comp fun σ ↦ σ x).symm
  have h_sum' : ((Algebra.trace ℚ K x : ℚ) : ℂ) = ∑ σ : InfinitePlace K, σ.embedding x :=
    h_sum.trans (embEquiv.sum_comp fun φ ↦ φ x).symm
  have h3 : (((Algebra.trace ℚ K x : ℚ) : ℝ) : ℂ) =
      ((∑ v : InfinitePlace K, realEmb K v x : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [realEmb_coe]
    rw [← h_sum']
    norm_cast
  exact_mod_cast h3

/-- **The product formula for the additive characters**: for `t ∈ K` and a finite set `F` of
finite places outside of which `t` is integral,
`∏_{w ∈ F} ψ_w(t) · ∏_{v ∣ ∞} e^{-2πi σ_v(t)} = 1`. -/
theorem prod_localAddChar_mul_real (t : K) (F : Finset (FinPlace K))
    (hF : ∀ w, w ∉ F → Valued.v (algebraMap K (LocField w) t) ≤ 1) :
    (∏ w ∈ F, (localAddChar K w (algebraMap K (LocField w) t) : ℂ)) *
      ∏ v : InfinitePlace K, cexp (-(2 * Real.pi * I * (realEmb K v t : ℂ))) = 1 := by
  have h1 := ψf_algebraMap_eq_prod K t F hF
  have h2 : ψf K (algebraMap K (𝔸f K) t) = Real.fourierChar (Algebra.trace ℚ K t : ℝ) :=
    ψf_coe t
  rw [← circle_coe_prod, ← h1, h2, Real.fourierChar_apply, ← Complex.exp_sum, ← Complex.exp_add,
    trace_eq_sum_realEmb, Complex.exp_eq_one_iff]
  refine ⟨0, ?_⟩
  push_cast
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

end ERH.Colmez
