import New.Colmez.GlobalAddChar
import New.Colmez.WeilHilbertSymbol

/-!
# From the finite places to the number field

Global statements read off the local ones at the finite places `w` of a number field `K`:

* `exists_global_approx`: strong approximation with integrality elsewhere — for finitely many
  places `w ∈ S` and `z w ∈ K_w` there is `t ∈ K` with `t - z w ∈ O_w` for `w ∈ S` and `t ∈ O_w`
  for `w ∉ S`;
* `isIntegral_iff_forall_valued_le_one`: `t ∈ K` is an algebraic integer if and only if it is
  integral at every finite place;
* `forall_localAddChar_eq_one_iff_trace`: the local characters `ψ_w` are all trivial on `t O_w`
  if and only if `Tr_{K/ℚ}(t z) ∈ ℤ` for every algebraic integer `z` (the global dual lattice is
  the trace dual of `𝓞 K`);
* `haarMod_locUnit_eq_one`: the modulus of `a ∈ K^×` is `1` at the places where `a` is a unit
  (these are all but finitely many: `finite_valued_ne_one`).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain
open scoped nonZeroDivisors

section

variable (K : Type*) [Field K] [NumberField K]

/-- **Strong approximation with integrality elsewhere**: given `z w ∈ K_w` at the places of a
finite set `S`, there is `t ∈ K` with `t - z w` integral at every `w ∈ S` and `t` integral at
every finite place outside `S`. -/
theorem exists_global_approx (S : Finset (FinPlace K)) (z : ∀ w : FinPlace K, LocField w) :
    ∃ t : K, (∀ w ∈ S, algebraMap K (LocField w) t - z w ∈ LocInt w) ∧
      ∀ w, w ∉ S → algebraMap K (LocField w) t ∈ LocInt w := by
  classical
  obtain ⟨t, ht⟩ := exists_sub_mem_Ô (∑ w ∈ S, singleAdele w (z w))
  have h1 : ∀ u : FinPlace K, (∑ w ∈ S, singleAdele w (z w) - algebraMap K (𝔸f K) t) u =
      ∑ w ∈ S, singleAdele w (z w) u - algebraMap K (LocField u) t := by
    intro u
    rw [← evalAt_apply, map_sub, map_sum]
    rfl
  have h2 : ∀ u : FinPlace K,
      ∑ w ∈ S, singleAdele w (z w) u - algebraMap K (LocField u) t ∈ LocInt u := by
    intro u
    rw [← h1]
    exact mem_Ô.1 ht u
  refine ⟨t, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have h3 := h2 u
    rw [Finset.sum_eq_single u (fun w _ hw ↦ singleAdele_of_ne (Ne.symm hw) _)
      (fun h ↦ absurd hu h), singleAdele_same] at h3
    simpa using neg_mem h3
  · have h3 := h2 u
    rw [Finset.sum_eq_zero fun w hw ↦ singleAdele_of_ne (fun h ↦ hu (by rw [h]; exact hw)) _,
      zero_sub] at h3
    simpa using neg_mem h3

/-- An element of `K` is an algebraic integer if and only if it is integral at every finite
place. -/
theorem isIntegral_iff_forall_valued_le_one (t : K) :
    IsIntegral ℤ t ↔ ∀ w : FinPlace K, Valued.v (algebraMap K (LocField w) t) ≤ 1 :=
  ⟨fun h w ↦ mem_Ô.1 (algebraMap_mem_Ô.2 h) w, fun h ↦ algebraMap_mem_Ô.1 (mem_Ô.2 h)⟩

/-- **The global dual lattice is the trace dual of `𝓞 K`**: for `t ∈ K`, the local characters
`ψ_w` are trivial on `t O_w` at every finite place if and only if `Tr_{K/ℚ}(t z)` is an integer
for every algebraic integer `z`. -/
theorem forall_localAddChar_eq_one_iff_trace (t : K) :
    (∀ w : FinPlace K, ∀ y ∈ LocInt w,
        localAddChar K w (algebraMap K (LocField w) t * y) = 1) ↔
      ∀ z : 𝓞 K, ∃ k : ℤ, Algebra.trace ℚ K (t * (z : K)) = k := by
  refine ⟨fun h z ↦ ?_, fun h w y hy ↦ ?_⟩
  · have h1 := ψf_algebraMap_eq_prod K (t * (z : K))
      (FiniteAdeleRing.finite_valued_one_lt (algebraMap K (𝔸f K) (t * (z : K)))).toFinset
      (fun w hw ↦ by
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hw
        exact hw)
    rw [Finset.prod_eq_one fun w _ ↦ by
      rw [map_mul]
      exact h w _ (mem_Ô.1 (algebraMap_mem_Ô.2 z.2) w)] at h1
    have h2 : ψf K (algebraMap K (𝔸f K) (t * (z : K))) =
        Real.fourierChar (Algebra.trace ℚ K (t * (z : K)) : ℝ) := ψf_coe _
    rw [h2] at h1
    obtain ⟨n, hn⟩ := fourierChar_eq_one_iff.1 h1
    exact ⟨n, by exact_mod_cast hn⟩
  · have h3 : t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [FractionalIdeal.mem_dual one_ne_zero]
      intro b hb
      obtain ⟨z, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hb
      obtain ⟨k, hk⟩ := h z
      refine ⟨k, ?_⟩
      rw [Algebra.traceForm_apply]
      exact_mod_cast hk.symm
    refine localAddChar_eq_one_of_mul_mem K w _ fun d hd ↦ ?_
    have h5 : (d : K) * t ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
      have h6 : (d : K) ∈ (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by
        rw [← coeIdeal_differentIdeal ℤ ℚ]
        exact FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ hd
      exact (FractionalIdeal.mem_inv_iff (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)).1 h6 t h3
    obtain ⟨z', hz'⟩ := (FractionalIdeal.mem_one_iff _).1 h5
    have h9 : algebraMap K (LocField w) (algebraMap (𝓞 K) K z') ∈ LocInt w :=
      mem_Ô.1 (algebraMap_mem_Ô.2 z'.2) w
    have h10 : algebraMap K (LocField w) t * y * algebraMap K (LocField w) (d : K) =
        algebraMap K (LocField w) (algebraMap (𝓞 K) K z') * y := by
      rw [hz', map_mul]
      ring
    rw [h10]
    exact mul_mem h9 hy

end

/-- The modulus `|a|_w` of `a ∈ K^×` is `1` at a finite place where `a` is a unit. -/
theorem haarMod_locUnit_eq_one {K : Type} [Field K] [NumberField K] {a : Kˣ} {w : FinPlace K}
    (h : Valued.v (algebraMap K (LocField w) (a : K)) = 1) : haarMod K w (locUnit w a) = 1 :=
  haarMod_eq_one_of_unit h

end ERH.Colmez
