
import Lib.Adelic.Adeles.AdditiveCharacter

/-!
# The local additive character at a finite place

For a number field `K` and a finite place `w`, the additive character
`ψ_w = ψ_f ∘ (extension by zero) : K_w → S¹`, where `ψ_f` is the standard character of the finite
adeles of the tree (`New.ψf`: `ψ_f(a) = e(Tr_{K/ℚ} a)` on `K`, trivial on `Ô`). This is the
character with respect to which the Fourier transform of the Weil representation at `w` is taken
(Yuan–Zhang–Zhang §1.6; used in Yuan–Zhang §6–§8).

* `localAddChar K w`;
* `localAddChar_eq_one_of_mem`: `ψ_w` is trivial on the integers `O_w`;
* `localAddChar_eq_of_sub_mem`: `ψ_w(x) = ψ_f(a) = e(Tr a)` for `a ∈ K` approximating `x`.

* `mul_mem_LocInt_of_localAddChar_eq_one`: the conductor of `ψ_w` is contained in the inverse
  different: `ψ_w(x 𝓞_K) = 1` implies `x · 𝔇_{K/ℚ} ⊆ O_w`.

* `localAddChar_eq_one_of_mul_mem`, `localAddChar_mul_eq_one_iff`: the converse, so the conductor
  of `ψ_w` is exactly the inverse different at `w`.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain
open scoped nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K)

/-- The local component at `w` of the standard additive character of the finite adeles. -/
def localAddChar : AddChar (LocField w) Circle :=
  (ψf K).compAddMonoidHom ((singleAdele w : LocField w →ₙ+* 𝔸f K) : LocField w →+ 𝔸f K)

lemma localAddChar_apply (x : LocField w) : localAddChar K w x = ψf K (singleAdele w x) := rfl

/-- `ψ_w` is trivial on the ring of integers of `K_w`. -/
lemma localAddChar_eq_one_of_mem {x : LocField w} (hx : x ∈ LocInt w) :
    localAddChar K w x = 1 := by
  have h : singleAdele w x ∈ Ô K := by
    refine mem_Ô.2 fun u ↦ ?_
    by_cases hu : u = w
    · subst hu
      rw [singleAdele_same]
      exact hx
    · rw [singleAdele_of_ne hu]
      simp
  rw [localAddChar_apply]
  exact ψf_eq_one_of_mem h

/-- If `a ∈ K` approximates `x ∈ K_w` (`a - x` integral at `w`, `a` integral at the other finite
places), then `ψ_w(x) = ψ_f(a)`, which is `e(Tr_{K/ℚ} a)` by `New.ψf_coe`. Such an `a` exists for
every `x` (`New.exists_sub_mem_Ô`). -/
lemma localAddChar_eq_of_sub_mem {x : LocField w} {a : K}
    (h : singleAdele w x - algebraMap K (𝔸f K) a ∈ Ô K) :
    localAddChar K w x = ψf K (algebraMap K (𝔸f K) a) := by
  rw [localAddChar_apply]
  have h1 : singleAdele w x = (singleAdele w x - algebraMap K (𝔸f K) a) + algebraMap K (𝔸f K) a := by
    ring
  rw [h1, AddChar.map_add_eq_mul, ψf_eq_one_of_mem h, one_mul]

/-- **The conductor of `ψ_w` is contained in the inverse different**: if `ψ_w(x y) = 1` for all
`y ∈ 𝓞 K`, then `x d` is integral at `w` for every `d` in the different ideal of `K / ℚ`. -/
theorem mul_mem_LocInt_of_localAddChar_eq_one (x : LocField w)
    (hx : ∀ y : 𝓞 K, localAddChar K w (x * algebraMap K (LocField w) (y : K)) = 1)
    (d : 𝓞 K) (hd : d ∈ differentIdeal ℤ (𝓞 K)) :
    x * algebraMap K (LocField w) (d : K) ∈ LocInt w := by
  obtain ⟨a, ha⟩ := exists_sub_mem_Ô (singleAdele w x)
  have hc : ∀ (b : K) (u : FinPlace K),
      (algebraMap K (𝔸f K) b) u = algebraMap K (LocField u) b := fun _ _ ↦ rfl
  -- `Tr(a y) ∈ ℤ` for every algebraic integer `y`
  have h1 : ∀ y : 𝓞 K, ∃ n : ℤ, (Algebra.trace ℚ K (a * (y : K)) : ℝ) = n := by
    intro y
    have hmem : singleAdele w (x * algebraMap K (LocField w) (y : K)) -
        algebraMap K (𝔸f K) (a * (y : K)) ∈ Ô K := by
      have hy : algebraMap K (𝔸f K) (y : K) ∈ Ô K := algebraMap_mem_Ô.2 y.2
      have heq : singleAdele w (x * algebraMap K (LocField w) (y : K)) -
          algebraMap K (𝔸f K) (a * (y : K)) =
          (singleAdele w x - algebraMap K (𝔸f K) a) * algebraMap K (𝔸f K) (y : K) := by
        refine FiniteAdeleRing.ext K fun u ↦ ?_
        change evalAt u (singleAdele w (x * algebraMap K (LocField w) (y : K)) -
            algebraMap K (𝔸f K) (a * (y : K))) =
          evalAt u ((singleAdele w x - algebraMap K (𝔸f K) a) * algebraMap K (𝔸f K) (y : K))
        simp only [map_sub, map_mul, evalAt_apply]
        by_cases hu : u = w
        · subst hu
          rw [singleAdele_same, singleAdele_same, hc, hc]
          ring
        · rw [singleAdele_of_ne hu, singleAdele_of_ne hu]
          ring
      rw [heq]
      exact (Ô K).mul_mem ha hy
    have h2 := localAddChar_eq_of_sub_mem K w hmem
    rw [hx y, ψf_coe] at h2
    exact fourierChar_eq_one_iff.1 h2.symm
  -- hence `a` is in the dual of `𝓞 K` for the trace form
  have h3 : a ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.mem_dual one_ne_zero]
    intro b hb
    obtain ⟨y, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hb
    obtain ⟨n, hn⟩ := h1 y
    refine ⟨n, ?_⟩
    have h4 : ((Algebra.trace ℚ K (a * (y : K)) : ℚ) : ℝ) = ((n : ℚ) : ℝ) := by
      rw [hn]; norm_cast
    rw [Algebra.traceForm_apply]
    exact_mod_cast h4.symm
  -- so `a d` is an algebraic integer
  have h5 : (d : K) * a ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    have h6 : (d : K) ∈ (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by
      rw [← coeIdeal_differentIdeal ℤ ℚ]
      exact FractionalIdeal.mem_coeIdeal_of_mem (𝓞 K)⁰ hd
    exact (FractionalIdeal.mem_inv_iff (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)).1 h6 a h3
  obtain ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff _).1 h5
  -- conclude at the place `w`
  have h7 : x - algebraMap K (LocField w) a ∈ LocInt w := by
    have h8 : (singleAdele w x - algebraMap K (𝔸f K) a) w ∈ LocInt w := mem_Ô.1 ha w
    have h8' : (singleAdele w x - algebraMap K (𝔸f K) a) w = x - algebraMap K (LocField w) a := by
      change evalAt w (singleAdele w x - algebraMap K (𝔸f K) a) = _
      rw [map_sub, evalAt_apply, evalAt_apply, singleAdele_same, hc]
    rwa [h8'] at h8
  have h9 : algebraMap K (LocField w) (algebraMap (𝓞 K) K z) ∈ LocInt w :=
    mem_Ô.1 (algebraMap_mem_Ô.2 z.2) w
  have h10 : x * algebraMap K (LocField w) (d : K) =
      (x - algebraMap K (LocField w) a) * algebraMap K (LocField w) (d : K) +
        algebraMap K (LocField w) (algebraMap (𝓞 K) K z) := by
    rw [hz, map_mul]
    ring
  rw [h10]
  exact add_mem (mul_mem h7 (mem_Ô.1 (algebraMap_mem_Ô.2 d.2) w)) h9

/-- If `z d` is integral at `w` for every `d` in the different ideal of `K / ℚ`, then
`ψ_w(z) = 1`. -/
theorem localAddChar_eq_one_of_mul_mem (z : LocField w)
    (hz : ∀ d : 𝓞 K, d ∈ differentIdeal ℤ (𝓞 K) →
      z * algebraMap K (LocField w) (d : K) ∈ LocInt w) :
    localAddChar K w z = 1 := by
  obtain ⟨a, ha⟩ := exists_sub_mem_Ô (singleAdele w z)
  have hc : ∀ (b : K) (u : FinPlace K),
      (algebraMap K (𝔸f K) b) u = algebraMap K (LocField u) b := fun _ _ ↦ rfl
  -- `a d` is an algebraic integer for every `d` in the different
  have h1 : ∀ d : 𝓞 K, d ∈ differentIdeal ℤ (𝓞 K) → IsIntegral ℤ (a * (d : K)) := by
    intro d hd
    rw [← algebraMap_mem_Ô]
    refine mem_Ô.2 fun u ↦ ?_
    have hdu : algebraMap K (LocField u) (d : K) ∈ LocInt u :=
      mem_Ô.1 (algebraMap_mem_Ô.2 d.2) u
    have hau : (singleAdele w z - algebraMap K (𝔸f K) a) u ∈ LocInt u := mem_Ô.1 ha u
    have hau' : (singleAdele w z - algebraMap K (𝔸f K) a) u =
        singleAdele w z u - algebraMap K (LocField u) a := by
      change evalAt u (singleAdele w z - algebraMap K (𝔸f K) a) = _
      rw [map_sub, evalAt_apply, evalAt_apply, hc]
    rw [hau'] at hau
    change algebraMap K (LocField u) (a * (d : K)) ∈ LocInt u
    rw [map_mul]
    by_cases hu : u = w
    · subst hu
      rw [singleAdele_same] at hau
      have h2 : algebraMap K (LocField u) a * algebraMap K (LocField u) (d : K) =
          z * algebraMap K (LocField u) (d : K) -
            (z - algebraMap K (LocField u) a) * algebraMap K (LocField u) (d : K) := by
        ring
      rw [h2]
      exact sub_mem (hz d hd) (mul_mem hau hdu)
    · rw [singleAdele_of_ne hu, zero_sub] at hau
      exact mul_mem (by simpa using neg_mem hau) hdu
  -- hence `a` lies in the dual of `𝓞 K` for the trace form, and `Tr a` is an integer
  have h3 : a ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    have h4 : a ∈ ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
      have hne : ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
        rw [coeIdeal_differentIdeal ℤ ℚ]
        exact inv_ne_zero (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
      rw [FractionalIdeal.mem_inv_iff hne]
      intro b hb
      obtain ⟨d, hd, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hb
      exact (FractionalIdeal.mem_one_iff _).2 ⟨⟨a * (d : K), h1 d hd⟩, rfl⟩
    rwa [coeIdeal_differentIdeal ℤ ℚ, inv_inv] at h4
  rw [FractionalIdeal.mem_dual one_ne_zero] at h3
  obtain ⟨n, hn⟩ := h3 1 (FractionalIdeal.one_mem_one _)
  rw [Algebra.traceForm_apply, mul_one] at hn
  rw [localAddChar_eq_of_sub_mem K w ha, ψf_coe, fourierChar_eq_one_iff]
  exact ⟨n, by rw [← hn]; simp⟩

/-- **The conductor of `ψ_w` is the inverse different.** For `x ∈ K_w`: `ψ_w` is trivial on
`x O_w` if and only if `x d` is integral at `w` for every `d` in the different ideal of
`K / ℚ`. -/
theorem localAddChar_mul_eq_one_iff (x : LocField w) :
    (∀ y ∈ LocInt w, localAddChar K w (x * y) = 1) ↔
      ∀ d : 𝓞 K, d ∈ differentIdeal ℤ (𝓞 K) →
        x * algebraMap K (LocField w) (d : K) ∈ LocInt w := by
  refine ⟨fun h d hd ↦ mul_mem_LocInt_of_localAddChar_eq_one K w x
    (fun y ↦ h _ (mem_Ô.1 (algebraMap_mem_Ô.2 y.2) w)) d hd, fun h y hy ↦ ?_⟩
  refine localAddChar_eq_one_of_mul_mem K w (x * y) fun d hd ↦ ?_
  have h1 : x * y * algebraMap K (LocField w) (d : K) =
      x * algebraMap K (LocField w) (d : K) * y := by ring
  rw [h1]
  exact mul_mem (h d hd) hy

end ERH.Colmez
