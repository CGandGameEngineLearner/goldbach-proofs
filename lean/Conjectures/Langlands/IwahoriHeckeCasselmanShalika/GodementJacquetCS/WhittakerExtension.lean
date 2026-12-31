
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.WhittakerIwasawa


/-!
# From the dominant chamber to the whole group

Diagonal entries of a triangular integral change of basis determine
the coweight. For a dominant coweight the ambiguity in the unipotent
factor has integral superdiagonal. Thus the character-weighted value
is independent of every choice in Iwasawa decomposition.
-/

noncomputable section
open Finset Matrix

namespace LanglandsAutomorphic.GodementJacquetCS.Whittaker

variable {F : Type*} [Field F] {n q : ℕ} {O : Subring F} {π : F}

variable {u v : GroupOf n F}

theorem upper_product (hu : unipotent u) (hv : unipotent v)
    (i j : Fin n) (h : j ≤ i) :
    (u * v).val i j = v.val i j := by
  rw [Units.val_mul, Matrix.mul_apply, sum_eq_single_of_mem i (mem_univ i)]
  · rw [hu.1, one_mul]
  intro k _ hki
  rcases hki.lt_or_gt with h'|h'
  · rw [hu.2 _ _ h', zero_mul]
  · rw [hv.2 _ _ (lt_of_le_of_lt h h'), mul_zero]

theorem upper_mul (hu : unipotent u) (hv : unipotent v) : unipotent (u * v) :=
  ⟨fun i => (upper_product hu hv i i le_rfl).trans (hv.1 i),
   fun i j h => (upper_product hu hv i j h.le).trans (hv.2 _ _ h)⟩

theorem upper_one : unipotent (1 : GroupOf n F) := by
  constructor
  · intro i
    simp
  · intro i j hij
    simp [hij.ne']

theorem upper_inv (hu : unipotent u) : unipotent u⁻¹ := by
  have aux (d : ℕ) (hd : d ≤ n) : ∀ i j : Fin n, d ≤ i.val → j ≤ i →
      u.inv i j = (1 : Mat n F) i j := by
    induction hd using Nat.decreasingInduction with
    | self => intro i j hi _; omega
    | of_succ d hd ih =>
      intro i j hi hj
      conv_rhs => rw [← Units.val_inv u, Matrix.mul_apply]
      rw [sum_eq_single_of_mem i (mem_univ i)]
      · rw [hu.1, one_mul]
      intro k _ hki
      rcases hki.lt_or_gt with h|h
      · rw [hu.2 _ _ h, zero_mul]
      · rw [ih k j (by omega) (by omega), Matrix.one_apply, ite_eq_right (by omega), mul_zero]
  constructor
  · intro i
    exact (aux 0 (Nat.zero_le _) i i (Nat.zero_le _) le_rfl).trans (Matrix.one_apply_eq _)
  · intro i j h
    exact (aux 0 (Nat.zero_le _) i j (Nat.zero_le _) h.le).trans (Matrix.one_apply_ne h.ne')

theorem upper_simple (hu : unipotent u) (hv : unipotent v)
    (i j : Fin n) (h : i.val + 1 = j.val) :
    (u * v).val i j = u.val i j + v.val i j := by
  rw [Units.val_mul, Matrix.mul_apply, ← sum_erase_add _ _ (mem_univ i)]
  have hji : j ≠ i := by omega
  rw [sum_eq_single_of_mem j (mem_erase.mpr ⟨hji, mem_univ _⟩), hu.1, hv.1, one_mul, mul_one]
  intro k hk hkj
  have hki := (mem_erase.mp hk).1
  rcases hki.lt_or_gt with h'|h'
  · rw [hu.2 _ _ h', zero_mul]
  · rw [hv.2 k j (by omega), mul_zero]

theorem simple_mul (hu : unipotent u) (hv : unipotent v) :
    simpleSum (u * v) = simpleSum u + simpleSum v := by
  unfold simpleSum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split
  · next h => exact upper_simple hu hv i j h
  · exact (zero_add _).symm

/-- A diagonal compression is integral only in the indicated direction. -/
theorem weight_le (hπ : π ≠ 0) (hO : π ∈ O) (hn : π⁻¹ ∉ O)
    (hu : unipotent u) (hv : unipotent v)
    {μ ν : Fin n → ℤ} (h : (u * torus hπ μ)⁻¹ * (v * torus hπ ν) ∈ compact O n) :
    ∀ i, μ i ≤ ν i := by
  intro i
  rw [DivisionMonoid.mul_inv_rev, mul_assoc, ← mul_assoc u⁻¹] at h
  have hi := h.1 i i
  change (diagonal (fun a => (π ^ μ a)⁻¹) *
    ((u⁻¹ * v).val * diagonal (fun a => π ^ ν a))) i i ∈ O at hi
  rw [diagonal_mul, mul_diagonal, (upper_mul (upper_inv hu) hv).1, one_mul, ← zpow_neg,
    ← zpow_add₀ hπ] at hi
  have := nonnegative_power hπ hO hn hi
  omega

/-- Integral ambiguity in the simple-root coordinates in the
dominant chamber. -/
theorem phase_integral (hπ : π ≠ 0) (hO : π ∈ O) {μ : Fin n → ℤ}
    (hm : Antitone μ) (h : (u * torus hπ μ)⁻¹ * (v * torus hπ μ) ∈ compact O n) :
    simpleSum (u⁻¹ * v) ∈ O := by
  rw [DivisionMonoid.mul_inv_rev, mul_assoc, ← mul_assoc u⁻¹] at h
  apply O.sum_mem
  intro i _
  apply O.sum_mem
  intro j _
  split
  · next hadj =>
    have hi := h.1 i j
    change (diagonal (fun a => (π ^ μ a)⁻¹) *
      ((u⁻¹ * v).val * diagonal (fun a => π ^ μ a))) i j ∈ O at hi
    rw [diagonal_mul, mul_diagonal, mul_left_comm, ← zpow_neg, ← zpow_add₀ hπ] at hi
    have e := O.mul_mem hi (zpow_mem hO (sub_nonneg.mpr (hm (show i ≤ j by omega))))
    rwa [mul_assoc, ← zpow_add₀ hπ, show -μ i + μ j + (μ i - μ j) = 0 by omega,
      zpow_zero, mul_one] at e
  · exact O.zero_mem

variable {ψ : F → ℂ} {W : GroupOf n F → ℂ}

theorem consistency (hπ : π ≠ 0) (hO : π ∈ O) (hn : π⁻¹ ∉ O)
    (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (triv : ∀ x ∈ O, ψ x = 1)
    {f : (Fin n → ℤ) → ℂ} (off : ∀ μ, ¬Antitone μ → f μ = 0)
    (hu : unipotent u) (hv : unipotent v) {μ ν : Fin n → ℤ} {k l : GroupOf n F}
    (hk : k ∈ compact O n) (hl : l ∈ compact O n)
    (he : u * torus hπ μ * k = v * torus hπ ν * l) :
    ψ (simpleSum u) * f μ = ψ (simpleSum v) * f ν := by
  have h : (u * torus hπ μ)⁻¹ * (v * torus hπ ν) ∈ compact O n := by
    rw [← (mul_inv_eq_iff_eq_mul.mpr he), ← mul_assoc, inv_mul_cancel_left]
    exact (compact O n).mul_mem hk ((compact O n).inv_mem hl)
  have h' := (compact O n).inv_mem h
  rw [DivisionMonoid.mul_inv_rev, inv_inv] at h'
  have hmn : μ = ν := funext fun i =>
    le_antisymm (weight_le hπ hO hn hu hv h i) (weight_le hπ hO hn hv hu h' i)
  subst ν
  by_cases hm : Antitone μ
  · have eq : simpleSum v = simpleSum u + simpleSum (u⁻¹ * v) := by
      rw [← simple_mul hu (upper_mul (upper_inv hu) hv), mul_inv_cancel_left]
    rw [eq, add, triv _ (phase_integral hπ hO hm h), mul_one]
  · rw [off μ hm, mul_zero, mul_zero]

/-- Every function supported on dominant coweights has an equivariant
extension to the group. -/
theorem extend (hπ : π ≠ 0) (hO : π ∈ O) (hn : π⁻¹ ∉ O) (hd : discrete O π)
    (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (triv : ∀ x ∈ O, ψ x = 1)
    {f : (Fin n → ℤ) → ℂ} (off : ∀ μ, ¬Antitone μ → f μ = 0) :
    ∃ W : GroupOf n F → ℂ, Spherical O ψ W ∧ ∀ μ, W (torus hπ μ) = f μ := by
  choose u hu m k hk he using iwasawa (n := n) hπ hO hn hd
  let W (g : GroupOf n F) := ψ (simpleSum (u g)) * f (m g)
  have spec (v : GroupOf n F) (hv : unipotent v) (μ : Fin n → ℤ) (l : GroupOf n F)
      (hl : l ∈ compact O n) :
      W (v * torus hπ μ * l) = ψ (simpleSum v) * f μ :=
    consistency hπ hO hn add triv off (hu (v * torus hπ μ * l)) hv (hk (v * torus hπ μ * l)) hl
      (he (v * torus hπ μ * l)).symm
  refine ⟨W, ⟨?_, ?_⟩, ?_⟩
  · intro g l hl
    rw [he g, mul_assoc (u g * torus hπ (m g)), spec _ (hu g) _ _ ((compact O n).mul_mem (hk g) hl),
      spec _ (hu g) _ _ (hk g)]
  · intro v g hv
    rw [he g, ← mul_assoc, ← mul_assoc, spec _ (upper_mul hv (hu g)) _ _ (hk g),
      spec _ (hu g) _ _ (hk g), simple_mul hv (hu g), add, mul_assoc]
  · intro μ
    have h := spec 1 upper_one μ 1 (compact O n).one_mem
    have hs : simpleSum (1 : GroupOf n F) ∈ O := simple_integral (compact O n).one_mem
    simpa only [one_mul, mul_one, triv _ hs] using h

/-- Restriction to the diagonal is injective on spherical Whittaker
functions, without requiring eigenrelations. -/
theorem ext_torus (hπ : π ≠ 0) (hO : π ∈ O) (hn : π⁻¹ ∉ O) (hd : discrete O π)
    {V : GroupOf n F → ℂ} (hW : Spherical O ψ W) (hV : Spherical O ψ V)
    (h : ∀ μ, W (torus hπ μ) = V (torus hπ μ)) : W = V := by
  funext g
  obtain ⟨a, ha, m, k, hk, rfl⟩ := iwasawa hπ hO hn hd g
  rw [hW.right _ _ hk, hV.right _ _ hk, hW.left _ _ ha, hV.left _ _ ha, h]

end LanglandsAutomorphic.GodementJacquetCS.Whittaker
