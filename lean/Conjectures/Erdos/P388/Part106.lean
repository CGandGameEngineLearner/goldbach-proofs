import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.MatrixApprox.Basic
import Conjectures.Erdos.P388.Part012
import Conjectures.Erdos.P388.Part047
import Conjectures.Erdos.P388.Part093
import Conjectures.Erdos.P388.Part105

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.GammaAssigned
section FileGammaAssigned
section
noncomputable section

namespace Consecutive.Gamma

open NumberField Consecutive.Flat
open OAI.NumberTheory.Transcendence.Arith (PPlace FinPlace)

variable {K : Type} [Field K] [NumberField K] {p b : ℕ} [Fact p.Prime]
    {z : ℤ_[p]}

def TestsAt (z : ℤ_[p]) (i : GroupField z →ₐ[ℚ] K)
    (b : ℕ) (helper reference : 𝓞 K) : Prop :=
  ∀ (v : PPlace K p) (ρ : Assigned z v), ρ.hom = i →
    v.val.abv ((reference : K) - (helper : K)) ≤ v.val.abv ((p : K)^b)

theorem tests_of_red (i : GroupField z →ₐ[ℚ] K)
    (u v : 𝓞 (GroupField z)) (he : groupReduction z b u = groupReduction z b v) :
    TestsAt z i b (RingOfIntegers.mapRingHom i.toRingHom u)
      (RingOfIntegers.mapRingHom i.toRingHom v) := by
  intro w ρ hρ
  subst i
  exact Assigned.abv_sub_le ρ he.symm

theorem tests_for_product {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p)
    {X I : Type} (target : X → 𝓞 K) (helper : I → X → 𝓞 K)
    (cover : ∀ p : ℕ, ∀ hp' : p ∈ S, let _ : Fact p.Prime := ⟨hp p hp'⟩
      ∀ w : PPlace K p, ∃ (i : I) (z : ℤ_[p]) (ρ : Assigned z w),
        ∀ x, TestsAt z ρ.hom b (helper i x) (target x)) :
    ∀ w : FinPlace K, w.abv ((↑(∏ p ∈ S, (p : ℤ)^b) : K)) < 1 →
      ∃ i, ∀ x, w.abv ((target x : K) - (helper i x : K)) ≤
        w.abv ((↑(∏ p ∈ S, (p : ℤ)^b) : K)) := by
  apply local_match (T := fun x => (target x : K)) (V := fun i x => (helper i x : K)) hp
  intro p h w
  let : Fact p.Prime := ⟨hp p h⟩
  obtain ⟨i, z, ρ, hρ⟩ := cover p h w
  exact ⟨i, fun x => hρ x w ρ rfl⟩

end Consecutive.Gamma
end
end
end FileGammaAssigned

-- Runs.GammaLeakage
section FileGammaLeakage
section
noncomputable section

namespace Consecutive.Gamma.Correction

open OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Transport.Hermite
  OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
  OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Transport (discrepancy discrepancy_apply discrepancy_mul)

variable {m ν b M p : ℕ} [Fact p.Prime] {V : Type} {P : Packet V p}
    {x y : Slot m ν → V} {cost C : ℝ}
    {U W : Matrix (Slot m ν) (Slot m ν) (ZMod p)}

def ConstantAtNodes (x : Slot m ν → V) : Prop :=
  ∀ i j : Slot m ν, i.1 = j.1 → x i = x j

theorem discrepancy_node (P : Packet V p) (hx : ConstantAtNodes x) (hU : NodeLocal U) :
    discrepancy (P.F ∘ x) (P.F ∘ x) U = 0 := by
  ext i j
  by_cases h : i.1.1 = j.1.1
  · simp [discrepancy_apply, hx _ _ h]
  · simp [discrepancy_apply, hU _ _ h]

theorem leaks_left (h : Leaks P x y U cost) (hy : ConstantAtNodes y) (hW : NodeLocal W) :
    Leaks P x y (W * U) cost := by
  rw [Leaks, discrepancy_mul _ (P.F ∘ y), discrepancy_node P hy hW, Matrix.zero_mul, add_zero]
  exact LowRank.mul_left h _

theorem leaks_right (h : Leaks P x y U cost) (hx : ConstantAtNodes x) (hW : NodeLocal W) :
    Leaks P x y (U * W) cost := by
  rw [Leaks, discrepancy_mul _ (P.F ∘ x), discrepancy_node P hx hW, Matrix.mul_zero, zero_add]
  exact LowRank.mul_right h _

theorem bad_card (m ν b : ℕ) (V : Type) [Fintype V] :
    Fintype.card {i : Slot m ν × V // ν < i.1.2.val + b} ≤ m * b * Fintype.card V := by
  let g : {i : Slot m ν × V // ν < i.1.2.val + b} → (Fin m × Fin b) × V :=
    fun i => ((i.val.1.1, ⟨ν - 1 - i.val.1.2.val, by have := i.property; omega⟩), i.val.2)
  have hi : Function.Injective g := by
    intro i j e
    simp only [g, Prod.mk.injEq, Fin.mk.injEq] at e
    exact Subtype.ext (Prod.ext (Prod.ext e.1.1 (Fin.ext (by omega))) e.2)
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective g hi

theorem leaks_patch (h : Leaks P x y U cost) (hν : 0 < ν)
    (hd : (Fintype.card P.V : ℝ) ≤ C * Fintype.card P.B)
    (he : ∀ i j : Slot m ν, i.2.val + b ≤ ν → W i j = U i j) :
    Leaks P x y W (cost + (b : ℝ) / ν * C) := by
  let D := discrepancy (P.F ∘ x) (P.F ∘ y) W - discrepancy (P.F ∘ x) (P.F ∘ y) U
  have hbad : LowRank ((b : ℝ) / ν * C * Fintype.card (Slot m ν) * Fintype.card P.B) D := by
    refine (LowRank.of_rows (fun i => ν < i.1.2.val + b) ?_).mono ?_
    · intro i j hi
      simp only [D, Matrix.sub_apply, discrepancy_apply, he _ _ (le_of_not_gt hi), sub_self]
    · apply (Nat.cast_le.mpr (bad_card m ν b P.V)).trans
      rw [Nat.cast_mul, Nat.cast_mul, show Fintype.card (Slot m ν) = m * ν by simp [OAI.NumberTheory.ABC.Transport.Hermite.Slot],
        Nat.cast_mul]
      apply (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (m : ℝ) * b)).trans
      exact le_of_eq (by field_simp)
  rw [Leaks, add_mul, add_mul]
  have hs := LowRank.add h hbad
  simpa only [D, add_sub_cancel] using hs

theorem leaks_corrected {R : Type} [CommRing R] (φ : R →+* ZMod M)
    (ρ : R →+* ZMod p) {u : R}
    (hunit : IsUnit (matrix (m := m) (ν := ν) (0 : ZMod M)).det)
    (hx : ConstantAtNodes x) (hy : ConstantAtNodes y)
    (h : Leaks P x y (matrix (ρ u)) cost) (hν : 0 < ν)
    (hd : (Fintype.card P.V : ℝ) ≤ C * Fintype.card P.B) :
    Leaks P x y ((corrected m ν b φ u).map ρ) (cost + (b : ℝ) / ν * C) := by
  have hmix : Leaks P x y ((mixed (m := m) (ν := ν) φ u).map ρ) cost := by
    rw [mixed, Matrix.map_mul, Matrix.map_mul, matrix_map]
    have hl : NodeLocal (mix (m := m) (ν := ν) (φ u)) := mix_off _
    exact leaks_right (leaks_left h hy ((hl.lift R).map ρ)) hx ((normalize_local hunit).map ρ)
  apply leaks_patch hmix hν hd
  intro i j hi
  simp [corrected, patch, hi]

end Consecutive.Gamma.Correction
end
end
end FileGammaLeakage

-- Runs.FibrePack
section FileFibrePack
section
namespace Consecutive.Fibre

open Polynomial Filter Real Finset

structure LocalData (ℓ d N s : ℕ) [Fact ℓ.Prime] (x a r t : ℤ) (z : ℤ_[ℓ])
    (V B : ℝ) : Prop where
  place : Flat.Place ℓ d s x a r t z
  index_lt : N < ℓ
  clearing_coprime : ℓ.Coprime (clearing d N)
  lcm_coprime : ℓ.Coprime N.lcmUpto
  representatives : ∀ (m : ℕ) (v : ℤ), m ≤ N → ‖v‖ ≤ V →
    ∃ P : ℤ[X], Representative ℓ (2 * s) d N m x a v B P

namespace LocalData

variable {ℓ d N s : ℕ} [hℓ : Fact ℓ.Prime] {x a r t : ℤ} {z : ℤ_[ℓ]} {V B : ℝ}

theorem eval_divisible (h : Flat.Place ℓ d s x a r t z) :
    (ℓ : ℤ) ^ (2 * s) ∣ (fibrePolynomial ℤ d a).eval x := by
  have hres := h.residue
  rw [ZMod.intCast_eq_intCast_iff, Nat.cast_pow] at hres
  rw [Flat.eval_fibre_int]
  exact dvd_mul_of_dvd_right hres.dvd _

theorem congruence (h : LocalData ℓ d N s x a r t z V B)
    {m : ℕ} {v : ℤ} {P : ℤ[X]} (hr : Representative ℓ (2 * s) d N m x a v B P) :
    PadicInt.toZModPow (2 * s) (Flat.atRoot P z) =
      ((normalized d N (x + v) m : ℤ) : ZMod (ℓ ^ (2 * s))) := by
  rw [Flat.map_atRoot, h.place.reduction, Flat.atRoot_int,
    ZMod.intCast_eq_intCast_iff, Nat.cast_pow]
  exact hr.residue

theorem product_jets (h : LocalData ℓ d N s x a r t z V B) {R : Type*}
    [CommRing R] [BinomialRing R] [BinomialRing R[X]] {α : R}
    (hroot : (ascPochhammer R d).eval (α + 1) = (d.factorial : R) * (a : R))
    {ι : Type*} (I : Finset ι) (m : ι → ℕ) (v : ι → ℤ) (hm : ∀ i ∈ I, m i ≤ N)
    {j J : ℕ} (hj : j ≤ J) :
    (N.lcmUpto : R) ^ J *
        (∏ i ∈ I, normalized d N (C (α + v i) + X) (m i)).coeff j ∈
      Algebra.adjoin ℤ ({α} : Set R) := by
  apply Subalgebra.mem_toSubring.mp
  apply jetSubring_coeff_mem _ hj
  apply Subring.prod_mem
  intro i hi
  apply normalized_mem_jetSubring h.place.degree_pos _ _ (hm i hi)
  · exact Algebra.subset_adjoin (Set.mem_singleton α)
  · rw [multichoose_of_root hroot]
    exact intCast_mem _ _

end LocalData

structure SimulationSet (S : Finset ℕ) (χ A H V B : ℝ) (x D d N s : ℕ) : Prop where
  nonempty : S.Nonempty
  weight : ∀ T : ℝ, H ≤ T →
    exp (500 * χ) * T * H ≤ simOrders χ T * (S.card : ℝ) * log (A * H)
  clearing_bound : log (clearing d N : ℝ) ≤ B
  primes : ∀ ℓ ∈ S, ℓ.Prime ∧ A * H < ℓ ∧ (ℓ : ℝ) ≤ 2 * A * H ∧
    (¬ℓ ∣ D) ∧ (¬ℓ ∣ x) ∧ ¬ (ℓ : ℤ) ∣ (rising (1 : ℤ) d).derivative.eval (x : ℤ)
  local_data : ∀ ℓ ∈ S, ∀ [Fact ℓ.Prime], ∃ (a r t : ℤ) (z : ℤ_[ℓ]),
    LocalData ℓ d N s x a r t z V B

theorem simulation_sets {ε δ : ℝ} {U s : ℕ} (χ C₁ : ℝ) (hU : 0 < U) (hs : 0 < s)
    (hε : 0 < ε) (hε' : ε < 1 / 2) (hδ : 0 < δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ k : ℕ in atTop, ∀ (x D : ℕ) (H : ℝ),
      k ≤ x → 0 < D → D ≤ (x + k) ^ k → k * log x ≤ H →
      let d := fibreDegree ε k
      SimulationSet (simPrimes ⌊A * H⌋₊ (excluded D x d)) χ A H (C₁ * k)
        ((U * ε + δ) * H) x D d (U * k) s := by
  obtain ⟨A, hA, hsel⟩ := simulation_prime_selection χ 6
  obtain ⟨H₀, hsel⟩ := eventually_atTop.1 hsel
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_log_clearing_le hU hε hε' hδ,
    eventually_size_controls U (max H₀ (max (2 * A) s)),
    eventually_representatives (C₁ := C₁) s hU hε hε' hδ hA] with k hk hc hu hr
  intro x D H hx hD hD' hH d
  obtain ⟨hd, hdk, _⟩ := fibreDegree_bounds hε.le (by linarith) (show 1 ≤ k by omega)
  obtain ⟨hkH, hNH, hmax⟩ := hu x H hx hH
  obtain ⟨hH₀, hmax⟩ := max_le_iff.mp hmax
  obtain ⟨hAH, hsH⟩ := max_le_iff.mp hmax
  have hH₁ : 0 ≤ H := by linarith
  have hX := excluded_pos hD (show 0 < x by omega) hd
  have hlog : log (excluded D x d) ≤ 6 * H := by
    apply (log_excluded_le hk hx hd hdk hD hD').trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hH (by norm_num)
  obtain ⟨hne, hpr, hw⟩ := hsel H hH₀ (excluded D x d) hX hlog
  refine ⟨hne, hw, ?_, ?_, ?_⟩
  · apply hc.trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hkH (by positivity)
  · intro ℓ hℓ
    obtain ⟨hp, h₁, h₂, h₃⟩ := hpr ℓ hℓ
    exact ⟨hp, h₁, h₂, not_dvd_excluded h₃⟩
  · intro ℓ hℓ inst
    obtain ⟨hp, h₁, h₂, h₃⟩ := hpr ℓ hℓ
    have hHℓ := (le_mul_of_one_le_left hH₁ hA).trans_lt h₁
    have hNℓ : U * k < ℓ := by exact_mod_cast hNH.trans_lt hHℓ
    have hsℓ : s < ℓ := by exact_mod_cast hsH.trans_lt hHℓ
    have hdℓ := (hdk.trans (Nat.le_mul_of_pos_left k hU)).trans_lt hNℓ
    have hder := (not_dvd_excluded h₃).2.2
    obtain ⟨a, r, t, z, hz⟩ := Flat.exists_place hd hdℓ hs hsℓ hder
    refine ⟨a, r, t, z, hz, hNℓ, coprime_clearing hp hNℓ _, ?_, ?_⟩
    · exact hp.coprime_iff_not_dvd.mpr (fun h =>
        hNℓ.not_ge (hp.dvd_factorial.mp (h.trans (Nat.lcmUpto_dvd_factorial _))))
    · exact hr H x a ℓ hAH hkH hp hNℓ h₂ hz.parameter.1 hz.parameter.2
        (LocalData.eval_divisible hz)

end Consecutive.Fibre
end
end FileFibrePack
