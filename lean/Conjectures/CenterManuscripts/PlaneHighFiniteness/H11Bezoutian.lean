import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/PlaneModel/Bezoutian.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open MvPolynomial Module Submodule SetLike TensorProduct Algebra.TensorProduct

variable {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype ι] {𝒥 : ℕ → Submodule K S}
  {d : ℕ}

namespace PlaneModel

variable {H : MvPolynomial (Fin 2) K} {e : ι → MvPolynomial (Fin 2) K} {w : ι → ℕ}

def cross {T : Type} [CommRing T] (a b : Fin 2 → T) : T := a 0 * b 1 - a 1 * b 0

theorem cross_mem [GradedMonoid 𝒥] {a b : Fin 2 → S} {i j : ℕ} (ha : ∀ l, a l ∈ 𝒥 i)
    (hb : ∀ l, b l ∈ 𝒥 j) : cross a b ∈ 𝒥 (i + j) :=
  sub_mem (mul_mem_graded (ha 0) (hb 1)) (mul_mem_graded (ha 1) (hb 0))

def IsIndependentMod (w : ι → ℕ) (G : MvPolynomial (Fin 2) K) (e : ι → MvPolynomial (Fin 2) K) :
    Prop :=
  ∀ x : ι → MvPolynomial (Fin 2) K, (∀ l, (x l).totalDegree ≤ w l) → G ∣ x ⬝ᵥ e → ∀ l, G ∣ x l

theorem IsIndependentMod.pow (h : IsIndependentMod w H e) (ne : H ≠ 0) (i : ℕ) :
    IsIndependentMod w (H ^ i) e := by

  induction i with
  | zero => simp [IsIndependentMod]
  | succ i ih =>
    intro x x_le (relation : H ^ (i + 1) ∣ x ⬝ᵥ e)
    have dvd : ∀ l, H ∣ x l := h x x_le ((dvd_pow_self H i.succ_ne_zero).trans relation)
    choose y y_le hy using fun l ↦
      exists_totalDegree_le_and_eq_mul_of_dvd (dvd l) (le_add_right (x_le l))
    obtain rfl : x = H • y := funext hy
    simp only [smul_dotProduct, Pi.smul_apply, smul_eq_mul, pow_succ', mul_dvd_mul_iff_left ne]
      at relation ⊢
    exact ih y y_le relation

theorem IsIndependentMod.exists_dual_apply_cross_ne_zero {b : ℕ}
    (independent : IsIndependentMod (b + 1 + w ·) H e) (ne : H ≠ 0) {p : Fin 2 → K} {ε : ι → K}
    {l₀ : ι} (one : ε l₀ = 1)
    {u h α : Fin 2 → MvPolynomial (Fin 2) K} (hu : u = fun i ↦ X i - C (p i))
    (hh : ∀ i, (h i).totalDegree ≤ b + 1) (H_eq : H = u ⬝ᵥ h) (e_eq : ∑ l, ε l • e l = u ⬝ᵥ α) :
    ∃ ρ : Dual K (MvPolynomial (Fin 2) K), ρ (cross h α) ≠ 0 ∧ (∀ v, ρ (H * v) = 0) ∧
      ∀ l v, v.totalDegree ≤ b + w l → ρ (e l * v) = 0 := by

  classical
  let V := pi .univ fun l ↦ restrictTotalDegree (Fin 2) K (b + w l)
  let W := (LinearMap.mulLeft K H).range ⊔ V.map ((dotProductBilin K K).flip e)
  suffices notMem : cross h α ∉ W by
    obtain ⟨ρ, ρ_ne, kills⟩ := exists_le_ker_of_notMem notMem
    exact ⟨ρ, ρ_ne, fun v ↦ kills (mem_sup_left ⟨v, rfl⟩), fun l v le ↦ kills (mem_sup_right
      ⟨Pi.single l v,
        le_comap_single_pi _ ((mem_restrictTotalDegree ..).2 le), by simp [mul_comm]⟩)⟩
  rw [mem_sup]
  rintro ⟨_, ⟨q, rfl⟩, _, ⟨x, low, rfl⟩, eq : H * q + x ⬝ᵥ e = cross h α⟩

  have divides (i) {a : MvPolynomial (Fin 2) K} (ha : a.totalDegree ≤ b + 1)
      (relation : H ∣ u i * x ⬝ᵥ e + a * ∑ l, ε l • e l) : H ∣ u i * x l₀ + a := by
    let y (l) := u i * x l + ε l • a
    have y_le (l) : (y l).totalDegree ≤ b + 1 + w l := by
      grw [totalDegree_add, totalDegree_mul, totalDegree_smul_le, ha, hu, totalDegree_sub_C_le,
        totalDegree_X, (mem_restrictTotalDegree ..).1 (low l trivial)]
      omega
    have sum_eq : y ⬝ᵥ e = u i * x ⬝ᵥ e + a * ∑ l, ε l • e l := by
      simp [y, dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    simpa [y, one] using independent y y_le (sum_eq ▸ relation) l₀

  simp only [dotProduct, Fin.sum_univ_two] at H_eq e_eq
  rw [cross] at eq
  obtain ⟨q₀, eq₀ : u 0 * x l₀ + h 1 = H * q₀⟩ := divides 0 (hh 1)
    ⟨α 1 - u 0 * q, by linear_combination u 0 * eq + h 1 * e_eq - α 1 * H_eq⟩
  obtain ⟨q₁, eq₁ : u 1 * x l₀ + -h 0 = H * q₁⟩ := divides 1 ((totalDegree_neg _).trans_le (hh 0))
    ⟨-α 0 - u 1 * q, by linear_combination u 1 * eq - h 0 * e_eq + α 0 * H_eq⟩

  have unit : u 1 * q₀ - u 0 * q₁ = 1 :=
    mul_left_cancel₀ ne (by linear_combination u 0 * eq₁ - u 1 * eq₀ - H_eq)
  simpa [hu] using congr(eval p $unit)

variable (𝒥) in

def VanishesAtInfinity (z : Fin 2 → S) (a b : S) (n j : ℕ) (y : S) : Prop :=
  ∀ φ : MvPolynomial (Fin 2) K, φ.totalDegree ≤ j →
    ∃ r ∈ 𝒥 (2 * j), ∃ q ∈ 𝒥 (2 * j), aeval z φ * y - a * r - b * q ∈ 𝒥 n

variable (𝒥) in

noncomputable def tensorWeightLE (d : ℕ) : Submodule K (S ⊗[K] MvPolynomial (Fin 2) K) :=
  span K {x | ∃ i, ∃ s ∈ 𝒥 i, ∃ u, i + u.totalDegree ≤ d ∧ s ⊗ₜ u = x}

theorem tmul_mem_tensorWeightLE {i s u} (hs : s ∈ 𝒥 i) (le : i + u.totalDegree ≤ d) :
    s ⊗ₜ u ∈ tensorWeightLE 𝒥 d :=
  subset_span ⟨i, s, hs, u, le, rfl⟩

theorem totalDegree_productMap_le (π : S →ₐ[K] K) {P} (hP : P ∈ tensorWeightLE 𝒥 d) :
    (productMap ((Algebra.ofId K _).comp π) (.id K _) P).totalDegree ≤ d := by
  induction hP using span_induction with
  | mem _ hx =>
    obtain ⟨i, s, -, u, le, rfl⟩ := hx
    simpa [C_mul'] using (totalDegree_smul_le ..).trans (le_of_add_le_right le)
  | zero => simp
  | add => grw [map_add, totalDegree_add, max_le ‹_› ‹_›]
  | smul => grw [map_smul, totalDegree_smul_le, ‹totalDegree _ ≤ d›]

variable [GradedMonoid 𝒥]

instance : GradedMonoid (tensorWeightLE 𝒥) where
  one_mem := tmul_mem_tensorWeightLE (one_mem_graded 𝒥) (by simp)
  mul_mem i j x y hx hy := by
    refine (span_mul_span ..).trans_le (span_le.2 ?_) (mul_mem_mul hx hy)
    rintro _ ⟨_, ⟨i, s, hs, u, hu, rfl⟩, _, ⟨j, s', hs', u', hu', rfl⟩, rfl⟩
    simpa using tmul_mem_tensorWeightLE (mul_mem_graded hs hs') (by lia [totalDegree_mul u u'])

variable (mono : Monotone 𝒥)
include mono

theorem baseChange_mul_mem {ρ : Dual K (MvPolynomial (Fin 2) K)} {s u i n P} (hs : s ∈ 𝒥 i)
    (hP : P ∈ tensorWeightLE 𝒥 d) (kills : ∀ v, v.totalDegree + n < i + d → ρ (u * v) = 0) :
    ρ.baseChange S (s ⊗ₜ u * P) ∈ 𝒥 n := by

  let L := (ρ.baseChange S).restrictScalars K ∘ₗ .mulLeft K (s ⊗ₜ u)
  refine (span_le (p := (𝒥 n).comap L)).2 ?_ hP
  rintro _ ⟨i', s', hs', v, le, rfl⟩
  obtain lt | ge := lt_or_ge (v.totalDegree + n) (i + d)
  · simp [L, kills v lt]
  · simpa [L] using smul_mem _ _ (mono (by omega) (mul_mem_graded hs hs'))

variable {z : Fin 2 → S} (hz : ∀ i, z i ∈ 𝒥 1)
include hz

omit mono in

theorem exists_sub_eq_dotProduct {P} (hP : P ∈ tensorWeightLE 𝒥 d) :
    ∃ m, (∀ i, m i ∈ tensorWeightLE 𝒥 d) ∧
      P - productMap (.id K S) (aeval z) P ⊗ₜ 1 = (fun i ↦ 1 ⊗ₜ X i - z i ⊗ₜ 1) ⬝ᵥ m := by

  set U : Fin 2 → S ⊗[K] MvPolynomial (Fin 2) K := fun i ↦ 1 ⊗ₜ X i - z i ⊗ₜ 1
  let V := (pi .univ fun _ ↦ tensorWeightLE 𝒥 d).map (dotProductBilin K K U)
  let Δ := .id - (includeLeft.comp (productMap (.id K S) (aeval z))).toLinearMap
  suffices Δ P ∈ V from this.imp fun m hm ↦ ⟨(hm.1 · trivial), hm.2.symm⟩

  have monomial_mem (n a) :
      ∀ i, ∀ s ∈ 𝒥 i, i + (monomial n a).totalDegree ≤ d → Δ (s ⊗ₜ monomial n a) ∈ V := by
    refine induction_on_monomial (fun a _ _ _ _ ↦ ?_) (fun u j ih i s hs le ↦ ?_) n a
    · simp [Δ, C_eq_smul_one, smul_tmul']
    obtain rfl | ne := eq_or_ne u 0
    · simp
    rw [totalDegree_mul_of_isDomain ne (X_ne_zero j), totalDegree_X] at le

    have step : Δ (s ⊗ₜ (u * X j)) = U j * s ⊗ₜ u + Δ ((s * z j) ⊗ₜ u) := by
      simp [Δ, U, mul_sub, mul_comm, mul_assoc]
    have first : U j * s ⊗ₜ u ∈ V := ⟨Pi.single j (s ⊗ₜ u),
      le_comap_single_pi _ (tmul_mem_tensorWeightLE hs (by omega)), by simp⟩
    exact step ▸ add_mem first (ih _ _ (mul_mem_graded hs (hz j)) (by omega))

  refine (span_le (p := V.comap Δ)).2 ?_ hP
  rintro _ ⟨i, s, hs, u, le, rfl⟩
  rw [u.as_sum, tmul_sum]
  exact sum_mem fun n hn ↦ monomial_mem n _ i s hs <| le.trans' <| add_le_add_right ((totalDegree_monomial_le ..).trans (le_totalDegree hn)) i

theorem IsIndependentMod.exists_vanishingAtInfinity {g c n κ : ℕ} (hn : g + c ≤ n)
    (independent : IsIndependentMod (κ + g + 1 + w ·) H e) (ne : H ≠ 0) (hH : H.totalDegree ≤ g)
    (he : ∀ l, w l + (e l).totalDegree ≤ c) {ζ : ι → S} (hζ : ∀ l, ζ l ∈ 𝒥 (w l)) {E : S}
    (hE : E = ∑ l, ζ l * aeval z (e l)) (π : S →ₐ[K] K) {l₀ : ι} (one : π (ζ l₀) = 1) :
    ∃ y ∈ 𝒥 n, π y ≠ 0 ∧ VanishesAtInfinity 𝒥 z E (aeval z H) n (n + κ) y := by

  have values {f : MvPolynomial (Fin 2) K} {d} (hf : f.totalDegree ≤ d) : aeval z f ∈ 𝒥 d :=
    aeval_mem_of_mem_weightLE 𝒥 mono hz (mem_weightLE_one_iff_totalDegree_le.2 hf)
  have E_mem : E ∈ 𝒥 c :=
    hE ▸ sum_mem fun l _ ↦ mono (he l) (mul_mem_graded (hζ l) (values le_rfl))
  obtain off | root := ne_or_eq (π (aeval z H)) 0
  · exact ⟨_, values (by omega), off, fun φ hφ ↦
      ⟨0, zero_mem _, aeval z φ, values (by omega), by simp [mul_comm]⟩⟩
  obtain off | root' := ne_or_eq (π E) 0
  · exact ⟨E, mono (by omega) E_mem, off, fun φ hφ ↦
      ⟨aeval z φ, values (by omega), 0, zero_mem _, by simp [mul_comm]⟩⟩

  let F := tensorWeightLE 𝒥
  let U (i) : S ⊗[K] MvPolynomial (Fin 2) K := 1 ⊗ₜ X i - z i ⊗ₜ 1
  have expand {f d} (hf : f.totalDegree ≤ d) :
      ∃ m, (∀ i, m i ∈ F d) ∧ 1 ⊗ₜ f - aeval z f ⊗ₜ 1 = U ⬝ᵥ m := by
    simpa using exists_sub_eq_dotProduct hz (tmul_mem_tensorWeightLE (one_mem_graded 𝒥) (by simpa))
  obtain ⟨h, h_mem, H_eq⟩ := expand hH
  obtain ⟨α, α_mem, E_eq⟩ : ∃ α, (∀ i, α i ∈ F c) ∧ ∑ l, ζ l ⊗ₜ e l - E ⊗ₜ 1 = U ⬝ᵥ α := by
    simpa [hE] using exists_sub_eq_dotProduct hz
      (sum_mem (t := .univ) fun l _ ↦ tmul_mem_tensorWeightLE (hζ l) (he l))

  let atPoint := productMap ((Algebra.ofId K (MvPolynomial (Fin 2) K)).comp π) (.id K _)
  have H_at : H = (fun i ↦ X i - C (π (z i))) ⬝ᵥ (atPoint <| h ·) := by
    simpa [atPoint, U, dotProduct, root] using congr(atPoint $H_eq)
  have E_at : ∑ l, π (ζ l) • e l = (fun i ↦ X i - C (π (z i))) ⬝ᵥ (atPoint <| α ·) := by
    simpa [atPoint, U, dotProduct, root', C_mul'] using congr(atPoint $E_eq)
  obtain ⟨ρ, ρ_ne, kills_H, kills_e⟩ := independent.exists_dual_apply_cross_ne_zero ne one rfl
    (fun i ↦ (totalDegree_productMap_le π (h_mem i)).trans (by omega)) H_at E_at

  let ρ' := ρ.baseChange S
  have low {P d j} (hP : P ∈ F d) (u) (le : d ≤ j) : ρ' (1 ⊗ₜ u * P) ∈ 𝒥 j :=
    baseChange_mul_mem mono (one_mem_graded 𝒥) hP (by omega)
  have low₁ {P d j} (hP : P ∈ F d) (le : d ≤ j) : ρ' P ∈ 𝒥 j := one_mul P ▸ low hP 1 le
  have B_mem : cross h α ∈ F (g + c) := cross_mem h_mem α_mem
  have value (P) : π (ρ' P) = ρ (atPoint P) := by
    induction P with
    | tmul s u => simp [ρ', atPoint, C_mul', mul_comm (ρ u)]
    | add => simp [*]
  have y_ne : π (ρ' (cross h α)) ≠ 0 := by simpa [value, cross] using ρ_ne
  refine ⟨_, low₁ B_mem hn, y_ne, fun φ hφ ↦ ?_⟩

  obtain ⟨m, m_mem, φ_eq : 1 ⊗ₜ φ - aeval z φ ⊗ₜ 1 = U ⬝ᵥ m⟩ := expand hφ
  have r_mem : cross h m ∈ F (g + (n + κ)) := cross_mem h_mem m_mem
  have q_mem : cross m α ∈ F (n + κ + c) := cross_mem m_mem α_mem
  have cramer : aeval z φ ⊗ₜ 1 * cross h α - E ⊗ₜ 1 * cross h m - aeval z H ⊗ₜ 1 * cross m α =
      1 ⊗ₜ φ * cross h α - (∑ l, ζ l ⊗ₜ e l) * cross h m - 1 ⊗ₜ H * cross m α := by
    linear_combination (norm := grind [cross, dotProduct, Fin.sum_univ_two])
      cross m α * H_eq + cross h m * E_eq - cross h α * φ_eq

  have linear (s P) : ρ' (s ⊗ₜ 1 * P) = s * ρ' P := by
    have hs : s ⊗ₜ[K] (1 : MvPolynomial (Fin 2) K) * P = s • P := by
      exact (Algebra.smul_def s P).symm
    rw [hs, map_smul, smul_eq_mul]
  have identity : aeval z φ * ρ' (cross h α) - E * ρ' (cross h m) - aeval z H * ρ' (cross m α) =
      ρ' (1 ⊗ₜ φ * cross h α) - ∑ l, ρ' (ζ l ⊗ₜ e l * cross h m) - ρ' (1 ⊗ₜ H * cross m α) := by
    simpa only [map_sub, linear, Finset.sum_mul, map_sum] using congr(ρ' $cramer)
  have E_term (l) : ρ' (ζ l ⊗ₜ e l * cross h m) ∈ 𝒥 n :=
    baseChange_mul_mem mono (hζ l) r_mem fun v _ ↦ kills_e l v (by omega)
  have H_term : ρ' (1 ⊗ₜ H * cross m α) ∈ 𝒥 n :=
    baseChange_mul_mem mono (one_mem_graded 𝒥) q_mem fun v _ ↦ kills_H v
  exact ⟨_, low₁ r_mem (by omega), _, low₁ q_mem (by omega),
    identity ▸ sub_mem (sub_mem (low B_mem φ hn) (sum_mem fun l _ ↦ E_term l)) H_term⟩

end PlaneModel
