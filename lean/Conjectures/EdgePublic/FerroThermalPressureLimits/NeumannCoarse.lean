import Mathlib
import Conjectures.EdgePublic.FerroThermalPressureLimits.PressureFn

namespace Conjectures.EdgePublic.FerroThermalPressureLimits

open scoped Classical BigOperators

/-! ### Part 6a: Coarse Neumann Boson Spectrum & Discrete Sobolev/Poincaré Helpers -/

/-- Clamped successor on `Fin M` (avoids dependent `omega` inside `Finset.filter`). -/
def finNext {M : ℕ} (x : Fin M) : Fin M :=
  ⟨min (x.val + 1) (M - 1), by have := x.isLt; omega⟩

lemma finNext_val_of_lt {M : ℕ} (x : Fin M) (h : x.val + 1 < M) : (finNext x).val = x.val + 1 := by
  dsimp [finNext]; omega

/-- 1D discrete Neumann eigenmode on `Fin M`: `cos (π * q * (x + 1/2) / M)`. -/
noncomputable def neumCos (M : ℕ) (q x : Fin M) : ℝ :=
  if q.val = 0 then (Real.sqrt (M : ℝ))⁻¹
  else Real.sqrt (2 / (M : ℝ)) * Real.cos (Real.pi * (q.val : ℝ) * ((x.val : ℝ) + 1 / 2) / (M : ℝ))

/-- Exact 1D cosine sum `∑_{x=0}^{M-1} cos (k * π * (x + 1/2) / M) = 0` for `0 < k < 2 * M`. -/
lemma sum_cos_half_eq_zero {M k : ℕ} (hM : 0 < M) (hk0 : 0 < k) (hk2 : k < 2 * M) :
    ∑ x ∈ Finset.range M, Real.cos ((k : ℝ) * Real.pi * ((x : ℝ) + 1 / 2) / (M : ℝ)) = 0 := by
  set θ : ℝ := (k : ℝ) * Real.pi / (M : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < 2 * Real.pi := by
    dsimp only [θ]; rw [div_lt_iff₀ hM_pos]
    have : (k : ℝ) < 2 * (M : ℝ) := by exact_mod_cast hk2
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin (θ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hstep : ∀ x : ℕ, 2 * Real.sin (θ / 2) * Real.cos (θ * ((x : ℝ) + 1 / 2)) =
      Real.sin (θ * ((x : ℝ) + 1)) - Real.sin (θ * (x : ℝ)) := fun x => by
    have h1 := Real.sin_add (θ * ((x : ℝ) + 1 / 2)) (θ / 2)
    have h2 := Real.sin_sub (θ * ((x : ℝ) + 1 / 2)) (θ / 2)
    have hs1 : θ * ((x : ℝ) + 1 / 2) + θ / 2 = θ * ((x : ℝ) + 1) := by ring
    have hs2 : θ * ((x : ℝ) + 1 / 2) - θ / 2 = θ * (x : ℝ) := by ring
    rw [hs1] at h1; rw [hs2] at h2; linarith
  have htele : 2 * Real.sin (θ / 2) * ∑ x ∈ Finset.range M, Real.cos (θ * ((x : ℝ) + 1 / 2)) =
      Real.sin (θ * (M : ℝ)) - Real.sin 0 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun x _ => hstep x]
    have haux : ∀ n : ℕ, ∑ x ∈ Finset.range n, (Real.sin (θ * ((x : ℝ) + 1)) - Real.sin (θ * (x : ℝ))) =
        Real.sin (θ * (n : ℝ)) - Real.sin 0 := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    exact haux M
  have hsinM : Real.sin (θ * (M : ℝ)) = 0 := by
    rw [show θ * (M : ℝ) = (k : ℝ) * Real.pi by dsimp [θ]; field_simp [hM_pos.ne'], Real.sin_nat_mul_pi]
  rw [hsinM, Real.sin_zero, sub_self] at htele
  have hzero := (mul_eq_zero.mp htele).resolve_left (mul_ne_zero two_ne_zero hsin_ne)
  rw [← hzero]
  exact Finset.sum_congr rfl fun x _ => congr_arg Real.cos (by dsimp [θ]; ring)

lemma neumCos_orthonormal {M : ℕ} (hM : 0 < M) (q₁ q₂ : Fin M) :
    ∑ x : Fin M, neumCos M q₁ x * neumCos M q₂ x = if q₁ = q₂ then 1 else 0 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsum_cos : ∀ k : ℕ, 0 < k → k < 2 * M →
      ∑ x : Fin M, Real.cos ((k : ℝ) * Real.pi * ((x.val : ℝ) + 1 / 2) / (M : ℝ)) = 0 := fun k h0 h2 => by
    rw [Fin.sum_univ_eq_sum_range (fun x => Real.cos ((k : ℝ) * Real.pi * ((x : ℝ) + 1 / 2) / (M : ℝ)))]
    exact sum_cos_half_eq_zero hM h0 h2
  by_cases h1 : q₁.val = 0 <;> by_cases h2 : q₂.val = 0
  · have heq : q₁ = q₂ := Fin.ext (h1.trans h2.symm)
    subst heq; simp only [↓reduceIte, neumCos, h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← sq, inv_pow,
      Real.sq_sqrt hM_pos.le, mul_inv_cancel₀ hM_pos.ne']
  · have hne : q₁ ≠ q₂ := fun h => h2 (h ▸ h1)
    simp only [hne, ↓reduceIte, neumCos, h1, h2]
    rw [show ∑ x : Fin M, (Real.sqrt (M : ℝ))⁻¹ * (Real.sqrt (2 / (M : ℝ)) *
          Real.cos (Real.pi * (q₂.val : ℝ) * ((x.val : ℝ) + 1 / 2) / (M : ℝ))) =
        ((Real.sqrt (M : ℝ))⁻¹ * Real.sqrt (2 / (M : ℝ))) *
          ∑ x : Fin M, Real.cos ((q₂.val : ℝ) * Real.pi * ((x.val : ℝ) + 1 / 2) / (M : ℝ)) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
    rw [hsum_cos q₂.val (Nat.pos_of_ne_zero h2) (by omega), mul_zero]
  · have hne : q₁ ≠ q₂ := fun h => h1 (h ▸ h2)
    simp only [hne, ↓reduceIte, neumCos, h1, h2]
    rw [show ∑ x : Fin M, Real.sqrt (2 / (M : ℝ)) *
          Real.cos (Real.pi * (q₁.val : ℝ) * ((x.val : ℝ) + 1 / 2) / (M : ℝ)) * (Real.sqrt (M : ℝ))⁻¹ =
        (Real.sqrt (2 / (M : ℝ)) * (Real.sqrt (M : ℝ))⁻¹) *
          ∑ x : Fin M, Real.cos ((q₁.val : ℝ) * Real.pi * ((x.val : ℝ) + 1 / 2) / (M : ℝ)) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
    rw [hsum_cos q₁.val (Nat.pos_of_ne_zero h1) (by omega), mul_zero]
  · simp only [neumCos, h1, h2, ↓reduceIte]
    have hprod : ∀ x : Fin M,
        (Real.sqrt (2 / (M : ℝ)) * Real.cos (Real.pi * (q₁.val : ℝ) * ((x.val : ℝ) + 1 / 2) / (M : ℝ))) *
        (Real.sqrt (2 / (M : ℝ)) * Real.cos (Real.pi * (q₂.val : ℝ) * ((x.val : ℝ) + 1 / 2) / (M : ℝ))) =
        (1 / (M : ℝ)) * (Real.cos (((q₁.val + q₂.val : ℕ) : ℝ) * Real.pi * ((x.val : ℝ) + 1 / 2) / (M : ℝ)) +
          Real.cos (((if q₂.val ≤ q₁.val then q₁.val - q₂.val else q₂.val - q₁.val : ℕ) : ℝ) * Real.pi * ((x.val : ℝ) + 1 / 2) / (M : ℝ))) := fun x => by
      have hsq : Real.sqrt (2 / (M : ℝ)) * Real.sqrt (2 / (M : ℝ)) = 2 / (M : ℝ) := Real.mul_self_sqrt (by positivity)
      set α := Real.pi * (q₁.val : ℝ) * ((x.val : ℝ) + 1 / 2) / (M : ℝ)
      set β := Real.pi * (q₂.val : ℝ) * ((x.val : ℝ) + 1 / 2) / (M : ℝ)
      have hcos_p : 2 * Real.cos α * Real.cos β = Real.cos (α + β) + Real.cos (α - β) := by
        rw [Real.cos_add, Real.cos_sub]; ring
      have hadd : α + β = ((q₁.val + q₂.val : ℕ) : ℝ) * Real.pi * ((x.val : ℝ) + 1 / 2) / (M : ℝ) := by
        dsimp [α, β]; push_cast; ring
      have hsub : Real.cos (α - β) =
          Real.cos (((if q₂.val ≤ q₁.val then q₁.val - q₂.val else q₂.val - q₁.val : ℕ) : ℝ) * Real.pi * ((x.val : ℝ) + 1 / 2) / (M : ℝ)) := by
        split_ifs with hle
        · congr 1; dsimp [α, β]; rw [Nat.cast_sub hle]; ring
        · rw [← Real.cos_neg]; congr 1; dsimp [α, β]; rw [Nat.cast_sub (by omega : q₁.val ≤ q₂.val)]; ring
      calc (Real.sqrt (2 / (M : ℝ)) * Real.cos α) * (Real.sqrt (2 / (M : ℝ)) * Real.cos β)
          = (1 / (M : ℝ)) * (2 * Real.cos α * Real.cos β) := by
              rw [show (Real.sqrt (2 / (M : ℝ)) * Real.cos α) * (Real.sqrt (2 / (M : ℝ)) * Real.cos β) =
                (Real.sqrt (2 / (M : ℝ)) * Real.sqrt (2 / (M : ℝ))) * Real.cos α * Real.cos β by ring, hsq]; ring
        _ = (1 / (M : ℝ)) * (Real.cos (α + β) + Real.cos (α - β)) := by rw [hcos_p]
        _ = _ := by rw [hadd, hsub]
    simp_rw [hprod]; rw [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hsum_cos (q₁.val + q₂.val) (by omega) (by omega), zero_add]
    by_cases heq : q₁ = q₂
    · subst heq; simp only [↓reduceIte, le_refl, Nat.sub_self, Nat.cast_zero, zero_mul, zero_div, Real.cos_zero]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_div_mul_cancel hM_pos.ne']
    · have hne : q₁.val ≠ q₂.val := fun h => heq (Fin.ext h)
      rw [ite_eq_right heq, hsum_cos _ (by split_ifs <;> omega) (by split_ifs <;> omega), mul_zero]

/-- Exact 1D Neumann Laplacian action on `neumCos M q` (uses `finNext`!). -/
private lemma neumCos_laplacian {M : ℕ} (hM : 0 < M) (q x : Fin M) :
    ((neumCos M q x - neumCos M q (finNext x)) +
      (neumCos M q x - neumCos M q ⟨x.val - 1, by omega⟩)) =
    (2 * (1 - Real.cos (Real.pi * (q.val : ℝ) / (M : ℝ)))) * neumCos M q x := by
  by_cases hq0 : q.val = 0
  · simp only [neumCos, hq0, ↓reduceIte, sub_self, add_zero, Nat.cast_zero, mul_zero,
      zero_div, Real.cos_zero, zero_mul]
  · simp only [neumCos, hq0, ↓reduceIte]
    set θ : ℝ := Real.pi * (q.val : ℝ) / (M : ℝ)
    have harg : ∀ y : Fin M, Real.pi * (q.val : ℝ) * ((y.val : ℝ) + 1 / 2) / (M : ℝ) = θ * ((y.val : ℝ) + 1 / 2) := fun y => by
      dsimp [θ]; ring
    have hleft : Real.cos (θ * (((⟨x.val - 1, by omega⟩ : Fin M).val : ℝ) + 1 / 2)) = Real.cos (θ * ((x.val : ℝ) + 1 / 2) - θ) := by
      by_cases hx0 : 0 < x.val
      · congr 1; dsimp only; rw [Nat.cast_sub hx0]; ring
      · have hx : x.val = 0 := by omega
        have hfp : x.val - 1 = 0 := by omega
        dsimp only; rw [hfp, hx, Nat.cast_zero, zero_add, show θ * (1 / 2) - θ = -(θ * (1 / 2)) by ring, Real.cos_neg]
    have hright : Real.cos (θ * (((finNext x).val : ℝ) + 1 / 2)) = Real.cos (θ * ((x.val : ℝ) + 1 / 2) + θ) := by
      by_cases hxM : x.val + 1 < M
      · congr 1; rw [finNext_val_of_lt x hxM]; push_cast; ring
      · have hx : x.val + 1 = M := by omega
        have hfn : (finNext x).val = x.val := by dsimp [finNext]; omega
        rw [hfn]
        have h1 : θ * ((x.val : ℝ) + 1 / 2) + θ = (q.val : ℕ) * (2 * Real.pi) - θ * ((x.val : ℝ) + 1 / 2) := by
          have hM_r : (M : ℝ) = (x.val : ℝ) + 1 := by exact_mod_cast hx.symm
          dsimp [θ]; field_simp [(Nat.cast_pos.mpr hM).ne']; rw [hM_r]; ring
        have hsin0 : Real.sin ((q.val : ℕ) * (2 * Real.pi)) = 0 := by
          rw [show (q.val : ℕ) * (2 * Real.pi) = ((2 * q.val : ℕ) : ℝ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
        rw [h1, Real.cos_sub, Real.cos_nat_mul_two_pi, hsin0]; ring
    simp_rw [harg]
    have hleft' : Real.cos (Real.pi * (q.val : ℝ) * (((x.val - 1 : ℕ) : ℝ) + 1 / 2) / (M : ℝ)) =
        Real.cos (θ * ((x.val : ℝ) + 1 / 2) - θ) := by
      have ha : Real.pi * (q.val : ℝ) * (((x.val - 1 : ℕ) : ℝ) + 1 / 2) / (M : ℝ) =
          θ * (((⟨x.val - 1, by omega⟩ : Fin M).val : ℝ) + 1 / 2) := harg ⟨x.val - 1, by omega⟩
      rw [ha, hleft]
    rw [hleft', hright, Real.cos_add, Real.cos_sub]; ring

/-- 1D discrete Neumann Dirichlet-form orthogonality:
`∑_{t : Fin M} Δ(φ_{q₁})(t) * Δ(φ_{q₂})(t) = δ_{q₁,q₂} * (1 - cos(π q₁ / M))`. -/
lemma neumCos_energy_pair {M : ℕ} (hM : 0 < M) (q₁ q₂ : Fin M) :
    (1 / 2 : ℝ) * ∑ t : Fin M,
      (neumCos M q₁ (finNext t) - neumCos M q₁ t) *
      (neumCos M q₂ (finNext t) - neumCos M q₂ t) =
    if q₁ = q₂ then 1 - Real.cos (Real.pi * (q₁.val : ℝ) / (M : ℝ)) else 0 := by
  let finPrev : Fin M → Fin M := fun x => ⟨x.val - 1, by omega⟩
  have hibp : ∑ t : Fin M,
      (neumCos M q₁ (finNext t) - neumCos M q₁ t) * (neumCos M q₂ (finNext t) - neumCos M q₂ t) =
      ∑ x : Fin M, neumCos M q₂ x *
        ((neumCos M q₁ x - neumCos M q₁ (finNext x)) + (neumCos M q₁ x - neumCos M q₁ (finPrev x))) := by
    let fA : Fin M → ℝ := fun t => neumCos M q₂ t * (neumCos M q₁ t - neumCos M q₁ (finNext t))
    let fB : Fin M → ℝ := fun t => neumCos M q₂ (finNext t) * (neumCos M q₁ (finNext t) - neumCos M q₁ t)
    let fC : Fin M → ℝ := fun x => neumCos M q₂ x * (neumCos M q₁ x - neumCos M q₁ (finPrev x))
    have hL_eq : ∑ t : Fin M, (neumCos M q₁ (finNext t) - neumCos M q₁ t) * (neumCos M q₂ (finNext t) - neumCos M q₂ t) =
        (∑ t : Fin M, fA t) + ∑ t : Fin M, fB t := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by dsimp only [fA, fB]; ring
    have hR_eq : ∑ x : Fin M, neumCos M q₂ x *
          ((neumCos M q₁ x - neumCos M q₁ (finNext x)) + (neumCos M q₁ x - neumCos M q₁ (finPrev x))) =
        (∑ x : Fin M, fA x) + ∑ x : Fin M, fC x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by dsimp only [fA, fC]; ring
    rw [hL_eq, hR_eq]
    refine congr_arg ((∑ x : Fin M, fA x) + ·) ?_
    let S1 := Finset.univ.filter fun t : Fin M => t.val + 1 < M
    let S2 := Finset.univ.filter fun x : Fin M => 0 < x.val
    have h1 : ∑ t : Fin M, fB t = ∑ t ∈ S1, fB t := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun t _ hn => ?_
      have he : finNext t = t := Fin.ext (by
        have hge : ¬ t.val + 1 < M := fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        dsimp [finNext]; omega)
      dsimp [fB]; rw [he, sub_self, mul_zero]
    have h2 : ∑ x : Fin M, fC x = ∑ x ∈ S2, fC x := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hn => ?_
      have he : finPrev x = x := Fin.ext (by
        have h0 : ¬ 0 < x.val := fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        dsimp [finPrev]; omega)
      dsimp [fC]; rw [he, sub_self, mul_zero]
    rw [h1, h2]
    refine Finset.sum_bij (fun t _ => finNext t)
      (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [finNext_val_of_lt t (Finset.mem_filter.mp ht).2]; omega⟩)
      (fun t₁ h1 t₂ h2 heq => Fin.ext (by
        have hv := congr_arg Fin.val heq
        rw [finNext_val_of_lt t₁ (Finset.mem_filter.mp h1).2, finNext_val_of_lt t₂ (Finset.mem_filter.mp h2).2] at hv; omega))
      (fun x hx => ⟨finPrev x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hx).2; dsimp [finPrev]; omega⟩,
        Fin.ext (by have := (Finset.mem_filter.mp hx).2; dsimp [finNext, finPrev]; omega)⟩)
      (fun t ht => by
        have hp : finPrev (finNext t) = t := Fin.ext (by
          dsimp [finPrev]; rw [finNext_val_of_lt t (Finset.mem_filter.mp ht).2]; omega)
        dsimp [fB, fC]; rw [hp])
  rw [hibp]
  rw [Finset.sum_congr rfl fun x _ => by rw [neumCos_laplacian hM q₁ x]]
  rw [show ∑ x : Fin M, neumCos M q₂ x * (2 * (1 - Real.cos (Real.pi * (q₁.val : ℝ) / (M : ℝ))) * neumCos M q₁ x) =
      2 * (1 - Real.cos (Real.pi * (q₁.val : ℝ) / (M : ℝ))) * ∑ x : Fin M, neumCos M q₁ x * neumCos M q₂ x by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
  rw [neumCos_orthonormal hM q₁ q₂]; split_ifs <;> ring

/-- 3D coarse grid `G = G 0 × G 1 × G 2` Neumann eigenmode and eigenvalue. -/
abbrev GridPt (G : Fin 3 → ℕ) := (i : Fin 3) → Fin (G i)

noncomputable def neumEig3D (G : Fin 3 → ℕ) (q : GridPt G) : ℝ :=
  ∑ i : Fin 3, (1 - Real.cos (Real.pi * ((q i).val : ℝ) / (G i : ℝ)))

lemma neumEig3D_nonneg (G : Fin 3 → ℕ) (q : GridPt G) : 0 ≤ neumEig3D G q :=
  Finset.sum_nonneg fun i _ => by linarith [Real.cos_le_one (Real.pi * ((q i).val : ℝ) / (G i : ℝ))]

noncomputable def neumMode3D (G : Fin 3 → ℕ) (q x : GridPt G) : ℝ :=
  ∏ i : Fin 3, neumCos (G i) (q i) (x i)

lemma neumMode3D_orthonormal {G : Fin 3 → ℕ} (hG : ∀ i, 0 < G i) (q₁ q₂ : GridPt G) :
    ∑ x : GridPt G, neumMode3D G q₁ x * neumMode3D G q₂ x = if q₁ = q₂ then 1 else 0 := by
  have heq : ∑ x : GridPt G, neumMode3D G q₁ x * neumMode3D G q₂ x =
      ∏ i : Fin 3, ∑ y : Fin (G i), neumCos (G i) (q₁ i) y * neumCos (G i) (q₂ i) y := by
    simp_rw [neumMode3D, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun i y => neumCos (G i) (q₁ i) y * neumCos (G i) (q₂ i) y).symm
  rw [heq]; simp_rw [neumCos_orthonormal (hG _)]
  by_cases h : q₁ = q₂
  · subst h; simp
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin 3, q₁ i ≠ q₂ i := by by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- 3D Neumann eigenmode pairing using `finNext` (zero boundary filter needed!). -/
lemma neumMode3D_energy_pair {G : Fin 3 → ℕ} (hG : ∀ i, 0 < G i) (q₁ q₂ : GridPt G) :
    (1 / 2 : ℝ) * ∑ d : Fin 3, ∑ c : GridPt G,
      (neumMode3D G q₁ (Function.update c d (finNext (c d))) - neumMode3D G q₁ c) *
      (neumMode3D G q₂ (Function.update c d (finNext (c d))) - neumMode3D G q₂ c) =
    if q₁ = q₂ then neumEig3D G q₁ else 0 := by
  have hdir : ∀ d : Fin 3,
      (1 / 2 : ℝ) * ∑ c : GridPt G,
        (neumMode3D G q₁ (Function.update c d (finNext (c d))) - neumMode3D G q₁ c) *
        (neumMode3D G q₂ (Function.update c d (finNext (c d))) - neumMode3D G q₂ c) =
      if q₁ = q₂ then 1 - Real.cos (Real.pi * ((q₁ d).val : ℝ) / (G d : ℝ)) else 0 := by
    intro d
    let e_d : GridPt G ≃ (Fin (G d) × ((i : {i : Fin 3 // i ≠ d}) → Fin (G i.1))) :=
      { toFun := fun c => (c d, fun i => c i.1)
        invFun := fun p i => if hi : i = d then hi ▸ p.1 else p.2 ⟨i, hi⟩
        left_inv := fun c => funext fun i => by
          by_cases hi : i = d
          · subst hi; simp
          · simp [hi]
        right_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by simp [hi]) }
    have hfac : ∀ (q c : GridPt G),
        neumMode3D G q (Function.update c d (finNext (c d))) - neumMode3D G q c =
        (neumCos (G d) (q d) (finNext (c d)) - neumCos (G d) (q d) (c d)) *
        ∏ i : {i : Fin 3 // i ≠ d}, neumCos (G i.1) (q i.1) (c i.1) := fun q c => by
      dsimp only [neumMode3D]
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ d, Fintype.prod_eq_mul_prod_subtype_ne _ d, Function.update_self]
      have heq_p : ∏ i : {i : Fin 3 // i ≠ d}, neumCos (G i.1) (q i.1) (Function.update c d (finNext (c d)) i.1) =
          ∏ i : {i : Fin 3 // i ≠ d}, neumCos (G i.1) (q i.1) (c i.1) :=
        Finset.prod_congr rfl fun ⟨i, hi⟩ _ => by rw [Function.update_of_ne hi]
      rw [heq_p]; ring
    rw [Fintype.sum_equiv e_d _ (fun p =>
        ((neumCos (G d) (q₁ d) (finNext p.1) - neumCos (G d) (q₁ d) p.1) *
         (neumCos (G d) (q₂ d) (finNext p.1) - neumCos (G d) (q₂ d) p.1)) *
        ∏ i : {i : Fin 3 // i ≠ d}, neumCos (G i.1) (q₁ i.1) (p.2 i) * neumCos (G i.1) (q₂ i.1) (p.2 i))
      fun c => by rw [hfac q₁ c, hfac q₂ c, Finset.prod_mul_distrib]; dsimp [e_d]; ring]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← mul_assoc, neumCos_energy_pair (hG d) (q₁ d) (q₂ d)]
    rw [← Fintype.prod_sum fun (i : {i : Fin 3 // i ≠ d}) y => neumCos (G i.1) (q₁ i.1) y * neumCos (G i.1) (q₂ i.1) y]
    simp_rw [neumCos_orthonormal (hG _)]
    by_cases heq : q₁ = q₂
    · subst heq; simp
    · rw [ite_eq_right heq]
      by_cases hd : q₁ d = q₂ d
      · have hex : ∃ i : {i : Fin 3 // i ≠ d}, q₁ i.1 ≠ q₂ i.1 := by
          by_contra hall; push Not at hall; apply heq; funext i
          by_cases hi : i = d; exact hi ▸ hd; exact hall ⟨i, hi⟩
        rcases hex with ⟨i, hi⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]
      · rw [ite_eq_right hd, zero_mul]
  rw [Finset.mul_sum]; simp_rw [hdir]
  by_cases heq : q₁ = q₂
  · subst heq; simp [neumEig3D]
  · simp [heq]

/-- `p`-particle bosonic energy on `GridPt G` (uses `finNext`: boundary self-steps have difference `0`!). -/
noncomputable def gridEnergyP (G : Fin 3 → ℕ) {p : ℕ} (g : (Fin p → GridPt G) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin p, ∑ d : Fin 3, ∑ c : Fin p → GridPt G,
    (g (Function.update c k (Function.update (c k) d (finNext (c k d)))) - g c) ^ 2

/-- Symmetric `p`-particle subspace on `GridPt G`. -/
noncomputable def symSub (G : Fin 3 → ℕ) (p : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin p → GridPt G)) where
  carrier := {g | ∀ π : Equiv.Perm (Fin p), ∀ c, g.ofLp (c ∘ π) = g.ofLp c}; add_mem' {a b} ha hb π c := by
    have h1 := ha π c; have h2 := hb π c
    change a.ofLp (c ∘ π) + b.ofLp (c ∘ π) = a.ofLp c + b.ofLp c; rw [h1, h2]
  zero_mem' _ _ := rfl
  smul_mem' r {a} ha π c := by
    have h1 := ha π c
    change r * a.ofLp (c ∘ π) = r * a.ofLp c; rw [h1]

/-- Tensor product of `neumMode3D` modes. -/
noncomputable def neumModeP (G : Fin 3 → ℕ) {p : ℕ} (qs c : Fin p → GridPt G) : ℝ :=
  ∏ k : Fin p, neumMode3D G (qs k) (c k)

lemma neumModeP_orthonormal {G : Fin 3 → ℕ} (hG : ∀ i, 0 < G i) {p : ℕ} (q₁ q₂ : Fin p → GridPt G) :
    ∑ c : Fin p → GridPt G, neumModeP G q₁ c * neumModeP G q₂ c = if q₁ = q₂ then 1 else 0 := by
  dsimp only [neumModeP]; simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun k x => neumMode3D G (q₁ k) x * neumMode3D G (q₂ k) x]
  simp_rw [neumMode3D_orthonormal hG]
  by_cases h : q₁ = q₂
  · subst h; simp
  · rw [ite_eq_right h]
    have hex : ∃ k : Fin p, q₁ k ≠ q₂ k := by by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

lemma neumModeP_energy_pair {G : Fin 3 → ℕ} (hG : ∀ i, 0 < G i) {p : ℕ} (q₁ q₂ : Fin p → GridPt G) :
    (1 / 2 : ℝ) * ∑ k : Fin p, ∑ d : Fin 3, ∑ c : Fin p → GridPt G,
      (neumModeP G q₁ (Function.update c k (Function.update (c k) d (finNext (c k d)))) - neumModeP G q₁ c) *
      (neumModeP G q₂ (Function.update c k (Function.update (c k) d (finNext (c k d)))) - neumModeP G q₂ c) =
    if q₁ = q₂ then ∑ k : Fin p, neumEig3D G (q₁ k) else 0 := by
  have hk_eq : ∀ k : Fin p,
      (1 / 2 : ℝ) * ∑ d : Fin 3, ∑ c : Fin p → GridPt G,
        (neumModeP G q₁ (Function.update c k (Function.update (c k) d (finNext (c k d)))) - neumModeP G q₁ c) *
        (neumModeP G q₂ (Function.update c k (Function.update (c k) d (finNext (c k d)))) - neumModeP G q₂ c) =
      if q₁ = q₂ then neumEig3D G (q₁ k) else 0 := by
    intro k
    let e_k : (Fin p → GridPt G) ≃ (GridPt G × ({j : Fin p // j ≠ k} → GridPt G)) :=
      { toFun := fun c => (c k, fun j => c j.1)
        invFun := fun r j => if hj : j = k then r.1 else r.2 ⟨j, hj⟩
        left_inv := fun c => funext fun j => by
          by_cases hj : j = k
          · subst hj; simp
          · simp [hj]
        right_inv := fun ⟨a, r⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
    have hfac : ∀ (q c : Fin p → GridPt G) (y : GridPt G),
        neumModeP G q (Function.update c k y) - neumModeP G q c =
        (neumMode3D G (q k) y - neumMode3D G (q k) (c k)) *
        ∏ j : {j : Fin p // j ≠ k}, neumMode3D G (q j.1) (c j.1) := fun q c y => by
      dsimp only [neumModeP]
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ k, Fintype.prod_eq_mul_prod_subtype_ne _ k, Function.update_self]
      have heq_p : ∏ j : {j : Fin p // j ≠ k}, neumMode3D G (q j.1) (Function.update c k y j.1) =
          ∏ j : {j : Fin p // j ≠ k}, neumMode3D G (q j.1) (c j.1) :=
        Finset.prod_congr rfl fun ⟨j, hj⟩ _ => by rw [Function.update_of_ne hj]
      rw [heq_p]; ring
    have hd_pull : ∀ d : Fin 3, ∑ c : Fin p → GridPt G,
        (neumModeP G q₁ (Function.update c k (Function.update (c k) d (finNext (c k d)))) - neumModeP G q₁ c) *
        (neumModeP G q₂ (Function.update c k (Function.update (c k) d (finNext (c k d)))) - neumModeP G q₂ c) =
        (∑ x : GridPt G,
          (neumMode3D G (q₁ k) (Function.update x d (finNext (x d))) - neumMode3D G (q₁ k) x) *
          (neumMode3D G (q₂ k) (Function.update x d (finNext (x d))) - neumMode3D G (q₂ k) x)) *
        (∏ j : {j : Fin p // j ≠ k}, ∑ y : GridPt G, neumMode3D G (q₁ j.1) y * neumMode3D G (q₂ j.1) y) := fun d => by
      rw [Fintype.sum_equiv e_k _ (fun r =>
          ((neumMode3D G (q₁ k) (Function.update r.1 d (finNext (r.1 d))) - neumMode3D G (q₁ k) r.1) *
           (neumMode3D G (q₂ k) (Function.update r.1 d (finNext (r.1 d))) - neumMode3D G (q₂ k) r.1)) *
          ∏ j : {j : Fin p // j ≠ k}, neumMode3D G (q₁ j.1) (r.2 j) * neumMode3D G (q₂ j.1) (r.2 j))
        fun c => by rw [hfac q₁ c, hfac q₂ c, Finset.prod_mul_distrib]; dsimp [e_k]; ring]
      rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]; congr 1
      exact (Fintype.prod_sum fun (j : {j : Fin p // j ≠ k}) y => neumMode3D G (q₁ j.1) y * neumMode3D G (q₂ j.1) y).symm
    simp_rw [hd_pull]; rw [← Finset.sum_mul, ← mul_assoc, neumMode3D_energy_pair hG (q₁ k) (q₂ k)]
    simp_rw [neumMode3D_orthonormal hG]
    by_cases heq : q₁ = q₂
    · subst heq; simp
    · rw [ite_eq_right heq]
      by_cases hk : q₁ k = q₂ k
      · have hex : ∃ j : {j : Fin p // j ≠ k}, q₁ j.1 ≠ q₂ j.1 := by
          by_contra hall; push Not at hall; apply heq; funext j
          by_cases hj : j = k; exact hj ▸ hk; exact hall ⟨j, hj⟩
        rcases hex with ⟨j, hj⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj), mul_zero]
      · rw [ite_eq_right hk, zero_mul]
  rw [Finset.mul_sum]; simp_rw [hk_eq]
  by_cases heq : q₁ = q₂
  · subst heq; simp
  · simp [heq]

private lemma sym_inner_orbit_eq {G : Fin 3 → ℕ} {p : ℕ}
    (g : (Fin p → GridPt G) → ℝ)
    (hsym : ∀ (π : Equiv.Perm (Fin p)) (c : Fin p → GridPt G), g (c ∘ π) = g c)
    (q₁ q₂ : Fin p → GridPt G)
    (hperm : (List.ofFn q₁).Perm (List.ofFn q₂)) :
    ∑ c : Fin p → GridPt G, g c * neumModeP G q₁ c =
    ∑ c : Fin p → GridPt G, g c * neumModeP G q₂ c := by
  have hcnt : ∀ (q : Fin p → GridPt G) (x : GridPt G),
      (List.ofFn q).count x = (Finset.univ.filter fun k : Fin p => q k = x).card := fun q x => by
    have hgen : ∀ (L : List (Fin p)), L.Nodup →
        (L.map q).count x = (L.toFinset.filter fun k => q k = x).card := fun L hL => by
      induction L with
      | nil => simp
      | cons a tl ih =>
        rw [List.nodup_cons] at hL; simp only [List.map_cons, List.toFinset_cons]
        rw [Finset.filter_insert]
        by_cases ha : q a = x
        · rw [ite_eq_left ha, ha, List.count_cons_self,
            Finset.card_insert_of_notMem (by simp [hL.1]), ih hL.2]
        · rw [ite_eq_right ha]; simp [ha, ih hL.2]
    have h := hgen (List.finRange p) (List.nodup_finRange p)
    rw [show (List.finRange p).map q = List.ofFn q from List.ofFn_eq_map.symm,
        show (List.finRange p).toFinset = Finset.univ by ext k; simp] at h
    exact h
  have hcard_f : ∀ x : GridPt G,
      (Finset.univ.filter fun k : Fin p => q₁ k = x).card =
      (Finset.univ.filter fun k : Fin p => q₂ k = x).card := fun x => by
    rw [← hcnt q₁ x, ← hcnt q₂ x]; exact hperm.count_eq x
  let ef : ∀ x : GridPt G, {k : Fin p // q₂ k = x} ≃ {k : Fin p // q₁ k = x} := fun x =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, hcard_f x])
  let π : Equiv.Perm (Fin p) :=
    { toFun := fun k => (ef (q₂ k) ⟨k, rfl⟩).1
      invFun := fun k => ((ef (q₁ k)).symm ⟨k, rfl⟩).1
      left_inv := fun k => by
        dsimp only
        let y := ef (q₂ k) ⟨k, rfl⟩
        have hy : q₁ y.1 = q₂ k := y.2
        have hsub : ∀ (a₁ a₂ : GridPt G) (_h : a₁ = a₂) (h1 : q₁ y.1 = a₁) (h2 : q₁ y.1 = a₂),
            ((ef a₁).symm ⟨y.1, h1⟩).1 = ((ef a₂).symm ⟨y.1, h2⟩).1 := by
          rintro a _ rfl _ _; rfl
        exact (hsub (q₁ y.1) (q₂ k) hy rfl hy).trans (congr_arg Subtype.val ((ef (q₂ k)).symm_apply_apply ⟨k, rfl⟩))
      right_inv := fun k => by
        dsimp only
        let y := (ef (q₁ k)).symm ⟨k, rfl⟩
        have hy : q₂ y.1 = q₁ k := y.2
        have hsub : ∀ (a₁ a₂ : GridPt G) (_h : a₁ = a₂) (h1 : q₂ y.1 = a₁) (h2 : q₂ y.1 = a₂),
            (ef a₁ ⟨y.1, h1⟩).1 = (ef a₂ ⟨y.1, h2⟩).1 := by
          rintro a _ rfl _ _; rfl
        exact (hsub (q₂ y.1) (q₁ k) hy rfl hy).trans (congr_arg Subtype.val ((ef (q₁ k)).apply_symm_apply ⟨k, rfl⟩)) }
  have hq2 : q₂ = q₁ ∘ π := funext fun k => ((ef (q₂ k) ⟨k, rfl⟩).2).symm
  have hsym_mode : ∀ c : Fin p → GridPt G, neumModeP G q₁ c = neumModeP G q₂ (c ∘ π) := fun c => by
    rw [hq2]; exact (Fintype.prod_equiv π (fun k => neumMode3D G (q₁ (π k)) (c (π k)))
      (fun k => neumMode3D G (q₁ k) (c k)) fun _ => rfl).symm
  let eC : (Fin p → GridPt G) ≃ (Fin p → GridPt G) :=
    { toFun := fun c => c ∘ π
      invFun := fun c => c ∘ π.symm
      left_inv := fun c => funext fun k => by simp
      right_inv := fun c => funext fun k => by simp }
  calc ∑ c : Fin p → GridPt G, g c * neumModeP G q₁ c
      = ∑ c : Fin p → GridPt G, g (c ∘ π) * neumModeP G q₂ (c ∘ π) :=
        Finset.sum_congr rfl fun c _ => by rw [hsym π c, hsym_mode c]
    _ = ∑ c : Fin p → GridPt G, g c * neumModeP G q₂ c :=
        Fintype.sum_equiv eC _ _ fun _ => rfl

/-- Symmetrized `p`-particle Neumann eigenbasis dimension bound via `Sym (GridPt G) p`! -/
lemma sym_neumann_trace_bound {G : Fin 3 → ℕ} (hG : ∀ i, 0 < G i) (p : ℕ) {t : ℝ} (ht : 0 < t)
    {Λ : ℝ} (_hΛ : 0 ≤ Λ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin p → GridPt G)))
    (hW_sym : W ≤ symSub G p)
    (hW_en : ∀ g ∈ W, gridEnergyP G g.ofLp ≤ (Λ / t) * ‖g‖ ^ 2) :
    (Module.finrank ℝ W : ℝ) * Real.exp (-Λ) ≤
      ∑ m ∈ (Finset.univ : Finset (Sym (GridPt G) p)),
        Real.exp (-t * (m.1.map (neumEig3D G)).sum) := by
  have ho : Orthonormal ℝ (fun qs : Fin p → GridPt G => WithLp.toLp 2 (neumModeP G qs)) := by
    rw [orthonormal_iff_ite]; intro q₁ q₂
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
    rw [show ∑ x : Fin p → GridPt G, neumModeP G q₂ x * neumModeP G q₁ x =
        ∑ x : Fin p → GridPt G, neumModeP G q₁ x * neumModeP G q₂ x from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _]
    rw [neumModeP_orthonormal hG q₁ q₂]
  let b : OrthonormalBasis (Fin p → GridPt G) ℝ (EuclideanSpace ℝ (Fin p → GridPt G)) :=
    OrthonormalBasis.mk ho (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card ho.linearIndependent, finrank_euclideanSpace])).ge
  have hE_expand : ∀ g : EuclideanSpace ℝ (Fin p → GridPt G),
      gridEnergyP G g.ofLp = ∑ qs : Fin p → GridPt G, (∑ k : Fin p, neumEig3D G (qs k)) * (inner ℝ (b qs) g) ^ 2 := by
    intro g
    have hg_exp : ∀ c, g.ofLp c = ∑ qs : Fin p → GridPt G, inner ℝ (b qs) g * neumModeP G qs c := fun c => by
      have h := congr_fun (congr_arg WithLp.ofLp (b.sum_repr' g).symm) c
      simpa [b, OrthonormalBasis.coe_mk] using h
    have hstep : ∀ (k : Fin p) (d : Fin 3) (c : Fin p → GridPt G),
        (g.ofLp (Function.update c k (Function.update (c k) d (finNext (c k d)))) - g.ofLp c) ^ 2 =
        ∑ q₁, ∑ q₂, inner ℝ (b q₁) g * inner ℝ (b q₂) g *
          ((neumModeP G q₁ (Function.update c k (Function.update (c k) d (finNext (c k d)))) - neumModeP G q₁ c) *
           (neumModeP G q₂ (Function.update c k (Function.update (c k) d (finNext (c k d)))) - neumModeP G q₂ c)) := fun k d c => by
      rw [hg_exp, hg_exp, ← Finset.sum_sub_distrib, sq]
      simp_rw [← mul_sub, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    dsimp only [gridEnergyP]
    simp_rw [hstep]
    have hswap : ∀ (f : Fin p → Fin 3 → (Fin p → GridPt G) → (Fin p → GridPt G) → (Fin p → GridPt G) → ℝ),
        ∑ k, ∑ d, ∑ c, ∑ q₁, ∑ q₂, f k d c q₁ q₂ = ∑ q₁, ∑ q₂, ∑ k, ∑ d, ∑ c, f k d c q₁ q₂ := fun f => by
      calc ∑ k, ∑ d, ∑ c, ∑ q₁, ∑ q₂, f k d c q₁ q₂
          = ∑ k, ∑ d, ∑ q₁, ∑ q₂, ∑ c, f k d c q₁ q₂ :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun d _ => by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q₁ _ => Finset.sum_comm
        _ = ∑ k, ∑ q₁, ∑ q₂, ∑ d, ∑ c, f k d c q₁ q₂ :=
            Finset.sum_congr rfl fun k _ => by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q₁ _ => Finset.sum_comm
        _ = ∑ q₁, ∑ q₂, ∑ k, ∑ d, ∑ c, f k d c q₁ q₂ := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q₁ _ => Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.mul_sum]
    have hrow : ∀ q₂, (1 / 2 : ℝ) * ∑ k, ∑ d, ∑ c,
          inner ℝ (b q₁) g * inner ℝ (b q₂) g *
            ((neumModeP G q₁ (Function.update c k (Function.update (c k) d (finNext (c k d)))) - neumModeP G q₁ c) *
             (neumModeP G q₂ (Function.update c k (Function.update (c k) d (finNext (c k d)))) - neumModeP G q₂ c)) =
        inner ℝ (b q₁) g * inner ℝ (b q₂) g * (if q₁ = q₂ then ∑ k, neumEig3D G (q₁ k) else 0) := fun q₂ => by
      simp_rw [← Finset.mul_sum]
      rw [← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc, neumModeP_energy_pair hG q₁ q₂]
    simp_rw [hrow]
    rw [Finset.sum_eq_single q₁]
    · simp [sq]; ring
    · intro q₂ _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ q₁) h
  let eigM : Sym (GridPt G) p → ℝ := fun m => (m.1.map (neumEig3D G)).sum
  let lowM : Finset (Sym (GridPt G) p) := Finset.univ.filter fun m => eigM m ≤ Λ / t
  let orbit : Sym (GridPt G) p → Finset (Fin p → GridPt G) := fun m =>
    Finset.univ.filter fun qs => Multiset.ofList (List.ofFn qs) = m.1
  have horb_ne : ∀ m : Sym (GridPt G) p, (orbit m).Nonempty := fun ⟨ms, hms⟩ => by
    rcases Quot.exists_rep ms with ⟨L, rfl⟩
    have hlen : L.length = p := by simpa using hms
    refine ⟨fun k => L.get (k.cast hlen.symm), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    congr 1; apply List.ext_getElem (by simp [hlen]); intro i hi1 hi2; simp
  have horb_eig : ∀ (m : Sym (GridPt G) p) (qs : Fin p → GridPt G), qs ∈ orbit m →
      ∑ k : Fin p, neumEig3D G (qs k) = eigM m := fun m qs hqs => by
    dsimp only [eigM]; rw [← (Finset.mem_filter.mp hqs).2, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    rfl
  let symVec : Sym (GridPt G) p → EuclideanSpace ℝ (Fin p → GridPt G) := fun m =>
    (Real.sqrt ((orbit m).card : ℝ))⁻¹ • ∑ qs ∈ orbit m, b qs
  have hker_zero : ∀ g ∈ W, (∀ m ∈ lowM, inner ℝ (symVec m) g = 0) → g = 0 := by
    intro g hg horth
    have hconst : ∀ (m : Sym (GridPt G) p) (q₁ q₂ : Fin p → GridPt G),
        q₁ ∈ orbit m → q₂ ∈ orbit m → inner ℝ (b q₁) g = inner ℝ (b q₂) g := by
      intro m q₁ q₂ h1 h2
      have hperm : (List.ofFn q₁).Perm (List.ofFn q₂) :=
        Multiset.coe_eq_coe.mp ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, b, OrthonormalBasis.coe_mk]
      exact sym_inner_orbit_eq g.ofLp (hW_sym hg) q₁ q₂ hperm
    have hcoeff_zero : ∀ m ∈ lowM, ∀ qs ∈ orbit m, inner ℝ (b qs) g = 0 := by
      intro m hm qs hqs
      have h0 := horth m hm; dsimp only [symVec] at h0
      rw [real_inner_smul_left, sum_inner] at h0
      have hpos_c : 0 < ((orbit m).card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos (horb_ne m))
      have hsum0 : ∑ q' ∈ orbit m, inner ℝ (b q') g = 0 :=
        (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr hpos_c).ne')
      rw [Finset.sum_congr rfl fun q' hq' => hconst m q' qs hq' hqs, Finset.sum_const, nsmul_eq_mul] at hsum0
      exact (mul_eq_zero.mp hsum0).resolve_left hpos_c.ne'
    by_contra hne
    have hpos_n : 0 < ‖g‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) 2
    have hnorm_eq : ‖g‖ ^ 2 = ∑ qs : Fin p → GridPt G, (inner ℝ (b qs) g) ^ 2 := by
      simpa [real_inner_self_eq_norm_sq] using (b.sum_sq_inner_right g).symm
    have hgt : (Λ / t) * ‖g‖ ^ 2 < gridEnergyP G g.ofLp := by
      rw [hE_expand g, hnorm_eq, Finset.mul_sum]
      refine Finset.sum_lt_sum (fun qs _ => ?_) ?_
      · let m : Sym (GridPt G) p := ⟨Multiset.ofList (List.ofFn qs), by simp⟩
        have hqs_m : qs ∈ orbit m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        by_cases hm : m ∈ lowM
        · rw [hcoeff_zero m hm qs hqs_m]; simp
        · have hbig : Λ / t < eigM m := by
            by_contra hle; push Not at hle; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
          rw [horb_eig m qs hqs_m]; exact mul_le_mul_of_nonneg_right hbig.le (sq_nonneg _)
      · have hex : ∃ qs : Fin p → GridPt G, inner ℝ (b qs) g ≠ 0 := by
          by_contra hall; push Not at hall
          rw [Finset.sum_eq_zero fun qs _ => by simp [hall qs]] at hnorm_eq; linarith
        rcases hex with ⟨qs, hqs_nz⟩
        let m : Sym (GridPt G) p := ⟨Multiset.ofList (List.ofFn qs), by simp⟩
        have hqs_m : qs ∈ orbit m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hm_not : m ∉ lowM := fun hm => hqs_nz (hcoeff_zero m hm qs hqs_m)
        have hbig : Λ / t < eigM m := by
          by_contra hle; push Not at hle; exact hm_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        exact ⟨qs, Finset.mem_univ _, by
          rw [horb_eig m qs hqs_m]
          exact mul_lt_mul_of_pos_right hbig ((pow_pos (abs_pos.mpr hqs_nz) 2).trans_eq (sq_abs _))⟩
    linarith [hW_en g hg]
  let L : W →ₗ[ℝ] (lowM → ℝ) :=
    { toFun := fun g m => inner ℝ (symVec m.1) g.1
      map_add' := fun _ _ => funext fun _ => inner_add_right _ _ _
      map_smul' := fun _ _ => funext fun _ => real_inner_smul_right _ _ _ }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]; intro ⟨g, hg⟩ h0
    exact Subtype.ext (hker_zero g hg fun m hm => congr_fun h0 ⟨m, hm⟩)
  have hdim_le : Module.finrank ℝ W ≤ lowM.card := by
    simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hL_inj
  calc (Module.finrank ℝ W : ℝ) * Real.exp (-Λ)
      ≤ (lowM.card : ℝ) * Real.exp (-Λ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hdim_le) (Real.exp_pos _).le
    _ = ∑ _m ∈ lowM, Real.exp (-Λ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ lowM, Real.exp (-t * eigM m) := Finset.sum_le_sum fun m hm =>
        Real.exp_le_exp.mpr (by
          have := mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hm).2 ht.le
          field_simp [ht.ne'] at this; linarith)
    _ ≤ ∑ m ∈ (Finset.univ : Finset (Sym (GridPt G) p)), Real.exp (-t * eigM m) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (Real.exp_pos _).le

private lemma sym_boltzmann_subset_le {G : Fin 3 → ℕ} (N : ℕ) {t : ℝ}
    (S : Finset (GridPt G)) (c : ℝ) (hc : ∀ q ∈ S, 0 < c + t * neumEig3D G q) :
    ∑ x ∈ (Finset.univ : Finset (Σ p : Fin (N + 1), Sym (GridPt G) p.val)).filter (fun x => ∀ q ∈ x.2.1, q ∈ S),
      Real.exp (-c * (x.1.val : ℝ) - t * (x.2.1.map (neumEig3D G)).sum) ≤
    Real.exp (∑ q ∈ S, -Real.log (1 - Real.exp (-c - t * neumEig3D G q))) := by
  have hRHS : Real.exp (∑ q ∈ S, -Real.log (1 - Real.exp (-c - t * neumEig3D G q))) =
      ∏ q ∈ S, (1 - Real.exp (-c - t * neumEig3D G q))⁻¹ := by
    rw [Real.exp_sum]; refine Finset.prod_congr rfl fun q hq => ?_
    have hpos : 0 < 1 - Real.exp (-c - t * neumEig3D G q) := by
      linarith [Real.exp_lt_one_iff.mpr (by linarith [hc q hq] : -c - t * neumEig3D G q < 0)]
    rw [Real.exp_neg, Real.exp_log hpos]
  rw [hRHS]
  let occ : (Σ p : Fin (N + 1), Sym (GridPt G) p.val) → (S → Fin (N + 1)) := fun ⟨p, m⟩ q =>
    ⟨m.1.count q.1, lt_of_le_of_lt (m.1.count_le_card q.1) (by rw [m.2]; exact p.isLt)⟩
  let dom := (Finset.univ : Finset (Σ p : Fin (N + 1), Sym (GridPt G) p.val)).filter (fun x => ∀ q ∈ x.2.1, q ∈ S)
  let term : (S → Fin (N + 1)) → ℝ := fun f => ∏ q : S, (Real.exp (-c - t * neumEig3D G q.1)) ^ (f q).val
  have hterm_eq : ∀ x ∈ dom,
      Real.exp (-c * (x.1.val : ℝ) - t * (x.2.1.map (neumEig3D G)).sum) = term (occ x) := by
    intro ⟨p, m⟩ hx; have hmem := (Finset.mem_filter.mp hx).2
    dsimp only [term]; simp_rw [← Real.exp_nat_mul]; rw [← Real.exp_sum]; congr 1
    have hcard : (m.1.card : ℝ) = ∑ q : S, ((m.1.count q.1 : ℕ) : ℝ) := by
      have hc_eq : m.1.card = ∑ q : S, m.1.count q.1 := by
        rw [show m.1.card = ∑ q ∈ m.1.toFinset, m.1.count q by simp,
            Finset.sum_coe_sort S (fun q => m.1.count q)]
        exact Finset.sum_subset (fun q hq => hmem q (Multiset.mem_toFinset.mp hq)) fun q _ hnot =>
          Multiset.count_eq_zero.mpr fun hm => hnot (Multiset.mem_toFinset.mpr hm)
      exact_mod_cast hc_eq
    have hsum_e : (m.1.map (neumEig3D G)).sum = ∑ q : S, ((m.1.count q.1 : ℕ) : ℝ) * neumEig3D G q.1 := by
      have hs : ∀ ms : Multiset (GridPt G),
          (ms.map (neumEig3D G)).sum = ∑ q ∈ ms.toFinset, ((ms.count q : ℕ) : ℝ) * neumEig3D G q := fun ms => by
        induction ms using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.toFinset_cons]
          by_cases ha : a ∈ s.toFinset
          · rw [Finset.insert_eq_of_mem ha, ih, ← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha]
            have hc : (a ::ₘ s).count a = s.count a + 1 := by simp
            have ho : ∑ q ∈ s.toFinset.erase a, (((a ::ₘ s).count q : ℕ) : ℝ) * neumEig3D G q =
                ∑ q ∈ s.toFinset.erase a, ((s.count q : ℕ) : ℝ) * neumEig3D G q :=
              Finset.sum_congr rfl fun q hq => by
                rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hq).1]
            rw [hc, ho]; push_cast; ring
          · rw [Finset.sum_insert ha, ih]
            have h0 : s.count a = 0 := Multiset.count_eq_zero.mpr fun hm => ha (Multiset.mem_toFinset.mpr hm)
            have hc : (a ::ₘ s).count a = 1 := by simp [h0]
            have ho : ∑ q ∈ s.toFinset, (((a ::ₘ s).count q : ℕ) : ℝ) * neumEig3D G q =
                ∑ q ∈ s.toFinset, ((s.count q : ℕ) : ℝ) * neumEig3D G q :=
              Finset.sum_congr rfl fun q hq => by
                have hne : q ≠ a := fun he => ha (he ▸ hq)
                rw [Multiset.count_cons_of_ne hne]
            rw [hc, ho]; push_cast; ring
      rw [hs m.1, Finset.sum_coe_sort S (fun q => ((m.1.count q : ℕ) : ℝ) * neumEig3D G q)]
      exact Finset.sum_subset (fun q hq => hmem q (Multiset.mem_toFinset.mp hq)) fun q _ hnot => by
        rw [Multiset.count_eq_zero.mpr fun hm => hnot (Multiset.mem_toFinset.mpr hm)]; simp
    have hp_eq : (p.val : ℝ) = (m.1.card : ℝ) := by exact_mod_cast m.2.symm
    rw [hp_eq, hcard, hsum_e, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by dsimp only [occ]; ring
  have hgeom : ∀ q ∈ S, ∑ n : Fin (N + 1), (Real.exp (-c - t * neumEig3D G q)) ^ n.val ≤
      (1 - Real.exp (-c - t * neumEig3D G q))⁻¹ := fun q hq => by
    set r := Real.exp (-c - t * neumEig3D G q)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [hc q hq])
    rw [Fin.sum_univ_eq_sum_range (fun n => r ^ n), geom_sum_eq hr1.ne, div_eq_mul_inv,
      show (r ^ (N + 1) - 1) * (r - 1)⁻¹ = (1 - r ^ (N + 1)) * (1 - r)⁻¹ by
        field_simp [sub_ne_zero.mpr hr1.ne, sub_ne_zero.mpr hr1.ne']; ring]
    nlinarith [pow_nonneg hr0 (N + 1), inv_nonneg.mpr (by linarith : 0 ≤ 1 - r)]
  have hinj : Set.InjOn occ (↑dom) := by
    rintro ⟨p₁, m₁⟩ h1 ⟨p₂, m₂⟩ h2 heq
    have hcnt : ∀ q : GridPt G, m₁.1.count q = m₂.1.count q := fun q => by
      by_cases hq : q ∈ S
      · exact congr_arg Fin.val (congr_fun heq ⟨q, hq⟩)
      · rw [Multiset.count_eq_zero.mpr fun hm => hq ((Finset.mem_filter.mp h1).2 q hm),
            Multiset.count_eq_zero.mpr fun hm => hq ((Finset.mem_filter.mp h2).2 q hm)]
    have hm_eq : m₁.1 = m₂.1 := Multiset.ext.mpr hcnt
    have hp_eq : p₁ = p₂ := Fin.ext (by rw [← m₁.2, ← m₂.2, hm_eq])
    subst hp_eq; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hm_eq))
  have hs1 : ∑ x ∈ dom, Real.exp (-c * (x.1.val : ℝ) - t * (x.2.1.map (neumEig3D G)).sum) ≤
      ∑ f : S → Fin (N + 1), term f := by
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_image (s := dom) (f := term) (g := occ) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      Finset.prod_nonneg fun _ _ => pow_nonneg (Real.exp_pos _).le _
  have hs2 : ∑ f : S → Fin (N + 1), term f =
      ∏ q : S, ∑ n : Fin (N + 1), (Real.exp (-c - t * neumEig3D G q.1)) ^ n.val :=
    (Fintype.prod_sum fun (q : S) (n : Fin (N + 1)) => (Real.exp (-c - t * neumEig3D G q.1)) ^ n.val).symm
  have hs3 : ∏ q : S, ∑ n : Fin (N + 1), (Real.exp (-c - t * neumEig3D G q.1)) ^ n.val ≤
      ∏ q : S, (1 - Real.exp (-c - t * neumEig3D G q.1))⁻¹ :=
    Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg (Real.exp_pos _).le _)
      (fun q _ => hgeom q.1 q.2)
  exact hs1.trans (hs2.le.trans (hs3.trans_eq (Finset.prod_coe_sort S fun q => (1 - Real.exp (-c - t * neumEig3D G q))⁻¹)))

/-- Generating-function bound on the `Sym (GridPt G) p` Boltzmann sum. -/
lemma sym_boltzmann_sum_le {G : Fin 3 → ℕ} (hG : ∀ i, 0 < G i) (N : ℕ) {b t : ℝ} (_hb : 0 ≤ b) (ht : 0 < t) :
    (0 < b →
      ∑ p ∈ Finset.range (N + 1), Real.exp (-b * (p : ℝ)) *
        ∑ m ∈ (Finset.univ : Finset (Sym (GridPt G) p)), Real.exp (-t * (m.1.map (neumEig3D G)).sum) ≤
      Real.exp (∑ q : GridPt G, -Real.log (1 - Real.exp (-b - t * neumEig3D G q)))) ∧
    (∑ p ∈ Finset.range (N + 1),
        ∑ m ∈ (Finset.univ : Finset (Sym (GridPt G) p)), Real.exp (-t * (m.1.map (neumEig3D G)).sum) ≤
      ((N : ℝ) + 1) * Real.exp (∑ q ∈ (Finset.univ : Finset (GridPt G)).filter (fun q => ∃ i, 0 < (q i).val),
        -Real.log (1 - Real.exp (-t * neumEig3D G q)))) := by
  constructor
  · intro hb_pos
    have h := sym_boltzmann_subset_le N Finset.univ b (fun q _ => by linarith [mul_nonneg ht.le (neumEig3D_nonneg G q)])
    rw [show (Finset.univ : Finset (Σ p : Fin (N + 1), Sym (GridPt G) p.val)).filter (fun x => ∀ q ∈ x.2.1, q ∈ Finset.univ) = Finset.univ by ext; simp] at h
    rw [← Fin.sum_univ_eq_sum_range]
    refine le_trans ?_ h
    rw [Fintype.sum_sigma (f := fun x : Σ p : Fin (N + 1), Sym (GridPt G) p.val =>
      Real.exp (-b * (x.1.val : ℝ) - t * (x.2.1.map (neumEig3D G)).sum))]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ => le_of_eq (by rw [← Real.exp_add]; congr 1; ring)
  · let S0 : Finset (GridPt G) := Finset.univ.filter fun q => ∃ i, 0 < (q i).val
    have h := sym_boltzmann_subset_le N S0 0 (fun q hq => by
      rcases (Finset.mem_filter.mp hq).2 with ⟨i, hi⟩
      have hpos_i : 0 < 1 - Real.cos (Real.pi * ((q i).val : ℝ) / (G i : ℝ)) := by
        have hlt_pi : Real.pi * ((q i).val : ℝ) / (G i : ℝ) < Real.pi := by
          rw [div_lt_iff₀ (Nat.cast_pos.mpr (hG i))]
          have : ((q i).val : ℝ) < (G i : ℝ) := by exact_mod_cast (q i).isLt
          nlinarith [Real.pi_pos]
        have hpos_θ : 0 < Real.pi * ((q i).val : ℝ) / (G i : ℝ) :=
          div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hi)) (Nat.cast_pos.mpr (hG i))
        have hcos_lt : Real.cos (Real.pi * ((q i).val : ℝ) / (G i : ℝ)) < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos_θ.le, hlt_pi.le⟩ hpos_θ
        rw [Real.cos_zero] at hcos_lt; linarith
      have hge : 1 - Real.cos (Real.pi * ((q i).val : ℝ) / (G i : ℝ)) ≤ neumEig3D G q :=
        Finset.single_le_sum (f := fun j : Fin 3 => 1 - Real.cos (Real.pi * ((q j).val : ℝ) / (G j : ℝ)))
          (fun j _ => by linarith [Real.cos_le_one (Real.pi * ((q j).val : ℝ) / (G j : ℝ))]) (Finset.mem_univ i)
      linarith [mul_pos ht (lt_of_lt_of_le hpos_i hge)])
    simp only [neg_zero, zero_mul, zero_sub] at h
    let q0 : GridPt G := fun i => ⟨0, hG i⟩
    have hS0_compl : ∀ q : GridPt G, q ∉ S0 ↔ q = q0 := fun q => by
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_lt, Nat.le_zero]
      exact ⟨fun h => funext fun i => Fin.ext (h i), fun h i => by rw [h]⟩
    have heig0 : neumEig3D G q0 = 0 := by simp [neumEig3D, q0]
    let strip0 : (Σ p : Fin (N + 1), Sym (GridPt G) p.val) → (Σ p' : Fin (N + 1), Sym (GridPt G) p'.val) :=
      fun ⟨p, m⟩ =>
        let ms' := m.1.filter (· ≠ q0)
        ⟨⟨ms'.card, lt_of_le_of_lt (Multiset.card_le_card (Multiset.filter_le _ _)) (by rw [m.2]; exact p.isLt)⟩, ⟨ms', rfl⟩⟩
    have hstrip_mem : ∀ x, ∀ q ∈ (strip0 x).2.1, q ∈ S0 := fun x q hq => by
      by_contra hn; exact (Multiset.mem_filter.mp hq).2 ((hS0_compl q).mp hn)
    have hstrip_eig : ∀ x : Σ p : Fin (N + 1), Sym (GridPt G) p.val,
        ((strip0 x).2.1.map (neumEig3D G)).sum = (x.2.1.map (neumEig3D G)).sum := fun ⟨_, m⟩ => by
      have hsp := (Multiset.filter_add_not (· ≠ q0) m.1).symm
      conv_rhs => rw [hsp, Multiset.map_add, Multiset.sum_add]
      have hz : ((m.1.filter (fun q => ¬ q ≠ q0)).map (neumEig3D G)).sum = 0 :=
        Multiset.sum_eq_zero fun r hr => by
          rcases Multiset.mem_map.mp hr with ⟨q, hq, rfl⟩
          rw [not_not.mp (Multiset.mem_filter.mp hq).2, heig0]
      rw [hz, add_zero]
    have hfiber_le : ∀ y ∈ (Finset.univ : Finset (Σ p' : Fin (N + 1), Sym (GridPt G) p'.val)).filter (fun y => ∀ q ∈ y.2.1, q ∈ S0),
        ((Finset.univ : Finset (Σ p : Fin (N + 1), Sym (GridPt G) p.val)).filter (fun x => strip0 x = y)).card ≤ N + 1 := fun y _ => by
      have hinj : Set.InjOn (fun x : Σ p : Fin (N + 1), Sym (GridPt G) p.val => x.1)
          (↑((Finset.univ : Finset _).filter (fun x => strip0 x = y))) := by
        rintro ⟨p₁, m₁⟩ h1 ⟨p₂, m₂⟩ h2 hp; dsimp only at hp; subst hp
        have hfl : m₁.1.filter (· ≠ q0) = m₂.1.filter (· ≠ q0) :=
          congr_arg (fun z => z.2.1) ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
        have hcnt : ∀ q, m₁.1.count q = m₂.1.count q := fun q => by
          by_cases hq : q = q0
          · subst hq
            have hc1 := congr_arg Multiset.card (Multiset.filter_add_not (· ≠ q0) m₁.1)
            have hc2 := congr_arg Multiset.card (Multiset.filter_add_not (· ≠ q0) m₂.1)
            rw [Multiset.card_add] at hc1 hc2
            have he1 : (m₁.1.filter (fun r => ¬ r ≠ q0)).card = m₁.1.count q0 := by
              rw [Multiset.count_eq_card_filter_eq]; congr 1; exact Multiset.filter_congr fun r _ => by simp [eq_comm]
            have he2 : (m₂.1.filter (fun r => ¬ r ≠ q0)).card = m₂.1.count q0 := by
              rw [Multiset.count_eq_card_filter_eq]; congr 1; exact Multiset.filter_congr fun r _ => by simp [eq_comm]
            have : (m₁.1.filter (· ≠ q0)).card = (m₂.1.filter (· ≠ q0)).card := congr_arg Multiset.card hfl
            rw [m₁.2] at hc1; rw [m₂.2] at hc2; omega
          · have h1' := congr_arg (fun s => s.count q) hfl; simpa [Multiset.count_filter, hq] using h1'
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Multiset.ext.mpr hcnt)))
      exact (Finset.card_le_card_of_injOn (fun x => x.1) (fun _ _ => Finset.mem_univ _) hinj).trans_eq (by simp)
    let tgt : Finset (Σ p' : Fin (N + 1), Sym (GridPt G) p'.val) :=
      Finset.univ.filter fun y => ∀ q ∈ y.2.1, q ∈ S0
    let wfn : (Σ p : Fin (N + 1), Sym (GridPt G) p.val) → ℝ :=
      fun x => Real.exp (-t * (x.2.1.map (neumEig3D G)).sum)
    have hstep1 : ∑ p ∈ Finset.range (N + 1), ∑ m ∈ (Finset.univ : Finset (Sym (GridPt G) p)),
          Real.exp (-t * (m.1.map (neumEig3D G)).sum) =
        ∑ y ∈ tgt, ∑ x ∈ Finset.univ.filter (fun x => strip0 x = y), wfn x := by
      rw [← Fin.sum_univ_eq_sum_range, ← Fintype.sum_sigma (f := wfn)]
      exact (Finset.sum_fiberwise_of_maps_to (g := strip0) (t := tgt)
        (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstrip_mem x⟩) wfn).symm
    have hstep2 : ∑ y ∈ tgt, ∑ x ∈ Finset.univ.filter (fun x => strip0 x = y), wfn x ≤
        ((N : ℝ) + 1) * ∑ y ∈ tgt, wfn y := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      have hcongr : ∑ x ∈ Finset.univ.filter (fun x => strip0 x = y), wfn x =
          ((Finset.univ.filter (fun x => strip0 x = y)).card : ℝ) * wfn y := by
        calc ∑ x ∈ Finset.univ.filter (fun x => strip0 x = y), wfn x
            = ∑ _x ∈ Finset.univ.filter (fun x => strip0 x = y), wfn y :=
              Finset.sum_congr rfl fun x hx => by
                dsimp only [wfn]
                congr 2; rw [← hstrip_eig x, (Finset.mem_filter.mp hx).2]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber_le y hy) (Real.exp_pos _).le
    exact hstep1.le.trans (hstep2.trans (mul_le_mul_of_nonneg_left (by simpa [tgt, wfn] using h) (by positivity)))

/-! ### Discrete 1D/2D Path & Sobolev Inequalities (For Coarse Averaging) -/

/-- 1D Cauchy–Schwarz along a path `γ : Fin (L + 1) → α`. -/
lemma path_sq_le {α : Type*} (f : α → ℝ) {L : ℕ} (γ : Fin (L + 1) → α) :
    (f (γ (Fin.last L)) - f (γ 0)) ^ 2 ≤
      (L : ℝ) * ∑ k : Fin L, (f (γ k.succ) - f (γ k.castSucc)) ^ 2 := by
  have htele : f (γ (Fin.last L)) - f (γ 0) = ∑ k : Fin L, (f (γ k.succ) - f (γ k.castSucc)) := by
    induction L with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      have hih := ih (fun j => γ j.castSucc)
      have hsum_eq : ∑ i : Fin n, (f (γ i.castSucc.succ) - f (γ i.castSucc.castSucc)) =
          ∑ i : Fin n, (f (γ i.succ.castSucc) - f (γ i.castSucc.castSucc)) :=
        Finset.sum_congr rfl fun i _ => by rw [Fin.succ_castSucc]
      rw [hsum_eq, ← hih]
      have h1 : (Fin.last n).succ = Fin.last (n + 1) := rfl
      have h3 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
      rw [h1, h3]; ring
  rw [htele]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin L)))
    (f := fun k => f (γ k.succ) - f (γ k.castSucc))
  simpa [Finset.card_univ, Fintype.card_fin] using hcs

/-- 2D discrete energy on `Fin s × Fin s` using `finNext` (zero boundary filter!). -/
noncomputable def energy2D {s : ℕ} (h : (Fin s × Fin s) → ℝ) : ℝ :=
  (∑ u : Fin s × Fin s, (h (finNext u.1, u.2) - h u) ^ 2) +
  (∑ u : Fin s × Fin s, (h (u.1, finNext u.2) - h u) ^ 2)

/-- 2D dyadic Sobolev inequality: `(h a - avg h)^2 ≤ 8 * (Nat.clog 2 s + 1)^2 * energy2D h`! -/
lemma point_to_square_avg_2d {s : ℕ} (hs : 2 ≤ s) (h : (Fin s × Fin s) → ℝ) (a : Fin s × Fin s) :
    (h a - ((s * s : ℕ) : ℝ)⁻¹ * ∑ v : Fin s × Fin s, h v) ^ 2 ≤
      8 * ((Nat.clog 2 s + 1 : ℕ) : ℝ) ^ 2 * energy2D h := by
  have hE_nn : 0 ≤ energy2D h := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h1d_x : ∀ (x y z : Fin s) (a₂ L₂ : ℕ), a₂ ≤ x.val → x.val < a₂ + L₂ → a₂ ≤ y.val → y.val < a₂ + L₂ → a₂ + L₂ ≤ s →
      (h (x, z) - h (y, z)) ^ 2 ≤ (L₂ : ℝ) *
        ∑ t ∈ (Finset.univ : Finset (Fin s)).filter (fun t => a₂ ≤ t.val ∧ t.val < a₂ + L₂),
          (h (finNext t, z) - h (t, z)) ^ 2 := by
    intro x y z a₂ L₂ hx1 hx2 hy1 hy2 hbd
    have hord : ∀ (p q : Fin s), a₂ ≤ p.val → p.val ≤ q.val → q.val < a₂ + L₂ →
        (h (q, z) - h (p, z)) ^ 2 ≤ (L₂ : ℝ) *
          ∑ t ∈ (Finset.univ : Finset (Fin s)).filter (fun t => a₂ ≤ t.val ∧ t.val < a₂ + L₂),
            (h (finNext t, z) - h (t, z)) ^ 2 := fun p q hp hpq hq => by
      let γ : Fin (q.val - p.val + 1) → Fin s := fun k => ⟨p.val + k.val, by omega⟩
      have hcs := path_sq_le (fun u : Fin s => h (u, z)) γ
      have hlast : γ (Fin.last (q.val - p.val)) = q := Fin.ext (by dsimp [γ, Fin.last]; omega)
      have hzero : γ 0 = p := Fin.ext (by dsimp [γ])
      rw [hlast, hzero] at hcs
      have hstep : ∀ k : Fin (q.val - p.val), γ k.succ = finNext (γ k.castSucc) := fun k =>
        Fin.ext (by
          have hk := k.isLt
          have h1 : (γ k.succ).val = p.val + (k.val + 1) := rfl
          have h2 : (γ k.castSucc).val = p.val + k.val := rfl
          rw [h1, finNext_val_of_lt _ (by rw [h2]; omega), h2]; omega)
      simp_rw [hstep] at hcs
      let img := Finset.univ.image fun k : Fin (q.val - p.val) => γ k.castSucc
      have hsub : img ⊆ (Finset.univ : Finset (Fin s)).filter (fun t => a₂ ≤ t.val ∧ t.val < a₂ + L₂) := fun u hu => by
        rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [γ]; omega⟩
      have heq : ∑ k : Fin (q.val - p.val), (h (finNext (γ k.castSucc), z) - h (γ k.castSucc, z)) ^ 2 =
          ∑ t ∈ img, (h (finNext t, z) - h (t, z)) ^ 2 :=
        (Finset.sum_image (s := Finset.univ) (f := fun t => (h (finNext t, z) - h (t, z)) ^ 2)
          (g := fun k : Fin (q.val - p.val) => γ k.castSucc)
          (fun k₁ _ k₂ _ he => Fin.ext (by have := congr_arg Fin.val he; dsimp [γ] at this; omega))).symm
      rw [heq] at hcs
      exact hcs.trans (mul_le_mul (by exact_mod_cast (by omega : q.val - p.val ≤ L₂))
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
    rcases le_total x.val y.val with hle | hle
    · rw [show (h (x, z) - h (y, z)) ^ 2 = (h (y, z) - h (x, z)) ^ 2 by ring]; exact hord x y hx1 hle hy2
    · exact hord y x hy1 hle hx2
  have h1d_y : ∀ (x y z : Fin s) (b₂ L₂ : ℕ), b₂ ≤ x.val → x.val < b₂ + L₂ → b₂ ≤ y.val → y.val < b₂ + L₂ → b₂ + L₂ ≤ s →
      (h (z, x) - h (z, y)) ^ 2 ≤ (L₂ : ℝ) *
        ∑ t ∈ (Finset.univ : Finset (Fin s)).filter (fun t => b₂ ≤ t.val ∧ t.val < b₂ + L₂),
          (h (z, finNext t) - h (z, t)) ^ 2 := by
    intro x y z b₂ L₂ hx1 hx2 hy1 hy2 hbd
    have hord : ∀ (p q : Fin s), b₂ ≤ p.val → p.val ≤ q.val → q.val < b₂ + L₂ →
        (h (z, q) - h (z, p)) ^ 2 ≤ (L₂ : ℝ) *
          ∑ t ∈ (Finset.univ : Finset (Fin s)).filter (fun t => b₂ ≤ t.val ∧ t.val < b₂ + L₂),
            (h (z, finNext t) - h (z, t)) ^ 2 := fun p q hp hpq hq => by
      let γ : Fin (q.val - p.val + 1) → Fin s := fun k => ⟨p.val + k.val, by omega⟩
      have hcs := path_sq_le (fun u : Fin s => h (z, u)) γ
      have hlast : γ (Fin.last (q.val - p.val)) = q := Fin.ext (by dsimp [γ, Fin.last]; omega)
      have hzero : γ 0 = p := Fin.ext (by dsimp [γ])
      rw [hlast, hzero] at hcs
      have hstep : ∀ k : Fin (q.val - p.val), γ k.succ = finNext (γ k.castSucc) := fun k =>
        Fin.ext (by
          have hk := k.isLt
          have h1 : (γ k.succ).val = p.val + (k.val + 1) := rfl
          have h2 : (γ k.castSucc).val = p.val + k.val := rfl
          rw [h1, finNext_val_of_lt _ (by rw [h2]; omega), h2]; omega)
      simp_rw [hstep] at hcs
      let img := Finset.univ.image fun k : Fin (q.val - p.val) => γ k.castSucc
      have hsub : img ⊆ (Finset.univ : Finset (Fin s)).filter (fun t => b₂ ≤ t.val ∧ t.val < b₂ + L₂) := fun u hu => by
        rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [γ]; omega⟩
      have heq : ∑ k : Fin (q.val - p.val), (h (z, finNext (γ k.castSucc)) - h (z, γ k.castSucc)) ^ 2 =
          ∑ t ∈ img, (h (z, finNext t) - h (z, t)) ^ 2 :=
        (Finset.sum_image (s := Finset.univ) (f := fun t => (h (z, finNext t) - h (z, t)) ^ 2)
          (g := fun k : Fin (q.val - p.val) => γ k.castSucc)
          (fun k₁ _ k₂ _ he => Fin.ext (by have := congr_arg Fin.val he; dsimp [γ] at this; omega))).symm
      rw [heq] at hcs
      exact hcs.trans (mul_le_mul (by exact_mod_cast (by omega : q.val - p.val ≤ L₂))
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
    rcases le_total x.val y.val with hle | hle
    · rw [show (h (z, x) - h (z, y)) ^ 2 = (h (z, y) - h (z, x)) ^ 2 by ring]; exact hord x y hx1 hle hy2
    · exact hord y x hy1 hle hx2
  -- Square-to-doubled-square bound (constant 8, zero boundary filters!)
  have hsq_diff : ∀ {a₁ b₁ L₁ a₂ b₂ L₂ : ℕ}, 0 < L₁ → L₂ ≤ 2 * L₁ →
      a₂ ≤ a₁ → a₁ + L₁ ≤ a₂ + L₂ → b₂ ≤ b₁ → b₁ + L₁ ≤ b₂ + L₂ → a₂ + L₂ ≤ s → b₂ + L₂ ≤ s →
      let S₁ : Finset (Fin s × Fin s) := Finset.univ.filter fun u => a₁ ≤ u.1.val ∧ u.1.val < a₁ + L₁ ∧ b₁ ≤ u.2.val ∧ u.2.val < b₁ + L₁
      let S₂ : Finset (Fin s × Fin s) := Finset.univ.filter fun u => a₂ ≤ u.1.val ∧ u.1.val < a₂ + L₂ ∧ b₂ ≤ u.2.val ∧ u.2.val < b₂ + L₂
      ((S₁.card : ℝ)⁻¹ * ∑ u ∈ S₁, h u - (S₂.card : ℝ)⁻¹ * ∑ v ∈ S₂, h v) ^ 2 ≤ 8 * energy2D h := by
    intro a₁ b₁ L₁ a₂ b₂ L₂ hL₁ hL₂ ha1 ha2 hb1 hb2 hbd_a hbd_b S₁ S₂
    have hcard_rect : ∀ a0 b0 L0, a0 + L0 ≤ s → b0 + L0 ≤ s →
        (Finset.univ.filter fun u : Fin s × Fin s => a0 ≤ u.1.val ∧ u.1.val < a0 + L0 ∧ b0 ≤ u.2.val ∧ u.2.val < b0 + L0).card = L0 * L0 := by
      intro a0 b0 L0 h1 h2
      have he := Finset.card_bij (s := Finset.univ.filter fun u : Fin s × Fin s => a0 ≤ u.1.val ∧ u.1.val < a0 + L0 ∧ b0 ≤ u.2.val ∧ u.2.val < b0 + L0)
        (t := Finset.Ico a0 (a0 + L0) ×ˢ Finset.Ico b0 (b0 + L0)) (fun u _ => (u.1.val, u.2.val))
        (fun u hu => by have := (Finset.mem_filter.mp hu).2; exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨this.1, this.2.1⟩, Finset.mem_Ico.mpr ⟨this.2.2.1, this.2.2.2⟩⟩)
        (fun _ _ _ _ heq => Prod.ext (Fin.ext (congr_arg Prod.fst heq)) (Fin.ext (congr_arg Prod.snd heq)))
        (fun ⟨x, y⟩ hxy => by
          rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
          have hx' := Finset.mem_Ico.mp hx; have hy' := Finset.mem_Ico.mp hy
          exact ⟨(⟨x, by omega⟩, ⟨y, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.1, hx'.2, hy'.1, hy'.2⟩, rfl⟩)
      rw [he, Finset.card_product, Nat.card_Ico, Nat.card_Ico]; simp
    have hc1 : S₁.card = L₁ * L₁ := hcard_rect a₁ b₁ L₁ (by omega) (by omega)
    have hc2 : S₂.card = L₂ * L₂ := hcard_rect a₂ b₂ L₂ hbd_a hbd_b
    have hL2_pos : 0 < L₂ := by omega
    have h1_pos : (0 : ℝ) < (S₁.card : ℝ) := by rw [hc1]; exact_mod_cast Nat.mul_pos hL₁ hL₁
    have h2_pos : (0 : ℝ) < (S₂.card : ℝ) := by rw [hc2]; exact_mod_cast Nat.mul_pos hL2_pos hL2_pos
    have hdiff_eq : (S₁.card : ℝ)⁻¹ * ∑ u ∈ S₁, h u - (S₂.card : ℝ)⁻¹ * ∑ v ∈ S₂, h v =
        ((S₁.card : ℝ) * (S₂.card : ℝ))⁻¹ * ∑ u ∈ S₁, ∑ v ∈ S₂, (h u - h v) := by
      have hsum_eq : ∑ u ∈ S₁, ∑ v ∈ S₂, (h u - h v) =
          (S₂.card : ℝ) * (∑ u ∈ S₁, h u) - (S₁.card : ℝ) * (∑ v ∈ S₂, h v) := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        rw [← Finset.mul_sum]
      rw [hsum_eq]; field_simp [h1_pos.ne', h2_pos.ne']
    have hcs : ((S₁.card : ℝ)⁻¹ * ∑ u ∈ S₁, h u - (S₂.card : ℝ)⁻¹ * ∑ v ∈ S₂, h v) ^ 2 ≤
        ((S₁.card : ℝ) * (S₂.card : ℝ))⁻¹ * ∑ u ∈ S₁, ∑ v ∈ S₂, (h u - h v) ^ 2 := by
      rw [hdiff_eq, mul_pow]
      have hsq := sq_sum_le_card_mul_sum_sq (s := S₁ ×ˢ S₂) (f := fun p => h p.1 - h p.2)
      rw [Finset.sum_product, Finset.sum_product, Finset.card_product, Nat.cast_mul] at hsq
      calc (((S₁.card : ℝ) * (S₂.card : ℝ))⁻¹) ^ 2 * (∑ u ∈ S₁, ∑ v ∈ S₂, (h u - h v)) ^ 2
          ≤ (((S₁.card : ℝ) * (S₂.card : ℝ))⁻¹) ^ 2 * (((S₁.card : ℝ) * (S₂.card : ℝ)) * ∑ u ∈ S₁, ∑ v ∈ S₂, (h u - h v) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = _ := by field_simp [h1_pos.ne', h2_pos.ne']
    have hpt : ∀ u ∈ S₁, ∀ v ∈ S₂, (h u - h v) ^ 2 ≤
        2 * (L₂ : ℝ) * ∑ t : Fin s, (h (finNext t, u.2) - h (t, u.2)) ^ 2 +
        2 * (L₂ : ℝ) * ∑ t : Fin s, (h (v.1, finNext t) - h (v.1, t)) ^ 2 := fun u hu v hv => by
      have hu' := (Finset.mem_filter.mp hu).2; have hv' := (Finset.mem_filter.mp hv).2
      have htri : (h u - h v) ^ 2 ≤ 2 * (h (u.1, u.2) - h (v.1, u.2)) ^ 2 + 2 * (h (v.1, u.2) - h (v.1, v.2)) ^ 2 := by
        have hsq0 : 0 ≤ ((h (u.1, u.2) - h (v.1, u.2)) - (h (v.1, u.2) - h (v.1, v.2))) ^ 2 := sq_nonneg _
        have heq0 : h u - h v = (h (u.1, u.2) - h (v.1, u.2)) + (h (v.1, u.2) - h (v.1, v.2)) := by
          cases u; cases v; ring
        rw [heq0]; linarith
      have h1 := (h1d_x u.1 v.1 u.2 a₂ L₂ (by omega) (by omega) hv'.1 hv'.2.1 hbd_a).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      have h2 := (h1d_y u.2 v.2 v.1 b₂ L₂ (by omega) (by omega) hv'.2.2.1 hv'.2.2.2 hbd_b).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      linarith
    have hcard_u : ∀ y : Fin s, (S₁.filter fun u => u.2 = y).card ≤ L₁ := fun y => by
      rw [← Finset.card_image_of_injOn (s := S₁.filter fun u => u.2 = y) (f := fun u => u.1.val)
        (fun u₁ h₁ u₂ h₂ heq => Prod.ext (Fin.ext heq) ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm))]
      exact (Finset.card_le_card fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
        exact Finset.mem_Ico.mpr ⟨this.1, this.2.1⟩).trans_eq (by rw [Nat.card_Ico]; omega)
    have hcard_v : ∀ x : Fin s, (S₂.filter fun v => v.1 = x).card ≤ L₂ := fun x => by
      rw [← Finset.card_image_of_injOn (s := S₂.filter fun v => v.1 = x) (f := fun v => v.2.val)
        (fun v₁ h₁ v₂ h₂ heq => Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) (Fin.ext heq))]
      exact (Finset.card_le_card fun y hy => by
        rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        exact Finset.mem_Ico.mpr ⟨this.2.2.1, this.2.2.2⟩).trans_eq (by rw [Nat.card_Ico]; omega)
    have hs1 : ∑ u ∈ S₁, ∑ _v ∈ S₂, ∑ t : Fin s, (h (finNext t, u.2) - h (t, u.2)) ^ 2 ≤
        (S₂.card : ℝ) * (L₁ : ℝ) * ∑ w : Fin s × Fin s, (h (finNext w.1, w.2) - h w) ^ 2 := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [show ∑ w : Fin s × Fin s, (h (finNext w.1, w.2) - h w) ^ 2 =
          ∑ y : Fin s, ∑ t : Fin s, (h (finNext t, y) - h (t, y)) ^ 2 by
        rw [Fintype.sum_prod_type, Finset.sum_comm]]
      rw [show ∑ u ∈ S₁, ∑ t : Fin s, (h (finNext t, u.2) - h (t, u.2)) ^ 2 =
          ∑ y : Fin s, ((S₁.filter fun u => u.2 = y).card : ℝ) * ∑ t : Fin s, (h (finNext t, y) - h (t, y)) ^ 2 by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2], Finset.sum_const, nsmul_eq_mul]]
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_u y) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hs2 : ∑ _u ∈ S₁, ∑ v ∈ S₂, ∑ t : Fin s, (h (v.1, finNext t) - h (v.1, t)) ^ 2 ≤
        (S₁.card : ℝ) * (L₂ : ℝ) * ∑ w : Fin s × Fin s, (h (w.1, finNext w.2) - h w) ^ 2 := by
      simp_rw [Finset.sum_const, nsmul_eq_mul]; rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [Fintype.sum_prod_type]
      rw [show ∑ v ∈ S₂, ∑ t : Fin s, (h (v.1, finNext t) - h (v.1, t)) ^ 2 =
          ∑ x : Fin s, ((S₂.filter fun v => v.1 = x).card : ℝ) * ∑ t : Fin s, (h (x, finNext t) - h (x, t)) ^ 2 by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2], Finset.sum_const, nsmul_eq_mul]]
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_v x) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsum_uv : ∑ u ∈ S₁, ∑ v ∈ S₂, (h u - h v) ^ 2 ≤ 8 * (S₁.card : ℝ) * (S₂.card : ℝ) * energy2D h := by
      have he1_nn : 0 ≤ ∑ w : Fin s × Fin s, (h (finNext w.1, w.2) - h w) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have he2_nn : 0 ≤ ∑ w : Fin s × Fin s, (h (w.1, finNext w.2) - h w) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hL_r : (L₂ : ℝ) ≤ 2 * (L₁ : ℝ) := by exact_mod_cast hL₂
      have hc1_r : (S₁.card : ℝ) = (L₁ : ℝ) * (L₁ : ℝ) := by rw [hc1]; push_cast; rfl
      have hc2_r : (S₂.card : ℝ) = (L₂ : ℝ) * (L₂ : ℝ) := by rw [hc2]; push_cast; rfl
      calc _ ≤ 2 * (L₂ : ℝ) * (∑ u ∈ S₁, ∑ _v ∈ S₂, ∑ t : Fin s, (h (finNext t, u.2) - h (t, u.2)) ^ 2) +
               2 * (L₂ : ℝ) * (∑ _u ∈ S₁, ∑ v ∈ S₂, ∑ t : Fin s, (h (v.1, finNext t) - h (v.1, t)) ^ 2) := by
              calc _ ≤ ∑ u ∈ S₁, ∑ v ∈ S₂, (2 * (L₂ : ℝ) * ∑ t, _ + 2 * (L₂ : ℝ) * ∑ t, _) :=
                    Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hpt u hu v hv
                _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ 2 * (L₂ : ℝ) * ((S₂.card : ℝ) * (L₁ : ℝ) * ∑ w, (h (finNext w.1, w.2) - h w) ^ 2) +
            2 * (L₂ : ℝ) * ((S₁.card : ℝ) * (L₂ : ℝ) * ∑ w, (h (w.1, finNext w.2) - h w) ^ 2) := add_le_add (mul_le_mul_of_nonneg_left hs1 (by positivity)) (mul_le_mul_of_nonneg_left hs2 (by positivity))
        _ ≤ 8 * (S₁.card : ℝ) * (S₂.card : ℝ) * energy2D h := by
              have hL1_nn : (0 : ℝ) ≤ L₁ := Nat.cast_nonneg _
              have hL2_nn : (0 : ℝ) ≤ L₂ := Nat.cast_nonneg _
              have ht1 : 2 * (L₂ : ℝ) * ((S₂.card : ℝ) * (L₁ : ℝ)) ≤ 4 * (S₁.card : ℝ) * (S₂.card : ℝ) := by
                have h2L : 2 * (L₂ : ℝ) * (L₁ : ℝ) ≤ 4 * ((L₁ : ℝ) * (L₁ : ℝ)) := by nlinarith
                calc 2 * (L₂ : ℝ) * ((S₂.card : ℝ) * (L₁ : ℝ))
                    = (2 * (L₂ : ℝ) * (L₁ : ℝ)) * (S₂.card : ℝ) := by ring
                  _ ≤ (4 * ((L₁ : ℝ) * (L₁ : ℝ))) * (S₂.card : ℝ) := mul_le_mul_of_nonneg_right h2L h2_pos.le
                  _ = 4 * (S₁.card : ℝ) * (S₂.card : ℝ) := by rw [hc1_r]
              have ht2 : 2 * (L₂ : ℝ) * ((S₁.card : ℝ) * (L₂ : ℝ)) = 2 * (S₁.card : ℝ) * (S₂.card : ℝ) := by
                rw [hc2_r]; ring
              dsimp only [energy2D]
              calc 2 * (L₂ : ℝ) * ((S₂.card : ℝ) * (L₁ : ℝ) * ∑ w, (h (finNext w.1, w.2) - h w) ^ 2) +
                    2 * (L₂ : ℝ) * ((S₁.card : ℝ) * (L₂ : ℝ) * ∑ w, (h (w.1, finNext w.2) - h w) ^ 2)
                  = (2 * (L₂ : ℝ) * ((S₂.card : ℝ) * (L₁ : ℝ))) * ∑ w, (h (finNext w.1, w.2) - h w) ^ 2 +
                    (2 * (L₂ : ℝ) * ((S₁.card : ℝ) * (L₂ : ℝ))) * ∑ w, (h (w.1, finNext w.2) - h w) ^ 2 := by ring
                _ ≤ (4 * (S₁.card : ℝ) * (S₂.card : ℝ)) * ∑ w, (h (finNext w.1, w.2) - h w) ^ 2 +
                    (2 * (S₁.card : ℝ) * (S₂.card : ℝ)) * ∑ w, (h (w.1, finNext w.2) - h w) ^ 2 := add_le_add (mul_le_mul_of_nonneg_right ht1 he1_nn) (by rw [ht2])
                _ ≤ 8 * (S₁.card : ℝ) * (S₂.card : ℝ) *
                    (∑ w, (h (finNext w.1, w.2) - h w) ^ 2 + ∑ w, (h (w.1, finNext w.2) - h w) ^ 2) := by
                      nlinarith [mul_pos h1_pos h2_pos, he1_nn, he2_nn]
    calc _ ≤ ((S₁.card : ℝ) * (S₂.card : ℝ))⁻¹ * (8 * (S₁.card : ℝ) * (S₂.card : ℝ) * energy2D h) :=
          hcs.trans (mul_le_mul_of_nonneg_left hsum_uv (by positivity))
      _ = 8 * energy2D h := by field_simp [h1_pos.ne', h2_pos.ne']
  set m := Nat.clog 2 s
  have hs_le : s ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) s
  let L : ℕ → ℕ := fun j => min (2 ^ j) s
  let ax : ℕ → ℕ := fun j => min a.1.val (s - L j)
  let ay : ℕ → ℕ := fun j => min a.2.val (s - L j)
  let sq_j : ℕ → Finset (Fin s × Fin s) := fun j =>
    Finset.univ.filter fun u => ax j ≤ u.1.val ∧ u.1.val < ax j + L j ∧ ay j ≤ u.2.val ∧ u.2.val < ay j + L j
  let avg : ℕ → ℝ := fun j => ((sq_j j).card : ℝ)⁻¹ * ∑ u ∈ sq_j j, h u
  have hsq0 : sq_j 0 = {a} := by
    ext u; simp only [sq_j, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hL0 : L 0 = 1 := by dsimp [L]; omega
    have hax0 : ax 0 = a.1.val := by dsimp [ax]; omega
    have hay0 : ay 0 = a.2.val := by dsimp [ay]; omega
    rw [hL0, hax0, hay0]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)),
      fun he => by subst he; omega⟩
  have hsqm : sq_j m = Finset.univ := by
    ext u; simp only [sq_j, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hLm : L m = s := min_eq_right hs_le
    have haxm : ax m = 0 := by dsimp [ax]; rw [hLm]; omega
    have haym : ay m = 0 := by dsimp [ay]; rw [hLm]; omega
    rw [hLm, haxm, haym]; omega
  have hstep : ∀ j : ℕ, (avg (j + 1) - avg j) ^ 2 ≤ 8 * energy2D h := fun j => by
    rw [show (avg (j + 1) - avg j) ^ 2 = (avg j - avg (j + 1)) ^ 2 by ring]
    have hL_le : L j ≤ L (j + 1) := min_le_min_right s (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
    have hL_hi : L (j + 1) ≤ 2 * L j := by dsimp [L]; rw [pow_succ']; omega
    have hL_le_s : ∀ k, L k ≤ s := fun k => min_le_right _ _
    have hax_le : ax (j + 1) ≤ ax j := min_le_min_left a.1.val (Nat.sub_le_sub_left hL_le s)
    have hay_le : ay (j + 1) ≤ ay j := min_le_min_left a.2.val (Nat.sub_le_sub_left hL_le s)
    have hax_hi : ax j + L j ≤ ax (j + 1) + L (j + 1) := by
      have := hL_le_s j; have := hL_le_s (j + 1); dsimp [ax]; omega
    have hay_hi : ay j + L j ≤ ay (j + 1) + L (j + 1) := by
      have := hL_le_s j; have := hL_le_s (j + 1); dsimp [ay]; omega
    exact hsq_diff (lt_min (by positivity) (by omega)) hL_hi hax_le hax_hi hay_le hay_hi
      (by have := hL_le_s (j + 1); dsimp [ax]; omega)
      (by have := hL_le_s (j + 1); dsimp [ay]; omega)
  have hcs := path_sq_le avg (L := m) (fun k => k.val)
  have h0_eq : avg 0 = h a := by simp [avg, hsq0]
  have hm_eq : avg m = ((s * s : ℕ) : ℝ)⁻¹ * ∑ v : Fin s × Fin s, h v := by
    simp [avg, hsqm, Fintype.card_prod, Fintype.card_fin]
  have hlast_v : (Fin.last m).val = m := rfl
  have hzero_v : (0 : Fin (m + 1)).val = 0 := rfl
  rw [hlast_v, hzero_v, hm_eq, h0_eq] at hcs
  have hsum_le : ∑ k : Fin m, (avg k.succ.val - avg k.castSucc.val) ^ 2 ≤ (m : ℝ) * (8 * energy2D h) :=
    (Finset.sum_le_sum fun k _ => hstep k.val).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  rw [show (h a - ((s * s : ℕ) : ℝ)⁻¹ * ∑ v : Fin s × Fin s, h v) ^ 2 =
      (((s * s : ℕ) : ℝ)⁻¹ * ∑ v : Fin s × Fin s, h v - h a) ^ 2 by ring]
  calc _ ≤ (m : ℝ) * ((m : ℝ) * (8 * energy2D h)) := hcs.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
    _ = 8 * (m : ℝ) ^ 2 * energy2D h := by ring
    _ ≤ 8 * ((m + 1 : ℕ) : ℝ) ^ 2 * energy2D h := by push_cast; nlinarith [hE_nn, Nat.cast_nonneg (α := ℝ) m]

/-- Monotonicity of the Neumann log-sum in box side lengths: `G i ≤ M` only shrinks the sum! -/
lemma neumann_log_sum_mono_box {G : Fin 3 → ℕ} {M : ℕ}
    (hG_pos : ∀ i, 0 < G i) (hG_le : ∀ i, G i ≤ M) {b t : ℝ} (hb : 0 ≤ b) (ht : 0 < t) :
    ∑ q ∈ (Finset.univ : Finset (GridPt G)).filter (fun q => ∃ i, 0 < (q i).val),
      -Real.log (1 - Real.exp (-b - t * neumEig3D G q)) ≤
    ∑ q ∈ (Finset.univ : Finset (Fin 3 → Fin M)).filter (fun q => ∃ i, 0 < (q i).val),
      -Real.log (1 - Real.exp (-b - t * ∑ i : Fin 3, (1 - Real.cos (Real.pi * (q i).val / (M : ℝ))))) := by
  let emb : GridPt G → (Fin 3 → Fin M) := fun q i => ⟨(q i).val, lt_of_lt_of_le (q i).isLt (hG_le i)⟩
  have hinj : Function.Injective emb := fun q₁ q₂ h => funext fun i =>
    Fin.ext (show (emb q₁ i).val = (emb q₂ i).val from congr_arg Fin.val (congr_fun h i))
  have hM_pos : 0 < M := lt_of_lt_of_le (hG_pos 0) (hG_le 0)
  have heig_pos_fn : ∀ (K : Fin 3 → ℕ) (hK : ∀ i, 0 < K i) (q : GridPt K),
      (∃ i, 0 < (q i).val) → 0 < neumEig3D K q := fun K hK q ⟨i, hi⟩ => by
    have h1 : 0 < Real.pi * ((q i).val : ℝ) / (K i : ℝ) :=
      div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hi)) (Nat.cast_pos.mpr (hK i))
    have h2 : Real.pi * ((q i).val : ℝ) / (K i : ℝ) < Real.pi := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr (hK i))]
      have : ((q i).val : ℝ) < (K i : ℝ) := by exact_mod_cast (q i).isLt
      nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos (Real.pi * ((q i).val : ℝ) / (K i : ℝ)) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h1.le, h2.le⟩ h1
    rw [Real.cos_zero] at hcos_lt
    have hpi : 0 < 1 - Real.cos (Real.pi * ((q i).val : ℝ) / (K i : ℝ)) := by linarith
    exact lt_of_lt_of_le hpi (Finset.single_le_sum
      (f := fun j : Fin 3 => 1 - Real.cos (Real.pi * ((q j).val : ℝ) / (K j : ℝ)))
      (fun j _ => by linarith [Real.cos_le_one (Real.pi * ((q j).val : ℝ) / (K j : ℝ))]) (Finset.mem_univ i))
  have hterm_le : ∀ q ∈ (Finset.univ : Finset (GridPt G)).filter (fun q => ∃ i, 0 < (q i).val),
      -Real.log (1 - Real.exp (-b - t * neumEig3D G q)) ≤
      -Real.log (1 - Real.exp (-b - t * ∑ i : Fin 3, (1 - Real.cos (Real.pi * ((emb q i).val : ℝ) / (M : ℝ))))) := by
    intro q hq
    have hcos_le : ∑ i : Fin 3, (1 - Real.cos (Real.pi * ((q i).val : ℝ) / (M : ℝ))) ≤ neumEig3D G q := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : 0 ≤ Real.pi * ((q i).val : ℝ) / (M : ℝ) := by positivity
      have h2 : Real.pi * ((q i).val : ℝ) / (M : ℝ) ≤ Real.pi * ((q i).val : ℝ) / (G i : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (hG_pos i)) (by exact_mod_cast hG_le i)
      have h3 : Real.pi * ((q i).val : ℝ) / (G i : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (hG_pos i))]
        have : ((q i).val : ℝ) ≤ (G i : ℝ) := by exact_mod_cast (q i).isLt.le
        nlinarith [Real.pi_pos]
      linarith [Real.strictAntiOn_cos.antitoneOn ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2]
    have heig_pos : 0 < ∑ i : Fin 3, (1 - Real.cos (Real.pi * ((q i).val : ℝ) / (M : ℝ))) :=
      heig_pos_fn (fun _ => M) (fun _ => hM_pos) (emb q) (Finset.mem_filter.mp hq).2
    have hexp_le : Real.exp (-b - t * neumEig3D G q) ≤
        Real.exp (-b - t * ∑ i : Fin 3, (1 - Real.cos (Real.pi * ((q i).val : ℝ) / (M : ℝ)))) :=
      Real.exp_le_exp.mpr (by nlinarith [ht, hcos_le])
    have hpos_r : 0 < 1 - Real.exp (-b - t * ∑ i : Fin 3, (1 - Real.cos (Real.pi * ((q i).val : ℝ) / (M : ℝ)))) := by
      have hlt : -b - t * ∑ i : Fin 3, (1 - Real.cos (Real.pi * ((q i).val : ℝ) / (M : ℝ))) < 0 := by
        linarith [mul_pos ht heig_pos]
      linarith [Real.exp_lt_one_iff.mpr hlt]
    exact neg_le_neg (Real.log_le_log hpos_r (by linarith))
  have hnn : ∀ q ∈ (Finset.univ : Finset (Fin 3 → Fin M)).filter (fun q => ∃ i, 0 < (q i).val),
      0 ≤ -Real.log (1 - Real.exp (-b - t * ∑ i : Fin 3, (1 - Real.cos (Real.pi * (q i).val / (M : ℝ))))) := by
    intro q hq
    have heig_pos : 0 < ∑ j : Fin 3, (1 - Real.cos (Real.pi * ((q j).val : ℝ) / (M : ℝ))) :=
      heig_pos_fn (fun _ => M) (fun _ => hM_pos) q (Finset.mem_filter.mp hq).2
    have hexp_pos := Real.exp_pos (-b - t * ∑ j : Fin 3, (1 - Real.cos (Real.pi * ((q j).val : ℝ) / (M : ℝ))))
    have hlt1 : Real.exp (-b - t * ∑ j : Fin 3, (1 - Real.cos (Real.pi * ((q j).val : ℝ) / (M : ℝ)))) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [mul_pos ht heig_pos])
    exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
  let dom := (Finset.univ : Finset (GridPt G)).filter (fun q => ∃ i, 0 < (q i).val)
  let img := dom.image emb
  let fn : (Fin 3 → Fin M) → ℝ := fun q =>
    -Real.log (1 - Real.exp (-b - t * ∑ i : Fin 3, (1 - Real.cos (Real.pi * (q i).val / (M : ℝ)))))
  have hsub : img ⊆ (Finset.univ : Finset (Fin 3 → Fin M)).filter (fun q => ∃ i, 0 < (q i).val) :=
    Finset.image_subset_iff.mpr fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
  calc ∑ q ∈ dom, -Real.log (1 - Real.exp (-b - t * neumEig3D G q))
      ≤ ∑ q ∈ dom, fn (emb q) := Finset.sum_le_sum hterm_le
    _ = ∑ q ∈ img, fn q := (Finset.sum_image (s := dom) (f := fn) (g := emb) (fun _ _ _ _ h => hinj h)).symm
    _ ≤ ∑ q ∈ (Finset.univ : Finset (Fin 3 → Fin M)).filter (fun q => ∃ i, 0 < (q i).val), fn q :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => hnn q hq

end Conjectures.EdgePublic.FerroThermalPressureLimits
