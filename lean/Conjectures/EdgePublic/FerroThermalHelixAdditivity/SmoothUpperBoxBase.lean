import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothBox1P

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy
open FerroPermCmp

/-!
Single-box residual upper bound for `topZMat (rectBox L) ((1 - δ) β' H - α β' V) 0`,
following Chapter 30 §4 of LUOLINGc325/EDGE-Public
papers/quantum-ferromagnets-cycles-diffusion/V08/paper.md.
-/

namespace FerroHelix

section ScaledResidual

/-- Generalized `blocked_mass_bound` allowing `K a b ≤ MK` instead of `K a b ≤ 1`. -/
lemma blocked_mass_bound_scaled {B : Type*} [Fintype B] {p : ℕ}
    (K : B → B → ℝ) (v : (Fin p → B) → ℝ)
    (D d MK : ℝ) (hd : 0 ≤ d) (hMK : 0 ≤ MK)
    (hk : ∀ a b, 0 ≤ K a b) (hk' : ∀ a b, K a b ≤ MK)
    (hrow : ∀ a, ∑ b, K a b ≤ d) (hdiag : ∀ a, K a a = 0)
    (hgrad : ∀ x : Fin p → B, ∀ i y, K (x i) y ≠ 0 →
      |v x - v (Function.update x i y)| ≤ D) :
    (Fintype.card B : ℝ) * ∑ x, blockedAct K v x ^ 2 ≤
      (p : ℝ) ^ 4 * d * MK * D ^ 2 * (Fintype.card B : ℝ) ^ p := by
  have hpt : ∀ x : Fin p → B, blockedAct K v x ^ 2 ≤
      (p : ℝ) ^ 2 * MK * ((∑ i, ∑ j, K (x i) (x j)) * D ^ 2) := fun x => by
    let f := fun z : Fin p × Fin p =>
      K (x z.1) (x z.2) * (v x - v (Function.update x z.1 (x z.2)))
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) f
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, ← sq] at cs
    have he : blockedAct K v x = ∑ z, f z := by rw [Fintype.sum_prod_type]; rfl
    rw [he]
    refine cs.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    change (K (x i) (x j) * (v x - v (Function.update x i (x j)))) ^ 2 ≤
      MK * (K (x i) (x j) * D ^ 2)
    by_cases h : K (x i) (x j) = 0
    · simp [h]
    rw [mul_pow]
    have hK2 : K (x i) (x j) ^ 2 ≤ MK * K (x i) (x j) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hk' _ _) (hk _ _)
    have hD2 : (v x - v (Function.update x i (x j))) ^ 2 ≤ D ^ 2 :=
      sq_le_sq.mpr ((hgrad x i (x j) h).trans (le_abs_self _))
    exact (mul_le_mul hK2 hD2 (sq_nonneg _) (mul_nonneg hMK (hk _ _))).trans_eq (by ring)
  let m := (Fintype.card B : ℝ)
  have h1 : m * (∑ x : Fin p → B, ∑ i, ∑ j, K (x i) (x j)) ≤ (p : ℝ) ^ 2 * (m ^ p * d) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine (Finset.sum_le_sum (g := fun _ : Fin p => (p : ℝ) * (m ^ p * d)) ?_).trans ?_
    · intro i _
      rw [Finset.sum_comm, Finset.mul_sum]
      exact (Finset.sum_le_sum fun j _ => pair_move_mass K d hd hrow hdiag i j).trans (by simp [m])
    · simp [sq, mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ => hpt x) (Nat.cast_nonneg _)).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  change m * _ ≤ (p : ℝ) ^ 4 * d * MK * D ^ 2 * m ^ p
  calc _ = ((p : ℝ) ^ 2 * MK * D ^ 2) * (m * (∑ x : Fin p → B, ∑ i, ∑ j, K (x i) (x j))) := by ring
    _ ≤ ((p : ℝ) ^ 2 * MK * D ^ 2) * ((p : ℝ) ^ 2 * (m ^ p * d)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-- Scaled residual bound for `K = KH - KV` using separate `L^∞` / Lipschitz estimates on
`KH` (`dH, MKH, δH`) and `KV` (`dV, MKV, δV`). -/
lemma res_scaled_residual {B : Type*} [Fintype B] [DecidableEq B] {p : ℕ}
    (KH KV : B → B → ℝ) (hsH : ∀ a b, KH a b = KH b a) (hsV : ∀ a b, KV a b = KV b a)
    (φ : B → B → ℝ) (k : Fin p → B) (ψ : ParticleSet B p → ℝ) (E e : ℝ)
    (hE : ∀ A, spinAct (fun a b => KH a b - KV a b) ψ A = E * ψ A)
    (he : ∀ x, tLap (X := fun _ : Fin p => B)
      (fun _ => kernelLap (fun a b => KH a b - KV a b)) (avgWord φ k) x = e * avgWord φ k x)
    (hv : ∀ x (τ : Equiv.Perm (Fin p)), avgWord φ k (x ∘ τ) = avgWord φ k x)
    (hpair : (∑ x, avgWord φ k x * labelled ψ x) = coeff (tensorWord φ) (labelled ψ) k)
    (hψ : ∑ A, ψ A * ψ A = 1)
    (dH MKH δH dV MKV δV Cinf : ℝ)
    (hdH : 0 ≤ dH) (hMKH : 0 ≤ MKH) (hdV : 0 ≤ dV) (hMKV : 0 ≤ MKV) (hCinf : 1 ≤ Cinf)
    (hkH : ∀ a b, 0 ≤ KH a b) (hkH' : ∀ a b, KH a b ≤ MKH)
    (hrowH : ∀ a, ∑ b, KH a b ≤ dH) (hdiagH : ∀ a, KH a a = 0)
    (hkV : ∀ a b, 0 ≤ KV a b) (hkV' : ∀ a b, KV a b ≤ MKV)
    (hrowV : ∀ a, ∑ b, KV a b ≤ dV) (hdiagV : ∀ a, KV a a = 0)
    (hm : (0 : ℝ) < Fintype.card B)
    (hC : ∀ j z, |φ (k j) z| ≤ Cinf * Real.sqrt (8 / (Fintype.card B : ℝ)))
    (hgH : ∀ j x y, KH x y ≠ 0 → |φ (k j) x - φ (k j) y| ≤ δH * Real.sqrt (8 / (Fintype.card B : ℝ)))
    (hgV : ∀ j x y, KV x y ≠ 0 → |φ (k j) x - φ (k j) y| ≤ δV * Real.sqrt (8 / (Fintype.card B : ℝ)))
    (t R : ℝ) (hr : 0 ≤ R)
    (hsize : 2 * t ^ 2 * (p : ℝ) ^ 4 * (dH * MKH * δH ^ 2 + dV * MKV * δV ^ 2) * (8 * Cinf ^ 2) ^ p ≤
      (Fintype.card B : ℝ) * R ^ 2) :
    |(t * e - t * E) * coeff (tensorWord φ) (labelled ψ) k| ≤ R := by
  let m := (Fintype.card B : ℝ)
  let K : B → B → ℝ := fun a b => KH a b - KV a b
  have hsK : ∀ a b, K a b = K b a := fun a b => by dsimp [K]; rw [hsH a b, hsV a b]
  rw [← hpair]
  have hres := eigen_residual K hsK (avgWord φ k) hv ψ E e hE he
  rw [show |(t * e - t * E) * ∑ x, avgWord φ k x * labelled ψ x| =
      |t * ∑ x, blockedAct K (avgWord φ k) x * labelled ψ x| by
    rw [← hres]; ring_nf]
  have hblk_sub : ∀ x : Fin p → B, blockedAct K (avgWord φ k) x =
      blockedAct KH (avgWord φ k) x - blockedAct KV (avgWord φ k) x := fun x => by
    unfold blockedAct; simp_rw [← Finset.sum_sub_distrib, K, sub_mul]
  have hsq_b : ∀ x : Fin p → B, blockedAct K (avgWord φ k) x ^ 2 ≤
      2 * blockedAct KH (avgWord φ k) x ^ 2 + 2 * blockedAct KV (avgWord φ k) x ^ 2 := fun x => by
    rw [hblk_sub]; nlinarith [sq_nonneg (blockedAct KH (avgWord φ k) x + blockedAct KV (avgWord φ k) x)]
  have hgrad_step : ∀ (δ : ℝ), 0 ≤ δ →
      ∀ (x : Fin p → B) (i : Fin p) (y : B),
        (∀ j, |φ (k j) (x i) - φ (k j) y| ≤ δ * Real.sqrt (8 / m)) →
        |avgWord φ k x - avgWord φ k (Function.update x i y)| ≤ δ * (Cinf * Real.sqrt (8 / m)) ^ p := by
    intro δ hδnn x i y hg
    let φ' : B → B → ℝ := fun j z => if ∃ r : Fin p, k r = j then φ j z else 0
    have havg_eq : ∀ u : Fin p → B, avgWord φ' k u = avgWord φ k u := fun u => by
      unfold avgWord; congr 1; refine Finset.sum_congr rfl fun τ _ => ?_
      unfold tensorWord; refine Finset.prod_congr rfl fun r _ => ?_
      dsimp [φ']; exact ite_eq_left ⟨τ r, rfl⟩
    have hC' : ∀ j z, |φ' j z| ≤ Cinf * Real.sqrt (8 / m) := fun j z => by
      dsimp [φ']; split_ifs with h
      · obtain ⟨r, rfl⟩ := h; exact hC r z
      · simp only [abs_zero]; positivity
    have hδ' : ∀ j, |φ' (k j) (x i) - φ' (k j) y| ≤
        (δ / Cinf) * (Cinf * Real.sqrt (8 / m)) := fun j => by
      have h1 : φ' (k j) (x i) = φ (k j) (x i) := ite_eq_left ⟨j, rfl⟩
      have h2 : φ' (k j) y = φ (k j) y := ite_eq_left ⟨j, rfl⟩
      rw [h1, h2]
      have : (δ / Cinf) * (Cinf * Real.sqrt (8 / m)) = δ * Real.sqrt (8 / m) := by
        field_simp [show Cinf ≠ 0 by linarith]
      rw [this]; exact hg j
    rw [← havg_eq x, ← havg_eq (Function.update x i y)]
    have h1 := avgWord_gradient φ' k x i y (Cinf * Real.sqrt (8 / m)) (δ / Cinf) hC' hδ'
    have hle : δ / Cinf ≤ δ := div_le_self hδnn hCinf
    exact h1.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  have hbH := blocked_mass_bound_scaled KH (avgWord φ k) (δH * (Cinf * Real.sqrt (8 / m)) ^ p) dH MKH hdH hMKH
    hkH hkH' hrowH hdiagH (fun x i y hy => by
      have hδH_nn : 0 ≤ δH := by
        by_contra hlt; push Not at hlt
        have := (abs_nonneg (φ (k i) (x i) - φ (k i) y)).trans (hgH i (x i) y hy)
        have : δH * Real.sqrt (8 / m) < 0 := mul_neg_of_neg_of_pos hlt (Real.sqrt_pos.mpr (by positivity))
        linarith
      exact hgrad_step δH hδH_nn x i y (fun j => hgH j _ _ hy))
  have hbV := blocked_mass_bound_scaled KV (avgWord φ k) (δV * (Cinf * Real.sqrt (8 / m)) ^ p) dV MKV hdV hMKV
    hkV hkV' hrowV hdiagV (fun x i y hy => by
      have hδV_nn : 0 ≤ δV := by
        by_contra hlt; push Not at hlt
        have := (abs_nonneg (φ (k i) (x i) - φ (k i) y)).trans (hgV i (x i) y hy)
        have : δV * Real.sqrt (8 / m) < 0 := mul_neg_of_neg_of_pos hlt (Real.sqrt_pos.mpr (by positivity))
        linarith
      exact hgrad_step δV hδV_nn x i y (fun j => hgV j _ _ hy))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (blockedAct K (avgWord φ k)) (labelled ψ)
  have hu : ∑ x, labelled ψ x ^ 2 = 1 := by simp_rw [sq, labelled_orth, hψ]
  rw [hu, mul_one] at hcs
  have hmass : m * (∑ x, blockedAct K (avgWord φ k) x * labelled ψ x) ^ 2 ≤
      2 * (p : ℝ) ^ 4 * (dH * MKH * δH ^ 2 + dV * MKV * δV ^ 2) * (8 * Cinf ^ 2) ^ p := by
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hsq_b x
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have htot : m * (∑ x, blockedAct K (avgWord φ k) x * labelled ψ x) ^ 2 ≤
        2 * (m * ∑ x, blockedAct KH (avgWord φ k) x ^ 2) +
        2 * (m * ∑ x, blockedAct KV (avgWord φ k) x ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left (hcs.trans hsum) hm.le
      linarith only [h1]
    have hsq_m : ∀ δ : ℝ, (δ * (Cinf * Real.sqrt (8 / m)) ^ p) ^ 2 * m ^ p = δ ^ 2 * (8 * Cinf ^ 2) ^ p := fun δ => by
      rw [mul_pow, pow_right_comm, mul_pow, Real.sq_sqrt (by positivity), mul_assoc, ← mul_pow]
      congr 1; congr 1
      have hm_ne : m ≠ 0 := hm.ne'
      field_simp [hm_ne]
    have htot' : m * (∑ x, blockedAct K (avgWord φ k) x * labelled ψ x) ^ 2 ≤
        2 * ((p : ℝ) ^ 4 * dH * MKH * (δH * (Cinf * Real.sqrt (8 / m)) ^ p) ^ 2 * m ^ p) +
        2 * ((p : ℝ) ^ 4 * dV * MKV * (δV * (Cinf * Real.sqrt (8 / m)) ^ p) ^ 2 * m ^ p) :=
      htot.trans (by
        have h1 : 2 * (m * ∑ x, blockedAct KH (avgWord φ k) x ^ 2) ≤
            2 * ((p : ℝ) ^ 4 * dH * MKH * (δH * (Cinf * Real.sqrt (8 / m)) ^ p) ^ 2 * m ^ p) :=
          mul_le_mul_of_nonneg_left hbH (by norm_num)
        have h2 : 2 * (m * ∑ x, blockedAct KV (avgWord φ k) x ^ 2) ≤
            2 * ((p : ℝ) ^ 4 * dV * MKV * (δV * (Cinf * Real.sqrt (8 / m)) ^ p) ^ 2 * m ^ p) :=
          mul_le_mul_of_nonneg_left hbV (by norm_num)
        linarith only [h1, h2])
    refine htot'.trans_eq ?_
    calc 2 * ((p : ℝ) ^ 4 * dH * MKH * (δH * (Cinf * Real.sqrt (8 / m)) ^ p) ^ 2 * m ^ p) +
          2 * ((p : ℝ) ^ 4 * dV * MKV * (δV * (Cinf * Real.sqrt (8 / m)) ^ p) ^ 2 * m ^ p)
        = 2 * (p : ℝ) ^ 4 * dH * MKH * ((δH * (Cinf * Real.sqrt (8 / m)) ^ p) ^ 2 * m ^ p) +
          2 * (p : ℝ) ^ 4 * dV * MKV * ((δV * (Cinf * Real.sqrt (8 / m)) ^ p) ^ 2 * m ^ p) := by ring
      _ = 2 * (p : ℝ) ^ 4 * (dH * MKH * δH ^ 2 + dV * MKV * δV ^ 2) * (8 * Cinf ^ 2) ^ p := by
          rw [hsq_m δH, hsq_m δV]; ring
  suffices hh : |t * (∑ x, blockedAct K (avgWord φ k) x * labelled ψ x)| ≤ |R| by
    simpa [abs_of_nonneg hr] using hh
  rw [← sq_le_sq]
  apply le_of_mul_le_mul_left _ hm
  calc m * (t * ∑ x, blockedAct K (avgWord φ k) x * labelled ψ x) ^ 2
      = t ^ 2 * (m * (∑ x, blockedAct K (avgWord φ k) x * labelled ψ x) ^ 2) := by ring
    _ ≤ t ^ 2 * (2 * (p : ℝ) ^ 4 * (dH * MKH * δH ^ 2 + dV * MKV * δV ^ 2) * (8 * Cinf ^ 2) ^ p) :=
        mul_le_mul_of_nonneg_left hmass (sq_nonneg t)
    _ = 2 * t ^ 2 * (p : ℝ) ^ 4 * (dH * MKH * δH ^ 2 + dV * MKV * δV ^ 2) * (8 * Cinf ^ 2) ^ p := by ring
    _ ≤ m * R ^ 2 := hsize

end ScaledResidual

section BoxResKernel

/-- Off-diagonal zero residual kernel `resBoxK = (1 - δ) * rectKernel L - α * vBoxKernel`. -/
noncomputable def resBoxK (l l0 n : ℕ) (L : Fin 3 → ℕ) (δ α : ℝ) (x y : Rect L) : ℝ :=
  (1 - δ) * rectKernel L x y - α * vBoxKernel l l0 n L x y

lemma resBoxK_symm {l l0 n : ℕ} (hn : 1 ≤ n) (L : Fin 3 → ℕ) (δ α : ℝ) (x y : Rect L) :
    resBoxK l l0 n L δ α x y = resBoxK l l0 n L δ α y x := by
  unfold resBoxK; rw [rectKernel_symm, vBoxKernel_symm hn]

lemma resBoxK_diag {l l0 n : ℕ} (hn : 1 ≤ n) (hl0 : l0 ≤ n) (hfit : 2 * n + l0 < l + 3)
    (L : Fin 3 → ℕ) (δ α : ℝ) (x : Rect L) :
    resBoxK l l0 n L δ α x x = 0 := by
  unfold resBoxK; rw [rectKernel_diag, vBoxKernel_diag hn hl0 hfit]; ring

lemma kernelLap_resBoxK (l l0 n : ℕ) (L : Fin 3 → ℕ) (δ α : ℝ) (x y : Rect L) :
    kernelLap (resBoxK l l0 n L δ α) x y =
      (1 - δ) * rectLap false L x y - α * kernelLap (vBoxKernel l l0 n L) x y := by
  rw [← rectKernel_lap L]
  by_cases hxy : x = y
  · subst hxy
    simp only [kernelLap, resBoxK, ite_true, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  · simp only [kernelLap, resBoxK, hxy, ite_false, zero_sub]; ring

lemma opMat_resBoxK_eq (l l0 n p : ℕ) (L : Fin 3 → ℕ) (β' δ α : ℝ) :
    opMat (rectBox L) (fun x y => β' * resBoxK l l0 n L δ α x y) p =
      opMat (rectBox L) (fun x y => (1 - δ) * β' * symBoardKernel (rectBox L) x y -
        α * β' * vBoxKernel l l0 n L x y) p := by
  ext A B
  have hq : ∀ v : HSec (rectBox L) p → ℝ,
      dotProduct v (opMat (rectBox L) (fun x y => β' * resBoxK l l0 n L δ α x y) p *ᵥ v) =
      dotProduct v (opMat (rectBox L) (fun x y => (1 - δ) * β' * symBoardKernel (rectBox L) x y -
        α * β' * vBoxKernel l l0 n L x y) p *ᵥ v) := fun v => by
    rw [opMat_quad, opMat_quad]; congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : x = y
    · subst hxy
      change _ * ∑ A : HSec (rectBox L) p, (v (permAction (Equiv.swap x x) A) - v A) ^ 2 =
        _ * ∑ A : HSec (rectBox L) p, (v (permAction (Equiv.swap x x) A) - v A) ^ 2
      have h0 : ∑ A : HSec (rectBox L) p, (v (permAction (Equiv.swap x x) A) - v A) ^ 2 = 0 :=
        Finset.sum_eq_zero fun A _ => by
          rw [Equiv.swap_self, show (Equiv.refl (X (rectBox L)) : Equiv.Perm _) = 1 from rfl,
            permAction_one, Equiv.refl_apply, sub_self, zero_pow (by decide : 2 ≠ 0)]
      rw [h0, mul_zero, mul_zero]
    · congr 1
      have h1 : resBoxK l l0 n L δ α x y = (1 - δ) * (-rectLap false L x y) - α * vBoxKernel l l0 n L x y := by
        change (1 - δ) * rectKernel L x y - α * vBoxKernel l l0 n L x y = _
        congr 2; unfold rectKernel; exact ite_eq_right hxy
      rw [h1, symBoardKernel_rectBox_eq_neg_rectLap L x y hxy]; ring
  set D := opMat (rectBox L) (fun x y => β' * resBoxK l l0 n L δ α x y) p -
    opMat (rectBox L) (fun x y => (1 - δ) * β' * symBoardKernel (rectBox L) x y -
      α * β' * vBoxKernel l l0 n L x y) p
  have hsym : Dᵀ = D := by
    have h1 := (opMat_isHermitian (rectBox L) (fun x y => β' * resBoxK l l0 n L δ α x y) p).sub
      (opMat_isHermitian (rectBox L) (fun x y => (1 - δ) * β' * symBoardKernel (rectBox L) x y -
        α * β' * vBoxKernel l l0 n L x y) p)
    simpa [D, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hzero : ∀ v, dotProduct v (D *ᵥ v) = 0 := fun v => by
    dsimp [D]; rw [Matrix.sub_mulVec, dotProduct_sub, hq v, sub_self]
  have hpol : ∀ u w, dotProduct u (D *ᵥ w) = 0 := fun u w => by
    have h1 := hzero (u + w); have h2 := hzero u; have h3 := hzero w
    have hsw : dotProduct w (D *ᵥ u) = dotProduct u (D *ᵥ w) := by
      rw [dotProduct_comm w, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h2, h3, hsw] at h1
    linarith only [h1]
  have h := hpol (Pi.single A 1) (Pi.single B 1)
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, single_dotProduct, one_mul] at h
  exact sub_eq_zero.mp h

lemma spinAct_eq_opMat_mulVec {B : Type*} [Fintype B] [DecidableEq B]
    (L : Fin 3 → ℕ) (K : Rect L → Rect L → ℝ) (p : ℕ) (ψ : ParticleSet (Rect L) p → ℝ) :
    spinAct K ψ = (opMat (rectBox L) (K : X (rectBox L) → X (rectBox L) → ℝ) p).mulVec ψ := by
  let _ := (inferInstance : Fintype B)
  funext A
  let K' : X (rectBox L) → X (rectBox L) → ℝ := K
  show spinAct K ψ A = (opMat (rectBox L) K' p).mulVec ψ A
  have h1 : (opMat (rectBox L) K' p).mulVec ψ A =
      (∑ x : X (rectBox L), ∑ y : X (rectBox L), K' x y * (ψ A - ψ (permAction (Equiv.swap x y) A))) / 2 := by
    let ψ' : HSec (rectBox L) p → ℝ := ψ
    change (opMat (rectBox L) K' p).mulVec ψ' A =
      (∑ x : X (rectBox L), ∑ y : X (rectBox L), K' x y * (ψ' A - ψ' (permAction (Equiv.swap x y) A))) / 2
    unfold opMat hSwapMatGen
    have hsum_mv : ∀ (s : Finset (X (rectBox L)))
        (M : X (rectBox L) → Matrix (HSec (rectBox L) p) (HSec (rectBox L) p) ℝ),
        (∑ i ∈ s, M i).mulVec ψ' A = ∑ i ∈ s, (M i).mulVec ψ' A := fun s M => by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, Matrix.zero_mulVec]; rfl
      | @insert i t hi ih =>
        rw [Finset.sum_insert hi, Matrix.add_mulVec, Finset.sum_insert hi]
        change (M i).mulVec ψ' A + ((∑ x ∈ t, M x).mulVec ψ') A = _
        rw [ih]
    rw [hsum_mv Finset.univ, Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [hsum_mv Finset.univ, Finset.sum_div]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    change K' x y * ((1 / 2) * (ψ' A - (permMat (Equiv.swap x y) *ᵥ ψ') A)) = _
    have hpA : (permMat (Equiv.swap x y) *ᵥ ψ') A = ψ' (permAction (Equiv.swap x y) A) :=
      Conjectures.EdgePublic.FerroSingleDeficitEntropy.permMat_swap_mulVec x y ψ' A
    rw [hpA]; ring
  rw [h1]; rfl

/-- `opMat (rectBox L) (rectKernel L) p = HMat (rectBox L) p`. -/
lemma opMat_rectKernel_eq_HMat (L : Fin 3 → ℕ) (p : ℕ) :
    opMat (rectBox L) (rectKernel L) p = HMat (rectBox L) p := by
  ext A B
  let rK : X (rectBox L) → X (rectBox L) → ℝ := rectKernel L
  have hq : ∀ v : HSec (rectBox L) p → ℝ,
      dotProduct v (opMat (rectBox L) rK p *ᵥ v) =
      dotProduct v (HMat (rectBox L) p *ᵥ v) := fun v => by
    rw [← opMat_boardKernel, opMat_quad, opMat_quad]; congr 1
    have hsw : ∑ x : X (rectBox L), ∑ y : X (rectBox L), boardKernel (rectBox L) y x *
          ∑ A, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 =
        ∑ x : X (rectBox L), ∑ y : X (rectBox L), boardKernel (rectBox L) x y *
          ∑ A, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        rw [Equiv.swap_comm]
    have hsym_eq : ∑ x : X (rectBox L), ∑ y : X (rectBox L), symBoardKernel (rectBox L) x y *
          ∑ A, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 =
        ∑ x : X (rectBox L), ∑ y : X (rectBox L), boardKernel (rectBox L) x y *
          ∑ A, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 := by
      have hbd : ∀ x y : X (rectBox L), symBoardKernel (rectBox L) x y *
            ∑ A, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 =
          (boardKernel (rectBox L) x y * ∑ A, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 +
           boardKernel (rectBox L) y x * ∑ A, (v (permAction (Equiv.swap x y) A) - v A) ^ 2) / 2 :=
        fun x y => by unfold symBoardKernel; ring
      simp_rw [hbd, add_div, Finset.sum_add_distrib, ← Finset.sum_div, hsw]; ring
    rw [← hsym_eq]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : x = y
    · subst hxy
      rw [show ∑ A : HSec (rectBox L) p, (v (permAction (Equiv.swap x x) A) - v A) ^ 2 = 0 from
        Finset.sum_eq_zero fun A _ => by
          rw [Equiv.swap_self, show (Equiv.refl (X (rectBox L)) : Equiv.Perm _) = 1 from rfl,
            permAction_one, Equiv.refl_apply, sub_self, zero_pow (by decide : 2 ≠ 0)], mul_zero, mul_zero]
    · congr 1
      have h1 : rK x y = -rectLap false L x y := by
        change rectKernel L x y = _; unfold rectKernel; exact ite_eq_right hxy
      rw [h1, symBoardKernel_rectBox_eq_neg_rectLap L x y hxy]
  set D := opMat (rectBox L) (rectKernel L) p - HMat (rectBox L) p
  have hsym : Dᵀ = D := by
    have h1 := (opMat_isHermitian (rectBox L) rK p).sub (HMat_isHermitian (rectBox L) p)
    simpa [D, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hzero : ∀ v, dotProduct v (D *ᵥ v) = 0 := fun v => by
    dsimp [D]; rw [Matrix.sub_mulVec, dotProduct_sub, hq v, sub_self]
  have hpol : ∀ u w, dotProduct u (D *ᵥ w) = 0 := fun u w => by
    have h1 := hzero (u + w); have h2 := hzero u; have h3 := hzero w
    have hsw : dotProduct w (D *ᵥ u) = dotProduct u (D *ᵥ w) := by
      rw [dotProduct_comm w, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h2, h3, hsw] at h1
    linarith only [h1]
  have h := hpol (Pi.single A 1) (Pi.single B 1)
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, single_dotProduct, one_mul] at h
  exact sub_eq_zero.mp h

/-- Exact `rectBox` upper bound on `vBoxKernel` for ALL sectors `p`, via `SmoothOp.VBox_quad_le`. -/
lemma vBoxKernel_quad_le_HMat {l l0 n p : ℕ} (hl0 : 1 ≤ l0) (hn : 1 ≤ n)
    (L : Fin 3 → ℕ) (hfit : ∀ i, L i + (2 * n + l0) < l + 3)
    (v : HSec (rectBox L) p → ℝ) :
    dotProduct v (opMat (rectBox L) (vBoxKernel l l0 n L) p *ᵥ v) ≤
      (1 + 12 * ((l0 : ℝ) / (n : ℝ)) + 9 * ((l0 : ℝ) / (n : ℝ)) ^ 2) *
        dotProduct v (HMat (rectBox L) p *ᵥ v) := by
  let embR : Rect L → Torus l := fun a i => ((a i).val : ZMod (l + 3))
  have hL_le : ∀ i, L i ≤ l + 3 := fun i => by have := hfit i; omega
  have hemb_inj : Function.Injective embR := fun a b h => funext fun i => Fin.ext <| by
    have hi := congrArg ZMod.val (congr_fun h i)
    dsimp [embR] at hi
    rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le (a i).isLt (hL_le i)),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le (b i).isLt (hL_le i))] at hi
  let P : Torus l → Prop := fun x => ∀ i, (x i).val < L i
  have hP_emb : ∀ a : Rect L, P (embR a) := fun a i => by
    dsimp [embR]; rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (a i).isLt (hL_le i))]; exact (a i).isLt
  have hP_inv : ∀ x : Torus l, P x → ∃ a : Rect L, embR a = x := fun x hx =>
    ⟨fun i => ⟨(x i).val, hx i⟩, funext fun i => by dsimp [embR]; exact ZMod.natCast_zmod_val (x i)⟩
  have hconv : ∀ (x : Torus l) (δ : Fin 3 → ℤ),
      (∀ j : Fin 3, (δ j).natAbs ≤ 2 * n + l0) →
      P x → P (x + fun i => (δ i : ZMod (l + 3))) →
      ∀ (i : Fin 3) (k : ℕ), k ≤ (δ i).natAbs →
        let x' := x + (fun j => if j < i then (δ j : ZMod (l + 3)) else 0)
        P (x' + (if 0 ≤ δ i then (k : ℤ) else -(k : ℤ)) • unitVec l i) := by
    intro x δ hδ hx hxd i k hk x' j
    by_cases hji : j = i
    · subst hji
      have hval_x : (x j).val < L j := hx j
      have hval_xd : (x j + (δ j : ZMod (l + 3))).val < L j := hxd j
      have hbd : (δ j).natAbs ≤ 2 * n + l0 := hδ j
      have hfj := hfit j
      have hcoord : (x' + (if 0 ≤ δ j then (k : ℤ) else -(k : ℤ)) • unitVec l j) j =
          ((x j).val : ZMod (l + 3)) + ((if 0 ≤ δ j then (k : ℤ) else -(k : ℤ)) : ZMod (l + 3)) := by
        simp only [x', Pi.add_apply, lt_self_iff_false, ite_false, add_zero, ZMod.natCast_zmod_val]
        congr 1; by_cases hpos : 0 ≤ δ j <;> simp [hpos, unitVec]
      rw [hcoord]
      by_cases hpos : 0 ≤ δ j
      · rw [ite_eq_left hpos]
        have hdk : δ j = ((δ j).natAbs : ℤ) := (Int.natAbs_of_nonneg hpos).symm
        have hxd' : (((x j).val + (δ j).natAbs : ℕ) : ZMod (l + 3)).val < L j := by
          have hc : x j + (δ j : ZMod (l + 3)) = (((x j).val + (δ j).natAbs : ℕ) : ZMod (l + 3)) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val, hdk]; simp only [Int.natAbs_natCast, Int.cast_natCast]
          exact hc ▸ hval_xd
        rw [ZMod.val_natCast_of_lt (by omega)] at hxd'
        have hk' : ((x j).val + k : ℕ) < L j := by omega
        have hc : ((x j).val : ZMod (l + 3)) + ((k : ℤ) : ZMod (l + 3)) =
            (((x j).val + k : ℕ) : ZMod (l + 3)) := by push_cast; rfl
        rw [hc, ZMod.val_natCast_of_lt (by omega)]; exact hk'
      · rw [ite_eq_right hpos]
        have hdk : δ j = -((δ j).natAbs : ℤ) := by omega
        have hma : (δ j).natAbs ≤ (x j).val := by
          by_contra hlt; push Not at hlt
          have hcast : x j + (δ j : ZMod (l + 3)) =
              (((l + 3) + (x j).val - (δ j).natAbs : ℕ) : ZMod (l + 3)) := by
            have h1 : (δ j : ZMod (l + 3)) = -(((δ j).natAbs : ℕ) : ZMod (l + 3)) := by
              rw [hdk]; push_cast; simp
            rw [h1, Nat.cast_sub (by omega : (δ j).natAbs ≤ (l + 3) + (x j).val),
              Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]; abel
          rw [hcast, ZMod.val_natCast_of_lt (by omega)] at hval_xd; omega
        have hcast : ((x j).val : ZMod (l + 3)) + ((-(k : ℤ)) : ZMod (l + 3)) =
            (((x j).val - k : ℕ) : ZMod (l + 3)) := by
          have h1 : ((-(k : ℤ)) : ZMod (l + 3)) = -((k : ℕ) : ZMod (l + 3)) := by push_cast; rfl
          rw [h1, Nat.cast_sub (by omega : k ≤ (x j).val)]; abel
        rw [hcast, ZMod.val_natCast_of_lt (by omega)]; omega
    · by_cases hlt : j < i
      · have he : (x' + (if 0 ≤ δ i then (k : ℤ) else -(k : ℤ)) • unitVec l i) j =
            (x + fun r => (δ r : ZMod (l + 3))) j := by
          simp only [x', Pi.add_apply, hlt, ite_true]
          have : ((if 0 ≤ δ i then (k : ℤ) else -(k : ℤ)) • unitVec l i) j = 0 := by
            by_cases hpos : 0 ≤ δ i <;> simp [hpos, unitVec, hji]
          rw [this, add_zero]
        rw [he]; exact hxd j
      · have he : (x' + (if 0 ≤ δ i then (k : ℤ) else -(k : ℤ)) • unitVec l i) j = x j := by
          simp only [x', Pi.add_apply, hlt, ite_false, add_zero]
          have : ((if 0 ≤ δ i then (k : ℤ) else -(k : ℤ)) • unitVec l i) j = 0 := by
            by_cases hpos : 0 ≤ δ i <;> simp [hpos, unitVec, hji]
          rw [this, add_zero]
        rw [he]; exact hx j
  let embR' : X (rectBox L) → X (torus l) := embR
  have hemb_inj' : Function.Injective embR' := hemb_inj
  let embSet : HSec (rectBox L) p → HSec (torus l) p :=
    fun B => ⟨B.1.map ⟨embR', hemb_inj'⟩, (Finset.card_map _).trans B.2⟩
  have hembSet_inj : Function.Injective embSet := fun B1 B2 h => Subtype.ext <| by
    have := congrArg Subtype.val h
    exact Finset.map_injective ⟨embR', hemb_inj'⟩ this
  have hmem_embSet : ∀ A : HSec (torus l) p, (∃ B, embSet B = A) ↔ ∀ z ∈ A.1, P z := fun A => by
    constructor
    · rintro ⟨B, rfl⟩ z hz; obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hz; exact hP_emb a
    · intro h
      refine ⟨⟨A.1.attach.map ⟨fun ⟨z, hz⟩ => (hP_inv z (h z hz)).choose, fun ⟨z1, h1⟩ ⟨z2, h2⟩ he =>
        Subtype.ext <| by
          have := congrArg embR he
          rwa [(hP_inv z1 (h z1 h1)).choose_spec, (hP_inv z2 (h z2 h2)).choose_spec] at this⟩,
        by rw [Finset.card_map, Finset.card_attach, A.2]⟩, Subtype.ext ?_⟩
      ext z
      change z ∈ (A.1.attach.map _).map _ ↔ z ∈ A.1
      rw [Finset.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨⟨w, hw⟩, _, rfl⟩ := Finset.mem_map.mp ha
        change embR (hP_inv w (h w hw)).choose ∈ A.1
        rwa [(hP_inv w (h w hw)).choose_spec]
      · intro hz
        refine ⟨(hP_inv z (h z hz)).choose,
          Finset.mem_map.mpr ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩,
          (hP_inv z (h z hz)).choose_spec⟩
  let vT : HSec (torus l) p → ℝ := fun A => if h : ∃ B, embSet B = A then v h.choose else 0
  have hvT_emb : ∀ B, vT (embSet B) = v B := fun B => by
    dsimp [vT]; have hex : ∃ B', embSet B' = embSet B := ⟨B, rfl⟩
    rw [dite_eq_left hex]; exact congrArg v (hembSet_inj hex.choose_spec)
  have hswap_emb : ∀ (a b : Rect L) (B : HSec (rectBox L) p),
      permAction (Equiv.swap (embR' a) (embR' b)) (embSet B) = embSet (permAction (Equiv.swap a b) B) := by
    intro a b B; apply Subtype.ext; ext z
    change z ∈ (B.1.map ⟨embR', hemb_inj'⟩).image (Equiv.swap (embR' a) (embR' b)) ↔
      z ∈ (B.1.image (Equiv.swap a b)).map ⟨embR', hemb_inj'⟩
    constructor
    · intro hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hw
      refine Finset.mem_map.mpr ⟨Equiv.swap a b c, Finset.mem_image.mpr ⟨c, hc, rfl⟩, ?_⟩
      change embR' (Equiv.swap a b c) = Equiv.swap (embR' a) (embR' b) (embR' c)
      by_cases hca : c = a
      · subst hca; exact (congrArg embR' (Equiv.swap_apply_left c b)).trans (Equiv.swap_apply_left (embR' c) (embR' b)).symm
      · by_cases hcb : c = b
        · subst hcb; exact (congrArg embR' (Equiv.swap_apply_right a c)).trans (Equiv.swap_apply_right (embR' a) (embR' c)).symm
        · exact (congrArg embR' (Equiv.swap_apply_of_ne_of_ne hca hcb)).trans
            (Equiv.swap_apply_of_ne_of_ne (hemb_inj'.ne hca) (hemb_inj'.ne hcb)).symm
    · intro hz
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
      refine Finset.mem_image.mpr ⟨embR' c, Finset.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
      change Equiv.swap (embR' a) (embR' b) (embR' c) = embR' (Equiv.swap a b c)
      by_cases hca : c = a
      · subst hca; exact (Equiv.swap_apply_left (embR' c) (embR' b)).trans (congrArg embR' (Equiv.swap_apply_left c b)).symm
      · by_cases hcb : c = b
        · subst hcb; exact (Equiv.swap_apply_right (embR' a) (embR' c)).trans (congrArg embR' (Equiv.swap_apply_right a c)).symm
        · exact (Equiv.swap_apply_of_ne_of_ne (hemb_inj'.ne hca) (hemb_inj'.ne hcb)).trans
            (congrArg embR' (Equiv.swap_apply_of_ne_of_ne hca hcb)).symm
  have hswap_eq : ∀ a b : Rect L,
      dotProduct vT (hSwapMat l p (embR' a) (embR' b) *ᵥ vT) =
      dotProduct v (hSwapMatGen (rectBox L) p a b *ᵥ v) := fun a b => by
    rw [show hSwapMat l p (embR' a) (embR' b) = hSwapMatGen (torus l) p (embR' a) (embR' b) from rfl,
      hSwapMatGen_quad (torus l) p (embR' a) (embR' b) vT,
      hSwapMatGen_quad (rectBox L) p a b v]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun A : HSec (torus l) p => ∃ B, embSet B = A))
      (fun A _ hna => by
        have hnot : ¬ ∀ z ∈ A.1, P z := fun hh => hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_embSet A).mpr hh⟩)
        push Not at hnot; obtain ⟨z, hz, hnz⟩ := hnot
        have hnot' : ¬ ∃ B, embSet B = permAction (Equiv.swap (embR a) (embR b)) A := by
          rw [hmem_embSet]; intro hh
          have hza : z ≠ embR a := fun he => hnz (he ▸ hP_emb a)
          have hzb : z ≠ embR b := fun he => hnz (he ▸ hP_emb b)
          have hmem : z ∈ (permAction (Equiv.swap (embR a) (embR b)) A).1 :=
            Finset.mem_image.mpr ⟨z, hz, Equiv.swap_apply_of_ne_of_ne hza hzb⟩
          exact hnz (hh z hmem)
        have hnotA : ¬ ∃ B, embSet B = A := by
          intro hh; apply hnz; exact (hmem_embSet A).mp hh z hz
        dsimp [vT]; rw [dite_eq_right hnot', dite_eq_right hnotA]; norm_num)]
    exact (Finset.sum_bij (fun B _ => embSet B)
      (fun B _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, B, rfl⟩)
      (fun _ _ _ _ h => hembSet_inj h)
      (fun A hA => ⟨(Finset.mem_filter.mp hA).2.choose, Finset.mem_univ _, (Finset.mem_filter.mp hA).2.choose_spec⟩)
      (fun B _ => by rw [hswap_emb, hvT_emb, hvT_emb])).symm
  have hmain := VBox_quad_le hl0 hn vT P hconv
  have hL : dotProduct v (opMat (rectBox L) (vBoxKernel l l0 n L : X (rectBox L) → X (rectBox L) → ℝ) p *ᵥ v) =
      (stepVar n)⁻¹ * ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
        ∑ u : Torus l, muKernel l l0 u *
          ∑ x ∈ Finset.univ.filter (fun x => P x ∧ P (x + z • unitVec l i + u)),
            dotProduct vT (hSwapMat l p x (x + z • unitVec l i + u) *ᵥ vT) := by
    let vK : X (rectBox L) → X (rectBox L) → ℝ := vBoxKernel l l0 n L
    change dotProduct v (opMat (rectBox L) vK p *ᵥ v) = _
    rw [opMat_quad]
    have hq_sum : (1 / 4 : ℝ) * ∑ a : X (rectBox L), ∑ b : X (rectBox L), vK a b *
          ∑ B : HSec (rectBox L) p, (v (permAction (Equiv.swap a b) B) - v B) ^ 2 =
        ∑ a : Rect L, ∑ b : Rect L, vBoxKernel l l0 n L a b *
          dotProduct vT (hSwapMat l p (embR a) (embR b) *ᵥ vT) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [hswap_eq a b, hSwapMatGen_quad (rectBox L) p a b v]; ring
    rw [hq_sum]
    have hbox : ∑ a : Rect L, ∑ b : Rect L, vBoxKernel l l0 n L a b *
          dotProduct vT (hSwapMat l p (embR a) (embR b) *ᵥ vT) =
        ∑ x ∈ Finset.univ.filter P, ∑ y ∈ Finset.univ.filter P, vTorusKernel l l0 n x y *
          dotProduct vT (hSwapMat l p x y *ᵥ vT) := by
      refine Finset.sum_bij (fun a _ => embR a)
        (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_emb a⟩)
        (fun _ _ _ _ h => hemb_inj h)
        (fun x hx => let ⟨a, ha⟩ := hP_inv x (Finset.mem_filter.mp hx).2; ⟨a, Finset.mem_univ _, ha⟩)
        (fun a _ => Finset.sum_bij (fun b _ => embR b)
          (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_emb b⟩)
          (fun _ _ _ _ h => hemb_inj h)
          (fun y hy => let ⟨b, hb⟩ := hP_inv y (Finset.mem_filter.mp hy).2; ⟨b, Finset.mem_univ _, hb⟩)
          (fun b _ => rfl))
    rw [hbox]
    dsimp only [vTorusKernel]
    simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]; congr 1
    let swQ : Torus l → Torus l → ℝ := fun a b => dotProduct vT (hSwapMat l p a b *ᵥ vT)
    have hsw_lhs : ∑ x ∈ Finset.univ.filter P, ∑ y ∈ Finset.univ.filter P,
          ∑ i : Fin 3, ∑ z ∈ stepSupp n,
            stepProb n z * muKernel l l0 (y - x - z • unitVec l i) * dotProduct vT (hSwapMat l p x y *ᵥ vT) =
        ∑ x ∈ Finset.univ.filter P, ∑ y ∈ Finset.univ.filter P,
          ∑ i : Fin 3, ∑ z ∈ stepSupp n,
            stepProb n z * (muKernel l l0 (y - x - z • unitVec l i) * swQ x y) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => mul_assoc _ _ _
    rw [hsw_lhs]
    have hpull : ∀ x : Torus l, ∑ y ∈ Finset.univ.filter P, ∑ i : Fin 3, ∑ z ∈ stepSupp n,
          stepProb n z * (muKernel l l0 (y - x - z • unitVec l i) * swQ x y) =
        ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z * ∑ y ∈ Finset.univ.filter P,
          muKernel l l0 (y - x - z • unitVec l i) * swQ x y := fun x => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hpull]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
    refine (Finset.mul_sum _ _ _).symm.trans (congrArg (stepProb n z * ·) ?_)
    have hre : ∀ x ∈ Finset.univ.filter P,
        ∑ y ∈ Finset.univ.filter P, muKernel l l0 (y - x - z • unitVec l i) * swQ x y =
        ∑ u : Torus l, muKernel l l0 u * (if P (x + z • unitVec l i + u) then
          swQ x (x + z • unitVec l i + u) else 0) := fun x _ => by
      rw [Finset.sum_filter]
      refine Fintype.sum_equiv (Equiv.subRight (x + z • unitVec l i)) _ _ fun y => ?_
      have he1 : y - x - z • unitVec l i = y - (x + z • unitVec l i) := by abel
      have he2 : x + z • unitVec l i + (y - (x + z • unitVec l i)) = y := by abel
      change (if P y then muKernel l l0 (y - x - z • unitVec l i) * swQ x y else 0) =
        muKernel l l0 (y - (x + z • unitVec l i)) *
          if P (x + z • unitVec l i + (y - (x + z • unitVec l i))) then
            swQ x (x + z • unitVec l i + (y - (x + z • unitVec l i))) else 0
      rw [he1, he2]; by_cases hy : P y <;> simp [hy]
    rw [Finset.sum_congr rfl hre, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    refine (Finset.mul_sum _ _ _).symm.trans (congrArg (muKernel l l0 u * ·) ?_)
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : P x
    · by_cases hy : P (x + z • unitVec l i + u)
      · rw [ite_eq_left (show ∀ j, (x j).val < L j from hx), ite_eq_left hy,
          ite_eq_left (show P x ∧ P (x + z • unitVec l i + u) from ⟨hx, hy⟩)]
      · rw [ite_eq_left (show ∀ j, (x j).val < L j from hx), ite_eq_right hy,
          ite_eq_right (fun h : P x ∧ P (x + z • unitVec l i + u) => hy h.2)]
    · rw [ite_eq_right (show ¬∀ j, (x j).val < L j from hx),
        ite_eq_right (fun h : P x ∧ P (x + z • unitVec l i + u) => hx h.1)]
  have hR : dotProduct v (HMat (rectBox L) p *ᵥ v) =
      ∑ i : Fin 3, ∑ w ∈ Finset.univ.filter (fun w => P w ∧ P (w + unitVec l i)),
        dotProduct vT (hSwapMat l p w (w + unitVec l i) *ᵥ vT) := by
    rw [quad_HMat, Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    have hsplit : (1 / 4 : ℝ) * ∑ a : X (rectBox L),
          ∑ B : HSec (rectBox L) p, (v (permAction (Equiv.swap a ((rectBox L).neighbor (a, i))) B) - v B) ^ 2 =
        ∑ a ∈ Finset.univ.filter (fun a : Rect L => (a i).val + 1 < L i),
          dotProduct v (hSwapMatGen (rectBox L) p a ((rectBox L).neighbor (a, i)) *ᵥ v) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← hSwapMatGen_quad (rectBox L) p a ((rectBox L).neighbor (a, i)) v]
      by_cases h : (a i).val + 1 < L i
      · simp [h]
      · simp only [h, ite_false]
        have hn : (rectBox L).neighbor (a, i) = a := by
          change Function.update a i (nextSite (a i)) = a
          rw [show nextSite (a i) = a i by simp [nextSite, h]]
          ext j; by_cases hj : j = i
          · subst hj; simp [Function.update]
          · simp [Function.update, hj]
        rw [hn, hSwapMatGen_quad]
        have h0 : ∑ B : HSec (rectBox L) p, (v (permAction (Equiv.swap a a) B) - v B) ^ 2 = 0 :=
          Finset.sum_eq_zero fun B _ => by
            rw [Equiv.swap_self, show (Equiv.refl (X (rectBox L)) : Equiv.Perm _) = 1 from rfl,
              permAction_one, Equiv.refl_apply, sub_self, zero_pow (by decide : 2 ≠ 0)]
        rw [h0, mul_zero]
    change (1 / 4 : ℝ) * ∑ a : X (rectBox L),
        ∑ B : HSec (rectBox L) p, (v (permAction (Equiv.swap a ((rectBox L).neighbor (a, i))) B) - v B) ^ 2 = _
    rw [hsplit]
    refine Finset.sum_bij (fun a _ => embR a)
      (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_emb a, fun j => by
        have hlt : (a i).val + 1 < L i := (Finset.mem_filter.mp ha).2
        by_cases hji : j = i
        · subst hji; simp only [embR, unitVec, Pi.add_apply, ite_true]
          rw [show ((a j).val : ZMod (l + 3)) + 1 = (((a j).val + 1 : ℕ) : ZMod (l + 3)) by push_cast; rfl,
            ZMod.val_natCast_of_lt (by have := hL_le j; omega)]; exact hlt
        · simpa [embR, unitVec, hji] using hP_emb a j⟩)
      (fun _ _ _ _ h => hemb_inj h)
      (fun w hw => by
        obtain ⟨hPw, hPw1⟩ := (Finset.mem_filter.mp hw).2
        obtain ⟨a, rfl⟩ := hP_inv w hPw
        refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have h1 := hPw1 i
        simp only [embR, unitVec, Pi.add_apply, ite_true] at h1
        rw [show ((a i).val : ZMod (l + 3)) + 1 = (((a i).val + 1 : ℕ) : ZMod (l + 3)) by push_cast; rfl,
          ZMod.val_natCast_of_lt (by have := hfit i; have := (a i).isLt; omega)] at h1
        exact h1)
      (fun a ha => by
        have hlt : (a i).val + 1 < L i := (Finset.mem_filter.mp ha).2
        let b : Rect L := Function.update a i ⟨(a i).val + 1, hlt⟩
        have hnb : (rectBox L).neighbor (a, i) = b := by
          change Function.update a i (nextSite (a i)) = b
          dsimp [b]; congr 1; simp [nextSite, hlt]
        have hbe : embR b = embR a + unitVec l i := funext fun j => by
          by_cases hji : j = i
          · subst hji; simp [b, embR, unitVec, Nat.cast_add]
          · simp [b, embR, unitVec, hji]
        rw [hnb, ← hbe, hswap_eq a b, hSwapMatGen_quad (rectBox L) p a b v])
  rw [hL, hR]; exact hmain

/-- `rectLap false L` quadratic form equals `opMat (rectBox L) (rectKernel L) 1` quadratic form. -/
lemma rectLap_quad_eq_opMat_one (L : Fin 3 → ℕ) (K : Rect L → Rect L → ℝ)
    (hK : ∀ x y, K x y = K y x) (f : Rect L → ℝ) :
    ∑ x : Rect L, f x * (∑ y : Rect L, kernelLap K x y * f y) =
      dotProduct (fun A : HSec (rectBox L) 1 => ∑ x ∈ A.1, f x)
        (opMat (rectBox L) K 1 *ᵥ (fun A : HSec (rectBox L) 1 => ∑ x ∈ A.1, f x)) := by
  let v : HSec (rectBox L) 1 → ℝ := fun A => ∑ x ∈ A.1, f x
  let K' : X (rectBox L) → X (rectBox L) → ℝ := K
  change _ = v ⬝ᵥ opMat (rectBox L) K' 1 *ᵥ v
  rw [opMat_quad]
  have h1 : ∀ x y : X (rectBox L), ∑ A : HSec (rectBox L) 1, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 =
      2 * (f x - f y) ^ 2 := fun x y => by
    by_cases hxy : x = y
    · subst hxy
      have h0 : ∑ A : HSec (rectBox L) 1, (v (permAction (Equiv.swap x x) A) - v A) ^ 2 = 0 :=
        Finset.sum_eq_zero fun A _ => by
          rw [Equiv.swap_self, show (Equiv.refl (X (rectBox L)) : Equiv.Perm _) = 1 from rfl,
            permAction_one, Equiv.refl_apply, sub_self, zero_pow (by decide : 2 ≠ 0)]
      rw [h0, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
    let f' : X (rectBox L) → ℝ := f
    have hv' : ∀ A : HSec (rectBox L) 1, v A = ∑ w ∈ A.1, f' w := fun _ => rfl
    have hbij : ∑ A : HSec (rectBox L) 1, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 =
        ∑ z : X (rectBox L), (f' (Equiv.swap x y z) - f' z) ^ 2 :=
      Fintype.sum_equiv
        { toFun := fun A => (Finset.card_eq_one.mp A.2).choose
          invFun := fun z => ⟨{z}, Finset.card_singleton z⟩
          left_inv := fun A => Subtype.ext (Finset.card_eq_one.mp A.2).choose_spec.symm
          right_inv := fun z => by
            have := (Finset.card_eq_one.mp (Finset.card_singleton z)).choose_spec
            exact Finset.singleton_injective this.symm }
        _ _ fun A => by
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp A.2
          have hcz : (Finset.card_eq_one.mp A.2).choose = z :=
            Finset.singleton_injective ((Finset.card_eq_one.mp A.2).choose_spec.symm.trans hz)
          rw [hv', hv']
          change (∑ w ∈ (A.1.image (Equiv.swap x y)), f' w - ∑ w ∈ A.1, f' w) ^ 2 =
            (f' (Equiv.swap x y (Finset.card_eq_one.mp A.2).choose) - f' (Finset.card_eq_one.mp A.2).choose) ^ 2
          rw [hcz]; conv_lhs => rw [hz]
          rw [Finset.image_singleton, Finset.sum_singleton, Finset.sum_singleton]
    rw [hbij]
    rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (X (rectBox L)))) fun z _ hnz => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnz
      rw [Equiv.swap_apply_of_ne_of_ne hnz.1 hnz.2, sub_self, zero_pow (by decide : 2 ≠ 0)]]
    rw [Finset.sum_pair hxy, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
  have h2 : (1 / 4 : ℝ) * ∑ x, ∑ y, K x y * (2 * (f x - f y) ^ 2) =
      (1 / 2 : ℝ) * ∑ x, ∑ y, K x y * (f x - f y) ^ 2 := by
    simp_rw [← mul_assoc, mul_comm (K _ _) 2, mul_assoc, ← Finset.mul_sum]; ring
  have hsimp_rhs : (1 / 4 : ℝ) * ∑ x : X (rectBox L), ∑ y : X (rectBox L),
        K' x y * ∑ A : HSec (rectBox L) 1, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 =
      (1 / 4 : ℝ) * ∑ x : Rect L, ∑ y : Rect L, K x y * (2 * (f x - f y) ^ 2) := by
    have hpt : ∀ x y : X (rectBox L),
        K' x y * ∑ A : HSec (rectBox L) 1, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 =
        K' x y * (2 * (f x - f y) ^ 2) := fun x y => congrArg (K' x y * ·) (h1 x y)
    exact congrArg ((1 / 4 : ℝ) * ·) (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hpt x y)
  rw [hsimp_rhs, h2]
  have hL : ∑ x, f x * (∑ y, kernelLap K x y * f y) =
      ∑ x, ∑ y, K x y * (f x ^ 2 - f x * f y) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]; unfold kernelLap
    have hsum : ∑ y, f x * ((if x = y then ∑ z, K x z else 0) - K x y) * f y =
        ∑ y, (if x = y then f x ^ 2 * ∑ z, K x z else 0) - ∑ y, K x y * (f x * f y) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : x = y
      · subst hxy; simp; ring
      · simp [hxy]; ring
    have heq : ∑ y, f x * (((if x = y then ∑ z, K x z else 0) - K x y) * f y) =
        ∑ y, (if x = y then f x ^ 2 * ∑ z, K x z else 0) - ∑ y, K x y * (f x * f y) := by
      simpa only [mul_assoc] using hsum
    rw [heq, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ x), Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hL]
  have hsw : ∑ x, ∑ y, K x y * f y ^ 2 = ∑ x, ∑ y, K x y * f x ^ 2 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hK y x]
  have hexp : ∑ x, ∑ y, K x y * (f x - f y) ^ 2 =
      ∑ x, ∑ y, K x y * f x ^ 2 + ∑ x, ∑ y, K x y * f y ^ 2 - 2 * ∑ x, ∑ y, K x y * (f x * f y) := by
    simp_rw [show ∀ x y, K x y * (f x - f y) ^ 2 = K x y * f x ^ 2 + K x y * f y ^ 2 - 2 * (K x y * (f x * f y))
      from fun _ _ => by ring, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, hsw]
  simp_rw [mul_sub, Finset.sum_sub_distrib]; ring

/-- Sorted orthonormal eigenbasis of `B_1 = kernelLap (resBoxK l l0 n L δ α)` with `φ 0 = const`,
`eB 0 = 0`, `Monotone eB`, and dual Weyl lower bounds! -/
lemma box_1p_eigenbasis {l l0 n : ℕ} (hl0 : 1 ≤ l0) (hn : 1 ≤ n)
    (L : Fin 3 → ℕ) (hL_pos : ∀ i, 1 ≤ L i) (hL_hi : ∀ i, L i ≤ l + 3)
    {β' δ α G : ℝ} (hβ' : 0 < β') (hδ : 0 < δ) (hδ8 : δ < 1 / 8)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hG : 0 < G)
    (hs_lb : G ^ 2 * β' ≤ 4 * stepVar n)
    (hB_lb : ∀ f : Rect L → ℝ,
      2 * δ * ∑ x : Rect L, f x * (∑ y : Rect L, rectLap false L x y * f y) ≤
      (1 - δ) * ∑ x : Rect L, f x * (∑ y : Rect L, rectLap false L x y * f y) -
        α * ∑ x : Rect L, f x * (∑ y : Rect L, kernelLap (vBoxKernel l l0 n L) x y * f y)) :
    ∃ (φ : Fin (Fintype.card (Rect L)) → Rect L → ℝ)
      (eB : Fin (Fintype.card (Rect L)) → ℝ)
      (eN_idx : Fin (Fintype.card (Rect L)) ≃ Rect L),
      (∀ x, φ ⟨0, Fintype.card_pos_iff.mpr ⟨fun i => ⟨0, hL_pos i⟩⟩⟩ x = (Real.sqrt (Fintype.card (Rect L) : ℝ))⁻¹) ∧
      eB ⟨0, Fintype.card_pos_iff.mpr ⟨fun i => ⟨0, hL_pos i⟩⟩⟩ = 0 ∧
      Monotone eB ∧
      (∀ i, 0 ≤ eB i) ∧
      Monotone (fun i => nBoxEig L (eN_idx i)) ∧
      (∀ i j, ∑ x, φ i x * φ j x = if i = j then 1 else 0) ∧
      (∀ i x, ∑ y, kernelLap (resBoxK l l0 n L δ α) x y * φ i y = eB i * φ i x) ∧
      (∀ i, 2 * δ * nBoxEig L (eN_idx i) ≤ eB i) ∧
      (∀ i, (1 - δ) * nBoxEig L (eN_idx i) - 24 / (G ^ 2 * β') ≤ eB i) ∧
      (∀ i, eB i ≤ (1 - δ) * nBoxEig L (eN_idx i)) := by
  set N := Fintype.card (Rect L)
  have hN_pos : 0 < N := Fintype.card_pos_iff.mpr ⟨fun i => ⟨0, hL_pos i⟩⟩
  have hNr_pos : (0 : ℝ) < N := by exact_mod_cast hN_pos
  let KB := kernelLap (resBoxK l l0 n L δ α)
  have hKB_sym : ∀ x y, KB x y = KB y x := fun x y => by
    dsimp [KB]; rw [kernelLap_resBoxK, kernelLap_resBoxK, rectLap_symm]
    have hV : kernelLap (vBoxKernel l l0 n L) x y = kernelLap (vBoxKernel l l0 n L) y x := by
      unfold kernelLap
      by_cases h : x = y
      · subst h; simp
      · simp [h, Ne.symm h, vBoxKernel_symm hn]
    rw [hV]
  have hKB_const : ∀ x, ∑ y : Rect L, KB x y = 0 := fun x => by
    have := kernelLap_act (resBoxK l l0 n L δ α) (fun _ => 1) x
    simpa only [mul_one, sub_self, mul_zero, Finset.sum_const_zero] using this
  let BL : EuclideanSpace ℝ (Rect L) →ₗ[ℝ] EuclideanSpace ℝ (Rect L) :=
    Matrix.toEuclideanLin (Matrix.of KB)
  have hBL_sym : BL.IsSymmetric := fun u v => by
    have hi : ∀ a b : EuclideanSpace ℝ (Rect L), inner ℝ a b = ∑ x, a.ofLp x * b.ofLp x :=
      fun a b => by rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hi, hi]
    have hBL_val : ∀ (w : EuclideanSpace ℝ (Rect L)) (x : Rect L), (BL w).ofLp x = ∑ y, KB x y * w.ofLp y :=
      fun _ _ => rfl
    simp_rw [hBL_val, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      rw [hKB_sym y x]; ring
  let c0 : EuclideanSpace ℝ (Rect L) := WithLp.toLp 2 (fun _ => (Real.sqrt (N : ℝ))⁻¹)
  have hc0_norm : ‖c0‖ = 1 := by
    have hsq : ‖c0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ x : Rect L, ‖c0.ofLp x‖ ^ 2 = (N : ℝ)⁻¹ := fun _ => by
        change ‖(Real.sqrt (N : ℝ))⁻¹‖ ^ 2 = (N : ℝ)⁻¹
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
          Real.sq_sqrt hNr_pos.le]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hNr_pos.ne'
    have hnn := norm_nonneg c0
    nlinarith only [hsq, hnn]
  have hBL_c0 : BL c0 = 0 := by
    ext x; change ∑ y, KB x y * (Real.sqrt (N : ℝ))⁻¹ = 0
    rw [← Finset.sum_mul, hKB_const x, zero_mul]
  let Wsub : Submodule ℝ (EuclideanSpace ℝ (Rect L)) := (Submodule.span ℝ {c0})ᗮ
  have hW_inv : ∀ w ∈ Wsub, BL w ∈ Wsub := fun w hw => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hw ⊢
    rw [hBL_sym w c0, hBL_c0, inner_zero_right]
  let BW : Wsub →ₗ[ℝ] Wsub := BL.restrict hW_inv
  have hBW_sym : BW.IsSymmetric := fun u v => hBL_sym u.1 v.1
  have hdimW : Module.finrank ℝ Wsub = N - 1 := by
    have hsp : Module.finrank ℝ (Submodule.span ℝ {c0}) = 1 :=
      finrank_span_singleton (fun h => by rw [h, norm_zero] at hc0_norm; norm_num at hc0_norm)
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {c0})
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Rect L)) = N := finrank_euclideanSpace
    rw [hsp, hE] at hadd
    exact Nat.eq_sub_of_add_eq' hadd
  let bW := hBW_sym.eigenvectorBasis hdimW
  let eW := hBW_sym.eigenvalues hdimW
  let σW := Tuple.sort eW
  have heW_nn : ∀ k : Fin (N - 1), 0 ≤ eW k := fun k => by
    have hquad : eW k = ∑ x, (bW k).1.ofLp x * (∑ y, KB x y * (bW k).1.ofLp y) := by
      have he := congrArg Subtype.val (hBW_sym.apply_eigenvectorBasis hdimW k)
      have h1 : inner ℝ (bW k).1 (BL (bW k).1) = eW k := by
        rw [show BL (bW k).1 = eW k • (bW k).1 from he, real_inner_smul_right]
        have hn : inner ℝ (bW k).1 (bW k).1 = 1 := by
          change inner ℝ (bW k) (bW k) = 1
          rw [real_inner_self_eq_norm_sq, bW.orthonormal.1 k, one_pow]
        rw [hn, mul_one]
      rw [← h1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hlb := hB_lb (bW k).1.ofLp
    have hKB_q : ∑ x, (bW k).1.ofLp x * (∑ y, KB x y * (bW k).1.ofLp y) =
        (1 - δ) * ∑ x, (bW k).1.ofLp x * (∑ y, rectLap false L x y * (bW k).1.ofLp y) -
        α * ∑ x, (bW k).1.ofLp x * (∑ y, kernelLap (vBoxKernel l l0 n L) x y * (bW k).1.ofLp y) := by
      have hA : (1 - δ) * ∑ x, (bW k).1.ofLp x * (∑ y, rectLap false L x y * (bW k).1.ofLp y) =
          ∑ x, (bW k).1.ofLp x * ((1 - δ) * ∑ y, rectLap false L x y * (bW k).1.ofLp y) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hB : α * ∑ x, (bW k).1.ofLp x * (∑ y, kernelLap (vBoxKernel l l0 n L) x y * (bW k).1.ofLp y) =
          ∑ x, (bW k).1.ofLp x * (α * ∑ y, kernelLap (vBoxKernel l l0 n L) x y * (bW k).1.ofLp y) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hA, hB, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_sub]; congr 1
      simp_rw [KB, kernelLap_resBoxK, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    have hH_nn : 0 ≤ ∑ x, (bW k).1.ofLp x * (∑ y, rectLap false L x y * (bW k).1.ofLp y) := by
      have hg := rectLap_grad_sq_eq L (bW k).1.ofLp
      have hnn : 0 ≤ ∑ i : Fin 3, ∑ x : Rect L,
          if h : (x i).val + 1 < L i then ((bW k).1.ofLp (Function.update x i ⟨(x i).val + 1, h⟩) - (bW k).1.ofLp x) ^ 2 else 0 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl
      linarith only [hg, hnn]
    rw [hquad, hKB_q]; linarith only [hlb, mul_nonneg (by linarith : 0 ≤ 2 * δ) hH_nn]
  -- Assemble full `Fin N` eigenbasis `(φ, eB)` by prepending `c0` with eigenvalue `0`!
  let e0 : Fin N ≃ Unit ⊕ Fin (N - 1) :=
    { toFun := fun i => if h : i.val = 0 then .inl () else .inr ⟨i.val - 1, by omega⟩
      invFun := fun u => match u with
        | .inl () => ⟨0, hN_pos⟩
        | .inr k => ⟨k.val + 1, by have := k.isLt; omega⟩
      left_inv := fun i => by
        by_cases h : i.val = 0
        · simp [h]; exact Fin.ext h.symm
        · simp only [h, dite_false]; exact Fin.ext (by change i.val - 1 + 1 = i.val; omega)
      right_inv := fun u => by
        rcases u with ⟨⟩ | k
        · simp
        · simp }
  let φ : Fin N → Rect L → ℝ := fun i =>
    match e0 i with
    | .inl () => c0.ofLp
    | .inr k => (bW (σW k)).1.ofLp
  let eB : Fin N → ℝ := fun i =>
    match e0 i with
    | .inl () => 0
    | .inr k => eW (σW k)
  have hφ0 : ∀ x, φ ⟨0, hN_pos⟩ x = (Real.sqrt (N : ℝ))⁻¹ := fun x => by
    simp [φ, e0, c0]
  have heB0 : eB ⟨0, hN_pos⟩ = 0 := by simp [eB, e0]
  have heB_nn : ∀ i, 0 ≤ eB i := fun i => by
    dsimp [eB]; cases e0 i with
    | inl _ => exact le_rfl
    | inr k => exact heW_nn (σW k)
  have heB_mono : Monotone eB := fun i j hij => by
    dsimp [eB]
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · simp [e0, hi, hj]
      · simp only [e0, hi, hj, Equiv.coe_fn_mk, dite_true, dite_false]; exact heW_nn _
    · have hj : j.val ≠ 0 := by omega
      simp only [e0, hi, hj, Equiv.coe_fn_mk, dite_false]
      exact Tuple.monotone_sort eW (Fin.mk_le_mk.mpr (by omega))
  have hφ_on : ∀ i j, ∑ x, φ i x * φ j x = if i = j then 1 else 0 := fun i j => by
    have hdot : ∀ a b : EuclideanSpace ℝ (Rect L), ∑ x, a.ofLp x * b.ofLp x = inner ℝ a b :=
      fun a b => by rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hc_orth : ∀ k, inner ℝ c0 (bW k).1 = 0 := fun k => by
      have := (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW k).2)
      rwa [real_inner_comm] at this
    dsimp [φ]
    rcases h1 : e0 i with ⟨⟩ | ki <;> rcases h2 : e0 j with ⟨⟩ | kj
    · have hij : i = j := e0.injective (h1.trans h2.symm)
      rw [ite_eq_left hij, hdot, real_inner_self_eq_norm_sq, hc0_norm, one_pow]
    · have hne : i ≠ j := fun h => by rw [h, h2] at h1; cases h1
      rw [ite_eq_right hne, hdot, hc_orth]
    · have hne : i ≠ j := fun h => by rw [h, h2] at h1; cases h1
      rw [ite_eq_right hne, hdot, real_inner_comm, hc_orth]
    · have hiff : i = j ↔ ki = kj := by
        constructor
        · intro h; rw [h, h2] at h1; cases h1; rfl
        · intro h; exact e0.injective (by rw [h1, h2, h])
      rw [hdot]; change inner ℝ (bW (σW ki)) (bW (σW kj)) = _
      rw [orthonormal_iff_ite.mp bW.orthonormal]
      by_cases h : ki = kj
      · simp [h, hiff.mpr h]
      · simp [h, mt hiff.mp h, σW.injective.ne h]
  have hφ_eig : ∀ i x, ∑ y, KB x y * φ i y = eB i * φ i x := fun i x => by
    dsimp [φ, eB]; rcases h : e0 i with ⟨⟩ | k
    · change (BL c0).ofLp x = 0 * c0.ofLp x
      rw [hBL_c0, zero_mul]; rfl
    · have he := congrArg Subtype.val (hBW_sym.apply_eigenvectorBasis hdimW (σW k))
      exact congr_fun (congrArg WithLp.ofLp he) x
  -- Sort `nBoxEig L` via `Tuple.sort` and apply `weyl_sorted_le` twice!
  let eFin : Fin N ≃ Rect L := (Fintype.equivFin (Rect L)).symm
  let eN_raw : Fin N → ℝ := fun i => nBoxEig L (eFin i)
  let σN := Tuple.sort eN_raw
  let eN_idx : Fin N ≃ Rect L := σN.trans eFin
  have heN_mono : Monotone (fun i => nBoxEig L (eN_idx i)) := Tuple.monotone_sort eN_raw
  let uN : Fin N → Fin N → ℝ := fun i j => nBoxMode L (eN_idx i) (eFin j)
  let vB : Fin N → Fin N → ℝ := fun i j => φ i (eFin j)
  have huN_on : ∀ i j, dotProduct (uN i) (uN j) = if i = j then 1 else 0 := fun i j => by
    unfold dotProduct; rw [Equiv.sum_comp eFin fun x => nBoxMode L (eN_idx i) x * nBoxMode L (eN_idx j) x, nBoxMode_orth]
    by_cases h : i = j
    · subst h; simp
    · simp [h, eN_idx.injective.ne h]
  have hvB_on : ∀ i j, dotProduct (vB i) (vB j) = if i = j then 1 else 0 := fun i j => by
    unfold dotProduct; rw [Equiv.sum_comp eFin fun x => φ i x * φ j x, hφ_on]
  have hq_N : ∀ (c : ℝ) (w : Fin N → ℝ),
      ∑ i : Fin N, (c * nBoxEig L (eN_idx i)) * (dotProduct w (uN i)) ^ 2 =
        c * ∑ x : Rect L, w (eFin.symm x) * (∑ y : Rect L, rectLap false L x y * w (eFin.symm y)) := by
    intro c w
    have hon : Orthonormal ℝ (fun i : Fin N => WithLp.toLp 2 (nBoxMode L (eN_idx i))) := by
      rw [orthonormal_iff_ite]; intro i j; change inner ℝ (WithLp.toLp 2 _) (WithLp.toLp 2 _) = _
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      simp_rw [mul_comm (nBoxMode L (eN_idx j) _)]; rw [nBoxMode_orth]
      by_cases h : i = j <;> simp [h, eN_idx.injective.ne]
    let bN : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Rect L)) :=
      OrthonormalBasis.mkOfOrthogonalEqBot hon (by
        have hd : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin N => WithLp.toLp 2 (nBoxMode L (eN_idx i)))) =
            Module.finrank ℝ (EuclideanSpace ℝ (Rect L)) := by
          rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin, finrank_euclideanSpace]
        rw [Submodule.eq_top_of_finrank_eq hd, Submodule.top_orthogonal_eq_bot])
    let fE : EuclideanSpace ℝ (Rect L) := WithLp.toLp 2 (fun x => w (eFin.symm x))
    have hdot_i : ∀ i, inner ℝ (bN i) fE = dotProduct w (uN i) := fun i => by
      simp only [bN, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, fE]
      exact (Fintype.sum_equiv eFin _ _ fun j => by simp [uN, mul_comm]).symm
    have h := congrArg (fun u => inner ℝ fE (Matrix.toEuclideanLin (Matrix.of (rectLap false L)) u)) (bN.sum_repr' fE)
    simp only [map_sum, map_smul, inner_sum] at h
    have hl : ∀ i, inner ℝ fE (Matrix.toEuclideanLin (Matrix.of (rectLap false L)) (bN i)) =
        nBoxEig L (eN_idx i) * dotProduct w (uN i) := fun i => by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      have he : ∀ x, (Matrix.toEuclideanLin (Matrix.of (rectLap false L)) (bN i)).ofLp x =
          nBoxEig L (eN_idx i) * nBoxMode L (eN_idx i) x := fun x => by
        have hbN : bN i = WithLp.toLp 2 (nBoxMode L (eN_idx i)) :=
          congr_fun (OrthonormalBasis.coe_of_orthogonal_eq_bot_mk hon _) i
        rw [hbN]; exact nBoxMode_eigen L (eN_idx i) x
      simp_rw [he]
      have := Fintype.sum_equiv eFin (fun j => w j * uN i j)
        (fun x => nBoxMode L (eN_idx i) x * w (eFin.symm x)) (fun j => by simp [uN, mul_comm])
      calc ∑ x, nBoxEig L (eN_idx i) * nBoxMode L (eN_idx i) x * w (eFin.symm x)
          = nBoxEig L (eN_idx i) * ∑ x, nBoxMode L (eN_idx i) x * w (eFin.symm x) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = nBoxEig L (eN_idx i) * dotProduct w (uN i) := by rw [← this, dotProduct]
    have hpull : ∑ i, inner ℝ fE (inner ℝ (bN i) fE • Matrix.toEuclideanLin (Matrix.of (rectLap false L)) (bN i)) =
        ∑ i, nBoxEig L (eN_idx i) * (dotProduct w (uN i)) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right, hdot_i i, hl i]; ring
    have hR : inner ℝ fE (Matrix.toEuclideanLin (Matrix.of (rectLap false L)) fE) =
        ∑ x, w (eFin.symm x) * (∑ y, rectLap false L x y * w (eFin.symm y)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hpull, hR] at h
    rw [← h, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hq_B : ∀ w : Fin N → ℝ,
      ∑ i : Fin N, eB i * (dotProduct w (vB i)) ^ 2 =
        ∑ x : Rect L, w (eFin.symm x) * (∑ y : Rect L, KB x y * w (eFin.symm y)) := by
    intro w
    have hon : Orthonormal ℝ (fun i : Fin N => WithLp.toLp 2 (φ i)) := by
      rw [orthonormal_iff_ite]; intro i j; change inner ℝ (WithLp.toLp 2 _) (WithLp.toLp 2 _) = _
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      simp_rw [mul_comm (φ j _)]; rw [hφ_on]
    let bB : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Rect L)) :=
      OrthonormalBasis.mkOfOrthogonalEqBot hon (by
        have hd : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin N => WithLp.toLp 2 (φ i))) =
            Module.finrank ℝ (EuclideanSpace ℝ (Rect L)) := by
          rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin, finrank_euclideanSpace]
        rw [Submodule.eq_top_of_finrank_eq hd, Submodule.top_orthogonal_eq_bot])
    let fE : EuclideanSpace ℝ (Rect L) := WithLp.toLp 2 (fun x => w (eFin.symm x))
    have hbB_coe : ∀ i, bB i = WithLp.toLp 2 (φ i) := fun i =>
      congr_fun (OrthonormalBasis.coe_of_orthogonal_eq_bot_mk hon _) i
    have hdot_i : ∀ i, inner ℝ (bB i) fE = dotProduct w (vB i) := fun i => by
      rw [hbB_coe i, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact (Fintype.sum_equiv eFin _ _ fun j => by
        dsimp only [vB, fE]; rw [eFin.symm_apply_apply, mul_comm]).symm
    have h := congrArg (fun u => inner ℝ fE (BL u)) (bB.sum_repr' fE)
    rw [map_sum, inner_sum] at h
    have hl : ∀ i, inner ℝ fE (BL (bB i)) = eB i * dotProduct w (vB i) := fun i => by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      have he : ∀ x, (BL (bB i)).ofLp x = eB i * φ i x := fun x => by
        rw [hbB_coe i]; exact hφ_eig i x
      simp_rw [he]
      have := Fintype.sum_equiv eFin (fun j => w j * vB i j)
        (fun x => φ i x * w (eFin.symm x)) (fun j => by
          dsimp only [vB]; rw [eFin.symm_apply_apply, mul_comm])
      calc ∑ x, eB i * φ i x * w (eFin.symm x)
          = eB i * ∑ x, φ i x * w (eFin.symm x) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = eB i * dotProduct w (vB i) := by rw [← this, dotProduct]
    have hpull : ∑ i, inner ℝ fE (BL (inner ℝ (bB i) fE • bB i)) =
        ∑ i, eB i * (dotProduct w (vB i)) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [map_smul, real_inner_smul_right, hdot_i i, hl i]; ring
    have hR : inner ℝ fE (BL fE) = ∑ x, w (eFin.symm x) * (∑ y, KB x y * w (eFin.symm y)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hpull, hR] at h; exact h
  have hKB_eq : ∀ f : Rect L → ℝ, ∑ x, f x * (∑ y, KB x y * f y) =
      (1 - δ) * ∑ x, f x * (∑ y, rectLap false L x y * f y) -
      α * ∑ x, f x * (∑ y, kernelLap (vBoxKernel l l0 n L) x y * f y) := fun f => by
    simp_rw [KB, kernelLap_resBoxK, sub_mul, Finset.sum_sub_distrib, mul_sub,
      Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, one_mul]
    congr 1
    · rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hweyl1 : ∀ k : Fin N, 2 * δ * nBoxEig L (eN_idx k) ≤ eB k :=
    weyl_sorted_le uN vB (fun i => 2 * δ * nBoxEig L (eN_idx i)) eB huN_on hvB_on
      (fun i j hij => mul_le_mul_of_nonneg_left (heN_mono hij) (by linarith)) heB_mono
      (fun w => by rw [hq_N, hq_B, hKB_eq]; exact hB_lb _)
  have hweyl2 : ∀ k : Fin N, (1 - δ) * nBoxEig L (eN_idx k) - 24 / (G ^ 2 * β') ≤ eB k :=
    weyl_sorted_le uN vB (fun i => (1 - δ) * nBoxEig L (eN_idx i) - 24 / (G ^ 2 * β')) eB huN_on hvB_on
      (fun i j hij => sub_le_sub_right (mul_le_mul_of_nonneg_left (heN_mono hij) (by linarith)) _) heB_mono
      (fun w => by
        let f := fun x => w (eFin.symm x)
        have hpN : ∑ i : Fin N, (dotProduct w (uN i)) ^ 2 = ∑ x : Rect L, f x ^ 2 := by
          have hon : Orthonormal ℝ (fun i : Fin N => WithLp.toLp 2 (nBoxMode L (eN_idx i))) := by
            rw [orthonormal_iff_ite]; intro i j; change inner ℝ (WithLp.toLp 2 _) (WithLp.toLp 2 _) = _
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
            simp_rw [mul_comm (nBoxMode L (eN_idx j) _)]; rw [nBoxMode_orth]
            by_cases h : i = j <;> simp [h, eN_idx.injective.ne]
          let bN := OrthonormalBasis.mkOfOrthogonalEqBot hon (by
            have hd : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin N => WithLp.toLp 2 (nBoxMode L (eN_idx i)))) =
                Module.finrank ℝ (EuclideanSpace ℝ (Rect L)) := by
              rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin, finrank_euclideanSpace]
            rw [Submodule.eq_top_of_finrank_eq hd, Submodule.top_orthogonal_eq_bot])
          have hp := bN.sum_sq_inner_right (WithLp.toLp 2 f)
          have hi : ∀ i, inner ℝ (bN i) (WithLp.toLp 2 f) = dotProduct w (uN i) := fun i => by
            rw [real_inner_comm]
            have hbN : bN i = WithLp.toLp 2 (nBoxMode L (eN_idx i)) := by
              change (OrthonormalBasis.mkOfOrthogonalEqBot hon _ i) = _
              rw [OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
            rw [hbN, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
            exact (Fintype.sum_equiv eFin _ _ fun j => by dsimp [f, uN]; rw [eFin.symm_apply_apply]; ring).symm
          simp_rw [hi] at hp; rw [EuclideanSpace.norm_sq_eq] at hp
          simpa only [Real.norm_eq_abs, sq_abs] using hp
        have hV_bd : ∑ x : Rect L, f x * (∑ y : Rect L, kernelLap (vBoxKernel l l0 n L) x y * f y) ≤
            (24 / (G ^ 2 * β')) * ∑ x : Rect L, f x ^ 2 := by
          have hl2 := kernelLap_vBoxKernel_l2_le hl0 hn L hL_hi hβ' hG hs_lb f
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f
            (fun x => β' * ∑ y, kernelLap (vBoxKernel l l0 n L) x y * f y)
          have hsq : (∑ x, f x * (β' * ∑ y, kernelLap (vBoxKernel l l0 n L) x y * f y)) ^ 2 ≤
              ((24 / G ^ 2) * ∑ x, f x ^ 2) ^ 2 := by
            calc _ ≤ (∑ x, f x ^ 2) * ∑ x, (β' * ∑ y, kernelLap (vBoxKernel l l0 n L) x y * f y) ^ 2 := hcs
              _ ≤ (∑ x, f x ^ 2) * ((24 / G ^ 2) ^ 2 * ∑ x, f x ^ 2) :=
                    mul_le_mul_of_nonneg_left hl2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              _ = _ := by ring
          have hle1 : ∑ x, f x * (β' * ∑ y, kernelLap (vBoxKernel l l0 n L) x y * f y) ≤
              (24 / G ^ 2) * ∑ x, f x ^ 2 := by
            nlinarith [sq_nonneg ((24 / G ^ 2) * ∑ x, f x ^ 2),
              show 0 ≤ (24 / G ^ 2) * ∑ x, f x ^ 2 by positivity]
          have hpull : β' * ∑ x, f x * (∑ y, kernelLap (vBoxKernel l l0 n L) x y * f y) =
              ∑ x, f x * (β' * ∑ y, kernelLap (vBoxKernel l l0 n L) x y * f y) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [← hpull] at hle1
          rw [show (24 / (G ^ 2 * β')) * ∑ x, f x ^ 2 = (24 / G ^ 2 * ∑ x, f x ^ 2) / β' by field_simp,
            le_div_iff₀ hβ']
          linarith only [hle1]
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hq_N 1, hq_N δ, hpN, hq_B, hKB_eq]
        have hαV := mul_le_mul_of_nonneg_left hV_bd hα0
        have hs0 : 0 ≤ ∑ x : Rect L, f x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hα1' := mul_le_mul_of_nonneg_right hα1 (mul_nonneg (show 0 ≤ 24 / (G ^ 2 * β') by positivity) hs0)
        dsimp only [f] at hαV hα1' ⊢
        linarith only [hαV, hα1'])
  have hweyl_hi : ∀ k : Fin N, eB k ≤ (1 - δ) * nBoxEig L (eN_idx k) :=
    weyl_sorted_le vB uN eB (fun i => (1 - δ) * nBoxEig L (eN_idx i)) hvB_on huN_on
      heB_mono (fun i j hij => mul_le_mul_of_nonneg_left (heN_mono hij) (by linarith))
      (fun w => by
        rw [hq_N, hq_B, hKB_eq]
        have hVnn : 0 ≤ ∑ x : Rect L, w (eFin.symm x) * (∑ y : Rect L, kernelLap (vBoxKernel l l0 n L) x y * w (eFin.symm y)) := by
          let f' : Rect L → ℝ := fun x => w (eFin.symm x)
          let K' : X (rectBox L) → X (rectBox L) → ℝ := vBoxKernel l l0 n L
          let v' : HSec (rectBox L) 1 → ℝ := fun A => ∑ x ∈ A.1, f' x
          have hqV := rectLap_quad_eq_opMat_one L (vBoxKernel l l0 n L) (vBoxKernel_symm hn L) f'
          rw [hqV]
          change 0 ≤ v' ⬝ᵥ opMat (rectBox L) K' 1 *ᵥ v'
          rw [opMat_quad]
          exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            mul_nonneg (vBoxKernel_nonneg _ _ _ _ _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        nlinarith only [hVnn, hα0])
  exact ⟨φ, eB, eN_idx, hφ0, heB0, heB_mono, heB_nn, heN_mono, hφ_on, hφ_eig, hweyl1, hweyl2, hweyl_hi⟩

/-- Explicit low-mode Bose tail bound:
`∑_{m ≠ 0, β' eN m ≤ 24 / (G^2 δ)} -log(1 - exp(-2 δ β' eN m)) ≤ 1152 / (G^2 δ √δ) * F^3`. -/
lemma bose_low_tail_le (L : Fin 3 → ℕ) (hL_pos : ∀ i, 1 ≤ L i)
    {β' δ F G : ℝ} (hβ' : 0 < β') (hδ : 0 < δ) (hF : 0 < F) (hG : 0 < G)
    (hLF : ∀ i, (L i : ℝ) ≤ 2 * F * Real.sqrt β') :
    let K0 : ℝ := 24 / (G ^ 2 * δ)
    ∑ m ∈ Finset.univ.filter (fun m : Rect L => (∃ i, 0 < (m i).val) ∧ β' * nBoxEig L m ≤ K0),
        -Real.log (1 - Real.exp (-(2 * δ * (β' * nBoxEig L m)))) ≤
      1152 / (G ^ 2 * δ * Real.sqrt δ) * F ^ 3 := by
  intro K0
  let maxC : Rect L → ℕ := fun m => Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 => (m i).val
  have heig_lb : ∀ m : Rect L, (maxC m : ℝ) ^ 2 / (2 * F ^ 2) ≤ β' * nBoxEig L m := fun m => by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin 3 => (m j).val)
    have hrm : (maxC m : ℝ) = ((m i).val : ℝ) := by exact_mod_cast hi
    have hLi_pos : (0 : ℝ) < L i := by exact_mod_cast hL_pos i
    have hcos : 2 * (((m i).val : ℝ) / (L i : ℝ)) ^ 2 ≤ nEig (L i) (m i) := by
      have h1 := one_sub_cos_ge_sq_div_pi
        (show 0 ≤ nAngle (L i) (m i) by unfold nAngle; positivity)
        (show nAngle (L i) (m i) ≤ Real.pi by
          unfold nAngle; have hlt : ((m i).val : ℝ) ≤ (L i : ℝ) := by exact_mod_cast (m i).isLt.le
          exact (div_le_iff₀ hLi_pos).mpr (by nlinarith [Real.pi_pos]))
      have ha : nAngle (L i) (m i) / Real.pi = ((m i).val : ℝ) / (L i : ℝ) := by unfold nAngle; field_simp
      rwa [ha] at h1
    have hLi_sq : (L i : ℝ) ^ 2 ≤ 4 * F ^ 2 * β' := by
      have h1 := pow_le_pow_left₀ hLi_pos.le (hLF i) 2
      rwa [mul_pow, mul_pow, Real.sq_sqrt hβ'.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
    have hdiv : ((m i).val : ℝ) ^ 2 / (2 * F ^ 2) ≤ β' * (2 * (((m i).val : ℝ) / (L i : ℝ)) ^ 2) := by
      rw [div_pow, show β' * (2 * (((m i).val : ℝ) ^ 2 / (L i : ℝ) ^ 2)) =
          2 * β' * ((m i).val : ℝ) ^ 2 / (L i : ℝ) ^ 2 by ring,
        le_div_iff₀ (sq_pos_of_pos hLi_pos)]
      have h1 := mul_le_mul_of_nonneg_left hLi_sq (show 0 ≤ ((m i).val : ℝ) ^ 2 / (2 * F ^ 2) by positivity)
      have h2 : ((m i).val : ℝ) ^ 2 / (2 * F ^ 2) * (4 * F ^ 2 * β') = 2 * β' * ((m i).val : ℝ) ^ 2 := by
        field_simp; ring
      rw [h2] at h1; linarith only [h1]
    rw [hrm]
    exact hdiv.trans (mul_le_mul_of_nonneg_left
      (hcos.trans (Finset.single_le_sum (fun j _ => nEig_nonneg (L j) (m j)) (Finset.mem_univ i))) hβ'.le)
  set R0 : ℕ := Nat.floor (Real.sqrt (48 / (G ^ 2 * δ)) * F)
  have hR0_sq : (R0 : ℝ) ^ 2 ≤ 48 / (G ^ 2 * δ) * F ^ 2 := by
    have h1 : (R0 : ℝ) ≤ Real.sqrt (48 / (G ^ 2 * δ)) * F := Nat.floor_le (by positivity)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2).trans_eq (by rw [mul_pow, Real.sq_sqrt (by positivity)])
  have hmaps : ∀ m ∈ Finset.univ.filter (fun m : Rect L => (∃ i, 0 < (m i).val) ∧ β' * nBoxEig L m ≤ K0),
      maxC m ∈ Finset.Icc 1 R0 := fun m hm => by
    obtain ⟨⟨i, hi⟩, hle⟩ := (Finset.mem_filter.mp hm).2
    refine Finset.mem_Icc.mpr ⟨lt_of_lt_of_le hi (Finset.le_sup' (fun j : Fin 3 => (m j).val) (Finset.mem_univ i)), ?_⟩
    refine Nat.le_floor ?_
    have h1 : (maxC m : ℝ) ^ 2 ≤ 48 / (G ^ 2 * δ) * F ^ 2 := by
      have := (heig_lb m).trans hle
      dsimp [K0] at this; field_simp at this ⊢; linarith only [this]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq hF.le] at h2
  have hlayer_card : ∀ r : ℕ, 1 ≤ r →
      ((Finset.univ.filter fun m : Rect L => maxC m = r).card : ℝ) ≤ 12 * (r : ℝ) ^ 2 := fun r hr => by
    let f : ↥(Finset.univ.filter fun m : Rect L => maxC m = r) →
        ↥(Finset.univ.filter fun k : Fin 3 → Fin (r + 1) => ∃ i : Fin 3, (k i).val = r) :=
      fun ⟨m, hm⟩ =>
        have hmr : maxC m = r := (Finset.mem_filter.mp hm).2
        ⟨fun i => ⟨(m i).val, by
            have := Finset.le_sup' (fun j : Fin 3 => (m j).val) (Finset.mem_univ i)
            change (m i).val ≤ maxC m at this; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin 3 => (m j).val)
            exact ⟨i, hi.symm.trans hmr⟩⟩⟩
    have hinj : Function.Injective f := by
      rintro ⟨m1, _⟩ ⟨m2, _⟩ he; apply Subtype.ext; funext i
      exact Fin.ext (congrArg (fun p => (p.1 i).val) he)
    exact (by simpa only [Fintype.card_coe] using Nat.cast_le (α := ℝ).mpr (Fintype.card_le_of_injective f hinj) : _ ≤ _).trans (card_max_coord_eq_le hr)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ r ∈ Finset.Icc 1 R0, ∑ m ∈ (Finset.univ.filter _).filter (fun m => maxC m = r),
          -Real.log (1 - Real.exp (-(2 * δ * (β' * nBoxEig L m))))
      ≤ ∑ r ∈ Finset.Icc 1 R0, ∑ _m ∈ Finset.univ.filter (fun m : Rect L => maxC m = r),
          (2 * F / (Real.sqrt δ * (r : ℝ))) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrp : (0 : ℝ) < r := by exact_mod_cast hr1
        calc _ ≤ ∑ m ∈ (Finset.univ.filter _).filter (fun m => maxC m = r),
                  (2 * F / (Real.sqrt δ * (r : ℝ))) := by
                refine Finset.sum_le_sum fun m hm => ?_
                have hmr : maxC m = r := (Finset.mem_filter.mp hm).2
                have hlb := heig_lb m; rw [hmr] at hlb
                have hu : δ * (r : ℝ) ^ 2 / F ^ 2 ≤ 2 * δ * (β' * nBoxEig L m) := by
                  have h1 := mul_le_mul_of_nonneg_left hlb (by linarith : 0 ≤ 2 * δ)
                  have heq : 2 * δ * ((r : ℝ) ^ 2 / (2 * F ^ 2)) = δ * (r : ℝ) ^ 2 / F ^ 2 := by field_simp
                  rwa [heq] at h1
                have hu_pos : 0 < δ * (r : ℝ) ^ 2 / F ^ 2 := by positivity
                have h1 := neg_log_one_sub_exp_le_inv_sqrt (lt_of_lt_of_le hu_pos hu)
                have h2 : 2 / Real.sqrt (2 * δ * (β' * nBoxEig L m)) ≤ 2 / Real.sqrt (δ * (r : ℝ) ^ 2 / F ^ 2) :=
                  div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hu_pos) (Real.sqrt_le_sqrt hu)
                have h3 : 2 / Real.sqrt (δ * (r : ℝ) ^ 2 / F ^ 2) = 2 * F / (Real.sqrt δ * (r : ℝ)) := by
                  rw [Real.sqrt_div (by positivity), Real.sqrt_mul hδ.le,
                    Real.sqrt_sq hrp.le, Real.sqrt_sq hF.le]; field_simp
                linarith only [h1, h2, h3]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩) fun _ _ _ => by positivity
    _ ≤ ∑ r ∈ Finset.Icc 1 R0, (12 * (r : ℝ) ^ 2) * (2 * F / (Real.sqrt δ * (r : ℝ))) := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hlayer_card r (Finset.mem_Icc.mp hr).1) (by positivity)
    _ ≤ ∑ _r ∈ Finset.Icc 1 R0, (24 * F / Real.sqrt δ) * (R0 : ℝ) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrp : (0 : ℝ) < r := by exact_mod_cast hr1
        have hrle : (r : ℝ) ≤ (R0 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).2
        have he : (12 * (r : ℝ) ^ 2) * (2 * F / (Real.sqrt δ * (r : ℝ))) = (24 * F / Real.sqrt δ) * (r : ℝ) := by
          field_simp; ring
        rw [he]; exact mul_le_mul_of_nonneg_left hrle (by positivity)
    _ = (24 * F / Real.sqrt δ) * (R0 : ℝ) ^ 2 := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show R0 + 1 - 1 = R0 by omega]; ring
    _ ≤ (24 * F / Real.sqrt δ) * (48 / (G ^ 2 * δ) * F ^ 2) :=
        mul_le_mul_of_nonneg_left hR0_sq (by positivity)
    _ = 1152 / (G ^ 2 * δ * Real.sqrt δ) * F ^ 3 := by field_simp; ring

end BoxResKernel

end FerroHelix
