import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothUpperTree

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy
open FerroPermCmp

/-!
1-particle spectral properties of the box residual operator `B_1 = (1 - δ) H_{B,1} - α V_{B,1}`:
Weyl eigenvalue comparison, Schur operator norm of `V_{B,1}`, `H³` energy bound, and uniform
`L^∞` + Lipschitz bounds for low-energy eigenfunctions, following Chapter 30 §4 of
LUOLINGc325/EDGE-Public papers/quantum-ferromagnets-cycles-diffusion/V08/paper.md.
-/

namespace FerroHelix

section WeylAndSchur

/-- Elementary finite-dimensional Weyl inequality: if `A ≤ B` in quadratic form on `Fin N → ℝ`,
then their sorted eigenvalues satisfy `a k ≤ b k` for every `k : Fin N`. -/
lemma weyl_sorted_le {N : ℕ}
    (u v : Fin N → Fin N → ℝ) (a b : Fin N → ℝ)
    (hu : ∀ i j, dotProduct (u i) (u j) = if i = j then 1 else 0)
    (hv : ∀ i j, dotProduct (v i) (v j) = if i = j then 1 else 0)
    (ha : Monotone a) (hb : Monotone b)
    (hle : ∀ w : Fin N → ℝ,
      ∑ i : Fin N, a i * (dotProduct w (u i)) ^ 2 ≤
      ∑ j : Fin N, b j * (dotProduct w (v j)) ^ 2)
    (k : Fin N) : a k ≤ b k := by
  let uE : Fin N → EuclideanSpace ℝ (Fin N) := fun i => WithLp.toLp 2 (u i)
  let vE : Fin N → EuclideanSpace ℝ (Fin N) := fun j => WithLp.toLp 2 (v j)
  have hu_on : Orthonormal ℝ uE := by
    rw [orthonormal_iff_ite]; intro i j
    change inner ℝ (uE i) (uE j) = _
    have : inner ℝ (uE i) (uE j) = dotProduct (u i) (u j) := by
      simp [uE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [this, hu]
  have hv_on : Orthonormal ℝ vE := by
    rw [orthonormal_iff_ite]; intro i j
    change inner ℝ (vE i) (vE j) = _
    have : inner ℝ (vE i) (vE j) = dotProduct (v i) (v j) := by
      simp [vE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [this, hv]
  let SU : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
    Submodule.span ℝ (uE '' {i : Fin N | k.val ≤ i.val})
  let SV : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
    Submodule.span ℝ (vE '' {j : Fin N | j.val ≤ k.val})
  have hdimU : Module.finrank ℝ SU = N - k.val := by
    have hli : LinearIndependent ℝ (fun i : {i : Fin N | k.val ≤ i.val} => uE i.val) :=
      hu_on.linearIndependent.comp Subtype.val Subtype.val_injective
    have hr : Set.range (fun i : {i : Fin N | k.val ≤ i.val} => uE i.val) =
        uE '' {i : Fin N | k.val ≤ i.val} := Set.image_eq_range _ _ |>.symm
    rw [show SU = Submodule.span ℝ (Set.range (fun i : {i : Fin N | k.val ≤ i.val} => uE i.val)) by rw [hr],
      finrank_span_eq_card hli]
    rw [show Fintype.card {i : Fin N | k.val ≤ i.val} =
        (Finset.univ.filter fun i : Fin N => k.val ≤ i.val).card from Fintype.card_subtype _]
    have hbij : (Finset.univ.filter fun i : Fin N => k.val ≤ i.val).card = (Finset.Ico k.val N).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_Ico.mpr ⟨hi, i.isLt⟩
      · intro r hr; rw [Finset.mem_Ico] at hr
        exact ⟨⟨r, hr.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  have hdimV : Module.finrank ℝ SV = k.val + 1 := by
    have hli : LinearIndependent ℝ (fun j : {j : Fin N | j.val ≤ k.val} => vE j.val) :=
      hv_on.linearIndependent.comp Subtype.val Subtype.val_injective
    have hr : Set.range (fun j : {j : Fin N | j.val ≤ k.val} => vE j.val) =
        vE '' {j : Fin N | j.val ≤ k.val} := Set.image_eq_range _ _ |>.symm
    rw [show SV = Submodule.span ℝ (Set.range (fun j : {j : Fin N | j.val ≤ k.val} => vE j.val)) by rw [hr],
      finrank_span_eq_card hli]
    rw [show Fintype.card {j : Fin N | j.val ≤ k.val} =
        (Finset.univ.filter fun j : Fin N => j.val ≤ k.val).card from Fintype.card_subtype _]
    have hbij : (Finset.univ.filter fun j : Fin N => j.val ≤ k.val).card = (Finset.range (k.val + 1)).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr (by omega)
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨⟨r, by have := k.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show r ≤ k.val by omega⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hinf_pos : 0 < Module.finrank ℝ (↥(SU ⊓ SV)) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq SU SV
    have hsup : Module.finrank ℝ (↥(SU ⊔ SV)) ≤ N := by
      have := Submodule.finrank_le (SU ⊔ SV); simpa [finrank_euclideanSpace] using this
    omega
  have hnt : Nontrivial ↥(SU ⊓ SV) := Module.nontrivial_of_finrank_pos hinf_pos
  obtain ⟨⟨w, hwU, hwV⟩, hw_ne⟩ := exists_ne (0 : ↥(SU ⊓ SV))
  have hw_norm_pos : 0 < dotProduct w.ofLp w.ofLp := by
    have hne : w ≠ 0 := fun h => hw_ne (Subtype.ext h)
    have hn : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    rw [EuclideanSpace.norm_sq_eq] at hn
    simp only [Real.norm_eq_abs, sq_abs] at hn
    simpa only [sq, dotProduct] using hn
  have hdotU : ∀ i : Fin N, i.val < k.val → dotProduct w.ofLp (u i) = 0 := by
    intro i hi
    have horth : ∀ x ∈ SU, inner ℝ x (uE i) = 0 := by
      intro x hx; induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, hj, rfl⟩ := hy
        have : inner ℝ (uE j) (uE i) = dotProduct (u j) (u i) := by
          simp [uE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
        rw [this, hu, ite_eq_right (fun h => by
          have hj' : k.val ≤ j.val := hj; have := congrArg Fin.val h; omega)]
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
    have := horth w hwU
    simpa [uE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using this
  have hdotV : ∀ j : Fin N, k.val < j.val → dotProduct w.ofLp (v j) = 0 := by
    intro j hj
    have horth : ∀ x ∈ SV, inner ℝ x (vE j) = 0 := by
      intro x hx; induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, hi, rfl⟩ := hy
        have : inner ℝ (vE i) (vE j) = dotProduct (v i) (v j) := by
          simp [vE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
        rw [this, hv, ite_eq_right (fun h => by
          have hi' : i.val ≤ k.val := hi; have := congrArg Fin.val h; omega)]
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
    have := horth w hwV
    simpa [vE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using this
  let bu : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hu_on (by
      have hd : Module.finrank ℝ (Submodule.span ℝ (Set.range uE)) = Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
        rw [finrank_span_eq_card hu_on.linearIndependent, Fintype.card_fin, finrank_euclideanSpace, Fintype.card_fin]
      rw [Submodule.eq_top_of_finrank_eq hd, Submodule.top_orthogonal_eq_bot])
  let bv : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hv_on (by
      have hd : Module.finrank ℝ (Submodule.span ℝ (Set.range vE)) = Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
        rw [finrank_span_eq_card hv_on.linearIndependent, Fintype.card_fin, finrank_euclideanSpace, Fintype.card_fin]
      rw [Submodule.eq_top_of_finrank_eq hd, Submodule.top_orthogonal_eq_bot])
  have hpU : ∑ i : Fin N, (dotProduct w.ofLp (u i)) ^ 2 = dotProduct w.ofLp w.ofLp := by
    have h := bu.sum_sq_inner_right w
    rw [EuclideanSpace.norm_sq_eq] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    simpa only [bu, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk, uE,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      sq, dotProduct, mul_comm] using h
  have hpV : ∑ j : Fin N, (dotProduct w.ofLp (v j)) ^ 2 = dotProduct w.ofLp w.ofLp := by
    have h := bv.sum_sq_inner_right w
    rw [EuclideanSpace.norm_sq_eq] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    simpa only [bv, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk, vE,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      sq, dotProduct, mul_comm] using h
  have hlo : a k * dotProduct w.ofLp w.ofLp ≤ ∑ i : Fin N, a i * (dotProduct w.ofLp (u i)) ^ 2 := by
    rw [← hpU, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i.val < k.val
    · rw [hdotU i hi, zero_pow (by norm_num), mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (ha (show k ≤ i by exact Fin.mk_le_mk.mpr (by omega))) (sq_nonneg _)
  have hhi : ∑ j : Fin N, b j * (dotProduct w.ofLp (v j)) ^ 2 ≤ b k * dotProduct w.ofLp w.ofLp := by
    rw [← hpV, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : k.val < j.val
    · rw [hdotV j hj, zero_pow (by norm_num), mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hb (show j ≤ k by exact Fin.mk_le_mk.mpr (by omega))) (sq_nonneg _)
  exact le_of_mul_le_mul_right ((hlo.trans (hle w.ofLp)).trans hhi) hw_norm_pos

/-- Symmetric Schur test: `∑_x (∑_y K x y f y)^2 ≤ d^2 ∑_x f x^2`. -/
lemma schur_l2_le {B : Type*} [Fintype B] (K : B → B → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hrow : ∀ x, ∑ y, |K x y| ≤ d) (hcol : ∀ y, ∑ x, |K x y| ≤ d) (f : B → ℝ) :
    ∑ x : B, (∑ y : B, K x y * f y) ^ 2 ≤ d ^ 2 * ∑ y : B, f y ^ 2 := by
  have hpt : ∀ x : B, (∑ y : B, K x y * f y) ^ 2 ≤ d * ∑ y : B, |K x y| * f y ^ 2 := by
    intro x
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun y : B => Real.sqrt |K x y|) (fun y : B => Real.sqrt |K x y| * f y)
    have hl : |∑ y : B, K x y * f y| ≤ ∑ y : B, |K x y| * |f y| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _)
    have hsq : (∑ y : B, K x y * f y) ^ 2 ≤ (∑ y : B, |K x y| * |f y|) ^ 2 := by
      rw [← sq_abs (∑ y, K x y * f y)]
      exact pow_le_pow_left₀ (abs_nonneg _) hl 2
    have h1 : ∀ y : B, Real.sqrt |K x y| * (Real.sqrt |K x y| * |f y|) = |K x y| * |f y| := fun y => by
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have cs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun y : B => Real.sqrt |K x y|) (fun y : B => Real.sqrt |K x y| * |f y|)
    simp_rw [h1, Real.sq_sqrt (abs_nonneg _), mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs] at cs2
    exact hsq.trans (cs2.trans (mul_le_mul_of_nonneg_right (hrow x)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))))
  calc _ ≤ d * ∑ x : B, ∑ y : B, |K x y| * f y ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ => hpt x
    _ = d * ∑ y : B, (∑ x : B, |K x y|) * f y ^ 2 := by
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
    _ ≤ d * ∑ y : B, d * f y ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (hcol y) (sq_nonneg _)) hd
    _ = d ^ 2 * ∑ y : B, f y ^ 2 := by rw [← Finset.mul_sum]; ring

/-- Operator `L²` bound on `kernelLap K`: `‖kernelLap K f‖₂ ≤ 2 d ‖f‖₂`. -/
lemma kernelLap_l2_le {B : Type*} [Fintype B] [DecidableEq B] (K : B → B → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hk : ∀ x y, 0 ≤ K x y) (hsym : ∀ x y, K x y = K y x) (hrow : ∀ x, ∑ y, K x y ≤ d) (f : B → ℝ) :
    ∑ x : B, (∑ y : B, kernelLap K x y * f y) ^ 2 ≤ (2 * d) ^ 2 * ∑ x : B, f x ^ 2 := by
  have h1 : ∀ x : B, (∑ y : B, kernelLap K x y * f y) ^ 2 ≤
      2 * (d ^ 2 * f x ^ 2) + 2 * (∑ y : B, K x y * f y) ^ 2 := fun x => by
    have he : ∑ y : B, kernelLap K x y * f y = (∑ y : B, K x y) * f x - ∑ y : B, K x y * f y := by
      rw [kernelLap_act]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [he]
    have hd_sq : ((∑ y : B, K x y) * f x) ^ 2 ≤ d ^ 2 * f x ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hk _ _) (hrow x) 2) (sq_nonneg _)
    nlinarith [sq_nonneg ((∑ y : B, K x y) * f x + ∑ y : B, K x y * f y)]
  have hsch := schur_l2_le K d hd
    (fun x => by simpa only [abs_of_nonneg (hk x _)] using hrow x)
    (fun y => by simpa only [hsym _ y, abs_of_nonneg (hk y _)] using hrow y) f
  calc _ ≤ ∑ x, (2 * (d ^ 2 * f x ^ 2) + 2 * (∑ y, K x y * f y) ^ 2) :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = 2 * (d ^ 2 * ∑ x, f x ^ 2) + 2 * ∑ x, (∑ y, K x y * f y) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (d ^ 2 * ∑ x, f x ^ 2) + 2 * (d ^ 2 * ∑ x, f x ^ 2) := by linarith only [hsch]
    _ = (2 * d) ^ 2 * ∑ x, f x ^ 2 := by ring

end WeylAndSchur

section ElementarySeries

/-- `1 - cos θ ≥ 2 (θ / π)^2` for `0 ≤ θ ≤ π`. -/
lemma one_sub_cos_ge_sq_div_pi {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    2 * (θ / Real.pi) ^ 2 ≤ 1 - Real.cos θ := by
  have h1 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin := Real.mul_le_sin (show 0 ≤ θ / 2 by linarith) (show θ / 2 ≤ Real.pi / 2 by linarith)
  rw [show 2 / Real.pi * (θ / 2) = θ / Real.pi by field_simp] at hsin
  rw [h1]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsin 2) (by norm_num)

/-- `log(1 + x) ≤ 2 √x` for `0 ≤ x`. -/
lemma log_one_add_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ 2 * Real.sqrt x := by
  have h1 : 1 + x ≤ (1 + Real.sqrt x) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hx]; nlinarith [Real.sqrt_nonneg x]
  have h2 := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h2; push_cast at h2
  have h3 := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.sqrt x by linarith [Real.sqrt_nonneg x])
  linarith only [h2, h3]

/-- `-log(1 - exp(-u)) ≤ 2 / √u` for `0 < u`. -/
lemma neg_log_one_sub_exp_le_inv_sqrt {u : ℝ} (hu : 0 < u) :
    -Real.log (1 - Real.exp (-u)) ≤ 2 / Real.sqrt u := by
  have h := (bose_log_le hu).trans (log_one_add_le_two_sqrt (inv_nonneg.mpr hu.le))
  rw [Real.sqrt_inv, ← div_eq_mul_inv] at h; exact h

/-- Telescoping tail bound `∑_{r=1}^S 1/r^2 ≤ 2`. -/
lemma sum_inv_sq_le_two (S : ℕ) :
    ∑ r ∈ Finset.Icc 1 S, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 2 := by
  induction S with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => norm_num
    | succ m =>
      have htel : ∀ k : ℕ, ∑ r ∈ Finset.Icc 2 (k + 1), (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 - 1 / ((k + 1 : ℕ) : ℝ) := by
        intro k; induction k with
        | zero => simp
        | succ k' ihk =>
          rw [show Finset.Icc 2 (k' + 2) = insert (k' + 2) (Finset.Icc 2 (k' + 1)) by
            ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp)]
          have hstep : (1 : ℝ) / ((k' + 2 : ℕ) : ℝ) ^ 2 ≤
              1 / ((k' + 1 : ℕ) : ℝ) - 1 / ((k' + 2 : ℕ) : ℝ) := by
            have h1 : (0 : ℝ) < (k' + 1 : ℕ) := by positivity
            have h2 : (0 : ℝ) < (k' + 2 : ℕ) := by positivity
            rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos h1 h2)]
            push_cast; nlinarith
          linarith only [ihk, hstep]
      have hsplit : Finset.Icc 1 (m + 2) = insert 1 (Finset.Icc 2 (m + 2)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have ht := htel (m + 1)
      have hnn : (0 : ℝ) ≤ 1 / ((m + 2 : ℕ) : ℝ) := by positivity
      have ht' : ∑ r ∈ Finset.Icc 2 (m + 2), (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 - 1 / ((m + 2 : ℕ) : ℝ) := ht
      have h1_eq : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
      rw [h1_eq]; linarith only [ht', hnn]

/-- Count of `k : Fin 3 → ℕ` with `max_i k_i = r` is at most `12 r^2` for `r ≥ 1`. -/
lemma card_max_coord_eq_le {r : ℕ} (hr : 1 ≤ r) :
    ((Finset.univ.filter fun k : Fin 3 → Fin (r + 1) => ∃ i : Fin 3, (k i).val = r).card : ℝ) ≤
      12 * (r : ℝ) ^ 2 := by
  have hsub : (Finset.univ.filter fun k : Fin 3 → Fin (r + 1) => ∃ i : Fin 3, (k i).val = r) ⊆
      Finset.univ.biUnion fun i : Fin 3 => Finset.univ.filter fun k : Fin 3 → Fin (r + 1) => (k i).val = r := by
    intro k hk; obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hk).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hface : ∀ i : Fin 3, (Finset.univ.filter fun k : Fin 3 → Fin (r + 1) => (k i).val = r).card ≤ (r + 1) ^ 2 := by
    intro i
    let f : ↥(Finset.univ.filter fun k : Fin 3 → Fin (r + 1) => (k i).val = r) → Fin (r + 1) × Fin (r + 1) :=
      fun ⟨k, _⟩ => match i with
        | 0 => (k 1, k 2)
        | 1 => (k 0, k 2)
        | 2 => (k 0, k 1)
    have hinj : Function.Injective f := by
      rintro ⟨k1, h1⟩ ⟨k2, h2⟩ he
      have hc1 := (Finset.mem_filter.mp h1).2
      have hc2 := (Finset.mem_filter.mp h2).2
      apply Subtype.ext; funext j
      fin_cases i <;> fin_cases j
      · exact Fin.ext (hc1.trans hc2.symm)
      · exact congrArg Prod.fst he
      · exact congrArg Prod.snd he
      · exact congrArg Prod.fst he
      · exact Fin.ext (hc1.trans hc2.symm)
      · exact congrArg Prod.snd he
      · exact congrArg Prod.fst he
      · exact congrArg Prod.snd he
      · exact Fin.ext (hc1.trans hc2.symm)
    have hle := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at hle
    simpa [sq] using hle
  have hnat : (Finset.univ.filter fun k : Fin 3 → Fin (r + 1) => ∃ i : Fin 3, (k i).val = r).card ≤ 12 * r ^ 2 := by
    calc _ ≤ (Finset.univ.biUnion fun i : Fin 3 => Finset.univ.filter fun k : Fin 3 → Fin (r + 1) => (k i).val = r).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i : Fin 3, (Finset.univ.filter fun k : Fin 3 → Fin (r + 1) => (k i).val = r).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin 3, (r + 1) ^ 2 := Finset.sum_le_sum fun i _ => hface i
      _ = 3 * (r + 1) ^ 2 := by simp
      _ ≤ 12 * r ^ 2 := by nlinarith
  exact_mod_cast hnat

end ElementarySeries

section Box1PBounds

/-- 1-particle matrix `kernelLap K` on `Rect L`. -/
noncomputable def lapMat (L : Fin 3 → ℕ) (K : Rect L → Rect L → ℝ) : Matrix (Rect L) (Rect L) ℝ :=
  Matrix.of (kernelLap K)

lemma kernelLap_symBoardKernel (L : Fin 3 → ℕ) (x y : Rect L) :
    kernelLap (symBoardKernel (rectBox L)) x y = rectLap false L x y := by
  by_cases hxy : x = y
  · subst hxy
    have hw : wall (rectLap false L) x = 0 := by rw [rectLap_wall]; simp
    have hsum : ∑ b : Rect L, rectLap false L x b = 0 := hw
    have hsumK : ∑ b : Rect L, kernelLap (symBoardKernel (rectBox L)) x b = 0 := by
      have h : ∑ y : X (rectBox L), kernelLap (symBoardKernel (rectBox L)) x y = 0 := by
        simpa only [mul_one, sub_self, mul_zero, Finset.sum_const_zero] using
          kernelLap_act (symBoardKernel (rectBox L)) (fun _ => 1) x
      exact h
    have heq_off : ∀ b : Rect L, b ≠ x →
        kernelLap (symBoardKernel (rectBox L)) x b = rectLap false L x b := fun b hbx => by
      have h : kernelLap (symBoardKernel (rectBox L)) x b = -symBoardKernel (rectBox L) x b := by
        unfold kernelLap; change (if x = b then _ else 0) - _ = _; rw [ite_eq_right (Ne.symm hbx), zero_sub]
      rw [h, symBoardKernel_rectBox_eq_neg_rectLap L x b (Ne.symm hbx)]; ring
    have h1 : kernelLap (symBoardKernel (rectBox L)) x x +
        ∑ b ∈ Finset.univ.erase x, kernelLap (symBoardKernel (rectBox L)) x b = 0 :=
      (Finset.add_sum_erase Finset.univ (fun b => kernelLap (symBoardKernel (rectBox L)) x b) (Finset.mem_univ x)).trans hsumK
    have h2 : rectLap false L x x +
        ∑ b ∈ Finset.univ.erase x, rectLap false L x b = 0 :=
      (Finset.add_sum_erase Finset.univ (fun b => rectLap false L x b) (Finset.mem_univ x)).trans hsum
    have heq_s : ∑ b ∈ Finset.univ.erase x, kernelLap (symBoardKernel (rectBox L)) x b =
        ∑ b ∈ Finset.univ.erase x, rectLap false L x b :=
      Finset.sum_congr rfl fun b hb => heq_off b (Finset.mem_erase.mp hb).1
    linarith only [h1, h2, heq_s]
  · have h : kernelLap (symBoardKernel (rectBox L)) x y = -symBoardKernel (rectBox L) x y := by
      unfold kernelLap; change (if x = y then _ else 0) - _ = _; rw [ite_eq_right hxy, zero_sub]
    rw [h, symBoardKernel_rectBox_eq_neg_rectLap L x y hxy]; ring

/-- Discrete 1D energy identity: `∑_i ∑_{x, x+e_i ∈ B} (g(x+e_i) - g(x))^2 = 2 ⟨g, H_{B,1} g⟩`. -/
lemma rectLap_grad_sq_eq (L : Fin 3 → ℕ) (g : Rect L → ℝ) :
    ∑ i : Fin 3, ∑ x : Rect L,
      (if h : (x i).val + 1 < L i then
        (g (Function.update x i ⟨(x i).val + 1, h⟩) - g x) ^ 2 else 0) =
    2 * ∑ x : Rect L, g x * (∑ y : Rect L, rectLap false L x y * g y) := by
  have h1 : ∑ x : Rect L, g x * (∑ y : Rect L, rectLap false L x y * g y) =
      (1 / 2 : ℝ) * ∑ x : Rect L, ∑ y : Rect L, symBoardKernel (rectBox L) x y * (g x - g y) ^ 2 := by
    have hk_eq : ∀ x : Rect L, ∑ y : Rect L, rectLap false L x y * g y =
        ∑ y : Rect L, symBoardKernel (rectBox L) x y * (g x - g y) := fun x => by
      simp_rw [← kernelLap_symBoardKernel]
      exact kernelLap_act (symBoardKernel (rectBox L)) g x
    simp_rw [hk_eq, Finset.mul_sum]
    have hsym : ∀ a b, symBoardKernel (rectBox L) a b = symBoardKernel (rectBox L) b a :=
      fun a b => by unfold symBoardKernel; ring
    have hsw : ∑ x : Rect L, ∑ y : Rect L, symBoardKernel (rectBox L) x y * (g y * (g y - g x)) =
        ∑ x : Rect L, ∑ y : Rect L, symBoardKernel (rectBox L) x y * (g x * (g x - g y)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hsym y x]
    have h2 : ∑ x : Rect L, ∑ y : Rect L, symBoardKernel (rectBox L) x y * (g x - g y) ^ 2 =
        ∑ x : Rect L, ∑ y : Rect L, symBoardKernel (rectBox L) x y * (g x * (g x - g y)) +
        ∑ x : Rect L, ∑ y : Rect L, symBoardKernel (rectBox L) x y * (g y * (g y - g x)) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have hmul : (1 / 2 : ℝ) * ∑ x : Rect L, ∑ y : Rect L, symBoardKernel (rectBox L) x y * (g x - g y) ^ 2 =
        ∑ x : Rect L, ∑ y : Rect L, symBoardKernel (rectBox L) x y * (g x * (g x - g y)) := by
      linarith only [h2, hsw]
    have heq : ∑ x : Rect L, ∑ y : Rect L, g x * (symBoardKernel (rectBox L) x y * (g x - g y)) =
        ∑ x : Rect L, ∑ y : Rect L, symBoardKernel (rectBox L) x y * (g x * (g x - g y)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    calc ∑ x : Rect L, ∑ y : Rect L, g x * (symBoardKernel (rectBox L) x y * (g x - g y))
        = (1 / 2 : ℝ) * ∑ x : Rect L, ∑ y : Rect L, symBoardKernel (rectBox L) x y * (g x - g y) ^ 2 :=
            heq.trans hmul.symm
      _ = ∑ x : Rect L, ∑ y : Rect L, 1 / 2 * (symBoardKernel (rectBox L) x y * (g x - g y) ^ 2) := by
            simp_rw [Finset.mul_sum]
  rw [h1]
  have h2 : ∑ x : Rect L, ∑ y : Rect L, symBoardKernel (rectBox L) x y * (g x - g y) ^ 2 =
      ∑ i : Fin 3, ∑ x : Rect L,
        (if h : (x i).val + 1 < L i then
          (g (Function.update x i ⟨(x i).val + 1, h⟩) - g x) ^ 2 else 0) := by
    have hbd : ∀ x y : Rect L, symBoardKernel (rectBox L) x y * (g x - g y) ^ 2 =
        (boardKernel (rectBox L) x y * (g x - g y) ^ 2 +
         boardKernel (rectBox L) y x * (g x - g y) ^ 2) / 2 := fun x y => by
      unfold symBoardKernel; ring
    simp_rw [hbd, add_div, Finset.sum_add_distrib]
    have hsw : ∑ x : Rect L, ∑ y : Rect L, boardKernel (rectBox L) y x * (g x - g y) ^ 2 / 2 =
        ∑ x : Rect L, ∑ y : Rect L, boardKernel (rectBox L) x y * (g x - g y) ^ 2 / 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hsw, ← Finset.sum_add_distrib]
    have he : ∑ x : Rect L, (∑ y : Rect L, boardKernel (rectBox L) x y * (g x - g y) ^ 2 / 2 +
          ∑ y : Rect L, boardKernel (rectBox L) x y * (g x - g y) ^ 2 / 2) =
        ∑ x : Rect L, ∑ y : Rect L, boardKernel (rectBox L) x y * (g x - g y) ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he]
    unfold boardKernel
    simp_rw [Finset.sum_mul]
    have hsw2 : ∀ x : X (rectBox L), ∑ y : X (rectBox L), ∑ i : Fin 3,
          (if tip (l := rectBox L) (x, i) = y then (1 : ℝ) else 0) * (g x - g y) ^ 2 =
        ∑ i : Fin 3, (g x - g (tip (l := rectBox L) (x, i))) ^ 2 := fun x => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (tip (l := rectBox L) (x, i))]
      · rw [ite_eq_left rfl, one_mul]
      · intro y _ hne; rw [ite_eq_right (Ne.symm hne), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsw_all : ∑ x : X (rectBox L), ∑ y : X (rectBox L), ∑ i : Fin 3,
          (if tip (l := rectBox L) (x, i) = y then (1 : ℝ) else 0) * (g x - g y) ^ 2 =
        ∑ i : Fin 3, ∑ x : X (rectBox L), (g x - g (tip (l := rectBox L) (x, i))) ^ 2 := by
      rw [Finset.sum_congr rfl fun x _ => hsw2 x, Finset.sum_comm]
    refine hsw_all.trans ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    change (g x - g (Function.update x i (nextSite (x i)))) ^ 2 = _
    by_cases hlt : (x i).val + 1 < L i
    · rw [dite_eq_left hlt]
      have hns : nextSite (x i) = ⟨(x i).val + 1, hlt⟩ := by unfold nextSite; rw [dite_eq_left hlt]
      rw [hns]; ring
    · rw [dite_eq_right hlt]
      have hns : nextSite (x i) = x i := by unfold nextSite; rw [dite_eq_right hlt]
      have he : g (Function.update x i (nextSite (x i))) = g x :=
        congrArg g (by rw [hns]; exact Function.update_eq_self i x)
      rw [he, sub_self, zero_pow (by norm_num)]
  linarith only [h2]

/-- `L¹` shift bound on `vTorusKernel` (extracted for fast compiling). -/
private lemma vTorusKernel_shift_l1_le {l l0 n : ℕ} (hl0 : 1 ≤ l0) (hl0R : 2 * l0 < l + 3) (hn : 1 ≤ n)
    (i : Fin 3) (y : Torus l) :
    ∑ u : Torus l, |vTorusKernel l l0 n (u + unitVec l i) y - vTorusKernel l l0 n u y| ≤
      6 / (stepVar n * (l0 : ℝ)) := by
  have hs_pos : 0 < stepVar n := lt_of_lt_of_le (by positivity) (stepVar_bounds hn).1
  have hpt : ∀ u : Torus l,
      |vTorusKernel l l0 n (u + unitVec l i) y - vTorusKernel l l0 n u y| ≤
      (stepVar n)⁻¹ * ∑ r : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
        |muKernel l l0 (u - y - z • unitVec l r + unitVec l i) -
          muKernel l l0 (u - y - z • unitVec l r)| := fun u => by
    rw [vTorusKernel_symm hn (u + unitVec l i), vTorusKernel_symm hn u]
    unfold vTorusKernel; rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (stepProb_nonneg n z)]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (stepProb_nonneg n z)
    congr 2; abel
  have h1 : ∑ u : Torus l, |vTorusKernel l l0 n (u + unitVec l i) y - vTorusKernel l l0 n u y| ≤
      (stepVar n)⁻¹ * ∑ u : Torus l, ∑ r : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
        |muKernel l l0 (u - y - z • unitVec l r + unitVec l i) -
          muKernel l l0 (u - y - z • unitVec l r)| := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun u _ => hpt u
  have h2 : ∑ u : Torus l, ∑ r : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
        |muKernel l l0 (u - y - z • unitVec l r + unitVec l i) -
          muKernel l l0 (u - y - z • unitVec l r)| =
      ∑ r : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
        ∑ w : Torus l, |muKernel l l0 (w - unitVec l i) - muKernel l l0 w| := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.mul_sum]
    refine congrArg (stepProb n z * ·) ?_
    let c0 : Torus l := unitVec l i - y - z • unitVec l r
    have hsum_eq : ∑ u : Torus l, |muKernel l l0 (u - y - z • unitVec l r + unitVec l i) -
          muKernel l l0 (u - y - z • unitVec l r)| =
        ∑ u : Torus l, |muKernel l l0 ((u + c0) - unitVec l i) - muKernel l l0 (u + c0)| := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have ha : u - y - z • unitVec l r + unitVec l i = u + c0 := by
        funext j; change u j - y j - (z • unitVec l r) j + unitVec l i j = u j + (unitVec l i j - y j - (z • unitVec l r) j); ring
      have hb : u - y - z • unitVec l r = u + c0 - unitVec l i := by
        funext j; change u j - y j - (z • unitVec l r) j = u j + (unitVec l i j - y j - (z • unitVec l r) j) - unitVec l i j; ring
      rw [ha, hb, abs_sub_comm]
    rw [hsum_eq]
    exact Finset.sum_bij (fun u _ => u + c0) (fun _ _ => Finset.mem_univ _)
      (fun u1 _ u2 _ h => add_right_cancel h)
      (fun w _ => ⟨w - c0, Finset.mem_univ _, sub_add_cancel w c0⟩)
      (fun _ _ => rfl)
  rw [h2] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (muKernel_shift_l1_le hl0 hl0R i) (stepProb_nonneg n z)) (by positivity)).trans_eq ?_)
  rw [← Finset.sum_mul, stepProb_sum_one hn, one_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; ring

/-- Extracted spectral-Sobolev `L² → L^∞ + Lipschitz` step from `eigen_linf_and_lip`. -/
private lemma eigen_l2_to_linf_lip (L : Fin 3 → ℕ) (hL_pos : ∀ i, 1 ≤ L i)
    {β' F C2 : ℝ} (hβ' : 0 < β') (hF : 0 < F) (hC2_nn : 0 ≤ C2)
    (hLF : ∀ i, (L i : ℝ) ≤ 2 * F * Real.sqrt β')
    (φ c : Rect L → ℝ)
    (hφ_exp : ∀ x : Rect L, φ x = ∑ m : Rect L, c m * nBoxMode L m x)
    (hH3_bd : ∑ m : Rect L, c m ^ 2 * (1 + (β' * nBoxEig L m) ^ 3) ≤ C2) :
    let cF : ℝ := 1 / (2 * F ^ 2)
    let Cinf : ℝ := Real.sqrt C2 * Real.sqrt (1 + 48 / cF ^ 3)
    let Clip : ℝ := Real.pi * Real.sqrt C2 * Real.sqrt (24 / cF ^ 3)
    (∀ x : Rect L, |φ x| ≤ Cinf * Real.sqrt (8 / (Fintype.card (Rect L) : ℝ))) ∧
    (∀ x y : Rect L, (∃ i : Fin 3, Function.update x i (y i) = y ∧ ((x i).val + 1 = (y i).val ∨ (y i).val + 1 = (x i).val)) →
      |φ x - φ y| ≤ Clip / (Finset.inf' Finset.univ Finset.univ_nonempty (fun i => (L i : ℝ))) *
        Real.sqrt (8 / (Fintype.card (Rect L) : ℝ))) := by
  intro cF Cinf Clip
  set vol : ℝ := (Fintype.card (Rect L) : ℝ)
  have hcF_pos : 0 < cF := by dsimp [cF]; positivity
  have hcF3_pos : 0 < cF ^ 3 := pow_pos hcF_pos 3
  have : Nonempty (Rect L) := ⟨fun i => ⟨0, hL_pos i⟩⟩
  let maxC : Rect L → ℕ := fun m => Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 => (m i).val
  have heig_lb : ∀ m : Rect L, cF * (maxC m : ℝ) ^ 2 ≤ β' * nBoxEig L m := fun m => by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin 3 => (m j).val)
    have hrm : (maxC m : ℝ) = ((m i).val : ℝ) := by exact_mod_cast hi
    have hLi_pos : (0 : ℝ) < L i := by exact_mod_cast hL_pos i
    have hcos : 2 * (((m i).val : ℝ) / (L i : ℝ)) ^ 2 ≤ nEig (L i) (m i) := by
      have h1 := one_sub_cos_ge_sq_div_pi
        (show 0 ≤ nAngle (L i) (m i) by unfold nAngle; positivity)
        (show nAngle (L i) (m i) ≤ Real.pi by
          unfold nAngle
          have hlt : ((m i).val : ℝ) ≤ (L i : ℝ) := by exact_mod_cast (m i).isLt.le
          exact (div_le_iff₀ hLi_pos).mpr (by nlinarith [Real.pi_pos]))
      have ha : nAngle (L i) (m i) / Real.pi = ((m i).val : ℝ) / (L i : ℝ) := by
        unfold nAngle; field_simp
      rw [ha] at h1; exact h1
    have hsum_ge : nEig (L i) (m i) ≤ nBoxEig L m :=
      Finset.single_le_sum (fun j _ => nEig_nonneg (L j) (m j)) (Finset.mem_univ i)
    have hLi_sq : (L i : ℝ) ^ 2 ≤ 4 * F ^ 2 * β' := by
      have h1 := pow_le_pow_left₀ hLi_pos.le (hLF i) 2
      rwa [mul_pow, mul_pow, Real.sq_sqrt hβ'.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
    have hdiv : cF * ((m i).val : ℝ) ^ 2 ≤ β' * (2 * (((m i).val : ℝ) / (L i : ℝ)) ^ 2) := by
      dsimp [cF]; rw [div_pow, show β' * (2 * (((m i).val : ℝ) ^ 2 / (L i : ℝ) ^ 2)) =
          2 * β' * ((m i).val : ℝ) ^ 2 / (L i : ℝ) ^ 2 by ring,
        le_div_iff₀ (sq_pos_of_pos hLi_pos)]
      have h1 := mul_le_mul_of_nonneg_left hLi_sq (show 0 ≤ ((m i).val : ℝ) ^ 2 / (2 * F ^ 2) by positivity)
      have h2 : ((m i).val : ℝ) ^ 2 / (2 * F ^ 2) * (4 * F ^ 2 * β') = 2 * β' * ((m i).val : ℝ) ^ 2 := by
        field_simp; ring
      rw [h2] at h1
      have heq_l : 1 / (2 * F ^ 2) * ((m i).val : ℝ) ^ 2 * (L i : ℝ) ^ 2 =
          ((m i).val : ℝ) ^ 2 / (2 * F ^ 2) * (L i : ℝ) ^ 2 := by ring
      rw [heq_l]; exact h1
    rw [hrm]
    exact hdiv.trans (mul_le_mul_of_nonneg_left (hcos.trans hsum_ge) hβ'.le)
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
      rintro ⟨m1, _⟩ ⟨m2, _⟩ he
      apply Subtype.ext; funext i
      exact Fin.ext (congrArg (fun p => (p.1 i).val) he)
    have hle : ((Finset.univ.filter fun m : Rect L => maxC m = r).card : ℝ) ≤
        ((Finset.univ.filter fun k : Fin 3 → Fin (r + 1) => ∃ i : Fin 3, (k i).val = r).card : ℝ) := by
      have hcard := Fintype.card_le_of_injective f hinj
      rw [Fintype.card_coe, Fintype.card_coe] at hcard
      exact_mod_cast hcard
    exact hle.trans (card_max_coord_eq_le hr)
  set Smax : ℕ := Finset.univ.sup' Finset.univ_nonempty maxC
  have hlayer_sum : ∀ (w : ℕ → ℝ), (∀ r, 0 ≤ w r) →
      ∑ m : Rect L, (if maxC m = 0 then (0 : ℝ) else w (maxC m) / (1 + (β' * nBoxEig L m) ^ 3)) ≤
      (12 / cF ^ 3) * ∑ r ∈ Finset.Icc 1 Smax, w r / (r : ℝ) ^ 4 := fun w hw => by
    have hpart : ∑ m : Rect L, (if maxC m = 0 then (0 : ℝ) else w (maxC m) / (1 + (β' * nBoxEig L m) ^ 3)) =
        ∑ r ∈ Finset.Icc 1 Smax, ∑ m ∈ Finset.univ.filter (fun m : Rect L => maxC m = r),
          w r / (1 + (β' * nBoxEig L m) ^ 3) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := insert 0 (Finset.Icc 1 Smax))
        (g := maxC) (fun m _ => by
          by_cases h0 : maxC m = 0
          · exact Finset.mem_insert.mpr (Or.inl h0)
          · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0,
              Finset.le_sup' maxC (Finset.mem_univ m)⟩))]
      rw [Finset.sum_insert (by simp)]
      have hz : ∑ m ∈ Finset.univ.filter (fun m : Rect L => maxC m = 0),
          (if maxC m = 0 then (0 : ℝ) else w (maxC m) / (1 + (β' * nBoxEig L m) ^ 3)) = 0 :=
        Finset.sum_eq_zero fun m hm => by simp [(Finset.mem_filter.mp hm).2]
      rw [hz, zero_add]
      refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun m hm => ?_
      have hmr : maxC m = r := (Finset.mem_filter.mp hm).2
      have hne : r ≠ 0 := by rw [Finset.mem_Icc] at hr; omega
      simp [hmr, hne]
    rw [hpart, Finset.mul_sum]; refine Finset.sum_le_sum fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrp : (0 : ℝ) < r := by exact_mod_cast hr1
    calc ∑ m ∈ Finset.univ.filter (fun m : Rect L => maxC m = r), w r / (1 + (β' * nBoxEig L m) ^ 3)
        ≤ ∑ _m ∈ Finset.univ.filter (fun m : Rect L => maxC m = r), w r / (cF ^ 3 * (r : ℝ) ^ 6) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmr : maxC m = r := (Finset.mem_filter.mp hm).2
          have hlb := heig_lb m; rw [hmr] at hlb
          have hcube : cF ^ 3 * (r : ℝ) ^ 6 ≤ 1 + (β' * nBoxEig L m) ^ 3 := by
            have hc3 := pow_le_pow_left₀ (by positivity) hlb 3
            rw [mul_pow, ← pow_mul, show 2 * 3 = 6 by norm_num] at hc3; linarith only [hc3]
          exact div_le_div_of_nonneg_left (hw r) (by positivity) hcube
      _ = ((Finset.univ.filter fun m : Rect L => maxC m = r).card : ℝ) * (w r / (cF ^ 3 * (r : ℝ) ^ 6)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (12 * (r : ℝ) ^ 2) * (w r / (cF ^ 3 * (r : ℝ) ^ 6)) :=
          mul_le_mul_of_nonneg_right (hlayer_card r hr1) (by have := hw r; positivity)
      _ = (12 / cF ^ 3) * (w r / (r : ℝ) ^ 4) := by field_simp
  have hwt_pos : ∀ m : Rect L, 0 < 1 + (β' * nBoxEig L m) ^ 3 := fun m => by
    have : 0 ≤ β' * nBoxEig L m := mul_nonneg hβ'.le (nBoxEig_nonneg L m); positivity
  constructor
  · intro x
    have hsum_inv : ∑ m : Rect L, (1 + (β' * nBoxEig L m) ^ 3)⁻¹ ≤ 1 + 48 / cF ^ 3 := by
      have h0_card : (Finset.univ.filter fun m : Rect L => maxC m = 0).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun m1 h1 m2 h2 => ?_
        have hm1 : maxC m1 = 0 := (Finset.mem_filter.mp h1).2
        have hm2 : maxC m2 = 0 := (Finset.mem_filter.mp h2).2
        funext i
        have v1 : (m1 i).val = 0 := Nat.eq_zero_of_le_zero ((Finset.le_sup' (fun j : Fin 3 => (m1 j).val) (Finset.mem_univ i)).trans_eq hm1)
        have v2 : (m2 i).val = 0 := Nat.eq_zero_of_le_zero ((Finset.le_sup' (fun j : Fin 3 => (m2 j).val) (Finset.mem_univ i)).trans_eq hm2)
        exact Fin.ext (v1.trans v2.symm)
      have hsplit : ∑ m : Rect L, (1 + (β' * nBoxEig L m) ^ 3)⁻¹ =
          ∑ m : Rect L, (if maxC m = 0 then (1 + (β' * nBoxEig L m) ^ 3)⁻¹ else 0) +
          ∑ m : Rect L, (if maxC m = 0 then (0 : ℝ) else (1 : ℝ) / (1 + (β' * nBoxEig L m) ^ 3)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ => ?_
        by_cases h0 : maxC m = 0 <;> simp [h0]
      rw [hsplit]
      have hzero : ∑ m : Rect L, (if maxC m = 0 then (1 + (β' * nBoxEig L m) ^ 3)⁻¹ else 0) ≤ 1 := by
        rw [← Finset.sum_filter]
        calc _ ≤ ∑ _m ∈ Finset.univ.filter (fun m : Rect L => maxC m = 0), (1 : ℝ) :=
              Finset.sum_le_sum fun m _ => inv_le_one_of_one_le₀ (by
                have hnn : 0 ≤ β' * nBoxEig L m := mul_nonneg hβ'.le (nBoxEig_nonneg L m)
                linarith only [pow_nonneg hnn 3])
          _ = ((Finset.univ.filter fun m : Rect L => maxC m = 0).card : ℝ) := by simp
          _ ≤ 1 := by exact_mod_cast h0_card
      have hsum_r4 : ∑ r ∈ Finset.Icc 1 Smax, (1 : ℝ) / (r : ℝ) ^ 4 ≤ 2 := by
        refine (Finset.sum_le_sum fun r hr => ?_).trans (sum_inv_sq_le_two Smax)
        have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Icc.mp hr).1
        have hsq : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hr1]
        have hr4 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 4 := by
          have := mul_le_mul_of_nonneg_left hsq (sq_nonneg (r : ℝ))
          linarith only [this, show (r : ℝ) ^ 2 * (r : ℝ) ^ 2 = (r : ℝ) ^ 4 by ring]
        exact div_le_div_of_nonneg_left zero_le_one (by linarith only [hsq]) hr4
      have hnz : ∑ m : Rect L, (if maxC m = 0 then (0 : ℝ) else (1 : ℝ) / (1 + (β' * nBoxEig L m) ^ 3)) ≤
          (12 / cF ^ 3) * 2 :=
        (hlayer_sum (fun _ => 1) (fun _ => zero_le_one)).trans
          (mul_le_mul_of_nonneg_left hsum_r4 (div_nonneg (by norm_num) hcF3_pos.le))
      have h48 : (12 / cF ^ 3) * 2 ≤ 48 / cF ^ 3 := by
        have hpos : 0 ≤ 1 / cF ^ 3 := div_nonneg zero_le_one hcF3_pos.le
        linarith only [hpos, show (12 / cF ^ 3) * 2 = 24 * (1 / cF ^ 3) by ring,
          show 48 / cF ^ 3 = 48 * (1 / cF ^ 3) by ring]
      linarith only [hzero, hnz, h48]
    have hcs : (∑ m : Rect L, |c m|) ^ 2 ≤ C2 * (1 + 48 / cF ^ 3) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun m : Rect L => |c m| * Real.sqrt (1 + (β' * nBoxEig L m) ^ 3))
        (fun m : Rect L => (Real.sqrt (1 + (β' * nBoxEig L m) ^ 3))⁻¹)
      have hl : ∑ m : Rect L, |c m| * Real.sqrt (1 + (β' * nBoxEig L m) ^ 3) *
          (Real.sqrt (1 + (β' * nBoxEig L m) ^ 3))⁻¹ = ∑ m : Rect L, |c m| :=
        Finset.sum_congr rfl fun m _ => by
          rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hwt_pos m)).ne', mul_one]
      have hr1 : ∑ m : Rect L, (|c m| * Real.sqrt (1 + (β' * nBoxEig L m) ^ 3)) ^ 2 =
          ∑ m : Rect L, c m ^ 2 * (1 + (β' * nBoxEig L m) ^ 3) :=
        Finset.sum_congr rfl fun m _ => by
          rw [mul_pow, sq_abs, Real.sq_sqrt (hwt_pos m).le]
      have hr2 : ∑ m : Rect L, ((Real.sqrt (1 + (β' * nBoxEig L m) ^ 3))⁻¹) ^ 2 =
          ∑ m : Rect L, (1 + (β' * nBoxEig L m) ^ 3)⁻¹ :=
        Finset.sum_congr rfl fun m _ => by
          rw [inv_pow, Real.sq_sqrt (hwt_pos m).le]
      rw [hl, hr1, hr2] at h
      exact h.trans (mul_le_mul hH3_bd hsum_inv (Finset.sum_nonneg fun m _ => inv_nonneg.mpr (hwt_pos m).le) hC2_nn)
    calc |φ x| = |∑ m : Rect L, c m * nBoxMode L m x| := by rw [hφ_exp x]
      _ ≤ ∑ m : Rect L, |c m| * |nBoxMode L m x| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _)
      _ ≤ (∑ m : Rect L, |c m|) * Real.sqrt (8 / vol) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum fun m _ =>
            mul_le_mul_of_nonneg_left (nBoxMode_bound L m x) (abs_nonneg _)
      _ ≤ (Real.sqrt C2 * Real.sqrt (1 + 48 / cF ^ 3)) * Real.sqrt (8 / vol) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          rw [← Real.sqrt_mul hC2_nn]
          exact (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hcs)
  · rintro x y ⟨i, hy, hadj⟩
    set Lmin : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty (fun j : Fin 3 => (L j : ℝ))
    have hLmin_pos : 0 < Lmin := by
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin 3 => (L j : ℝ))
      rw [show Lmin = (L j : ℝ) from hj]; exact_mod_cast hL_pos j
    have hLmin_le : Lmin ≤ (L i : ℝ) := Finset.inf'_le _ (Finset.mem_univ i)
    have hsum_r : ∑ m : Rect L, (maxC m : ℝ) ^ 2 / (1 + (β' * nBoxEig L m) ^ 3) ≤ 24 / cF ^ 3 := by
      have he : ∑ m : Rect L, (maxC m : ℝ) ^ 2 / (1 + (β' * nBoxEig L m) ^ 3) =
          ∑ m : Rect L, (if maxC m = 0 then (0 : ℝ) else (maxC m : ℝ) ^ 2 / (1 + (β' * nBoxEig L m) ^ 3)) :=
        Finset.sum_congr rfl fun m _ => by by_cases h0 : maxC m = 0 <;> simp [h0]
      rw [he]
      have hnz := hlayer_sum (fun r => (r : ℝ) ^ 2) (fun r => sq_nonneg _)
      have hsim : ∑ r ∈ Finset.Icc 1 Smax, (r : ℝ) ^ 2 / (r : ℝ) ^ 4 =
          ∑ r ∈ Finset.Icc 1 Smax, (1 : ℝ) / (r : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrp : (0 : ℝ) < r := by exact_mod_cast (Finset.mem_Icc.mp hr).1
        field_simp
      rw [hsim] at hnz
      exact hnz.trans ((mul_le_mul_of_nonneg_left (sum_inv_sq_le_two Smax) (div_nonneg (by norm_num) hcF3_pos.le)).trans_eq (by ring))
    have hcs : (∑ m : Rect L, |c m| * (maxC m : ℝ)) ^ 2 ≤ C2 * (24 / cF ^ 3) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun m : Rect L => |c m| * Real.sqrt (1 + (β' * nBoxEig L m) ^ 3))
        (fun m : Rect L => (maxC m : ℝ) / Real.sqrt (1 + (β' * nBoxEig L m) ^ 3))
      have hl : ∑ m : Rect L, |c m| * Real.sqrt (1 + (β' * nBoxEig L m) ^ 3) *
          ((maxC m : ℝ) / Real.sqrt (1 + (β' * nBoxEig L m) ^ 3)) = ∑ m : Rect L, |c m| * (maxC m : ℝ) :=
        Finset.sum_congr rfl fun m _ => by
          have hs : Real.sqrt (1 + (β' * nBoxEig L m) ^ 3) ≠ 0 := (Real.sqrt_pos.mpr (hwt_pos m)).ne'
          calc |c m| * Real.sqrt (1 + (β' * nBoxEig L m) ^ 3) * ((maxC m : ℝ) / Real.sqrt (1 + (β' * nBoxEig L m) ^ 3))
              = |c m| * (Real.sqrt (1 + (β' * nBoxEig L m) ^ 3) * ((maxC m : ℝ) / Real.sqrt (1 + (β' * nBoxEig L m) ^ 3))) := by ring
            _ = |c m| * (maxC m : ℝ) := by rw [mul_div_cancel₀ _ hs]
      have hr1 : ∑ m : Rect L, (|c m| * Real.sqrt (1 + (β' * nBoxEig L m) ^ 3)) ^ 2 =
          ∑ m : Rect L, c m ^ 2 * (1 + (β' * nBoxEig L m) ^ 3) :=
        Finset.sum_congr rfl fun m _ => by rw [mul_pow, sq_abs, Real.sq_sqrt (hwt_pos m).le]
      have hr2 : ∑ m : Rect L, ((maxC m : ℝ) / Real.sqrt (1 + (β' * nBoxEig L m) ^ 3)) ^ 2 =
          ∑ m : Rect L, (maxC m : ℝ) ^ 2 / (1 + (β' * nBoxEig L m) ^ 3) :=
        Finset.sum_congr rfl fun m _ => by rw [div_pow, Real.sq_sqrt (hwt_pos m).le]
      rw [hl, hr1, hr2] at h
      exact h.trans (mul_le_mul hH3_bd hsum_r (Finset.sum_nonneg fun m _ => div_nonneg (sq_nonneg _) (hwt_pos m).le) hC2_nn)
    calc |φ x - φ y| = |∑ m : Rect L, c m * (nBoxMode L m x - nBoxMode L m y)| := by
            rw [hφ_exp x, hφ_exp y, ← Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ m : Rect L, |c m| * |nBoxMode L m x - nBoxMode L m y| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _)
      _ ≤ ∑ m : Rect L, |c m| * (nAngle (L i) (m i) * Real.sqrt (8 / vol)) := by
          refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [← hy]; exact nBoxMode_lipschitz L m x i (y i) hadj
      _ ≤ (Real.pi / Lmin) * (∑ m : Rect L, |c m| * (maxC m : ℝ)) * Real.sqrt (8 / vol) := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun m _ => ?_
          have hmi : ((m i).val : ℝ) ≤ (maxC m : ℝ) := by
            exact_mod_cast Finset.le_sup' (fun j : Fin 3 => (m j).val) (Finset.mem_univ i)
          have hna : nAngle (L i) (m i) ≤ (Real.pi / Lmin) * (maxC m : ℝ) := by
            unfold nAngle
            calc ((m i).val : ℝ) * Real.pi / (L i : ℝ)
                ≤ (maxC m : ℝ) * Real.pi / Lmin :=
                  div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hmi Real.pi_pos.le) hLmin_pos hLmin_le
              _ = (Real.pi / Lmin) * (maxC m : ℝ) := by ring
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hna (Real.sqrt_nonneg (8 / vol))) (abs_nonneg (c m))
          linarith only [this]
      _ ≤ (Real.pi / Lmin) * (Real.sqrt C2 * Real.sqrt (24 / cF ^ 3)) * Real.sqrt (8 / vol) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (Real.sqrt_nonneg _)
          rw [← Real.sqrt_mul hC2_nn]
          exact (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))).symm.le.trans
            (Real.sqrt_le_sqrt hcs)
      _ = Clip / Lmin * Real.sqrt (8 / vol) := by dsimp [Clip]; ring

/-- Uniform `L^∞` and nearest-neighbor Lipschitz bounds for any normalized eigenfunction `φ` of
`B_1 = (1 - δ) H_{B,1} - α V_{B,1}` with `β' * μ ≤ Λ`! -/
lemma eigen_linf_and_lip {l l0 n : ℕ} (hl0 : 1 ≤ l0) (hl0R : 2 * l0 < l + 3) (hn : 1 ≤ n)
    (L : Fin 3 → ℕ) (hL_pos : ∀ i, 1 ≤ L i) (hL_hi : ∀ i, L i ≤ l + 3)
    {β' δ α Λ F : ℝ} (hβ' : 0 < β') (hδ : 0 < δ) (hδ8 : δ < 1 / 8)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hΛ : 0 ≤ Λ) (hF : 0 < F)
    (hLF : ∀ i, (L i : ℝ) ≤ 2 * F * Real.sqrt β')
    (hV_op : ∀ f : Rect L → ℝ,
      ∑ x : Rect L, f x * (∑ y : Rect L, kernelLap (vBoxKernel l l0 n L) x y * f y) ≤
      (1 + δ / 2) * ∑ x : Rect L, f x * (∑ y : Rect L, rectLap false L x y * f y))
    (hB_lb : ∀ f : Rect L → ℝ,
      2 * δ * ∑ x : Rect L, f x * (∑ y : Rect L, rectLap false L x y * f y) ≤
      (1 - δ) * ∑ x : Rect L, f x * (∑ y : Rect L, rectLap false L x y * f y) -
        α * ∑ x : Rect L, f x * (∑ y : Rect L, kernelLap (vBoxKernel l l0 n L) x y * f y))
    (hs_lb : β' ≤ 4 * stepVar n) (hl0_lb : Real.sqrt β' ≤ (l0 : ℝ) * (4 * F))
    (φ : Rect L → ℝ) (μ : ℝ)
    (hnorm : ∑ x : Rect L, φ x ^ 2 = 1)
    (heig : ∀ x : Rect L,
      (1 - δ) * (∑ y : Rect L, rectLap false L x y * φ y) -
        α * (∑ y : Rect L, kernelLap (vBoxKernel l l0 n L) x y * φ y) = μ * φ x)
    (hμ_le : β' * μ ≤ Λ) :
    let C1 : ℝ := (Λ * Real.sqrt (Λ / δ) + 72 * (4 * F) + 24 * Real.sqrt (Λ / δ)) / (1 - δ)
    let C2 : ℝ := 1 + (3 / 2) * C1 ^ 2
    let cF : ℝ := 1 / (2 * F ^ 2)
    let Cinf : ℝ := Real.sqrt C2 * Real.sqrt (1 + 48 / cF ^ 3)
    let Clip : ℝ := Real.pi * Real.sqrt C2 * Real.sqrt (24 / cF ^ 3)
    (∀ x : Rect L, |φ x| ≤ Cinf * Real.sqrt (8 / (Fintype.card (Rect L) : ℝ))) ∧
    (∀ x y : Rect L, (∃ i : Fin 3, Function.update x i (y i) = y ∧ ((x i).val + 1 = (y i).val ∨ (y i).val + 1 = (x i).val)) →
      |φ x - φ y| ≤ Clip / (Finset.inf' Finset.univ Finset.univ_nonempty (fun i => (L i : ℝ))) *
        Real.sqrt (8 / (Fintype.card (Rect L) : ℝ))) := by
  intro C1 C2 cF Cinf Clip
  have _ := hV_op
  set vol : ℝ := (Fintype.card (Rect L) : ℝ)
  have hvol_pos : 0 < vol := by
    have hne : Nonempty (Rect L) := ⟨fun i => ⟨0, hL_pos i⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hs_pos : 0 < stepVar n := lt_of_lt_of_le (by positivity) (stepVar_bounds hn).1
  have hl0_pos : (0 : ℝ) < l0 := by exact_mod_cast hl0
  have h1d_pos : 0 < 1 - δ := by linarith
  -- Step 1: `⟨φ, H φ⟩ ≤ Λ / (2 δ β')` and `‖∇_i φ‖₂ ≤ √(Λ / (δ β'))`.
  have hH_quad : ∑ x : Rect L, φ x * (∑ y : Rect L, rectLap false L x y * φ y) ≤ Λ / (2 * δ * β') := by
    have h1 := hB_lb φ
    have h2 : (1 - δ) * (∑ x, φ x * ∑ y, rectLap false L x y * φ y) -
        α * (∑ x, φ x * ∑ y, kernelLap (vBoxKernel l l0 n L) x y * φ y) = μ := by
      calc _ = ∑ x, φ x * ((1 - δ) * (∑ y, rectLap false L x y * φ y) -
              α * (∑ y, kernelLap (vBoxKernel l l0 n L) x y * φ y)) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun x _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ x, φ x * (μ * φ x) := Finset.sum_congr rfl fun x _ => by rw [heig x]
        _ = μ * ∑ x, φ x ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = μ := by rw [hnorm, mul_one]
    rw [h2] at h1
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left h1 hβ'.le
    linarith only [hmul, hμ_le]
  have hgrad_l2 : ∀ i : Fin 3,
      ∑ x : Rect L, (if h : (x i).val + 1 < L i then
        (φ (Function.update x i ⟨(x i).val + 1, h⟩) - φ x) ^ 2 else 0) ≤ Λ / (δ * β') := fun i => by
    have htot := rectLap_grad_sq_eq L φ
    have hsingle := Finset.single_le_sum (f := fun j : Fin 3 => ∑ x : Rect L,
      if h : (x j).val + 1 < L j then (φ (Function.update x j ⟨(x j).val + 1, h⟩) - φ x) ^ 2 else 0)
      (fun j _ => Finset.sum_nonneg fun x _ => by split_ifs; exact sq_nonneg _; exact le_rfl)
      (Finset.mem_univ i)
    have h2 : 2 * (Λ / (2 * δ * β')) = Λ / (δ * β') := by field_simp
    linarith only [hsingle, htot, hH_quad, h2]
  -- Step 2: `‖∇_i (V_1 φ)‖₂` bound via `d(x) ≤ 3/s²`, `|d(x') - d(x)| ≤ 6/(s² l0)`, and Schur on `A`.
  let KV := vBoxKernel l l0 n L
  let Vφ : Rect L → ℝ := fun x => ∑ y : Rect L, kernelLap KV x y * φ y
  have hKV_nn : ∀ x y, 0 ≤ KV x y := vBoxKernel_nonneg l l0 n L
  have hKV_sym : ∀ x y, KV x y = KV y x := vBoxKernel_symm hn L
  have hKV_row : ∀ x, ∑ y : Rect L, KV x y ≤ 3 / stepVar n := vBoxKernel_row_sum_le hl0 hn L hL_hi
  have hgrad_V : ∀ i : Fin 3,
      Real.sqrt (∑ x : Rect L, if h : (x i).val + 1 < L i then
        (Vφ (Function.update x i ⟨(x i).val + 1, h⟩) - Vφ x) ^ 2 else 0) ≤
      (72 * (4 * F) + 24 * Real.sqrt (Λ / δ)) / (β' * Real.sqrt β') := by
    intro i
    let dK : Rect L → ℝ := fun x => ∑ y : Rect L, KV x y
    let Aφ : Rect L → ℝ := fun x => ∑ y : Rect L, KV x y * φ y
    have hV_eq : ∀ x, Vφ x = dK x * φ x - Aφ x := fun x => by
      dsimp [Vφ, dK, Aφ]; rw [kernelLap_act]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hdiff_l1 : ∀ (x : Rect L) (h : (x i).val + 1 < L i),
        ∑ y : Rect L, |KV (Function.update x i ⟨(x i).val + 1, h⟩) y - KV x y| ≤ 6 / (stepVar n * (l0 : ℝ)) := by
      intro x h; refine vBoxKernel_diff_l1_le hl0 hl0R hn L hL_hi x _ i ?_
      funext j; by_cases hji : j = i
      · subst hji; simp [unitVec, Nat.cast_add, Nat.cast_one]
      · simp [unitVec, hji]
    have hpt : ∀ (x : Rect L),
        (if h : (x i).val + 1 < L i then (Vφ (Function.update x i ⟨(x i).val + 1, h⟩) - Vφ x) ^ 2 else 0) ≤
        3 * (if h : (x i).val + 1 < L i then (dK (Function.update x i ⟨(x i).val + 1, h⟩) - dK x) ^ 2 * φ x ^ 2 else 0) +
        3 * (if h : (x i).val + 1 < L i then dK (Function.update x i ⟨(x i).val + 1, h⟩) ^ 2 *
          (φ (Function.update x i ⟨(x i).val + 1, h⟩) - φ x) ^ 2 else 0) +
        3 * (if h : (x i).val + 1 < L i then (Aφ (Function.update x i ⟨(x i).val + 1, h⟩) - Aφ x) ^ 2 else 0) := by
      intro x; by_cases h : (x i).val + 1 < L i
      · simp only [dite_eq_left h]
        set x' := Function.update x i ⟨(x i).val + 1, h⟩
        have he : Vφ x' - Vφ x = (dK x' - dK x) * φ x + dK x' * (φ x' - φ x) - (Aφ x' - Aφ x) := by
          rw [hV_eq x', hV_eq x]; ring
        rw [he]
        set a := (dK x' - dK x) * φ x
        set b := dK x' * (φ x' - φ x)
        set c := -(Aφ x' - Aφ x)
        have h3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
          nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
        have h3' : (a + b - (Aφ x' - Aφ x)) ^ 2 ≤
            3 * ((dK x' - dK x) ^ 2 * φ x ^ 2) +
            3 * (dK x' ^ 2 * (φ x' - φ x) ^ 2) +
            3 * (Aφ x' - Aφ x) ^ 2 := by
          dsimp [a, b, c] at h3 ⊢; linarith only [h3]
        exact h3'
      · simp [h]
    have hT1 : ∑ x : Rect L, (if h : (x i).val + 1 < L i then
          (dK (Function.update x i ⟨(x i).val + 1, h⟩) - dK x) ^ 2 * φ x ^ 2 else 0) ≤
        (6 / (stepVar n * (l0 : ℝ))) ^ 2 := by
      rw [← mul_one ((6 / (stepVar n * (l0 : ℝ))) ^ 2), ← hnorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases h : (x i).val + 1 < L i
      · rw [dite_eq_left h]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hd : |dK (Function.update x i ⟨(x i).val + 1, h⟩) - dK x| ≤ 6 / (stepVar n * (l0 : ℝ)) := by
          dsimp [dK]; rw [← Finset.sum_sub_distrib]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (hdiff_l1 x h)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      · rw [dite_eq_right h]; positivity
    have hT2 : ∑ x : Rect L, (if h : (x i).val + 1 < L i then
          dK (Function.update x i ⟨(x i).val + 1, h⟩) ^ 2 *
            (φ (Function.update x i ⟨(x i).val + 1, h⟩) - φ x) ^ 2 else 0) ≤
        (3 / stepVar n) ^ 2 * (Λ / (δ * β')) := by
      calc _ ≤ (3 / stepVar n) ^ 2 * ∑ x : Rect L,
              if h : (x i).val + 1 < L i then (φ (Function.update x i ⟨(x i).val + 1, h⟩) - φ x) ^ 2 else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ => ?_
            by_cases h : (x i).val + 1 < L i
            · rw [dite_eq_left h, dite_eq_left h]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hKV_nn _ _) (hKV_row _) 2) (sq_nonneg _)
            · simp [h]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hgrad_l2 i) (sq_nonneg _)
    have hT3 : ∑ x : Rect L, (if h : (x i).val + 1 < L i then
          (Aφ (Function.update x i ⟨(x i).val + 1, h⟩) - Aφ x) ^ 2 else 0) ≤
        (6 / (stepVar n * (l0 : ℝ))) ^ 2 := by
      let D : Rect L → Rect L → ℝ := fun x y =>
        if h : (x i).val + 1 < L i then KV (Function.update x i ⟨(x i).val + 1, h⟩) y - KV x y else 0
      have hrowD : ∀ x, ∑ y, |D x y| ≤ 6 / (stepVar n * (l0 : ℝ)) := fun x => by
        by_cases h : (x i).val + 1 < L i
        · simp only [D, dite_eq_left h]; exact hdiff_l1 x h
        · simp only [D, dite_eq_right h, abs_zero, Finset.sum_const_zero]; positivity
      have hcolD : ∀ y, ∑ x, |D x y| ≤ 6 / (stepVar n * (l0 : ℝ)) := fun y => by
        let emb : Rect L → (Fin 3 → ZMod (l + 3)) := fun b r => ((b r).val : ZMod (l + 3))
        have hinj : Function.Injective emb := by
          intro b1 b2 h; funext r
          have := congrArg ZMod.val (congr_fun h r)
          rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (b1 r).isLt (hL_hi r)),
              ZMod.val_natCast_of_lt (lt_of_lt_of_le (b2 r).isLt (hL_hi r))] at this
          exact Fin.ext this
        have hle_t : ∑ x : Rect L, |D x y| ≤
            ∑ u : Torus l, |vTorusKernel l l0 n (u + unitVec l i) (emb y) - vTorusKernel l l0 n u (emb y)| := by
          have hsub : ∑ x : Rect L, |D x y| ≤
              ∑ x : Rect L, |vTorusKernel l l0 n (emb x + unitVec l i) (emb y) - vTorusKernel l l0 n (emb x) (emb y)| :=
            Finset.sum_le_sum fun x _ => by
              by_cases h : (x i).val + 1 < L i
              · simp only [D, dite_eq_left h]
                have he : emb (Function.update x i ⟨(x i).val + 1, h⟩) = emb x + unitVec l i := by
                  funext r; by_cases hri : r = i
                  · subst hri; simp [emb, unitVec, Nat.cast_add, Nat.cast_one]
                  · simp [emb, unitVec, hri]
                rw [show KV (Function.update x i ⟨(x i).val + 1, h⟩) y =
                    vTorusKernel l l0 n (emb (Function.update x i ⟨(x i).val + 1, h⟩)) (emb y) from rfl,
                  he]; rfl
              · simp only [D, dite_eq_right h, abs_zero]; exact abs_nonneg _
          have himg : ∑ x : Rect L,
                |vTorusKernel l l0 n (emb x + unitVec l i) (emb y) - vTorusKernel l l0 n (emb x) (emb y)| =
              ∑ u ∈ Finset.univ.image emb,
                |vTorusKernel l l0 n (u + unitVec l i) (emb y) - vTorusKernel l l0 n u (emb y)| :=
            (Finset.sum_image (f := fun u : Torus l =>
              |vTorusKernel l l0 n (u + unitVec l i) (emb y) - vTorusKernel l l0 n u (emb y)|)
              fun a _ b _ h => hinj h).symm
          exact hsub.trans (himg.le.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _))
        exact hle_t.trans (vTorusKernel_shift_l1_le hl0 hl0R hn i (emb y))
      have hsch := schur_l2_le D (6 / (stepVar n * (l0 : ℝ))) (by positivity) hrowD hcolD φ
      rw [hnorm, mul_one] at hsch
      refine le_trans (le_of_eq ?_) hsch
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : (x i).val + 1 < L i
      · simp only [dite_eq_left h, D, Aφ, ← Finset.sum_sub_distrib, sub_mul]
      · simp [h, D]
    have hsum : ∑ x : Rect L, (if h : (x i).val + 1 < L i then
          (Vφ (Function.update x i ⟨(x i).val + 1, h⟩) - Vφ x) ^ 2 else 0) ≤
        6 * (6 / (stepVar n * (l0 : ℝ))) ^ 2 + 3 * (3 / stepVar n) ^ 2 * (Λ / (δ * β')) := by
      have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      linarith only [h1, hT1, hT2, hT3]
    have hA_bd : 6 / (stepVar n * (l0 : ℝ)) ≤ 24 * (4 * F) / (β' * Real.sqrt β') := by
      have h1 : β' * Real.sqrt β' ≤ 4 * stepVar n * ((l0 : ℝ) * (4 * F)) :=
        mul_le_mul hs_lb hl0_lb (Real.sqrt_nonneg _) (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [h1]
    have hB_bd : 3 / stepVar n ≤ 12 / β' := by
      rw [div_le_div_iff₀ hs_pos hβ']; linarith only [hs_lb]
    have hsq_bd : 6 * (6 / (stepVar n * (l0 : ℝ))) ^ 2 + 3 * (3 / stepVar n) ^ 2 * (Λ / (δ * β')) ≤
        ((72 * (4 * F) + 24 * Real.sqrt (Λ / δ)) / (β' * Real.sqrt β')) ^ 2 := by
      set aT : ℝ := 72 * (4 * F) / (β' * Real.sqrt β')
      set bT : ℝ := 24 * Real.sqrt (Λ / δ) / (β' * Real.sqrt β')
      have hA_sq : 6 * (6 / (stepVar n * (l0 : ℝ))) ^ 2 ≤ aT ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hA_bd 2
        have h2 : (24 * (4 * F) / (β' * Real.sqrt β')) ^ 2 = (1 / 9 : ℝ) * aT ^ 2 := by
          dsimp [aT]; ring
        rw [h2] at h1; linarith only [h1, sq_nonneg aT]
      have hB_sq : 3 * (3 / stepVar n) ^ 2 * (Λ / (δ * β')) ≤ bT ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hB_bd 2
        have h2 : (12 / β') ^ 2 * (Λ / (δ * β')) = (1 / 4 : ℝ) * bT ^ 2 := by
          dsimp [bT]
          rw [div_pow, div_pow, mul_pow, mul_pow,
            Real.sq_sqrt (by positivity), Real.sq_sqrt hβ'.le]; ring
        have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ Λ / (δ * β') by positivity)
        rw [h2] at h3; linarith only [h3, sq_nonneg bT]
      have hab : aT ^ 2 + bT ^ 2 ≤ (aT + bT) ^ 2 := by
        nlinarith [show 0 ≤ aT by dsimp [aT]; positivity, show 0 ≤ bT by dsimp [bT]; positivity]
      have he : aT + bT = (72 * (4 * F) + 24 * Real.sqrt (Λ / δ)) / (β' * Real.sqrt β') := by
        dsimp [aT, bT]; ring
      rw [← he]; linarith only [hA_sq, hB_sq, hab]
    exact (Real.sqrt_le_sqrt hsum).trans ((Real.sqrt_le_sqrt hsq_bd).trans_eq (Real.sqrt_sq (by positivity)))
  -- Step 3: `‖∇_i (H_{B,1} φ)‖₂ ≤ C1 / (β' * √β')` → `∑_m c_m^2 (1 + (β' * nBoxEig L m)^3) ≤ C2`.
  have hμ_nn : 0 ≤ μ := by
    have h1 := hB_lb φ
    have h2 : (1 - δ) * (∑ x, φ x * ∑ y, rectLap false L x y * φ y) -
        α * (∑ x, φ x * ∑ y, kernelLap KV x y * φ y) = μ := by
      have hA : (1 - δ) * (∑ x, φ x * ∑ y, rectLap false L x y * φ y) =
          ∑ x, φ x * ((1 - δ) * ∑ y, rectLap false L x y * φ y) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hB : α * (∑ x, φ x * ∑ y, kernelLap KV x y * φ y) =
          ∑ x, φ x * (α * ∑ y, kernelLap KV x y * φ y) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      calc _ = ∑ x, φ x * ((1 - δ) * (∑ y, rectLap false L x y * φ y) -
              α * (∑ y, kernelLap KV x y * φ y)) := by
            rw [hA, hB, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ x, φ x * (μ * φ x) := Finset.sum_congr rfl fun x _ => by rw [heig x]
        _ = μ * ∑ x, φ x ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = μ := by rw [hnorm, mul_one]
    have hH_nn : 0 ≤ ∑ x : Rect L, φ x * (∑ y : Rect L, rectLap false L x y * φ y) := by
      have hg := rectLap_grad_sq_eq L φ
      have hnn : 0 ≤ ∑ i : Fin 3, ∑ x : Rect L,
          if h : (x i).val + 1 < L i then (φ (Function.update x i ⟨(x i).val + 1, h⟩) - φ x) ^ 2 else 0 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl
      linarith only [hg, hnn]
    rw [h2] at h1; nlinarith [hδ, hH_nn]
  let g : Rect L → ℝ := fun x => ∑ y : Rect L, rectLap false L x y * φ y
  have hgrad_g : ∀ i : Fin 3,
      ∑ x : Rect L, (if h : (x i).val + 1 < L i then
        (g (Function.update x i ⟨(x i).val + 1, h⟩) - g x) ^ 2 else 0) ≤
      C1 ^ 2 / β' ^ 3 := fun i => by
    let u : Rect L → ℝ := fun x =>
      if h : (x i).val + 1 < L i then μ * (φ (Function.update x i ⟨(x i).val + 1, h⟩) - φ x) else 0
    let v : Rect L → ℝ := fun x =>
      if h : (x i).val + 1 < L i then α * (Vφ (Function.update x i ⟨(x i).val + 1, h⟩) - Vφ x) else 0
    have hmink : Real.sqrt (∑ x : Rect L, (u x + v x) ^ 2) ≤
        Real.sqrt (∑ x : Rect L, u x ^ 2) + Real.sqrt (∑ x : Rect L, v x ^ 2) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
      have huv : ∑ x, u x * v x ≤ Real.sqrt (∑ x, u x ^ 2) * Real.sqrt (∑ x, v x ^ 2) := by
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact (le_abs_self _).trans ((Real.sqrt_sq (abs_nonneg _)).symm.le.trans
          (Real.sqrt_le_sqrt (by rw [sq_abs]; exact hcs)))
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hexp : ∑ x, (u x + v x) ^ 2 = ∑ x, u x ^ 2 + 2 * ∑ x, u x * v x + ∑ x, v x ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hexp, add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      linarith only [huv]
    have hu_bd : Real.sqrt (∑ x : Rect L, u x ^ 2) ≤ Λ * Real.sqrt (Λ / δ) / (β' * Real.sqrt β') := by
      have h1 : ∑ x : Rect L, u x ^ 2 = μ ^ 2 * ∑ x : Rect L,
          if h : (x i).val + 1 < L i then (φ (Function.update x i ⟨(x i).val + 1, h⟩) - φ x) ^ 2 else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        dsimp [u]; split_ifs <;> ring
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hμ_nn]
      have hμ_div : μ ≤ Λ / β' := (le_div_iff₀ hβ').mpr (by linarith only [hμ_le])
      have hg_s : Real.sqrt (∑ x : Rect L, if h : (x i).val + 1 < L i then
          (φ (Function.update x i ⟨(x i).val + 1, h⟩) - φ x) ^ 2 else 0) ≤ Real.sqrt (Λ / δ) / Real.sqrt β' := by
        refine (Real.sqrt_le_sqrt (hgrad_l2 i)).trans_eq ?_
        rw [show Λ / (δ * β') = (Λ / δ) / β' by field_simp, Real.sqrt_div (by positivity)]
      exact (mul_le_mul hμ_div hg_s (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
    have hv_bd : Real.sqrt (∑ x : Rect L, v x ^ 2) ≤
        (72 * (4 * F) + 24 * Real.sqrt (Λ / δ)) / (β' * Real.sqrt β') := by
      have h1 : ∑ x : Rect L, v x ^ 2 = α ^ 2 * ∑ x : Rect L,
          if h : (x i).val + 1 < L i then (Vφ (Function.update x i ⟨(x i).val + 1, h⟩) - Vφ x) ^ 2 else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        dsimp [v]; split_ifs <;> ring
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hα0]
      exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hα1).trans (hgrad_V i)
    have hsum_eq : ∑ x : Rect L, (if h : (x i).val + 1 < L i then
          (g (Function.update x i ⟨(x i).val + 1, h⟩) - g x) ^ 2 else 0) =
        ((1 - δ)⁻¹) ^ 2 * ∑ x : Rect L, (u x + v x) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : (x i).val + 1 < L i
      · simp only [dite_eq_left h, u, v]
        have hg_pt : ∀ z : Rect L, g z = (1 - δ)⁻¹ * (μ * φ z + α * Vφ z) := fun z => by
          have hz := heig z; dsimp [g, Vφ] at hz ⊢
          have : (1 - δ) * (∑ y, rectLap false L z y * φ y) = μ * φ z + α * ∑ y, kernelLap KV z y * φ y := by
            linarith only [hz]
          rw [← this, inv_mul_cancel_left₀ h1d_pos.ne']
        rw [hg_pt _, hg_pt x]; ring
      · simp [h, u, v]
    rw [hsum_eq]
    have hroot : (1 - δ)⁻¹ * Real.sqrt (∑ x, (u x + v x) ^ 2) ≤ C1 / (β' * Real.sqrt β') := by
      have htot := hmink.trans (add_le_add hu_bd hv_bd)
      refine (mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr h1d_pos.le)).trans_eq ?_
      dsimp [C1]; field_simp; ring
    have hsq := pow_le_pow_left₀ (by positivity) hroot 2
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), div_pow, mul_pow,
      Real.sq_sqrt hβ'.le] at hsq
    rwa [show β' ^ 2 * β' = β' ^ 3 by ring] at hsq
  -- Expand `φ` in the orthonormal eigenbasis `nBoxMode L` of `rectLap false L`.
  let c : Rect L → ℝ := fun m => ∑ x : Rect L, φ x * nBoxMode L m x
  have hmode_on : Orthonormal ℝ (fun m : Rect L => WithLp.toLp 2 (nBoxMode L m)) := by
    rw [orthonormal_iff_ite]; intro m1 m2
    change inner ℝ (WithLp.toLp 2 (nBoxMode L m1)) (WithLp.toLp 2 (nBoxMode L m2)) = _
    have : inner ℝ (WithLp.toLp 2 (nBoxMode L m1)) (WithLp.toLp 2 (nBoxMode L m2)) =
        ∑ x : Rect L, nBoxMode L m1 x * nBoxMode L m2 x := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [this, nBoxMode_orth]
  let bN : OrthonormalBasis (Rect L) ℝ (EuclideanSpace ℝ (Rect L)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hmode_on (by
      have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range fun m : Rect L => WithLp.toLp 2 (nBoxMode L m))) =
          Module.finrank ℝ (EuclideanSpace ℝ (Rect L)) := by
        rw [finrank_span_eq_card hmode_on.linearIndependent, finrank_euclideanSpace]
      rw [Submodule.eq_top_of_finrank_eq hdim, Submodule.top_orthogonal_eq_bot])
  have hc_eq : ∀ m, c m = inner ℝ (bN m) (WithLp.toLp 2 φ) := fun m => by
    simp [c, bN, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct]
  have hφ_exp : ∀ x : Rect L, φ x = ∑ m : Rect L, c m * nBoxMode L m x := fun x => by
    have hr := bN.sum_repr' (WithLp.toLp 2 φ)
    have hx := congr_fun (congrArg WithLp.ofLp hr) x
    simpa [hc_eq, bN, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using hx.symm
  have hc_norm : ∑ m : Rect L, c m ^ 2 = 1 := by
    have hp := bN.sum_sq_inner_right (WithLp.toLp 2 φ)
    have hn : ‖WithLp.toLp 2 φ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simpa [Real.norm_eq_abs, sq_abs] using hnorm
    simpa [hc_eq, real_inner_comm (WithLp.toLp 2 φ), hn] using hp
  have hg_exp : ∀ x : Rect L, g x = ∑ m : Rect L, (c m * nBoxEig L m) * nBoxMode L m x := fun x => by
    dsimp [g]; conv_lhs => arg 2; ext y; rw [hφ_exp y, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
    have he := nBoxMode_eigen L m x
    calc ∑ y, rectLap false L x y * (c m * nBoxMode L m y)
        = c m * ∑ y, rectLap false L x y * nBoxMode L m y := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (c m * nBoxEig L m) * nBoxMode L m x := by rw [he]; ring
  have hH3_eq : ∑ x : Rect L, g x * (∑ y : Rect L, rectLap false L x y * g y) =
      ∑ m : Rect L, c m ^ 2 * (nBoxEig L m) ^ 3 := by
    have hLg : ∀ x : Rect L, ∑ y : Rect L, rectLap false L x y * g y =
        ∑ m : Rect L, (c m * (nBoxEig L m) ^ 2) * nBoxMode L m x := fun x => by
      conv_lhs => arg 2; ext y; rw [hg_exp y, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
      calc ∑ y, rectLap false L x y * (c m * nBoxEig L m * nBoxMode L m y)
          = (c m * nBoxEig L m) * ∑ y, rectLap false L x y * nBoxMode L m y := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = (c m * (nBoxEig L m) ^ 2) * nBoxMode L m x := by rw [nBoxMode_eigen L m x]; ring
    simp_rw [hLg, hg_exp, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m1 _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single m1]
    · have hor : ∑ x : Rect L, nBoxMode L m1 x * nBoxMode L m1 x = 1 := by
        simpa using nBoxMode_orth L m1 m1
      calc ∑ x, c m1 * nBoxEig L m1 * nBoxMode L m1 x * (c m1 * (nBoxEig L m1) ^ 2 * nBoxMode L m1 x)
          = (c m1 ^ 2 * (nBoxEig L m1) ^ 3) * ∑ x, nBoxMode L m1 x * nBoxMode L m1 x := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = c m1 ^ 2 * (nBoxEig L m1) ^ 3 := by rw [hor, mul_one]
    · intro m2 _ hne
      have hor : ∑ x : Rect L, nBoxMode L m1 x * nBoxMode L m2 x = 0 := by
        simpa [Ne.symm hne] using nBoxMode_orth L m1 m2
      calc ∑ x, c m1 * nBoxEig L m1 * nBoxMode L m1 x * (c m2 * (nBoxEig L m2) ^ 2 * nBoxMode L m2 x)
          = (c m1 * nBoxEig L m1 * c m2 * (nBoxEig L m2) ^ 2) * ∑ x, nBoxMode L m1 x * nBoxMode L m2 x := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [hor, mul_zero]
    · intro h; exact absurd (Finset.mem_univ m1) h
  have hH3_bd : ∑ m : Rect L, c m ^ 2 * (1 + (β' * nBoxEig L m) ^ 3) ≤ C2 := by
    have hgrad_sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hgrad_g i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hgrad_sum
    push_cast at hgrad_sum
    have h2 := rectLap_grad_sq_eq L g
    rw [hH3_eq] at h2
    have h3 : β' ^ 3 * ∑ m : Rect L, c m ^ 2 * (nBoxEig L m) ^ 3 ≤ (3 / 2) * C1 ^ 2 := by
      have : ∑ m, c m ^ 2 * (nBoxEig L m) ^ 3 ≤ (3 / 2) * C1 ^ 2 / β' ^ 3 := by
        linarith only [hgrad_sum, h2, show 3 * (C1 ^ 2 / β' ^ 3) = 2 * ((3 / 2) * C1 ^ 2 / β' ^ 3) by ring]
      have hmul := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ β' ^ 3)
      rwa [mul_div_cancel₀ _ (by positivity)] at hmul
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hc_norm]
    have h4 : ∑ m : Rect L, c m ^ 2 * (β' * nBoxEig L m) ^ 3 =
        β' ^ 3 * ∑ m : Rect L, c m ^ 2 * (nBoxEig L m) ^ 3 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h4]; dsimp [C2]; linarith only [h3]
  have hC2_nn : 0 ≤ C2 := by
    have : 0 ≤ (3 / 2 : ℝ) * C1 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    exact show 0 ≤ 1 + (3 / 2) * C1 ^ 2 by linarith only [this]
  exact eigen_l2_to_linf_lip L hL_pos hβ' hF hC2_nn hLF φ c hφ_exp hH3_bd

/-- Operator `L²` bound on `β' * V_{B,1}`: `‖β' * V_{B,1} f‖₂ ≤ (24 / G^2) ‖f‖₂`. -/
lemma kernelLap_vBoxKernel_l2_le {l l0 n : ℕ} (hl0 : 1 ≤ l0) (hn : 1 ≤ n)
    (L : Fin 3 → ℕ) (hL_hi : ∀ i, L i ≤ l + 3) {β' G : ℝ} (hβ' : 0 < β') (hG : 0 < G)
    (hs_lb : G ^ 2 * β' ≤ 4 * stepVar n) (f : Rect L → ℝ) :
    ∑ x : Rect L, (β' * ∑ y : Rect L, kernelLap (vBoxKernel l l0 n L) x y * f y) ^ 2 ≤
      (24 / G ^ 2) ^ 2 * ∑ x : Rect L, f x ^ 2 := by
  have hs_pos : 0 < stepVar n := lt_of_lt_of_le (by positivity) (stepVar_bounds hn).1
  have h1 := kernelLap_l2_le (vBoxKernel l l0 n L) (3 / stepVar n) (by positivity)
    (vBoxKernel_nonneg l l0 n L) (vBoxKernel_symm hn L) (vBoxKernel_row_sum_le hl0 hn L hL_hi) f
  have h2 : β' * (2 * (3 / stepVar n)) ≤ 24 / G ^ 2 := by
    have he : β' * (2 * (3 / stepVar n)) = 6 * β' / stepVar n := by ring
    rw [he, div_le_div_iff₀ hs_pos (sq_pos_of_pos hG)]; linarith only [hs_lb]
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  calc ∑ x : Rect L, (β' * ∑ y : Rect L, kernelLap (vBoxKernel l l0 n L) x y * f y) ^ 2
      = β' ^ 2 * ∑ x : Rect L, (∑ y : Rect L, kernelLap (vBoxKernel l l0 n L) x y * f y) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ β' ^ 2 * ((2 * (3 / stepVar n)) ^ 2 * ∑ x : Rect L, f x ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = (β' * (2 * (3 / stepVar n))) ^ 2 * ∑ x : Rect L, f x ^ 2 := by ring
    _ ≤ (24 / G ^ 2) ^ 2 * ∑ x : Rect L, f x ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- 1-particle spectral overlap bound: `∑_{i : β' eB i > K1} ⟨u, φ_i⟩² ≤ |L| * (2 CV / K1)² * ‖u‖₂²`
for any `u` supported on `L = {m | β' eN m ≤ K1 / 2}`! -/
lemma overlap_high_low_le {N : ℕ} {B : Type*} [Fintype B]
    (eN : B → ℝ) (eB : Fin N → ℝ)
    (K1 CV δ α β' : ℝ) (hK1 : 0 < K1) (_hCV : 0 ≤ CV) (hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ' : 0 ≤ β')
    (HB HV HH : (B → ℝ) → (B → ℝ))
    (hrel : ∀ f x, HB f x = (1 - δ) * HH f x - α * HV f x)
    (hV_l2 : ∀ f, ∑ x, (β' * HV f x) ^ 2 ≤ CV ^ 2 * ∑ x, f x ^ 2)
    (φ : Fin N → B → ℝ) (ψ : B → B → ℝ)
    (hφ_on : ∀ i j, ∑ x, φ i x * φ j x = if i = j then 1 else 0)
    (hψ_on : ∀ m n, ∑ x, ψ m x * ψ n x = if m = n then 1 else 0)
    (hφ_eig : ∀ i x, HB (φ i) x = eB i * φ i x)
    (hψ_eig : ∀ m x, HH (ψ m) x = eN m * ψ m x)
    (heN_nn : ∀ m, 0 ≤ eN m)
    (hB_sym : ∀ f g, ∑ x, f x * HB g x = ∑ x, HB f x * g x)
    (u : B → ℝ) (hu_supp : ∀ m, K1 / 2 < β' * eN m → ∑ x, u x * ψ m x = 0)
    (hcardN : Fintype.card B = N) :
    let Lset : Finset B := Finset.univ.filter fun m : B => β' * eN m ≤ K1 / 2
    ∑ i ∈ Finset.univ.filter (fun i : Fin N => K1 < β' * eB i), (∑ x, u x * φ i x) ^ 2 ≤
      (Lset.card : ℝ) * (2 * CV / K1) ^ 2 * ∑ x, u x ^ 2 := by
  intro Lset
  have hψ_onE : Orthonormal ℝ (fun m : B => WithLp.toLp 2 (ψ m)) := by
    rw [orthonormal_iff_ite]; intro m n
    change inner ℝ (WithLp.toLp 2 (ψ m)) (WithLp.toLp 2 (ψ n)) = _
    have : inner ℝ (WithLp.toLp 2 (ψ m)) (WithLp.toLp 2 (ψ n)) = ∑ x, ψ m x * ψ n x := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [this, hψ_on]
  let bψ : OrthonormalBasis B ℝ (EuclideanSpace ℝ B) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hψ_onE (by
      have hd : Module.finrank ℝ (Submodule.span ℝ (Set.range fun m : B => WithLp.toLp 2 (ψ m))) =
          Module.finrank ℝ (EuclideanSpace ℝ B) := by
        rw [finrank_span_eq_card hψ_onE.linearIndependent, finrank_euclideanSpace]
      rw [Submodule.eq_top_of_finrank_eq hd, Submodule.top_orthogonal_eq_bot])
  have hφ_onE : Orthonormal ℝ (fun i : Fin N => WithLp.toLp 2 (φ i)) := by
    rw [orthonormal_iff_ite]; intro i j
    change inner ℝ (WithLp.toLp 2 (φ i)) (WithLp.toLp 2 (φ j)) = _
    have : inner ℝ (WithLp.toLp 2 (φ i)) (WithLp.toLp 2 (φ j)) = ∑ x, φ i x * φ j x := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [this, hφ_on]
  let bφ : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ B) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hφ_onE (by
      have hd : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin N => WithLp.toLp 2 (φ i))) =
          Module.finrank ℝ (EuclideanSpace ℝ B) := by
        rw [finrank_span_eq_card hφ_onE.linearIndependent, Fintype.card_fin, ← hcardN, finrank_euclideanSpace]
      rw [Submodule.eq_top_of_finrank_eq hd, Submodule.top_orthogonal_eq_bot])
  -- Single-mode bound: for `m ∈ Lset`, `∑_{i : K1 < β' eB i} ⟨ψ m, φ i⟩² ≤ (2 CV / K1)²`.
  have hmode : ∀ m ∈ Lset,
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => K1 < β' * eB i), (∑ x, ψ m x * φ i x) ^ 2 ≤
        (2 * CV / K1) ^ 2 := by
    intro m hm
    have hm_le : β' * eN m ≤ K1 / 2 := (Finset.mem_filter.mp hm).2
    have hgap : ∀ i ∈ Finset.univ.filter (fun i : Fin N => K1 < β' * eB i),
        (K1 / 2) ^ 2 ≤ (β' * eB i - (1 - δ) * (β' * eN m)) ^ 2 := fun i hi => by
      have hi_gt : K1 < β' * eB i := (Finset.mem_filter.mp hi).2
      have h1 : (1 - δ) * (β' * eN m) ≤ K1 / 2 :=
        (mul_le_of_le_one_left (mul_nonneg hβ' (heN_nn m)) (by linarith)).trans hm_le
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hres : ∀ i : Fin N,
        (β' * eB i - (1 - δ) * (β' * eN m)) * (∑ x, ψ m x * φ i x) =
          -α * ∑ x, (β' * HV (ψ m) x) * φ i x := fun i => by
      have hsym : ∑ x, ψ m x * (β' * HB (φ i) x) = ∑ x, (β' * HB (ψ m) x) * φ i x := by
        have h := hB_sym (ψ m) (φ i)
        calc ∑ x, ψ m x * (β' * HB (φ i) x) = β' * ∑ x, ψ m x * HB (φ i) x := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = β' * ∑ x, HB (ψ m) x * φ i x := by rw [h]
          _ = ∑ x, (β' * HB (ψ m) x) * φ i x := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hL : ∑ x, ψ m x * (β' * HB (φ i) x) = (β' * eB i) * ∑ x, ψ m x * φ i x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [hφ_eig i x]; ring
      have hR : ∑ x, (β' * HB (ψ m) x) * φ i x =
          (1 - δ) * (β' * eN m) * (∑ x, ψ m x * φ i x) - α * ∑ x, (β' * HV (ψ m) x) * φ i x := by
        simp_rw [hrel (ψ m), hψ_eig m]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hL, hR] at hsym; linarith only [hsym]
    have hparse : ∑ i : Fin N, (∑ x, (β' * HV (ψ m) x) * φ i x) ^ 2 =
        ∑ x : B, (β' * HV (ψ m) x) ^ 2 := by
      have hp := bφ.sum_sq_inner_right (WithLp.toLp 2 (fun x => β' * HV (ψ m) x))
      have hi : ∀ i, inner ℝ (bφ i) (WithLp.toLp 2 (fun x => β' * HV (ψ m) x)) =
          ∑ x, (β' * HV (ψ m) x) * φ i x := fun i => by
        have hb : bφ i = WithLp.toLp 2 (φ i) := by
          change (OrthonormalBasis.mkOfOrthogonalEqBot hφ_onE _) i = _
          simp [OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
        rw [hb, EuclideanSpace.inner_eq_star_dotProduct]
        rfl
      simp_rw [hi] at hp; rw [EuclideanSpace.norm_sq_eq] at hp
      simpa only [Real.norm_eq_abs, sq_abs] using hp
    have hψ_n : ∑ x : B, ψ m x ^ 2 = 1 := by simpa only [sq, ite_true] using hψ_on m m
    have hsq_bd : (K1 / 2) ^ 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin N => K1 < β' * eB i),
          (∑ x, ψ m x * φ i x) ^ 2 ≤ CV ^ 2 := by
      calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N => K1 < β' * eB i),
                (β' * eB i - (1 - δ) * (β' * eN m)) ^ 2 * (∑ x, ψ m x * φ i x) ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi =>
                mul_le_mul_of_nonneg_right (hgap i hi) (sq_nonneg _)
        _ ≤ ∑ i : Fin N, ((β' * eB i - (1 - δ) * (β' * eN m)) * (∑ x, ψ m x * φ i x)) ^ 2 := by
              simp_rw [← mul_pow]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
        _ = α ^ 2 * ∑ i : Fin N, (∑ x, (β' * HV (ψ m) x) * φ i x) ^ 2 := by
              simp_rw [hres, mul_pow, neg_sq, ← Finset.mul_sum]
        _ = α ^ 2 * ∑ x : B, (β' * HV (ψ m) x) ^ 2 := by rw [hparse]
        _ ≤ 1 * (CV ^ 2 * ∑ x : B, ψ m x ^ 2) :=
              mul_le_mul (by nlinarith) (hV_l2 (ψ m)) (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
        _ = CV ^ 2 := by rw [hψ_n, mul_one, one_mul]
    rw [show (2 * CV / K1) ^ 2 = CV ^ 2 / (K1 / 2) ^ 2 by field_simp, le_div_iff₀ (by positivity)]
    linarith only [hsq_bd]
  -- Expand `u = ∑_{m ∈ Lset} c m * ψ m` and apply Cauchy-Schwarz!
  let c : B → ℝ := fun m => ∑ x, u x * ψ m x
  have hu_exp : ∀ x, u x = ∑ m ∈ Lset, c m * ψ m x := fun x => by
    have hr := bψ.sum_repr' (WithLp.toLp 2 u)
    have hx := congr_fun (congrArg WithLp.ofLp hr) x
    have hc_eq : ∀ m, inner ℝ (bψ m) (WithLp.toLp 2 u) = c m := fun m => by
      simp [c, bψ, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hfull : u x = ∑ m : B, c m * ψ m x := by
      have hx' := hx.symm
      rw [WithLp.ofLp_sum, Finset.sum_apply] at hx'
      refine hx'.trans (Finset.sum_congr rfl fun m _ => ?_)
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hc_eq m]
      simp [bψ, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
    rw [hfull, ← Finset.sum_subset (Finset.subset_univ Lset)]
    intro m _ hnm
    have hgt : K1 / 2 < β' * eN m := by
      simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnm; exact hnm
    simp [c, hu_supp m hgt]
  have hc_norm : ∑ m ∈ Lset, c m ^ 2 = ∑ x, u x ^ 2 := by
    have hp := bψ.sum_sq_inner_right (WithLp.toLp 2 u)
    have hc_eq : ∀ m, inner ℝ (bψ m) (WithLp.toLp 2 u) = c m := fun m => by
      have hb : bψ m = WithLp.toLp 2 (ψ m) := by
        change (OrthonormalBasis.mkOfOrthogonalEqBot hψ_onE _) m = _
        simp [OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
      rw [hb, EuclideanSpace.inner_eq_star_dotProduct]
      rfl
    simp_rw [hc_eq] at hp; rw [EuclideanSpace.norm_sq_eq] at hp
    have hfull : ∑ m : B, c m ^ 2 = ∑ x, u x ^ 2 := by simpa only [Real.norm_eq_abs, sq_abs] using hp
    rw [← hfull, ← Finset.sum_subset (Finset.subset_univ Lset)]
    intro m _ hnm
    have hgt : K1 / 2 < β' * eN m := by
      simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnm; exact hnm
    simp [c, hu_supp m hgt]
  have hcs : ∀ i : Fin N, (∑ x, u x * φ i x) ^ 2 ≤
      (∑ m ∈ Lset, c m ^ 2) * ∑ m ∈ Lset, (∑ x, ψ m x * φ i x) ^ 2 := fun i => by
    have he : ∑ x, u x * φ i x = ∑ m ∈ Lset, c m * ∑ x, ψ m x * φ i x := by
      conv_lhs => arg 2; ext x; rw [hu_exp x, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he]; exact Finset.sum_mul_sq_le_sq_mul_sq Lset c (fun m => ∑ x, ψ m x * φ i x)
  calc ∑ i ∈ Finset.univ.filter (fun i : Fin N => K1 < β' * eB i), (∑ x, u x * φ i x) ^ 2
      ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N => K1 < β' * eB i),
          (∑ x, u x ^ 2) * ∑ m ∈ Lset, (∑ x, ψ m x * φ i x) ^ 2 :=
        Finset.sum_le_sum fun i _ => by rw [← hc_norm]; exact hcs i
    _ = (∑ x, u x ^ 2) * ∑ m ∈ Lset,
          ∑ i ∈ Finset.univ.filter (fun i : Fin N => K1 < β' * eB i), (∑ x, ψ m x * φ i x) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (∑ x, u x ^ 2) * ∑ _m ∈ Lset, (2 * CV / K1) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => hmode m hm)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = (Lset.card : ℝ) * (2 * CV / K1) ^ 2 * ∑ x, u x ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

end Box1PBounds

end FerroHelix
