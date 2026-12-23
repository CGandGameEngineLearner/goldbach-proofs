import Conjectures.ArxivProblems.KuperbergArea.Defs

namespace KuperbergArea

/-! ### Constants, Numerical Bounds, and Elementary Algebraic Helpers -/

noncomputable def P5 : ℝ := phiGold + 2 * z5

noncomputable def Q5 : ℝ := 5 * z5 * (phiGold + z5)

lemma sqrt5_eq_two_gGold_add_one : Real.sqrt 5 = 2 * gGold + 1 := by
  unfold gGold; ring

lemma gGold_cube : gGold ^ 3 = 2 * gGold - 1 := by
  have h := gGold_sq
  nlinarith

lemma gGold_pow4 : gGold ^ 4 = 2 - 3 * gGold := by
  have h := gGold_sq
  have h3 := gGold_cube
  nlinarith

lemma gGold_gt : (61803395 / 100000000 : ℝ) < gGold := by
  unfold gGold
  linarith [sqrt5_gt]

lemma gGold_lt : gGold < (61803400 / 100000000 : ℝ) := by
  unfold gGold
  linarith [sqrt5_lt]

lemma phiGold_gt : (161803395 / 100000000 : ℝ) < phiGold := by
  unfold phiGold
  linarith [gGold_gt]

lemma phiGold_lt : phiGold < (161803400 / 100000000 : ℝ) := by
  unfold phiGold
  linarith [gGold_lt]

lemma S5_gt : (361803395 / 100000000 : ℝ) < S5 := by
  unfold S5
  linarith [gGold_gt]

lemma S5_lt : S5 < (361803400 / 100000000 : ℝ) := by
  unfold S5
  linarith [gGold_lt]

lemma n5_gt : (47360679 / 10000000 : ℝ) < n5 := by
  unfold n5
  linarith [gGold_gt]

lemma n5_lt : n5 < (47360680 / 10000000 : ℝ) := by
  unfold n5
  linarith [gGold_lt]

lemma n5_pos : 0 < n5 := by
  linarith [n5_gt]

lemma P5_gt : (214603395 / 100000000 : ℝ) < P5 := by
  unfold P5 z5
  linarith [phiGold_gt]

lemma P5_lt : P5 < (214603400 / 100000000 : ℝ) := by
  unfold P5 z5
  linarith [phiGold_lt]

lemma P5_pos : 0 < P5 := by
  linarith [P5_gt]

lemma Q5_gt : (24842848 / 10000000 : ℝ) < Q5 := by
  unfold Q5 z5
  linarith [phiGold_gt]

lemma Q5_lt : Q5 < (24842849 / 10000000 : ℝ) := by
  unfold Q5 z5
  linarith [phiGold_lt]

lemma Q5_pos : 0 < Q5 := by
  linarith [Q5_gt]

lemma kappa_gt : (13416407 / 10000000 : ℝ) < kappa := by
  unfold kappa
  rw [lt_div_iff₀ sqrt5_pos]
  linarith [sqrt5_lt]

lemma kappa_lt : kappa < (13416409 / 10000000 : ℝ) := by
  unfold kappa
  rw [div_lt_iff₀ sqrt5_pos]
  linarith [sqrt5_gt]

lemma five_z5_sub_lt_Q5_div_P5 : 5 * z5 - 163 / 1000 < Q5 / P5 := by
  rw [lt_div_iff₀ P5_pos]
  unfold z5
  nlinarith [P5_lt, Q5_gt]

lemma Q5_div_P5_lt : Q5 / P5 < 1158 / 1000 := by
  rw [div_lt_iff₀ P5_pos]
  nlinarith [P5_gt, Q5_lt]

lemma two_Q5_div_P5_lt_two_P5 : 2 * Q5 / P5 < 2 * P5 := by
  rw [div_lt_iff₀ P5_pos]
  nlinarith [P5_gt, Q5_lt]

lemma quad_138_gt_Q5 : Q5 < (138 / 100) * P5 - (138 / 100) ^ 2 / 4 := by
  nlinarith [P5_gt, Q5_lt]

/-- Pure algebraic concavity criterion for a cubic on `[x0, x1]`. -/
lemma cubic_chord_nonneg {a3 a2 a1 a0 x0 x1 x : ℝ}
    (hx0 : x0 ≤ x) (hx1 : x ≤ x1)
    (h0 : 0 ≤ a3 * x0 ^ 3 + a2 * x0 ^ 2 + a1 * x0 + a0)
    (h1 : 0 ≤ a3 * x1 ^ 3 + a2 * x1 ^ 2 + a1 * x1 + a0)
    (hc0 : 6 * a3 * x0 + 2 * a2 ≤ 0)
    (hc1 : 6 * a3 * x1 + 2 * a2 ≤ 0) :
    0 ≤ a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0 := by
  rcases eq_or_lt_of_le (le_trans hx0 hx1) with hEq | hLt
  · have hx : x = x0 := le_antisymm (hEq ▸ hx1) hx0
    simpa [hx] using h0
  · have hcx : 6 * a3 * x + 2 * a2 ≤ 0 := by
      have hdiff : (x1 - x0) * (6 * a3 * x + 2 * a2) =
          (x1 - x) * (6 * a3 * x0 + 2 * a2) + (x - x0) * (6 * a3 * x1 + 2 * a2) := by ring
      have hle : (x1 - x0) * (6 * a3 * x + 2 * a2) ≤ 0 := by
        rw [hdiff]
        nlinarith
      nlinarith
    have hcoeff : 0 ≤ -(a2 + a3 * (x + x0 + x1)) := by linarith
    have hid : (x1 - x0) * (a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0) =
        (x1 - x) * (a3 * x0 ^ 3 + a2 * x0 ^ 2 + a1 * x0 + a0)
        + (x - x0) * (a3 * x1 ^ 3 + a2 * x1 ^ 2 + a1 * x1 + a0)
        + (x1 - x0) * (x - x0) * (x1 - x) * (-(a2 + a3 * (x + x0 + x1))) := by ring
    have hprod : 0 ≤ (x1 - x0) * (x - x0) * (x1 - x) * (-(a2 + a3 * (x + x0 + x1))) := by
      have h12 : 0 ≤ (x1 - x0) * (x - x0) := mul_nonneg (sub_nonneg.mpr (le_of_lt hLt)) (sub_nonneg.mpr hx0)
      have h123 : 0 ≤ (x1 - x0) * (x - x0) * (x1 - x) := mul_nonneg h12 (sub_nonneg.mpr hx1)
      exact mul_nonneg h123 hcoeff
    have hpos : 0 ≤ (x1 - x0) * (a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0) := by
      rw [hid]
      nlinarith
    nlinarith

/-- Elementary rational bound used at the corners `(H, 0)` and `(0, H)` in Section 5.5. -/
theorem aux_phi_bound (x : ℝ) (hx : 0 ≤ x) :
    (665 / 1000) * r5 * x / (736 / 1000 + x) ≤ (32 / 1000) * (x + 95 / 100) ^ 2 := by
  have hden : (0 : ℝ) < 736 / 1000 + x := by linarith
  have h1 : (665 / 1000) * r5 * x ≤ (224 / 10000) * (4 * x + 1) * (736 / 1000 + x) := by
    unfold r5
    nlinarith [sq_nonneg (x - 4284 / 10000)]
  have h2 : (224 / 10000) * (4 * x + 1) ≤ (32 / 1000) * (x + 95 / 100) ^ 2 := by
    nlinarith [sq_nonneg (x - 45 / 100)]
  rw [div_le_iff₀ hden]
  calc
    (665 / 1000) * r5 * x ≤ (224 / 10000) * (4 * x + 1) * (736 / 1000 + x) := h1
    _ ≤ (32 / 1000) * (x + 95 / 100) ^ 2 * (736 / 1000 + x) := by
      exact mul_le_mul_of_nonneg_right h2 (le_of_lt hden)

/-! ### Pure Algebraic Pentagon Identity Helper -/

theorem pentagon_sum_identity (D T : Fin 5 → ℝ)
    (hT : ∀ i : Fin 5, T i = gGold - (D i - 1) - (D (i + 1) - 1) - (D (i - 2) - 1))
    (hdet : ∀ i : Fin 5, D i * D (i + 2) = T i * T (i + 1) + T (i - 2) * D (i + 1)) :
    S5 * (∑ i : Fin 5, D i) = S5 ^ 2 + ∑ i : Fin 5, D i * D (i + 1) := by
  have h0 := hdet 0
  have hT0 := hT 0
  have hT1 := hT 1
  have hT3 := hT 3
  have hsub : (0 : Fin 5) - 2 = 3 := by decide
  have h01 : (0 : Fin 5) + 1 = 1 := by decide
  have h02 : (0 : Fin 5) + 2 = 2 := by decide
  have h11 : (1 : Fin 5) + 1 = 2 := by decide
  have h1m2 : (1 : Fin 5) - 2 = 4 := by decide
  have h31 : (3 : Fin 5) + 1 = 4 := by decide
  have h3m2 : (3 : Fin 5) - 2 = 1 := by decide
  simp only [hsub, h01, h02, h11, h1m2, h31, h3m2] at h0 hT0 hT1 hT3
  simp only [Fin.sum_univ_five, Fin.isValue]
  have h41 : (4 : Fin 5) + 1 = 0 := by decide
  have h21 : (2 : Fin 5) + 1 = 3 := by decide
  simp only [h01, h11, h21, h31, h41]
  unfold S5
  rw [hT0, hT1, hT3] at h0
  linear_combination h0

theorem pentagon_alpha_sum_eq_gGold_mul (D T : Fin 5 → ℝ)
    (hT : ∀ i : Fin 5, T i = gGold - (D i - 1) - (D (i + 1) - 1) - (D (i - 2) - 1))
    (hdet : ∀ i : Fin 5, D i * D (i + 2) = T i * T (i + 1) + T (i - 2) * D (i + 1)) :
    ∑ i : Fin 5, (D i - 1) = gGold * ∑ i : Fin 5, (D i - 1) * (D (i + 1) - 1) := by
  have hsum := pentagon_sum_identity D T hT hdet
  simp only [Fin.sum_univ_five, Fin.isValue] at hsum ⊢
  have h01 : (0 : Fin 5) + 1 = 1 := by decide
  have h11 : (1 : Fin 5) + 1 = 2 := by decide
  have h21 : (2 : Fin 5) + 1 = 3 := by decide
  have h31 : (3 : Fin 5) + 1 = 4 := by decide
  have h41 : (4 : Fin 5) + 1 = 0 := by decide
  simp only [h01, h11, h21, h31, h41] at hsum ⊢
  have hphi : phiGold * (∑ i : Fin 5, (D i - 1)) = ∑ i : Fin 5, (D i - 1) * (D (i + 1) - 1) := by
    simp only [Fin.sum_univ_five, Fin.isValue, h01, h11, h21, h31, h41]
    unfold S5 at hsum
    unfold phiGold
    linear_combination hsum + gGold_sq
  simp only [Fin.sum_univ_five, Fin.isValue, h01, h11, h21, h31, h41] at hphi
  calc
    (D 0 - 1) + (D 1 - 1) + (D 2 - 1) + (D 3 - 1) + (D 4 - 1)
        = (phiGold * gGold) * ((D 0 - 1) + (D 1 - 1) + (D 2 - 1) + (D 3 - 1) + (D 4 - 1)) := by
          rw [phiGold_mul_gGold, one_mul]
    _ = gGold * (phiGold * ((D 0 - 1) + (D 1 - 1) + (D 2 - 1) + (D 3 - 1) + (D 4 - 1))) := by ring
    _ = gGold * ((D 0 - 1) * (D 1 - 1) + (D 1 - 1) * (D 2 - 1) + (D 2 - 1) * (D 3 - 1) +
          (D 3 - 1) * (D 4 - 1) + (D 4 - 1) * (D 0 - 1)) := by rw [hphi]

/-! ### Definitions and Dihedral Symmetries on `PentagonEars` -/

namespace PentagonEars

def D (E : PentagonEars) (i : Fin 5) : ℝ := 1 + E.α i

noncomputable def x (E : PentagonEars) (i : Fin 5) : ℝ := E.α i + z5

noncomputable def T (E : PentagonEars) (i : Fin 5) : ℝ :=
  gGold - E.α i - E.α (i + 1) - E.α (i - 2)

def M (E : PentagonEars) : ℝ := ∑ i : Fin 5, (E.α i) ^ 2

def N (E : PentagonEars) : ℝ := ∑ i : Fin 5, E.α i * E.α (i + 1)

def ell (E : PentagonEars) : ℝ := ∑ i : Fin 5, E.α i

noncomputable def X (E : PentagonEars) : ℝ := ∑ i : Fin 5, E.x i

noncomputable def Pi (E : PentagonEars) : ℝ := ∑ i : Fin 5, E.x i * E.x (i + 1)

noncomputable def Rminus (E : PentagonEars) (i : Fin 5) : ℝ := S5 - E.D i - E.D (i - 2)

noncomputable def Rplus (E : PentagonEars) (i : Fin 5) : ℝ := S5 - E.D i - E.D (i + 2)

noncomputable def w (E : PentagonEars) (i : Fin 5) : ℝ :=
  ((S5 - E.D i) ^ 2 - (1 / 2) * E.D (i - 2) * E.D (i + 2) - gGold * E.Rminus i * E.Rplus i) / n5

noncomputable def Cstar (E : PentagonEars) : ℝ := (kappa / 2) * ∑ i : Fin 5, E.w i

noncomputable def Qquad (E : PentagonEars) : ℝ := (395 / 1000) * E.M - (615 / 1000) * E.N

noncomputable def A0 (E : PentagonEars) (i : Fin 5) : ℝ :=
  S5 / 2 + (E.D i / 2) * (E.D (i + 1) / E.Rminus i + E.D (i - 1) / E.Rplus i)

noncomputable def Z (E : PentagonEars) (j : Fin 5) : ℝ :=
  phiGold - E.α (j - 1) - E.α (j + 2)

noncomputable def lam (E : PentagonEars) (j : Fin 5) : ℝ :=
  E.T j / (E.D j * E.D (j + 1))

noncomputable def delta (E : PentagonEars) (j : Fin 5) : ℝ :=
  (E.α (j + 1) - E.α (j + 2)) / ((1 + E.α (j + 1)) * E.Z j)

noncomputable def delta' (E : PentagonEars) (j : Fin 5) : ℝ :=
  (E.α j - E.α (j - 1)) / ((1 + E.α j) * E.Z j)

def sEdge (E : PentagonEars) (j : Fin 5) : ℝ := E.α j + E.α (j + 1)

def wEdge (E : PentagonEars) (j : Fin 5) : ℝ := E.α (j - 1) + E.α (j + 2)

def tEdge (E : PentagonEars) (j : Fin 5) : ℝ := E.α j - E.α (j + 1)

def dEdge (E : PentagonEars) (j : Fin 5) : ℝ := E.α (j - 1) - E.α (j + 2)

noncomputable def hEdge (E : PentagonEars) (j : Fin 5) : ℝ :=
  (E.w (j - 1) + E.w (j + 2)) / 2

noncomputable def l1 (E : PentagonEars) (j : Fin 5) : ℝ :=
  E.w (j - 1) * (S5 - 1 - E.α (j + 2)) - E.hEdge j * (S5 - 1 - E.α (j - 1))

noncomputable def l1' (E : PentagonEars) (j : Fin 5) : ℝ :=
  E.w (j + 2) * (S5 - 1 - E.α (j - 1)) - E.hEdge j * (S5 - 1 - E.α (j + 2))

noncomputable def Dloc (E : PentagonEars) (j : Fin 5) : ℝ :=
  (2 / 100) * (E.dEdge j) ^ 2 + (5 / 1000) * (E.tEdge j) ^ 2

noncomputable def mPlus (E : PentagonEars) (j : Fin 5) : ℝ :=
  E.D j * E.D (j + 1) / (E.D (j + 1) + E.T j)

/-- Cyclic shift of a `PentagonEars` tuple by `k : Fin 5`. -/
def shift (E : PentagonEars) (k : Fin 5) : PentagonEars where
  α := fun i => E.α (i + k)
  hz := fun i => E.hz (i + k)
  hsum := by
    have h1 : (∑ i : Fin 5, E.α (i + k)) = ∑ i : Fin 5, E.α i :=
      Equiv.sum_comp (Equiv.addRight k) E.α
    have h2 : (∑ i : Fin 5, E.α (i + k) * E.α (i + 1 + k)) =
        ∑ i : Fin 5, E.α i * E.α (i + 1) := by
      have heq : (fun i : Fin 5 => E.α (i + k) * E.α (i + 1 + k)) =
          (fun i : Fin 5 => E.α i * E.α (i + 1)) ∘ (Equiv.addRight k) := by
        funext i; simp [add_right_comm]
      rw [heq]
      exact Equiv.sum_comp (Equiv.addRight k) (fun i => E.α i * E.α (i + 1))
    rw [h1, h2]
    exact E.hsum
  hnonadj := fun i => by
    have h1 : i - 1 + k = (i + k) - 1 := by abel
    have h2 : i + 1 + k = (i + k) + 1 := by abel
    simpa only [h1, h2] using E.hnonadj (i + k)

/-- Edge-preserving reflection of a `PentagonEars` tuple fixing edge `j` in reverse orientation. -/
def rev (E : PentagonEars) (j : Fin 5) : PentagonEars where
  α := fun i => E.α (2 * j + 1 - i)
  hz := fun i => E.hz (2 * j + 1 - i)
  hsum := by
    have h1 : (∑ i : Fin 5, E.α (2 * j + 1 - i)) = ∑ i : Fin 5, E.α i :=
      Equiv.sum_comp (Equiv.subLeft (2 * j + 1)) E.α
    have h2 : (∑ i : Fin 5, E.α (2 * j + 1 - i) * E.α (2 * j + 1 - (i + 1))) =
        ∑ i : Fin 5, E.α i * E.α (i + 1) := by
      have ha : (∑ i : Fin 5, E.α (2 * j + 1 - i) * E.α (2 * j + 1 - (i + 1))) =
          ∑ m : Fin 5, E.α m * E.α (m - 1) := by
        have heq : (fun i : Fin 5 => E.α (2 * j + 1 - i) * E.α (2 * j + 1 - (i + 1))) =
            (fun m : Fin 5 => E.α m * E.α (m - 1)) ∘ (Equiv.subLeft (2 * j + 1)) := by
          funext i
          simp only [Function.comp_apply, Equiv.subLeft_apply]
          congr 2
          abel
        rw [heq]
        exact Equiv.sum_comp (Equiv.subLeft (2 * j + 1)) (fun m => E.α m * E.α (m - 1))
      have hb : (∑ m : Fin 5, E.α m * E.α (m - 1)) = ∑ m : Fin 5, E.α (m + 1) * E.α m := by
        have heq : (fun m : Fin 5 => E.α (m + 1) * E.α m) =
            (fun m : Fin 5 => E.α m * E.α (m - 1)) ∘ (Equiv.addRight (1 : Fin 5)) := by
          funext m
          simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right]
        rw [heq]
        exact (Equiv.sum_comp (Equiv.addRight (1 : Fin 5)) (fun m => E.α m * E.α (m - 1))).symm
      rw [ha, hb]
      refine Finset.sum_congr rfl fun m _ => mul_comm _ _
    rw [h1, h2]
    exact E.hsum
  hnonadj := fun i => by
    have h1 : 2 * j + 1 - (i - 1) = (2 * j + 1 - i) + 1 := by abel
    have h2 : 2 * j + 1 - (i + 1) = (2 * j + 1 - i) - 1 := by abel
    rw [h1, h2]
    linarith [E.hnonadj (2 * j + 1 - i)]

lemma shift_D (E : PentagonEars) (k i : Fin 5) : (E.shift k).D i = E.D (i + k) := rfl

lemma shift_x (E : PentagonEars) (k i : Fin 5) : (E.shift k).x i = E.x (i + k) := rfl

lemma shift_T (E : PentagonEars) (k i : Fin 5) : (E.shift k).T i = E.T (i + k) := by
  unfold T shift
  have h1 : i + 1 + k = i + k + 1 := by abel
  have h2 : i - 2 + k = i + k - 2 := by abel
  simp only [h1, h2]

lemma shift_Rminus (E : PentagonEars) (k i : Fin 5) :
    (E.shift k).Rminus i = E.Rminus (i + k) := by
  unfold Rminus D shift
  have h1 : i - 2 + k = i + k - 2 := by abel
  simp only [h1]

lemma shift_Rplus (E : PentagonEars) (k i : Fin 5) :
    (E.shift k).Rplus i = E.Rplus (i + k) := by
  unfold Rplus D shift
  have h1 : i + 2 + k = i + k + 2 := by abel
  simp only [h1]

lemma shift_w (E : PentagonEars) (k i : Fin 5) : (E.shift k).w i = E.w (i + k) := by
  unfold w
  rw [shift_D, shift_D, shift_D, shift_Rminus, shift_Rplus]
  have h1 : i - 2 + k = i + k - 2 := by abel
  have h2 : i + 2 + k = i + k + 2 := by abel
  simp only [h1, h2]

lemma shift_X (E : PentagonEars) (k : Fin 5) : (E.shift k).X = E.X := by
  unfold X
  exact Equiv.sum_comp (Equiv.addRight k) E.x

lemma shift_ell (E : PentagonEars) (k : Fin 5) : (E.shift k).ell = E.ell := by
  unfold ell
  exact Equiv.sum_comp (Equiv.addRight k) E.α

lemma rev_D (E : PentagonEars) (j i : Fin 5) : (E.rev j).D i = E.D (2 * j + 1 - i) := rfl

lemma rev_Rminus (E : PentagonEars) (j i : Fin 5) :
    (E.rev j).Rminus i = E.Rplus (2 * j + 1 - i) := by
  unfold Rminus Rplus D rev
  have h1 : 2 * j + 1 - (i - 2) = (2 * j + 1 - i) + 2 := by abel
  simp only [h1]

lemma rev_Rplus (E : PentagonEars) (j i : Fin 5) :
    (E.rev j).Rplus i = E.Rminus (2 * j + 1 - i) := by
  unfold Rminus Rplus D rev
  have h1 : 2 * j + 1 - (i + 2) = (2 * j + 1 - i) - 2 := by abel
  simp only [h1]

lemma rev_w (E : PentagonEars) (j i : Fin 5) : (E.rev j).w i = E.w (2 * j + 1 - i) := by
  unfold w
  rw [rev_D, rev_D, rev_D, rev_Rminus, rev_Rplus]
  have h1 : 2 * j + 1 - (i - 2) = (2 * j + 1 - i) + 2 := by abel
  have h2 : 2 * j + 1 - (i + 2) = (2 * j + 1 - i) - 2 := by abel
  simp only [h1, h2]
  ring

lemma rev_Z (E : PentagonEars) (j : Fin 5) : (E.rev j).Z j = E.Z j := by
  unfold Z rev
  have h1 : 2 * j + 1 - (j - 1) = j + 2 := by fin_cases j <;> decide
  have h2 : 2 * j + 1 - (j + 2) = j - 1 := by fin_cases j <;> decide
  simp only [h1, h2]
  ring

lemma rev_T (E : PentagonEars) (j : Fin 5) : (E.rev j).T j = E.T j := by
  unfold T rev
  have h0 : 2 * j + 1 - j = j + 1 := by fin_cases j <;> decide
  have h1 : 2 * j + 1 - (j + 1) = j := by fin_cases j <;> decide
  have h2 : 2 * j + 1 - (j - 2) = j - 2 := by fin_cases j <;> decide
  simp only [h0, h1, h2]
  ring

lemma rev_delta (E : PentagonEars) (j : Fin 5) : (E.rev j).delta j = E.delta' j := by
  unfold delta delta'
  rw [rev_Z]
  unfold rev
  have h1 : 2 * j + 1 - (j + 1) = j := by fin_cases j <;> decide
  have h2 : 2 * j + 1 - (j + 2) = j - 1 := by fin_cases j <;> decide
  simp only [h1, h2]

lemma rev_delta' (E : PentagonEars) (j : Fin 5) : (E.rev j).delta' j = E.delta j := by
  unfold delta delta'
  rw [rev_Z]
  unfold rev
  have h1 : 2 * j + 1 - j = j + 1 := by fin_cases j <;> decide
  have h2 : 2 * j + 1 - (j - 1) = j + 2 := by fin_cases j <;> decide
  simp only [h1, h2]

/-! ### Section 5.1 Bounds `(5.4)` -/

lemma x_nonneg (E : PentagonEars) (i : Fin 5) : 0 ≤ E.x i := by
  unfold x
  linarith [E.hz i]

lemma X_eq_ell_add (E : PentagonEars) : E.X = E.ell + 5 * z5 := by
  unfold X ell x
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]

lemma ell_eq_gGold_mul_N (E : PentagonEars) : E.ell = gGold * E.N := E.hsum

lemma N_eq_phiGold_mul_ell (E : PentagonEars) : E.N = phiGold * E.ell := by
  rw [E.ell_eq_gGold_mul_N]
  calc
    E.N = (phiGold * gGold) * E.N := by rw [phiGold_mul_gGold, one_mul]
    _ = phiGold * (gGold * E.N) := by ring

lemma Pi_eq (E : PentagonEars) : E.Pi = P5 * E.X - Q5 := by
  have hshift : (∑ i : Fin 5, E.α (i + 1)) = E.ell := by
    unfold ell
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin 5)) E.α
  have hPi : E.Pi = E.N + 2 * z5 * E.ell + 5 * z5 ^ 2 := by
    unfold Pi x
    have hsplit : (∑ i : Fin 5, (E.α i + z5) * (E.α (i + 1) + z5)) =
        (∑ i : Fin 5, E.α i * E.α (i + 1))
        + z5 * (∑ i : Fin 5, E.α i)
        + z5 * (∑ i : Fin 5, E.α (i + 1))
        + ∑ _i : Fin 5, z5 ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, hshift]
    unfold N ell
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hPi, E.N_eq_phiGold_mul_ell, E.X_eq_ell_add]
  unfold P5 Q5
  ring

lemma Pi_nonneg (E : PentagonEars) : 0 ≤ E.Pi := by
  unfold Pi
  exact Finset.sum_nonneg fun i _ => mul_nonneg (E.x_nonneg i) (E.x_nonneg (i + 1))

lemma Q5_div_P5_le_X (E : PentagonEars) : Q5 / P5 ≤ E.X := by
  rw [div_le_iff₀ P5_pos]
  linarith [E.Pi_nonneg, E.Pi_eq]

lemma two_mul_Pi_le (E : PentagonEars) : 2 * E.Pi ≤ P5 * E.X := by
  have hterm : ∀ i : Fin 5, E.x i * (E.x (i - 1) + E.x (i + 1)) ≤ E.x i * P5 := fun i => by
    have hna : E.x (i - 1) + E.x (i + 1) ≤ P5 := E.hnonadj i
    exact mul_le_mul_of_nonneg_left hna (E.x_nonneg i)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  have hleft : (∑ i : Fin 5, E.x i * (E.x (i - 1) + E.x (i + 1))) = 2 * E.Pi := by
    have h1 : (∑ i : Fin 5, E.x i * (E.x (i - 1) + E.x (i + 1))) =
        (∑ i : Fin 5, E.x i * E.x (i - 1)) + (∑ i : Fin 5, E.x i * E.x (i + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : (∑ i : Fin 5, E.x i * E.x (i - 1)) = E.Pi := by
      unfold Pi
      have h3 : (∑ i : Fin 5, E.x (i + 1) * E.x i) = ∑ i : Fin 5, E.x i * E.x (i - 1) := by
        have heq : (fun i : Fin 5 => E.x (i + 1) * E.x i) =
            (fun i : Fin 5 => E.x i * E.x (i - 1)) ∘ (Equiv.addRight (1 : Fin 5)) := by
          funext i
          simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right]
        rw [heq]
        exact Equiv.sum_comp (Equiv.addRight (1 : Fin 5)) (fun i => E.x i * E.x (i - 1))
      rw [← h3]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, h2]
    unfold Pi
    ring
  have hright : (∑ i : Fin 5, E.x i * P5) = P5 * E.X := by
    unfold X
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  linarith

lemma X_le_two_Q5_div_P5 (E : PentagonEars) : E.X ≤ 2 * Q5 / P5 := by
  rw [le_div_iff₀ P5_pos]
  linarith [E.two_mul_Pi_le, E.Pi_eq]

lemma four_mul_Pi_le_X_sq (E : PentagonEars) : 4 * E.Pi ≤ E.X ^ 2 := by
  unfold Pi X
  simp only [Fin.sum_univ_five, Fin.isValue]
  have h01 : (0 : Fin 5) + 1 = 1 := by decide
  have h11 : (1 : Fin 5) + 1 = 2 := by decide
  have h21 : (2 : Fin 5) + 1 = 3 := by decide
  have h31 : (3 : Fin 5) + 1 = 4 := by decide
  have h41 : (4 : Fin 5) + 1 = 0 := by decide
  simp only [h01, h11, h21, h31, h41]
  have hx0 := E.x_nonneg 0
  have hx1 := E.x_nonneg 1
  have hx2 := E.x_nonneg 2
  have hx3 := E.x_nonneg 3
  have hx4 := E.x_nonneg 4
  rcases le_total (E.x 4) (E.x 0) with hle | hle
  · nlinarith [sq_nonneg (E.x 0 + E.x 2 - E.x 1 - E.x 3 - E.x 4),
      mul_nonneg hx3 (sub_nonneg.mpr hle), mul_nonneg hx4 hx2]
  · nlinarith [sq_nonneg (E.x 4 + E.x 2 - E.x 3 - E.x 1 - E.x 0),
      mul_nonneg hx1 (sub_nonneg.mpr hle), mul_nonneg hx0 hx2]

theorem ell_gt (E : PentagonEars) : -163 / 1000 < E.ell := by
  linarith [E.Q5_div_P5_le_X, five_z5_sub_lt_Q5_div_P5, E.X_eq_ell_add]

theorem X_lt (E : PentagonEars) : E.X < 138 / 100 := by
  have hQ : P5 * E.X - E.X ^ 2 / 4 ≤ Q5 := by
    linarith [E.Pi_eq, E.four_mul_Pi_le_X_sq]
  have hX2P : E.X < 2 * P5 := lt_of_le_of_lt E.X_le_two_Q5_div_P5 two_Q5_div_P5_lt_two_P5
  have hpos : 0 < P5 - (E.X + 138 / 100) / 4 := by
    linarith [P5_gt]
  have hprod : (E.X - 138 / 100) * (P5 - (E.X + 138 / 100) / 4) < 0 := by
    have hfac : (E.X - 138 / 100) * (P5 - (E.X + 138 / 100) / 4) =
        (P5 * E.X - E.X ^ 2 / 4) - ((138 / 100) * P5 - (138 / 100) ^ 2 / 4) := by ring
    rw [hfac]
    linarith [quad_138_gt_Q5]
  nlinarith

theorem X_lt_P5 (E : PentagonEars) : E.X < P5 := by
  linarith [E.X_lt, P5_gt]

theorem ell_lt (E : PentagonEars) : E.ell < 6 / 100 := by
  have h := E.X_lt
  rw [E.X_eq_ell_add] at h
  unfold z5 at h
  linarith

theorem T_ge (E : PentagonEars) (i : Fin 5) : gGold + 3 * z5 - E.X ≤ E.T i := by
  suffices h : ∀ F : PentagonEars, gGold + 3 * z5 - F.X ≤ F.T 0 by
    have h0 := h (E.shift i)
    rw [shift_X, shift_T, zero_add] at h0
    exact h0
  intro F
  unfold T X x
  simp only [Fin.sum_univ_five, Fin.isValue]
  have h01 : (0 : Fin 5) + 1 = 1 := by decide
  have h0m2 : (0 : Fin 5) - 2 = 3 := by decide
  simp only [h01, h0m2]
  have hx2 := F.x_nonneg 2
  have hx4 := F.x_nonneg 4
  unfold x at hx2 hx4
  linarith

theorem T_pos (E : PentagonEars) (i : Fin 5) : 0 < E.T i := by
  have h1 := E.T_ge i
  have h2 := E.X_lt
  unfold z5 at h1
  linarith [gGold_gt]

theorem x_add_x_nonadj_le (E : PentagonEars) (i : Fin 5) :
    E.x i + E.x (i + 2) ≤ Q5 / P5 := by
  suffices h : ∀ F : PentagonEars, F.x 0 + F.x 2 ≤ Q5 / P5 by
    have h0 := h (E.shift i)
    rw [shift_x, shift_x, zero_add] at h0
    simpa [add_comm] using h0
  intro F
  have hPi_le : F.Pi ≤ F.X * (F.X - F.x 0 - F.x 2) := by
    unfold Pi X
    simp only [Fin.sum_univ_five, Fin.isValue]
    have h01 : (0 : Fin 5) + 1 = 1 := by decide
    have h11 : (1 : Fin 5) + 1 = 2 := by decide
    have h21 : (2 : Fin 5) + 1 = 3 := by decide
    have h31 : (3 : Fin 5) + 1 = 4 := by decide
    have h41 : (4 : Fin 5) + 1 = 0 := by decide
    simp only [h01, h11, h21, h31, h41]
    have hx0 := F.x_nonneg 0
    have hx1 := F.x_nonneg 1
    have hx2 := F.x_nonneg 2
    have hx3 := F.x_nonneg 3
    have hx4 := F.x_nonneg 4
    nlinarith [sq_nonneg (F.x 1), sq_nonneg (F.x 3), sq_nonneg (F.x 4),
      mul_nonneg hx0 hx3, mul_nonneg hx1 hx3, mul_nonneg hx1 hx4,
      mul_nonneg hx2 hx4, mul_nonneg hx3 hx4]
  have hrem_nn : 0 ≤ F.X - F.x 0 - F.x 2 := by
    unfold X
    simp only [Fin.sum_univ_five, Fin.isValue]
    linarith [F.x_nonneg 1, F.x_nonneg 3, F.x_nonneg 4]
  have hPX : F.X * (F.X - F.x 0 - F.x 2) ≤ P5 * (F.X - F.x 0 - F.x 2) :=
    mul_le_mul_of_nonneg_right (le_of_lt F.X_lt_P5) hrem_nn
  rw [le_div_iff₀ P5_pos]
  linarith [F.Pi_eq, hPi_le, hPX]

theorem x_add_x_nonadj_lt (E : PentagonEars) (i : Fin 5) :
    E.x i + E.x (i + 2) < 1158 / 1000 :=
  lt_of_le_of_lt (E.x_add_x_nonadj_le i) Q5_div_P5_lt

theorem x_lt (E : PentagonEars) (i : Fin 5) : E.x i < 1158 / 1000 := by
  linarith [E.x_add_x_nonadj_lt i, E.x_nonneg (i + 2)]

lemma Rminus_eq_P5_sub (E : PentagonEars) (i : Fin 5) :
    E.Rminus i = P5 - (E.x i + E.x (i - 2)) := by
  unfold Rminus D x P5 S5 phiGold
  ring

lemma Rplus_eq_P5_sub (E : PentagonEars) (i : Fin 5) :
    E.Rplus i = P5 - (E.x i + E.x (i + 2)) := by
  unfold Rplus D x P5 S5 phiGold
  ring

theorem Rminus_pos (E : PentagonEars) (i : Fin 5) : 0 < E.Rminus i := by
  rw [E.Rminus_eq_P5_sub]
  have h := E.x_add_x_nonadj_lt (i - 2)
  have hsub : i - 2 + 2 = i := by abel
  rw [hsub] at h
  linarith [P5_gt]

theorem Rplus_pos (E : PentagonEars) (i : Fin 5) : 0 < E.Rplus i := by
  rw [E.Rplus_eq_P5_sub]
  linarith [E.x_add_x_nonadj_lt i, P5_gt]

theorem D_ge (E : PentagonEars) (i : Fin 5) : 1 - z5 ≤ E.D i := by
  unfold D
  linarith [E.hz i]

theorem D_pos (E : PentagonEars) (i : Fin 5) : 0 < E.D i := by
  have h := E.D_ge i
  unfold z5 at h
  linarith

lemma Z_eq_Rminus (E : PentagonEars) (j : Fin 5) : E.Z j = E.Rminus (j - 1) := by
  unfold Z Rminus D S5 phiGold
  have hsub : j - 1 - 2 = j + 2 := by
    have h5 : (5 : Fin 5) = 0 := by decide
    calc
      j - 1 - 2 = j + 2 - 5 := by abel
      _ = j + 2 := by rw [h5, sub_zero]
  rw [hsub]
  ring

lemma Z_eq_Rplus (E : PentagonEars) (j : Fin 5) : E.Z j = E.Rplus (j + 2) := by
  unfold Z Rplus D S5 phiGold
  have hsub : j + 2 + 2 = j - 1 := by
    have h5 : (5 : Fin 5) = 0 := by decide
    calc
      j + 2 + 2 = j - 1 + 5 := by abel
      _ = j - 1 := by rw [h5, add_zero]
  rw [hsub]
  ring

theorem Z_pos (E : PentagonEars) (j : Fin 5) : 0 < E.Z j := by
  rw [E.Z_eq_Rminus]
  exact E.Rminus_pos (j - 1)

lemma D_add_T_eq_Rminus (E : PentagonEars) (j : Fin 5) :
    E.D (j + 1) + E.T j = E.Rminus j := by
  unfold Rminus D T S5
  ring

theorem D_add_T_pos (E : PentagonEars) (j : Fin 5) : 0 < E.D (j + 1) + E.T j := by
  rw [E.D_add_T_eq_Rminus]
  exact E.Rminus_pos j

/-! ### Lemma 5.2: Weight Bounds and Weighted Pentagon Inequality -/

private lemma adj_pair_bound (E : PentagonEars) (i : Fin 5) :
    P5 * (E.x (i - 2) + E.x (i + 2)) ≤ Q5 + E.x (i - 2) * E.x (i + 2) := by
  suffices h : ∀ F : PentagonEars, P5 * (F.x 3 + F.x 2) ≤ Q5 + F.x 3 * F.x 2 by
    have h0 := h (E.shift i)
    rw [shift_x, shift_x] at h0
    have h3 : (3 : Fin 5) + i = i - 2 := by fin_cases i <;> decide
    have h2 : (2 : Fin 5) + i = i + 2 := by fin_cases i <;> decide
    rwa [h3, h2] at h0
  intro F
  have hPi_le : F.Pi - F.x 3 * F.x 2 ≤ F.X * (F.X - F.x 3 - F.x 2) := by
    unfold Pi X
    simp only [Fin.sum_univ_five, Fin.isValue]
    have h01 : (0 : Fin 5) + 1 = 1 := by decide
    have h11 : (1 : Fin 5) + 1 = 2 := by decide
    have h21 : (2 : Fin 5) + 1 = 3 := by decide
    have h31 : (3 : Fin 5) + 1 = 4 := by decide
    have h41 : (4 : Fin 5) + 1 = 0 := by decide
    simp only [h01, h11, h21, h31, h41]
    have hx0 := F.x_nonneg 0
    have hx1 := F.x_nonneg 1
    have hx2 := F.x_nonneg 2
    have hx3 := F.x_nonneg 3
    have hx4 := F.x_nonneg 4
    nlinarith [sq_nonneg (F.x 0), sq_nonneg (F.x 1), sq_nonneg (F.x 4),
      mul_nonneg hx0 hx1, mul_nonneg hx0 hx2, mul_nonneg hx0 hx3,
      mul_nonneg hx0 hx4, mul_nonneg hx1 hx3, mul_nonneg hx1 hx4,
      mul_nonneg hx2 hx4]
  have hrem_nn : 0 ≤ F.X - F.x 3 - F.x 2 := by
    unfold X
    simp only [Fin.sum_univ_five, Fin.isValue]
    linarith [F.x_nonneg 0, F.x_nonneg 1, F.x_nonneg 4]
  have hPX : F.X * (F.X - F.x 3 - F.x 2) ≤ P5 * (F.X - F.x 3 - F.x 2) :=
    mul_le_mul_of_nonneg_right (le_of_lt F.X_lt_P5) hrem_nn
  linarith [F.Pi_eq, hPi_le, hPX]

private lemma w_expansion (E : PentagonEars) (i : Fin 5) :
    let y0 := 1 - z5
    let C0 := (S5 - y0) ^ 2 - y0 ^ 2 / 2 - gGold * P5 ^ 2
    let A0' := 2 * (S5 - y0 - gGold * P5)
    let B0' := gGold * P5 - y0 / 2
    let xv := E.x i
    let u' := E.x (i - 2)
    let v' := E.x (i + 2)
    n5 * E.w i = C0 - A0' * xv + gGold ^ 2 * xv ^ 2
      + (B0' - gGold * xv) * (u' + v') - (gGold + 1 / 2) * u' * v' := by
  dsimp only
  unfold w
  rw [mul_div_cancel₀ _ (ne_of_gt n5_pos)]
  rw [E.Rminus_eq_P5_sub, E.Rplus_eq_P5_sub]
  have hDi : E.D i = (1 - z5) + E.x i := by unfold D x; ring
  have hDm : E.D (i - 2) = (1 - z5) + E.x (i - 2) := by unfold D x; ring
  have hDp : E.D (i + 2) = (1 - z5) + E.x (i + 2) := by unfold D x; ring
  rw [hDi, hDm, hDp]
  linear_combination -(E.x i) ^ 2 * gGold_sq

private lemma w_tail_bounds (E : PentagonEars) (i : Fin 5) :
    let y0 := 1 - z5
    let B0' := gGold * P5 - y0 / 2
    let xv := E.x i
    let u' := E.x (i - 2)
    let v' := E.x (i + 2)
    0 ≤ (B0' - gGold * xv) * (u' + v') - (gGold + 1 / 2) * u' * v' ∧
      (B0' - gGold * xv) * (u' + v') - (gGold + 1 / 2) * u' * v' ≤ B0' * Q5 / P5 := by
  dsimp only
  set y0 := 1 - z5
  set B0' := gGold * P5 - y0 / 2
  set xv := E.x i
  set u' := E.x (i - 2)
  set v' := E.x (i + 2)
  have hxv : 0 ≤ xv := E.x_nonneg i
  have hu' : 0 ≤ u' := E.x_nonneg (i - 2)
  have hv' : 0 ≤ v' := E.x_nonneg (i + 2)
  have hsum3 : xv + u' + v' ≤ E.X := by
    suffices h : ∀ F : PentagonEars, F.x 0 + F.x 3 + F.x 2 ≤ F.X by
      have h0 := h (E.shift i)
      rw [shift_x, shift_x, shift_x, shift_X, zero_add] at h0
      have h3 : (3 : Fin 5) + i = i - 2 := by fin_cases i <;> decide
      have h2 : (2 : Fin 5) + i = i + 2 := by fin_cases i <;> decide
      rwa [h3, h2] at h0
    intro F
    unfold X
    simp only [Fin.sum_univ_five, Fin.isValue]
    linarith [F.x_nonneg 1, F.x_nonneg 4]
  have hB0_gt : (138 / 100) * gGold < B0' := by
    change (138 / 100) * gGold < gGold * P5 - (1 - z5) / 2
    unfold z5
    nlinarith [gGold_gt, gGold_lt, P5_gt]
  have hB0_pos : 0 < B0' := by
    have : 0 < (138 / 100) * gGold := by positivity [gGold_pos]
    linarith
  constructor
  · have h4uv : 4 * u' * v' ≤ (u' + v') ^ 2 := by nlinarith [sq_nonneg (u' - v')]
    have hg1 : (gGold + 1 / 2) / 4 ≤ gGold := by linarith [gGold_gt]
    have hfac : 0 ≤ B0' - gGold * xv - ((gGold + 1 / 2) / 4) * (u' + v') := by
      have h1 : ((gGold + 1 / 2) / 4) * (u' + v') ≤ gGold * (u' + v') :=
        mul_le_mul_of_nonneg_right hg1 (by linarith)
      have h2 : gGold * (xv + u' + v') < gGold * (138 / 100) :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt hsum3 E.X_lt) gGold_pos
      linarith
    have hmul : 0 ≤ (u' + v') * (B0' - gGold * xv - ((gGold + 1 / 2) / 4) * (u' + v')) :=
      mul_nonneg (by linarith) hfac
    have hgpos : 0 < gGold + 1 / 2 := by linarith [gGold_pos]
    nlinarith
  · have hadj : u' + v' ≤ (Q5 + u' * v') / P5 := by
      rw [le_div_iff₀ P5_pos]
      linarith [E.adj_pair_bound i]
    have hcoef : B0' / P5 ≤ gGold + 1 / 2 := by
      rw [div_le_iff₀ P5_pos]
      change gGold * P5 - (1 - z5) / 2 ≤ (gGold + 1 / 2) * P5
      unfold z5
      nlinarith [P5_gt]
    have h1 : (B0' - gGold * xv) * (u' + v') ≤ B0' * (u' + v') := by
      have hgx : 0 ≤ gGold * xv * (u' + v') :=
        mul_nonneg (mul_nonneg (le_of_lt gGold_pos) hxv) (by linarith)
      nlinarith
    have h2 : B0' * (u' + v') ≤ B0' * ((Q5 + u' * v') / P5) :=
      mul_le_mul_of_nonneg_left hadj (le_of_lt hB0_pos)
    have h3 : (B0' / P5 - (gGold + 1 / 2)) * (u' * v') ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcoef) (mul_nonneg hu' hv')
    have hrew : B0' * ((Q5 + u' * v') / P5) - (gGold + 1 / 2) * u' * v' =
        B0' * Q5 / P5 + (B0' / P5 - (gGold + 1 / 2)) * (u' * v') := by ring
    linarith

theorem w_gt (E : PentagonEars) (i : Fin 5) : 443 / 1000 < E.w i := by
  set y0 := 1 - z5
  set C0 := (S5 - y0) ^ 2 - y0 ^ 2 / 2 - gGold * P5 ^ 2
  set A0' := 2 * (S5 - y0 - gGold * P5)
  have hexp : n5 * E.w i = C0 - A0' * E.x i + gGold ^ 2 * (E.x i) ^ 2 +
      ((gGold * P5 - (1 - z5) / 2 - gGold * E.x i) * (E.x (i - 2) + E.x (i + 2)) -
        (gGold + 1 / 2) * E.x (i - 2) * E.x (i + 2)) := by
    have h := E.w_expansion i
    dsimp only at h
    dsimp only [C0, A0', y0]
    linarith
  have htail := (E.w_tail_bounds i).1
  have hxv_nn : 0 ≤ E.x i := E.x_nonneg i
  have hxv_lt : E.x i < 1158 / 1000 := E.x_lt i
  have hC0_gt : (518893 / 100000 : ℝ) < C0 := by
    change (518893 / 100000 : ℝ) < (S5 - (1 - z5)) ^ 2 - (1 - z5) ^ 2 / 2 - gGold * P5 ^ 2
    unfold S5 P5 phiGold z5
    have hgsq := gGold_sq
    nlinarith [gGold_gt, gGold_lt]
  have hA0_lt : A0' < (311143 / 100000 : ℝ) := by
    change 2 * (S5 - (1 - z5) - gGold * P5) < 311143 / 100000
    unfold S5 P5 phiGold z5
    have hgsq := gGold_sq
    nlinarith [gGold_gt, gGold_lt]
  have hA0_gt : (311142 / 100000 : ℝ) < A0' := by
    change 311142 / 100000 < 2 * (S5 - (1 - z5) - gGold * P5)
    unfold S5 P5 phiGold z5
    have hgsq := gGold_sq
    nlinarith [gGold_gt, gGold_lt]
  have hmono : C0 - A0' * (1158 / 1000) + gGold ^ 2 * (1158 / 1000) ^ 2 ≤
      C0 - A0' * E.x i + gGold ^ 2 * (E.x i) ^ 2 := by
    have hfac : (C0 - A0' * E.x i + gGold ^ 2 * (E.x i) ^ 2) -
        (C0 - A0' * (1158 / 1000) + gGold ^ 2 * (1158 / 1000) ^ 2) =
        (1158 / 1000 - E.x i) * (A0' - gGold ^ 2 * (E.x i + 1158 / 1000)) := by ring
    have h2 : 0 < A0' - gGold ^ 2 * (E.x i + 1158 / 1000) := by
      have hgsq := gGold_sq
      nlinarith [gGold_gt, gGold_lt]
    nlinarith
  have hval : (443 / 1000) * n5 < C0 - A0' * (1158 / 1000) + gGold ^ 2 * (1158 / 1000) ^ 2 := by
    have hgsq := gGold_sq
    nlinarith [n5_lt, gGold_gt, gGold_lt]
  have hnw : (443 / 1000) * n5 < n5 * E.w i := by linarith
  nlinarith [n5_pos]

theorem w_lt (E : PentagonEars) (i : Fin 5) : E.w i < 133 / 100 := by
  set y0 := 1 - z5
  set C0 := (S5 - y0) ^ 2 - y0 ^ 2 / 2 - gGold * P5 ^ 2
  set A0' := 2 * (S5 - y0 - gGold * P5)
  set B0' := gGold * P5 - y0 / 2
  have hexp : n5 * E.w i = C0 - A0' * E.x i + gGold ^ 2 * (E.x i) ^ 2 +
      ((B0' - gGold * E.x i) * (E.x (i - 2) + E.x (i + 2)) -
        (gGold + 1 / 2) * E.x (i - 2) * E.x (i + 2)) := by
    have h := E.w_expansion i
    dsimp only at h
    dsimp only [C0, A0', B0', y0]
    linarith
  have htail : (B0' - gGold * E.x i) * (E.x (i - 2) + E.x (i + 2)) -
      (gGold + 1 / 2) * E.x (i - 2) * E.x (i + 2) ≤ B0' * Q5 / P5 := (E.w_tail_bounds i).2
  have hxv_nn : 0 ≤ E.x i := E.x_nonneg i
  have hxv_lt : E.x i < 1158 / 1000 := E.x_lt i
  have hA0_gt : (311142 / 100000 : ℝ) < A0' := by
    change 311142 / 100000 < 2 * (S5 - (1 - z5) - gGold * P5)
    unfold S5 P5 phiGold z5
    have hgsq := gGold_sq
    nlinarith [gGold_gt, gGold_lt]
  have hquad_le : C0 - A0' * E.x i + gGold ^ 2 * (E.x i) ^ 2 ≤ C0 := by
    have hgsq := gGold_sq
    nlinarith [gGold_gt, gGold_lt]
  have hC0_lt : C0 < (518895 / 100000 : ℝ) := by
    change (S5 - (1 - z5)) ^ 2 - (1 - z5) ^ 2 / 2 - gGold * P5 ^ 2 < 518895 / 100000
    unfold S5 P5 phiGold z5
    have hgsq := gGold_sq
    nlinarith [gGold_gt, gGold_lt]
  have hB0_lt : B0' < (95833 / 100000 : ℝ) := by
    change gGold * P5 - (1 - z5) / 2 < 95833 / 100000
    unfold P5 phiGold z5
    have hgsq := gGold_sq
    nlinarith [gGold_gt, gGold_lt]
  have hB0_pos : 0 < B0' := by
    change 0 < gGold * P5 - (1 - z5) / 2
    unfold P5 phiGold z5
    have hgsq := gGold_sq
    nlinarith [gGold_gt, gGold_lt]
  have hB0QP : B0' * Q5 / P5 < (95833 / 100000) * (1158 / 1000) := by
    have h1 : B0' * (Q5 / P5) < (95833 / 100000) * (1158 / 1000) :=
      mul_lt_mul'' hB0_lt Q5_div_P5_lt (le_of_lt hB0_pos) (div_nonneg (le_of_lt Q5_pos) (le_of_lt P5_pos))
    simpa only [mul_div_assoc] using h1
  have hnw : n5 * E.w i < (133 / 100) * n5 := by
    nlinarith [n5_gt]
  nlinarith [n5_pos]

theorem w_gt_linear (E : PentagonEars) (i : Fin 5) :
    109 / 100 - (2 / 3) * E.x i < E.w i := by
  set y0 := 1 - z5
  set C0 := (S5 - y0) ^ 2 - y0 ^ 2 / 2 - gGold * P5 ^ 2
  set A0' := 2 * (S5 - y0 - gGold * P5)
  have hexp : n5 * E.w i = C0 - A0' * E.x i + gGold ^ 2 * (E.x i) ^ 2 +
      ((gGold * P5 - (1 - z5) / 2 - gGold * E.x i) * (E.x (i - 2) + E.x (i + 2)) -
        (gGold + 1 / 2) * E.x (i - 2) * E.x (i + 2)) := by
    have h := E.w_expansion i
    dsimp only at h
    dsimp only [C0, A0', y0]
    linarith
  have htail := (E.w_tail_bounds i).1
  have hxv_nn : 0 ≤ E.x i := E.x_nonneg i
  have hC0_gt : (109 / 100) * n5 < C0 := by
    change (109 / 100) * n5 < (S5 - (1 - z5)) ^ 2 - (1 - z5) ^ 2 / 2 - gGold * P5 ^ 2
    unfold n5 S5 P5 phiGold z5
    have hgsq := gGold_sq
    nlinarith [gGold_gt, gGold_lt]
  have hA0_lt : A0' < (2 / 3) * n5 := by
    change 2 * (S5 - (1 - z5) - gGold * P5) < (2 / 3) * n5
    unfold n5 S5 P5 phiGold z5
    have hgsq := gGold_sq
    nlinarith [gGold_gt, gGold_lt]
  have hnw : ((109 / 100) - (2 / 3) * E.x i) * n5 < n5 * E.w i := by
    nlinarith [sq_nonneg (gGold * E.x i)]
  nlinarith [n5_pos]

theorem w_add_w_lt_Cstar (E : PentagonEars) (i : Fin 5) :
    E.w (i - 1) + E.w (i + 2) < E.Cstar := by
  suffices h : ∀ F : PentagonEars, F.w 4 + F.w 2 < F.Cstar by
    have h0 := h (E.shift i)
    unfold Cstar at h0 ⊢
    have hsum : (∑ k : Fin 5, (E.shift i).w k) = ∑ k : Fin 5, E.w k := by
      have heq : (fun k : Fin 5 => (E.shift i).w k) = E.w ∘ (Equiv.addRight i) := by
        funext k; exact shift_w E i k
      rw [heq]
      exact Equiv.sum_comp (Equiv.addRight i) E.w
    rw [hsum, shift_w, shift_w] at h0
    have h4 : (4 : Fin 5) + i = i - 1 := by fin_cases i <;> decide
    have h2 : (2 : Fin 5) + i = i + 2 := by fin_cases i <;> decide
    rwa [h4, h2] at h0
  intro F
  unfold Cstar
  simp only [Fin.sum_univ_five, Fin.isValue]
  have hw0 := F.w_gt 0
  have hw1 := F.w_gt 1
  have hw3 := F.w_gt 3
  have hw2 := F.w_lt 2
  have hw4 := F.w_lt 4
  have hk_gt := kappa_gt
  have hk_lt := kappa_lt
  nlinarith

/-- Numerator after cancelling `Z j` in the weighted pentagon sum (Section 5.2). -/
noncomputable def Xi (E : PentagonEars) (j : Fin 5) : ℝ :=
  let A := E.D (j - 1)
  let C := E.D j
  let Dv := E.D (j + 1)
  let B := E.D (j + 2)
  let Ev := E.D (j - 2)
  let Zj := S5 - A - B
  let Yj := S5 - C - Dv - Ev
  Zj * (A * C + B * Dv) + 2 * A * B * (C + Dv) + A * B * Yj
    - gGold * ((S5 - A - Dv) * A * C + (S5 - B - C) * B * Dv)

/-- Eigenmode vector `η_i = g α_i - α_{i-1} - α_{i+1} + h_0 ℓ` from Section 5.2. -/
noncomputable def eta (E : PentagonEars) (i : Fin 5) : ℝ :=
  gGold * E.α i - E.α (i - 1) - E.α (i + 1) + ((2 - gGold) / 5) * E.ell

private lemma pentagon_quad_rel (E : PentagonEars) (j : Fin 5) :
    let A := E.D (j - 1)
    let C := E.D j
    let Dv := E.D (j + 1)
    let B := E.D (j + 2)
    let Ev := E.D (j - 2)
    let Zj := S5 - A - B
    let Yj := S5 - C - Dv - Ev
    B * C + A * Dv - C * Dv = Zj * Yj := by
  suffices h : ∀ F : PentagonEars,
      F.D 2 * F.D 0 + F.D 4 * F.D 1 - F.D 0 * F.D 1 =
        (S5 - F.D 4 - F.D 2) * (S5 - F.D 0 - F.D 1 - F.D 3) by
    have h0 := h (E.shift j)
    simp only [shift_D, zero_add] at h0
    have h1 : (1 : Fin 5) + j = j + 1 := by fin_cases j <;> decide
    have h2 : (2 : Fin 5) + j = j + 2 := by fin_cases j <;> decide
    have h3 : (3 : Fin 5) + j = j - 2 := by fin_cases j <;> decide
    have h4 : (4 : Fin 5) + j = j - 1 := by fin_cases j <;> decide
    simpa only [h1, h2, h3, h4] using h0
  intro F
  have hN := F.N_eq_phiGold_mul_ell
  unfold N ell at hN
  simp only [Fin.sum_univ_five, Fin.isValue] at hN
  have h01 : (0 : Fin 5) + 1 = 1 := by decide
  have h11 : (1 : Fin 5) + 1 = 2 := by decide
  have h21 : (2 : Fin 5) + 1 = 3 := by decide
  have h31 : (3 : Fin 5) + 1 = 4 := by decide
  have h41 : (4 : Fin 5) + 1 = 0 := by decide
  simp only [h01, h11, h21, h31, h41] at hN
  unfold phiGold at hN
  unfold D S5
  linear_combination -hN - gGold_sq

theorem cancellation_identity (E : PentagonEars) (j : Fin 5) :
    n5 * (E.w (j - 1) * E.D (j - 1) * E.D j + E.w (j + 2) * E.D (j + 2) * E.D (j + 1)) =
      E.Z j * E.Xi j := by
  have hrel := E.pentagon_quad_rel j
  dsimp only at hrel
  have hZ : E.Z j = S5 - E.D (j - 1) - E.D (j + 2) := by
    unfold Z D S5 phiGold; ring
  have h1 : j - 1 - 2 = j + 2 := by
    have h5 : (5 : Fin 5) = 0 := by decide
    calc
      j - 1 - 2 = j + 2 - 5 := by abel
      _ = j + 2 := by rw [h5, sub_zero]
  have h2 : j - 1 + 2 = j + 1 := by abel
  have h3 : j + 2 - 2 = j := by abel
  have h4 : j + 2 + 2 = j - 1 := by
    have h5 : (5 : Fin 5) = 0 := by decide
    calc
      j + 2 + 2 = j - 1 + 5 := by abel
      _ = j - 1 := by rw [h5, add_zero]
  have hnw1 : n5 * E.w (j - 1) =
      (S5 - E.D (j - 1)) ^ 2 - (1 / 2) * E.D (j + 2) * E.D (j + 1) -
        gGold * (S5 - E.D (j - 1) - E.D (j + 2)) * (S5 - E.D (j - 1) - E.D (j + 1)) := by
    unfold w Rminus Rplus
    rw [mul_div_cancel₀ _ (ne_of_gt n5_pos), h1, h2]
  have hnw2 : n5 * E.w (j + 2) =
      (S5 - E.D (j + 2)) ^ 2 - (1 / 2) * E.D j * E.D (j - 1) -
        gGold * (S5 - E.D (j + 2) - E.D j) * (S5 - E.D (j + 2) - E.D (j - 1)) := by
    unfold w Rminus Rplus
    rw [mul_div_cancel₀ _ (ne_of_gt n5_pos), h3, h4]
  have hlhs : n5 * (E.w (j - 1) * E.D (j - 1) * E.D j + E.w (j + 2) * E.D (j + 2) * E.D (j + 1)) =
      (n5 * E.w (j - 1)) * E.D (j - 1) * E.D j + (n5 * E.w (j + 2)) * E.D (j + 2) * E.D (j + 1) := by
    ring
  rw [hlhs, hnw1, hnw2, hZ]
  unfold Xi
  dsimp only
  linear_combination (E.D (j - 1) * E.D (j + 2)) * hrel

theorem sum_w_A0_sub_eq (E : PentagonEars) :
    n5 * ∑ i : Fin 5, E.w i * (E.A0 i - kappa * S5 / 2) =
      (1 / 2) * (∑ j : Fin 5, E.Xi j) - gGold * n5 * ∑ i : Fin 5, E.w i := by
  have hkS : kappa * S5 / 2 = S5 / 2 + gGold := by linarith [kappa_mul_S5]
  have h1 : (∑ i : Fin 5, E.w i * (E.A0 i - kappa * S5 / 2)) =
      (1 / 2) * ((∑ i : Fin 5, E.w i * E.D i * E.D (i + 1) / E.Rminus i)
        + (∑ i : Fin 5, E.w i * E.D i * E.D (i - 1) / E.Rplus i))
      - gGold * (∑ i : Fin 5, E.w i) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold A0
    rw [hkS]
    ring
  have hshift1 : (∑ i : Fin 5, E.w i * E.D i * E.D (i + 1) / E.Rminus i) =
      ∑ j : Fin 5, E.w (j - 1) * E.D (j - 1) * E.D j / E.Z j := by
    have heq : (fun j : Fin 5 => E.w (j - 1) * E.D (j - 1) * E.D j / E.Z j) =
        (fun i : Fin 5 => E.w i * E.D i * E.D (i + 1) / E.Rminus i) ∘ (Equiv.subRight (1 : Fin 5)) := by
      funext j
      simp only [Function.comp_apply, Equiv.subRight_apply, sub_add_cancel, Z_eq_Rminus]
    rw [heq]
    exact (Equiv.sum_comp (Equiv.subRight (1 : Fin 5))
      (fun i => E.w i * E.D i * E.D (i + 1) / E.Rminus i)).symm
  have hshift2 : (∑ i : Fin 5, E.w i * E.D i * E.D (i - 1) / E.Rplus i) =
      ∑ j : Fin 5, E.w (j + 2) * E.D (j + 2) * E.D (j + 1) / E.Z j := by
    have heq : (fun j : Fin 5 => E.w (j + 2) * E.D (j + 2) * E.D (j + 1) / E.Z j) =
        (fun i : Fin 5 => E.w i * E.D i * E.D (i - 1) / E.Rplus i) ∘ (Equiv.addRight (2 : Fin 5)) := by
      funext j
      simp only [Function.comp_apply, Equiv.coe_addRight, Z_eq_Rplus]
      have h21 : j + 2 - 1 = j + 1 := by fin_cases j <;> decide
      rw [h21]
    rw [heq]
    exact (Equiv.sum_comp (Equiv.addRight (2 : Fin 5))
      (fun i => E.w i * E.D i * E.D (i - 1) / E.Rplus i)).symm
  have hpair : ∀ j : Fin 5,
      n5 * (E.w (j - 1) * E.D (j - 1) * E.D j / E.Z j +
        E.w (j + 2) * E.D (j + 2) * E.D (j + 1) / E.Z j) = E.Xi j := fun j => by
    have hZpos : E.Z j ≠ 0 := ne_of_gt (E.Z_pos j)
    have hcancel := E.cancellation_identity j
    field_simp [hZpos]
    linarith
  rw [h1, hshift1, hshift2]
  have hcomb : n5 * ((1 / 2) * ((∑ j : Fin 5, E.w (j - 1) * E.D (j - 1) * E.D j / E.Z j) +
      (∑ j : Fin 5, E.w (j + 2) * E.D (j + 2) * E.D (j + 1) / E.Z j))) =
      (1 / 2) * (∑ j : Fin 5, E.Xi j) := by
    rw [← Finset.sum_add_distrib]
    have : n5 * ((1 / 2) * ∑ j : Fin 5,
        (E.w (j - 1) * E.D (j - 1) * E.D j / E.Z j +
          E.w (j + 2) * E.D (j + 2) * E.D (j + 1) / E.Z j)) =
        (1 / 2) * ∑ j : Fin 5, n5 * (E.w (j - 1) * E.D (j - 1) * E.D j / E.Z j +
          E.w (j + 2) * E.D (j + 2) * E.D (j + 1) / E.Z j) := by
      rw [← Finset.mul_sum]; ring
    rw [this]
    congr 1
    exact Finset.sum_congr rfl fun j _ => hpair j
  linarith

/-- Exact polynomial identity (`xi_identity` of Section 5.2) for any `E : PentagonEars`. -/
theorem xi_identity (E : PentagonEars) :
    (1 / 2) * (∑ j : Fin 5, E.Xi j) - gGold * n5 * (∑ i : Fin 5, E.w i) =
      (-(3 / 4) * (2 + gGold) - E.ell / 20) * E.M
      + (1 + 7 * gGold / 2) * E.N
      + ((28 - 15 * gGold + E.ell) / 20) * E.ell ^ 2
      + (((2 - gGold) / 5) / 2) * ∑ i : Fin 5, (E.α i - (2 / 5) * E.ell) * (E.eta i) ^ 2 := by
  have hrel : E.ell - gGold * E.N = 0 := sub_eq_zero.mpr E.hsum
  suffices hgen :
      (1 / 2) * (∑ j : Fin 5, E.Xi j) - gGold * n5 * (∑ i : Fin 5, E.w i) =
        (-(3 / 4) * (2 + gGold) - E.ell / 20) * E.M
        + (1 + 7 * gGold / 2) * E.N
        + ((28 - 15 * gGold + E.ell) / 20) * E.ell ^ 2
        + (((2 - gGold) / 5) / 2) * ∑ i : Fin 5, (E.α i - (2 / 5) * E.ell) * (E.eta i) ^ 2
        + ((5 + 4 * Real.sqrt 5) / 2 - (3 - 5 * Real.sqrt 5) * E.ell / 20) * (E.ell - gGold * E.N) by
    rw [hgen, hrel, mul_zero, add_zero]
  have hnw : ∀ i : Fin 5, n5 * E.w i =
      (S5 - E.D i) ^ 2 - (1 / 2) * E.D (i - 2) * E.D (i + 2) - gGold * E.Rminus i * E.Rplus i := by
    intro i; unfold w; rw [mul_div_cancel₀ _ (ne_of_gt n5_pos)]
  have hsumw : gGold * n5 * (∑ i : Fin 5, E.w i) = gGold * (∑ i : Fin 5, n5 * E.w i) := by
    rw [← Finset.mul_sum]; ring
  rw [hsumw]
  simp only [hnw, Xi, eta, M, N, ell, Rminus, Rplus, D, S5, sqrt5_eq_two_gGold_add_one]
  simp only [Fin.sum_univ_five, Fin.isValue]
  have h01 : (0 : Fin 5) + 1 = 1 := by decide
  have h11 : (1 : Fin 5) + 1 = 2 := by decide
  have h21 : (2 : Fin 5) + 1 = 3 := by decide
  have h31 : (3 : Fin 5) + 1 = 4 := by decide
  have h41 : (4 : Fin 5) + 1 = 0 := by decide
  have h0m1 : (0 : Fin 5) - 1 = 4 := by decide
  have h1m1 : (1 : Fin 5) - 1 = 0 := by decide
  have h2m1 : (2 : Fin 5) - 1 = 1 := by decide
  have h3m1 : (3 : Fin 5) - 1 = 2 := by decide
  have h4m1 : (4 : Fin 5) - 1 = 3 := by decide
  have h02 : (0 : Fin 5) + 2 = 2 := by decide
  have h12 : (1 : Fin 5) + 2 = 3 := by decide
  have h22 : (2 : Fin 5) + 2 = 4 := by decide
  have h32 : (3 : Fin 5) + 2 = 0 := by decide
  have h42 : (4 : Fin 5) + 2 = 1 := by decide
  have h0m2 : (0 : Fin 5) - 2 = 3 := by decide
  have h1m2 : (1 : Fin 5) - 2 = 4 := by decide
  have h2m2 : (2 : Fin 5) - 2 = 0 := by decide
  have h3m2 : (3 : Fin 5) - 2 = 1 := by decide
  have h4m2 : (4 : Fin 5) - 2 = 2 := by decide
  simp only [h01, h11, h21, h31, h41, h0m1, h1m1, h2m1, h3m1, h4m1,
    h02, h12, h22, h32, h42, h0m2, h1m2, h2m2, h3m2, h4m2]
  set a0 := E.α 0
  set a1 := E.α 1
  set a2 := E.α 2
  set a3 := E.α 3
  set a4 := E.α 4
  set elv := a0 + a1 + a2 + a3 + a4
  set Nv := a0 * a1 + a1 * a2 + a2 * a3 + a3 * a4 + a4 * a0
  set S3 := a0 ^ 3 + a1 ^ 3 + a2 ^ 3 + a3 ^ 3 + a4 ^ 3
  set S21a := a0 ^ 2 * (a4 + a1) + a1 ^ 2 * (a0 + a2) + a2 ^ 2 * (a1 + a3) +
    a3 ^ 2 * (a2 + a4) + a4 ^ 2 * (a3 + a0)
  set S21n := a0 ^ 2 * (a3 + a2) + a1 ^ 2 * (a4 + a3) + a2 ^ 2 * (a0 + a4) +
    a3 ^ 2 * (a1 + a0) + a4 ^ 2 * (a2 + a1)
  set S111a := a0 * a1 * a2 + a1 * a2 * a3 + a2 * a3 * a4 + a3 * a4 * a0 + a4 * a0 * a1
  set S111n := a0 * a1 * a3 + a1 * a2 * a4 + a2 * a3 * a0 + a3 * a4 * a1 + a4 * a0 * a2
  linear_combination ((5 * gGold ^ 2 - 15) - 4 * gGold * elv + (elv ^ 2 + 2 * Nv)
    + (-8 / 125 + 4 / 125 * gGold) * S3
    + (76 / 125 - 11 / 250 * gGold) * S21a
    + (17 / 250 - 11 / 250 * gGold) * S21n
    + (122 / 125 + 9 / 125 * gGold) * S111a
    + (59 / 250 + 9 / 125 * gGold) * S111n) * gGold_sq

private lemma eta_adj_sum (E : PentagonEars) (i : Fin 5) :
    E.eta (i - 1) + E.eta (i + 1) = -phiGold * E.eta i := by
  suffices h : ∀ F : PentagonEars, F.eta 4 + F.eta 1 = -phiGold * F.eta 0 by
    have h0 := h (E.shift i)
    have heta : ∀ k : Fin 5, (E.shift i).eta k = E.eta (k + i) := fun k => by
      unfold eta
      rw [shift_ell]
      have h1 : k - 1 + i = k + i - 1 := by abel
      have h2 : k + 1 + i = k + i + 1 := by abel
      simp only [shift, h1, h2]
    rw [heta, heta, heta, zero_add] at h0
    have h4 : (4 : Fin 5) + i = i - 1 := by fin_cases i <;> decide
    have h1 : (1 : Fin 5) + i = i + 1 := by fin_cases i <;> decide
    rwa [h4, h1] at h0
  intro F
  unfold eta ell phiGold
  simp only [Fin.sum_univ_five, Fin.isValue]
  have h01 : (0 : Fin 5) + 1 = 1 := by decide
  have h11 : (1 : Fin 5) + 1 = 2 := by decide
  have h41 : (4 : Fin 5) + 1 = 0 := by decide
  have h0m1 : (0 : Fin 5) - 1 = 4 := by decide
  have h1m1 : (1 : Fin 5) - 1 = 0 := by decide
  have h4m1 : (4 : Fin 5) - 1 = 3 := by decide
  simp only [h01, h11, h41, h0m1, h1m1, h4m1]
  ring_nf
  simp only [gGold_sq]
  ring

private lemma eta_nonadj_sum (E : PentagonEars) (i : Fin 5) :
    E.eta (i - 2) + E.eta (i + 2) = gGold * E.eta i := by
  suffices h : ∀ F : PentagonEars, F.eta 3 + F.eta 2 = gGold * F.eta 0 by
    have h0 := h (E.shift i)
    have heta : ∀ k : Fin 5, (E.shift i).eta k = E.eta (k + i) := fun k => by
      unfold eta
      rw [shift_ell]
      have h1 : k - 1 + i = k + i - 1 := by abel
      have h2 : k + 1 + i = k + i + 1 := by abel
      simp only [shift, h1, h2]
    rw [heta, heta, heta, zero_add] at h0
    have h3 : (3 : Fin 5) + i = i - 2 := by fin_cases i <;> decide
    have h2 : (2 : Fin 5) + i = i + 2 := by fin_cases i <;> decide
    rwa [h3, h2] at h0
  intro F
  unfold eta ell
  simp only [Fin.sum_univ_five, Fin.isValue]
  have h01 : (0 : Fin 5) + 1 = 1 := by decide
  have h21 : (2 : Fin 5) + 1 = 3 := by decide
  have h31 : (3 : Fin 5) + 1 = 4 := by decide
  have h0m1 : (0 : Fin 5) - 1 = 4 := by decide
  have h2m1 : (2 : Fin 5) - 1 = 1 := by decide
  have h3m1 : (3 : Fin 5) - 1 = 2 := by decide
  simp only [h01, h21, h31, h0m1, h2m1, h3m1]
  ring_nf
  simp only [gGold_sq]
  ring

lemma eta_sq_sum_eq (E : PentagonEars) :
    (∑ i : Fin 5, (E.eta i) ^ 2) =
      Real.sqrt 5 * (gGold * E.M - 2 * E.N) + gGold * E.ell ^ 2 := by
  rw [sqrt5_eq_two_gGold_add_one]
  unfold eta M N ell
  simp only [Fin.sum_univ_five, Fin.isValue]
  have h01 : (0 : Fin 5) + 1 = 1 := by decide
  have h11 : (1 : Fin 5) + 1 = 2 := by decide
  have h21 : (2 : Fin 5) + 1 = 3 := by decide
  have h31 : (3 : Fin 5) + 1 = 4 := by decide
  have h41 : (4 : Fin 5) + 1 = 0 := by decide
  have h0m1 : (0 : Fin 5) - 1 = 4 := by decide
  have h1m1 : (1 : Fin 5) - 1 = 0 := by decide
  have h2m1 : (2 : Fin 5) - 1 = 1 := by decide
  have h3m1 : (3 : Fin 5) - 1 = 2 := by decide
  have h4m1 : (4 : Fin 5) - 1 = 3 := by decide
  simp only [h01, h11, h21, h31, h41, h0m1, h1m1, h2m1, h3m1, h4m1]
  ring_nf
  simp only [gGold_sq]
  ring

private lemma eta_sq_le_two_fifths (E : PentagonEars) (i : Fin 5) :
    (E.eta i) ^ 2 ≤ (2 / 5) * (∑ k : Fin 5, (E.eta k) ^ 2) := by
  have hsum : (∑ k : Fin 5, (E.eta k) ^ 2) =
      (E.eta i) ^ 2 + (E.eta (i - 1)) ^ 2 + (E.eta (i + 1)) ^ 2 +
        (E.eta (i - 2)) ^ 2 + (E.eta (i + 2)) ^ 2 := by
    have hshift : (∑ k : Fin 5, (E.eta k) ^ 2) = ∑ k : Fin 5, (E.eta (k + i)) ^ 2 :=
      (Equiv.sum_comp (Equiv.addRight i) (fun k => (E.eta k) ^ 2)).symm
    rw [hshift]
    simp only [Fin.sum_univ_five, Fin.isValue, zero_add]
    have h1 : (1 : Fin 5) + i = i + 1 := by fin_cases i <;> decide
    have h2 : (2 : Fin 5) + i = i + 2 := by fin_cases i <;> decide
    have h3 : (3 : Fin 5) + i = i - 2 := by fin_cases i <;> decide
    have h4 : (4 : Fin 5) + i = i - 1 := by fin_cases i <;> decide
    rw [h1, h2, h3, h4]
    ring
  have h1 := E.eta_adj_sum i
  have h2 := E.eta_nonadj_sum i
  have hcs1 : (E.eta (i - 1) + E.eta (i + 1)) ^ 2 ≤
      2 * ((E.eta (i - 1)) ^ 2 + (E.eta (i + 1)) ^ 2) := by
    nlinarith [sq_nonneg (E.eta (i - 1) - E.eta (i + 1))]
  have hcs2 : (E.eta (i - 2) + E.eta (i + 2)) ^ 2 ≤
      2 * ((E.eta (i - 2)) ^ 2 + (E.eta (i + 2)) ^ 2) := by
    nlinarith [sq_nonneg (E.eta (i - 2) - E.eta (i + 2))]
  rw [h1] at hcs1
  rw [h2] at hcs2
  have hcoef : 1 + phiGold ^ 2 / 2 + gGold ^ 2 / 2 = 5 / 2 := by
    unfold phiGold
    linarith [gGold_sq]
  rw [hsum]
  nlinarith

lemma eta_cubic_bound (E : PentagonEars) :
    (∑ i : Fin 5, (E.α i - (2 / 5) * E.ell) * (E.eta i) ^ 2) ≤
      z5 * (∑ k : Fin 5, (E.eta k) ^ 2) := by
  set Peta := ∑ k : Fin 5, (E.eta k) ^ 2
  have hterm : ∀ i : Fin 5, E.x i * (E.eta i) ^ 2 ≤ E.x i * ((2 / 5) * Peta) := fun i =>
    mul_le_mul_of_nonneg_left (E.eta_sq_le_two_fifths i) (E.x_nonneg i)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  have hlhs : (∑ i : Fin 5, E.x i * (E.eta i) ^ 2) =
      (∑ i : Fin 5, E.α i * (E.eta i) ^ 2) + z5 * Peta := by
    unfold x
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hrhs : (∑ i : Fin 5, E.x i * ((2 / 5) * Peta)) =
      (2 / 5) * E.ell * Peta + 2 * z5 * Peta := by
    rw [← Finset.sum_mul]
    change E.X * ((2 / 5) * Peta) = (2 / 5) * E.ell * Peta + 2 * z5 * Peta
    rw [E.X_eq_ell_add]
    ring
  have hsub : (∑ i : Fin 5, (E.α i - (2 / 5) * E.ell) * (E.eta i) ^ 2) =
      (∑ i : Fin 5, E.α i * (E.eta i) ^ 2) - (2 / 5) * E.ell * Peta := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith

lemma M_nonneg (E : PentagonEars) : 0 ≤ E.M := by
  unfold M
  exact Finset.sum_nonneg fun i _ => sq_nonneg (E.α i)

private lemma neg_M_le_N (E : PentagonEars) : -E.M ≤ E.N := by
  have hsq : 0 ≤ ∑ i : Fin 5, (E.α i + E.α (i + 1)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hexp : (∑ i : Fin 5, (E.α i + E.α (i + 1)) ^ 2) = 2 * E.M + 2 * E.N := by
    have hshift : (∑ i : Fin 5, (E.α (i + 1)) ^ 2) = E.M := by
      unfold M
      exact Equiv.sum_comp (Equiv.addRight (1 : Fin 5)) (fun i => (E.α i) ^ 2)
    have h1 : (∑ i : Fin 5, (E.α i + E.α (i + 1)) ^ 2) =
        (∑ i : Fin 5, (E.α i) ^ 2) + 2 * (∑ i : Fin 5, E.α i * E.α (i + 1)) +
          (∑ i : Fin 5, (E.α (i + 1)) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hshift]
    unfold M N
    ring
  linarith

private lemma N_le_32_mul_M_of_pos (E : PentagonEars) (hN : 0 < E.N) :
    E.N ≤ (32 / 100) * E.M := by
  have hPnn : 0 ≤ ∑ k : Fin 5, (E.eta k) ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  rw [E.eta_sq_sum_eq] at hPnn
  have hell_lt : E.ell < 6 / 100 := E.ell_lt
  have hell_sq : E.ell ^ 2 ≤ gGold * (6 / 100) * E.N := by
    have h1 : E.ell ^ 2 = gGold * E.ell * E.N := by
      rw [E.ell_eq_gGold_mul_N]; ring
    rw [h1]
    have hgN : 0 ≤ gGold * E.N := mul_nonneg (le_of_lt gGold_pos) (le_of_lt hN)
    nlinarith
  have hkey : (2 * Real.sqrt 5 - (6 / 100) * gGold ^ 2) * E.N ≤ Real.sqrt 5 * gGold * E.M := by
    nlinarith [gGold_pos]
  have hcoef : Real.sqrt 5 * gGold ≤ (32 / 100) * (2 * Real.sqrt 5 - (6 / 100) * gGold ^ 2) := by
    rw [sqrt5_eq_two_gGold_add_one]
    have hgsq := gGold_sq
    nlinarith [gGold_gt, gGold_lt]
  have hden : 0 < 2 * Real.sqrt 5 - (6 / 100) * gGold ^ 2 := by
    rw [sqrt5_eq_two_gGold_add_one]
    have hgsq := gGold_sq
    nlinarith [gGold_gt, gGold_lt]
  have hM := E.M_nonneg
  nlinarith

theorem weighted_A0_le (E : PentagonEars) :
    ∑ i : Fin 5, E.w i * (E.A0 i - kappa * S5 / 2) ≤ -E.Qquad := by
  suffices h : n5 * (∑ i : Fin 5, E.w i * (E.A0 i - kappa * S5 / 2) + E.Qquad) ≤ 0 by
    nlinarith [n5_pos]
  set astar : ℝ := -(3 / 4) * (2 + gGold) + z5 * gGold ^ 2 / 2 + (395 / 1000) * n5
  set bstar : ℝ → ℝ := fun l =>
    1 + 7 * gGold / 2 - gGold * z5 - (615 / 1000) * n5 +
      gGold * l * ((28 - 15 * gGold) / 20 + (3 * gGold - 1) * z5 / 10 + l / 20)
  have hstep1 : n5 * (∑ i : Fin 5, E.w i * (E.A0 i - kappa * S5 / 2) + E.Qquad) ≤
      (astar - E.ell / 20) * E.M + bstar E.ell * E.N := by
    have hsum := E.sum_w_A0_sub_eq
    have hxi := E.xi_identity
    have hcub := E.eta_cubic_bound
    have hPeq := E.eta_sq_sum_eq
    have hh0_pos : 0 < ((2 - gGold) / 5) / 2 := by linarith [gGold_lt]
    have hmul : (((2 - gGold) / 5) / 2) * ∑ i : Fin 5, (E.α i - (2 / 5) * E.ell) * (E.eta i) ^ 2 ≤
        (((2 - gGold) / 5) / 2) * (z5 * ∑ k : Fin 5, (E.eta k) ^ 2) :=
      mul_le_mul_of_nonneg_left hcub (le_of_lt hh0_pos)
    have hPsimp : (((2 - gGold) / 5) / 2) * (z5 * ∑ k : Fin 5, (E.eta k) ^ 2) =
        (z5 * gGold ^ 2 / 2) * E.M - gGold * z5 * E.N +
          ((3 * gGold - 1) * z5 / 10) * E.ell ^ 2 := by
      rw [hPeq, sqrt5_eq_two_gGold_add_one]
      have hgsq := gGold_sq
      have hgc := gGold_cube
      ring_nf
      simp only [gGold_cube, gGold_sq]
      ring
    have hell2 : E.ell ^ 2 = gGold * E.ell * E.N := by
      rw [E.ell_eq_gGold_mul_N]; ring
    have hrew : n5 * (∑ i : Fin 5, E.w i * (E.A0 i - kappa * S5 / 2) + E.Qquad) =
        n5 * (∑ i : Fin 5, E.w i * (E.A0 i - kappa * S5 / 2)) + n5 * E.Qquad := by ring
    rw [hrew, hsum, hxi]
    unfold Qquad
    dsimp only [astar, bstar]
    have hlin : (-(3 / 4) * (2 + gGold) - E.ell / 20) * E.M + (1 + 7 * gGold / 2) * E.N +
        ((28 - 15 * gGold + E.ell) / 20) * E.ell ^ 2 +
        ((z5 * gGold ^ 2 / 2) * E.M - gGold * z5 * E.N + ((3 * gGold - 1) * z5 / 10) * E.ell ^ 2) +
        n5 * ((395 / 1000) * E.M - (615 / 1000) * E.N) =
        (-(3 / 4) * (2 + gGold) + z5 * gGold ^ 2 / 2 + (395 / 1000) * n5 - E.ell / 20) * E.M +
        (1 + 7 * gGold / 2 - gGold * z5 - (615 / 1000) * n5 +
          gGold * E.ell * ((28 - 15 * gGold) / 20 + (3 * gGold - 1) * z5 / 10 + E.ell / 20)) * E.N := by
      rw [hell2]
      ring
    linarith
  have hastar_lt : astar < -42 / 1000 := by
    dsimp only [astar]
    unfold n5 z5
    have hgsq := gGold_sq
    nlinarith [gGold_gt, gGold_lt]
  have hb_mono : ∀ l1 l2 : ℝ, -163 / 1000 ≤ l1 → l1 ≤ l2 → l2 ≤ 6 / 100 →
      bstar l1 ≤ bstar l2 := fun l1 l2 hl1 h12 hl2 => by
    dsimp only [bstar]
    have hdiff : gGold * l2 * ((28 - 15 * gGold) / 20 + (3 * gGold - 1) * z5 / 10 + l2 / 20) -
        gGold * l1 * ((28 - 15 * gGold) / 20 + (3 * gGold - 1) * z5 / 10 + l1 / 20) =
        gGold * (l2 - l1) * ((28 - 15 * gGold) / 20 + (3 * gGold - 1) * z5 / 10 + (l1 + l2) / 20) := by
      ring
    have hmid : 0 < (28 - 15 * gGold) / 20 + (3 * gGold - 1) * z5 / 10 + (l1 + l2) / 20 := by
      unfold z5
      linarith [gGold_gt, gGold_lt]
    have hpos : 0 ≤ gGold * (l2 - l1) *
        ((28 - 15 * gGold) / 20 + (3 * gGold - 1) * z5 / 10 + (l1 + l2) / 20) :=
      mul_nonneg (mul_nonneg (le_of_lt gGold_pos) (sub_nonneg.mpr h12)) (le_of_lt hmid)
    linarith
  have hb_gt : -9 / 1000 < bstar (-163 / 1000) := by
    dsimp only [bstar]
    unfold n5 z5
    have hgsq := gGold_sq
    nlinarith [gGold_gt, gGold_lt]
  have hb_lt : bstar (6 / 100) < 127 / 1000 := by
    dsimp only [bstar]
    unfold n5 z5
    have hgsq := gGold_sq
    nlinarith [gGold_gt, gGold_lt]
  have hb_lo : -9 / 1000 < bstar E.ell :=
    lt_of_lt_of_le hb_gt (hb_mono _ _ le_rfl (le_of_lt E.ell_gt) (le_of_lt E.ell_lt))
  have hb_hi : bstar E.ell < 127 / 1000 :=
    lt_of_le_of_lt (hb_mono _ _ (le_of_lt E.ell_gt) (le_of_lt E.ell_lt) le_rfl) hb_lt
  have hM := E.M_nonneg
  rcases lt_or_ge 0 E.N with hNpos | hNle
  · have hell_pos : 0 < E.ell := by
      rw [E.ell_eq_gGold_mul_N]
      exact mul_pos gGold_pos hNpos
    have hNle32 := E.N_le_32_mul_M_of_pos hNpos
    have h1 : (astar - E.ell / 20) * E.M ≤ (-42 / 1000) * E.M :=
      mul_le_mul_of_nonneg_right (by linarith) hM
    have h2 : bstar E.ell * E.N ≤ (127 / 1000) * ((32 / 100) * E.M) := by
      have h2a : bstar E.ell * E.N ≤ (127 / 1000) * E.N :=
        mul_le_mul_of_nonneg_right (le_of_lt hb_hi) (le_of_lt hNpos)
      linarith
    linarith
  · have hNM := E.neg_M_le_N
    have h1 : (astar - E.ell / 20) * E.M ≤ (-42 / 1000 + 163 / 20000) * E.M :=
      mul_le_mul_of_nonneg_right (by linarith [E.ell_gt]) hM
    have h2 : bstar E.ell * E.N ≤ (9 / 1000) * E.M := by
      have h2a : (bstar E.ell + 9 / 1000) * E.N ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hNle
      linarith
    linarith

theorem Qquad_ge (E : PentagonEars) : (1982 / 10000) * E.M ≤ E.Qquad := by
  unfold Qquad
  rcases lt_or_ge 0 E.N with hNpos | hNle
  · have hN := E.N_le_32_mul_M_of_pos hNpos
    linarith
  · linarith [E.M_nonneg]

theorem Qquad_nonneg (E : PentagonEars) : 0 ≤ E.Qquad := by
  linarith [E.Qquad_ge, E.M_nonneg]

/-! ### Edge Inequalities `(5.18)` and Support Slope Positivity -/

private lemma n5_mul_W_eq (E : PentagonEars) (j : Fin 5) :
    let u := E.α j
    let v := E.α (j + 1)
    let c := E.α (j - 2)
    let s := u + v
    n5 * E.w (j - 2) =
      n5 - 2 * phiGold * c + s / 2 + gGold ^ 2 * c ^ 2 - gGold * c * s -
        (gGold + 1 / 2) * u * v := by
  dsimp only
  unfold w Rminus Rplus D
  rw [mul_div_cancel₀ _ (ne_of_gt n5_pos)]
  have h1 : j - 2 - 2 = j + 1 := by
    have h5 : (5 : Fin 5) = 0 := by decide
    calc
      j - 2 - 2 = j + 1 - 5 := by abel
      _ = j + 1 := by rw [h5, sub_zero]
  have h2 : j - 2 + 2 = j := by abel
  rw [h1, h2]
  unfold n5 S5 phiGold
  ring_nf
  simp only [gGold_cube, gGold_sq]
  ring

private lemma psi_triangle_nonneg (s c : ℝ)
    (hs : -528 / 1000 ≤ s) (hc : -264 / 1000 ≤ c) (hsc : s + c ≤ 588 / 1000) :
    0 ≤ (n5 - 2 * phiGold * c + s / 2 + gGold ^ 2 * c ^ 2 - gGold * c * s -
        (gGold + 1 / 2) * s ^ 2 / 4) * (1558 / 1000 + s + c) -
      (133 / 100) * n5 * (1 + s / 2) ^ 2 := by
  set F : ℝ → ℝ → ℝ := fun sv cv =>
    (n5 - 2 * phiGold * cv + sv / 2 + gGold ^ 2 * cv ^ 2 - gGold * cv * sv -
        (gGold + 1 / 2) * sv ^ 2 / 4) * (1558 / 1000 + sv + cv) -
      (133 / 100) * n5 * (1 + sv / 2) ^ 2
  have hs_hi : s ≤ 852 / 1000 := by linarith
  have hV1 : 0 ≤ F (-528 / 1000) (-264 / 1000) := by
    dsimp only [F]; unfold n5 phiGold
    rw [gGold_sq]
    linarith [gGold_gt, gGold_lt]
  have hV2 : 0 ≤ F (852 / 1000) (-264 / 1000) := by
    dsimp only [F]; unfold n5 phiGold
    rw [gGold_sq]
    linarith [gGold_gt, gGold_lt]
  have hV3 : 0 ≤ F (-528 / 1000) (1116 / 1000) := by
    dsimp only [F]; unfold n5 phiGold
    rw [gGold_sq]
    linarith [gGold_gt, gGold_lt]
  have hEdge1 : 0 ≤ F s (-264 / 1000) := by
    set c0 : ℝ := -264 / 1000
    set a3 : ℝ := -(gGold + 1 / 2) / 4
    set a2 : ℝ := -(gGold + 1 / 2) / 4 * (1558 / 1000 + c0) + (1 / 2 - gGold * c0) -
        (133 / 100) * n5 / 4
    set a1 : ℝ := (1 / 2 - gGold * c0) * (1558 / 1000 + c0) +
        (n5 - 2 * phiGold * c0 + gGold ^ 2 * c0 ^ 2) - (133 / 100) * n5
    set a0 : ℝ := (n5 - 2 * phiGold * c0 + gGold ^ 2 * c0 ^ 2) * (1558 / 1000 + c0) -
        (133 / 100) * n5
    have hpoly : ∀ sv : ℝ, F sv c0 = a3 * sv ^ 3 + a2 * sv ^ 2 + a1 * sv + a0 := fun sv => by
      dsimp only [F, a3, a2, a1, a0]; ring
    rw [hpoly s]
    apply cubic_chord_nonneg hs hs_hi
    · rw [← hpoly (-528 / 1000)]; exact hV1
    · rw [← hpoly (852 / 1000)]; exact hV2
    · dsimp only [a3, a2, c0]; unfold n5
      linarith [gGold_gt, gGold_lt]
    · dsimp only [a3, a2, c0]; unfold n5
      linarith [gGold_gt, gGold_lt]
  have hEdge2 : 0 ≤ F s (588 / 1000 - s) := by
    set K : ℝ := 1558 / 1000 + 588 / 1000
    set a2 : ℝ := (gGold ^ 2 + gGold - (gGold + 1 / 2) / 4) * K - (133 / 100) * n5 / 4
    set a1 : ℝ := (2 * phiGold + 1 / 2 - 2 * gGold ^ 2 * (588 / 1000) - gGold * (588 / 1000)) * K -
        (133 / 100) * n5
    set a0 : ℝ := (n5 - 2 * phiGold * (588 / 1000) + gGold ^ 2 * (588 / 1000) ^ 2) * K -
        (133 / 100) * n5
    have hpoly : ∀ sv : ℝ, F sv (588 / 1000 - sv) =
        0 * sv ^ 3 + a2 * sv ^ 2 + a1 * sv + a0 := fun sv => by
      dsimp only [F, K, a2, a1, a0]; ring
    rw [hpoly s]
    apply cubic_chord_nonneg hs hs_hi
    · rw [← hpoly (-528 / 1000)]
      have hval : (588 / 1000 : ℝ) - (-528 / 1000) = 1116 / 1000 := by norm_num
      rwa [hval]
    · rw [← hpoly (852 / 1000)]
      have hval : (588 / 1000 : ℝ) - (852 / 1000) = -264 / 1000 := by norm_num
      rwa [hval]
    · dsimp only [a2, K]; unfold n5
      rw [gGold_sq]
      linarith [gGold_gt, gGold_lt]
    · dsimp only [a2, K]; unfold n5
      rw [gGold_sq]
      linarith [gGold_gt, gGold_lt]
  set b3 : ℝ := gGold ^ 2
  set b2 : ℝ := gGold ^ 2 * (1558 / 1000 + s) - 2 * phiGold - gGold * s
  set b1 : ℝ := (-2 * phiGold - gGold * s) * (1558 / 1000 + s) +
      (n5 + s / 2 - (gGold + 1 / 2) * s ^ 2 / 4)
  set b0 : ℝ := (n5 + s / 2 - (gGold + 1 / 2) * s ^ 2 / 4) * (1558 / 1000 + s) -
      (133 / 100) * n5 * (1 + s / 2) ^ 2
  have hpolyC : ∀ cv : ℝ, F s cv = b3 * cv ^ 3 + b2 * cv ^ 2 + b1 * cv + b0 := fun cv => by
    dsimp only [F, b3, b2, b1, b0]; ring
  change 0 ≤ F s c
  rw [hpolyC c]
  apply cubic_chord_nonneg hc (by linarith : c ≤ 588 / 1000 - s)
  · rw [← hpolyC (-264 / 1000)]; exact hEdge1
  · rw [← hpolyC (588 / 1000 - s)]; exact hEdge2
  · dsimp only [b3, b2]; unfold phiGold
    rw [gGold_sq]
    have hsplit : 6 * (1 - gGold) * (-264 / 1000) +
        2 * ((1 - gGold) * (1558 / 1000 + s) - 2 * (1 + gGold) - gGold * s) =
        (2 - 4 * gGold) * (s + 528 / 1000) +
        (6 * (1 - gGold) * (-264 / 1000) +
          2 * ((1 - gGold) * (1558 / 1000 - 528 / 1000) - 2 * (1 + gGold) + gGold * (528 / 1000))) := by
      ring
    rw [hsplit]
    have hneg1 : (2 - 4 * gGold) * (s + 528 / 1000) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [gGold_gt]) (by linarith [hs])
    linarith [gGold_gt, gGold_lt]
  · dsimp only [b3, b2]; unfold phiGold
    rw [gGold_sq]
    have hsplit : 6 * (1 - gGold) * (588 / 1000 - s) +
        2 * ((1 - gGold) * (1558 / 1000 + s) - 2 * (1 + gGold) - gGold * s) =
        (-4 + 2 * gGold) * (s + 528 / 1000) +
        (6 * (1 - gGold) * (588 / 1000 + 528 / 1000) +
          2 * ((1 - gGold) * (1558 / 1000 - 528 / 1000) - 2 * (1 + gGold) + gGold * (528 / 1000))) := by
      ring
    rw [hsplit]
    have hneg1 : (-4 + 2 * gGold) * (s + 528 / 1000) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [gGold_lt]) (by linarith [hs])
    linarith [gGold_gt, gGold_lt]

theorem W_mul_lam_mul_Z_ge (E : PentagonEars) (j : Fin 5) :
    (133 / 100) * E.T j ≤ E.w (j - 2) * E.lam j * E.Z j := by
  set u := E.α j
  set v := E.α (j + 1)
  set c := E.α (j - 2)
  set s := u + v
  have hDj : 0 < E.D j := E.D_pos j
  have hDj1 : 0 < E.D (j + 1) := E.D_pos (j + 1)
  have hTj : 0 < E.T j := E.T_pos j
  have hWpos : 0 < E.w (j - 2) := lt_trans (by norm_num) (E.w_gt (j - 2))
  have hs_lo : -528 / 1000 ≤ s := by
    have h1 := E.hz j
    have h2 := E.hz (j + 1)
    unfold z5 at h1 h2
    linarith
  have hc_lo : -264 / 1000 ≤ c := by
    have h1 := E.hz (j - 2)
    unfold z5 at h1
    linarith
  have hsc_hi : s + c ≤ 588 / 1000 := by
    have hsum : E.x j + E.x (j + 1) + E.x (j - 2) ≤ E.X := by
      suffices h : ∀ F : PentagonEars, F.x 0 + F.x 1 + F.x 3 ≤ F.X by
        have h0 := h (E.shift j)
        rw [shift_x, shift_x, shift_x, shift_X, zero_add] at h0
        have h1 : (1 : Fin 5) + j = j + 1 := by fin_cases j <;> decide
        have h3 : (3 : Fin 5) + j = j - 2 := by fin_cases j <;> decide
        rwa [h1, h3] at h0
      intro F
      unfold X
      simp only [Fin.sum_univ_five, Fin.isValue]
      linarith [F.x_nonneg 2, F.x_nonneg 4]
    have hX := E.X_lt
    unfold x z5 at hsum
    linarith
  have hZ_ge : 1558 / 1000 + s + c ≤ E.Z j := by
    have hell_eq : E.ell = E.α (j - 1) + u + v + E.α (j + 2) + c := by
      have hshift : E.ell = (E.shift j).ell := (E.shift_ell j).symm
      rw [hshift]
      unfold ell shift
      simp only [Fin.sum_univ_five, Fin.isValue, zero_add]
      have h1 : (1 : Fin 5) + j = j + 1 := by fin_cases j <;> decide
      have h2 : (2 : Fin 5) + j = j + 2 := by fin_cases j <;> decide
      have h3 : (3 : Fin 5) + j = j - 2 := by fin_cases j <;> decide
      have h4 : (4 : Fin 5) + j = j - 1 := by fin_cases j <;> decide
      rw [h1, h2, h3, h4]
      ring
    unfold Z
    linarith [E.ell_lt, phiGold_gt]
  have hZ_lo_pos : 0 < 1558 / 1000 + s + c := by linarith
  have huv : u * v ≤ s ^ 2 / 4 := by nlinarith [sq_nonneg (u - v)]
  have hDD : E.D j * E.D (j + 1) ≤ (1 + s / 2) ^ 2 := by
    unfold D
    nlinarith
  have hnW_ge : n5 - 2 * phiGold * c + s / 2 + gGold ^ 2 * c ^ 2 - gGold * c * s -
      (gGold + 1 / 2) * s ^ 2 / 4 ≤ n5 * E.w (j - 2) := by
    rw [E.n5_mul_W_eq j]
    have hg : 0 < gGold + 1 / 2 := by linarith [gGold_pos]
    nlinarith
  have hpsi := psi_triangle_nonneg s c hs_lo hc_lo hsc_hi
  have hmain : (133 / 100) * n5 * (E.D j * E.D (j + 1)) ≤ n5 * E.w (j - 2) * E.Z j := by
    have h1 : (133 / 100) * n5 * (E.D j * E.D (j + 1)) ≤ (133 / 100) * n5 * (1 + s / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hDD (by positivity [n5_pos])
    have h2 : (n5 - 2 * phiGold * c + s / 2 + gGold ^ 2 * c ^ 2 - gGold * c * s -
        (gGold + 1 / 2) * s ^ 2 / 4) * (1558 / 1000 + s + c) ≤
        n5 * E.w (j - 2) * (1558 / 1000 + s + c) :=
      mul_le_mul_of_nonneg_right hnW_ge (le_of_lt hZ_lo_pos)
    have h3 : n5 * E.w (j - 2) * (1558 / 1000 + s + c) ≤ n5 * E.w (j - 2) * E.Z j :=
      mul_le_mul_of_nonneg_left hZ_ge (mul_nonneg (le_of_lt n5_pos) (le_of_lt hWpos))
    linarith
  have hmain' : (133 / 100) * (E.D j * E.D (j + 1)) ≤ E.w (j - 2) * E.Z j := by
    nlinarith [n5_pos]
  unfold lam
  have hDDpos : 0 < E.D j * E.D (j + 1) := mul_pos hDj hDj1
  rw [show E.w (j - 2) * (E.T j / (E.D j * E.D (j + 1))) * E.Z j =
      (E.w (j - 2) * E.Z j) * E.T j / (E.D j * E.D (j + 1)) by ring]
  rw [le_div_iff₀ hDDpos]
  have hmul := mul_le_mul_of_nonneg_right hmain' (le_of_lt hTj)
  linarith

lemma l1_add_l1'_eq (E : PentagonEars) (j : Fin 5) :
    E.l1 j + E.l1' j = (E.w (j - 1) - E.w (j + 2)) * E.dEdge j / 2 := by
  unfold l1 l1' hEdge dEdge
  ring

private lemma n5_mul_L_sub_R (E : PentagonEars) (j : Fin 5) :
    n5 * (E.w (j - 1) - E.w (j + 2)) =
      (-2 * phiGold - 1 / 2 + gGold ^ 2 * E.wEdge j + E.sEdge j / 4) * E.dEdge j +
        (-1 / 2 + (gGold + 1 / 4) * E.wEdge j) * E.tEdge j := by
  have h1 : j - 1 - 2 = j + 2 := by
    have h5 : (5 : Fin 5) = 0 := by decide
    calc
      j - 1 - 2 = j + 2 - 5 := by abel
      _ = j + 2 := by rw [h5, sub_zero]
  have h2 : j - 1 + 2 = j + 1 := by abel
  have h3 : j + 2 - 2 = j := by abel
  have h4 : j + 2 + 2 = j - 1 := by
    have h5 : (5 : Fin 5) = 0 := by decide
    calc
      j + 2 + 2 = j - 1 + 5 := by abel
      _ = j - 1 := by rw [h5, add_zero]
  have hL : n5 * E.w (j - 1) =
      (S5 - E.D (j - 1)) ^ 2 - (1 / 2) * E.D (j + 2) * E.D (j + 1) -
        gGold * (S5 - E.D (j - 1) - E.D (j + 2)) * (S5 - E.D (j - 1) - E.D (j + 1)) := by
    unfold w Rminus Rplus
    rw [mul_div_cancel₀ _ (ne_of_gt n5_pos), h1, h2]
  have hR : n5 * E.w (j + 2) =
      (S5 - E.D (j + 2)) ^ 2 - (1 / 2) * E.D j * E.D (j - 1) -
        gGold * (S5 - E.D (j + 2) - E.D j) * (S5 - E.D (j + 2) - E.D (j - 1)) := by
    unfold w Rminus Rplus
    rw [mul_div_cancel₀ _ (ne_of_gt n5_pos), h3, h4]
  rw [mul_sub, hL, hR]
  unfold D S5 phiGold wEdge sEdge dEdge tEdge
  ring_nf
  simp only [gGold_sq]
  ring

private lemma wEdge_sEdge_bounds (E : PentagonEars) (j : Fin 5) :
    -528 / 1000 ≤ E.wEdge j ∧ E.wEdge j ≤ 63 / 100 ∧
      -528 / 1000 ≤ E.sEdge j ∧ E.sEdge j ≤ 852 / 1000 := by
  have hw_lo : -528 / 1000 ≤ E.wEdge j := by
    unfold wEdge
    have h1 := E.hz (j - 1)
    have h2 := E.hz (j + 2)
    unfold z5 at h1 h2
    linarith
  have hw_hi : E.wEdge j ≤ 63 / 100 := by
    have h := E.x_add_x_nonadj_lt (j + 2)
    have hsub : j + 2 + 2 = j - 1 := by
      have h5 : (5 : Fin 5) = 0 := by decide
      calc
        j + 2 + 2 = j - 1 + 5 := by abel
        _ = j - 1 := by rw [h5, add_zero]
    rw [hsub] at h
    unfold wEdge
    unfold x z5 at h
    linarith
  have hs_lo : -528 / 1000 ≤ E.sEdge j := by
    unfold sEdge
    have h1 := E.hz j
    have h2 := E.hz (j + 1)
    unfold z5 at h1 h2
    linarith
  have hs_hi : E.sEdge j ≤ 852 / 1000 := by
    have hsum : E.x j + E.x (j + 1) ≤ E.X := by
      suffices h : ∀ F : PentagonEars, F.x 0 + F.x 1 ≤ F.X by
        have h0 := h (E.shift j)
        rw [shift_x, shift_x, shift_X, zero_add] at h0
        have h1 : (1 : Fin 5) + j = j + 1 := by abel
        rwa [h1] at h0
      intro F
      unfold X
      simp only [Fin.sum_univ_five, Fin.isValue]
      linarith [F.x_nonneg 2, F.x_nonneg 3, F.x_nonneg 4]
    unfold sEdge
    unfold x z5 at hsum
    linarith [E.X_lt]
  exact ⟨hw_lo, hw_hi, hs_lo, hs_hi⟩

theorem abs_w_sub_w_le (E : PentagonEars) (j : Fin 5) :
    |E.w (j - 1) - E.w (j + 2)| ≤ (86 / 100) * |E.dEdge j| + (21 / 100) * |E.tEdge j| := by
  rcases E.wEdge_sEdge_bounds j with ⟨hw_lo, hw_hi, hs_lo, hs_hi⟩
  set cd : ℝ := (-2 * phiGold - 1 / 2 + gGold ^ 2 * E.wEdge j + E.sEdge j / 4) / n5
  set ct : ℝ := (-1 / 2 + (gGold + 1 / 4) * E.wEdge j) / n5
  have hLR : E.w (j - 1) - E.w (j + 2) = cd * E.dEdge j + ct * E.tEdge j := by
    have h := E.n5_mul_L_sub_R j
    have hn : n5 ≠ 0 := ne_of_gt n5_pos
    dsimp only [cd, ct]
    field_simp [hn]
    linarith
  have hcd_lo : -(86 / 100) ≤ cd := by
    dsimp only [cd]
    rw [le_div_iff₀ n5_pos]
    unfold n5 phiGold
    have hgsq := gGold_sq
    nlinarith [gGold_gt, gGold_lt]
  have hcd_hi : cd ≤ 86 / 100 := by
    dsimp only [cd]
    rw [div_le_iff₀ n5_pos]
    unfold n5 phiGold
    have hgsq := gGold_sq
    nlinarith [gGold_gt, gGold_lt]
  have hct_lo : -(21 / 100) ≤ ct := by
    dsimp only [ct]
    rw [le_div_iff₀ n5_pos]
    unfold n5
    nlinarith [gGold_gt, gGold_lt]
  have hct_hi : ct ≤ 21 / 100 := by
    dsimp only [ct]
    rw [div_le_iff₀ n5_pos]
    unfold n5
    nlinarith [gGold_gt, gGold_lt]
  have hcd_abs : |cd| ≤ 86 / 100 := abs_le.mpr ⟨hcd_lo, hcd_hi⟩
  have hct_abs : |ct| ≤ 21 / 100 := abs_le.mpr ⟨hct_lo, hct_hi⟩
  rw [hLR]
  calc
    |cd * E.dEdge j + ct * E.tEdge j|
        ≤ |cd * E.dEdge j| + |ct * E.tEdge j| := abs_add_le _ _
    _ = |cd| * |E.dEdge j| + |ct| * |E.tEdge j| := by rw [abs_mul, abs_mul]
    _ ≤ (86 / 100) * |E.dEdge j| + (21 / 100) * |E.tEdge j| := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right hcd_abs (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hct_abs (abs_nonneg _))

theorem l1_add_l1'_le (E : PentagonEars) (j : Fin 5) :
    E.l1 j + E.l1' j ≤ -(34 / 100) * (E.dEdge j) ^ 2 + (105 / 1000) * |E.tEdge j * E.dEdge j| := by
  rcases E.wEdge_sEdge_bounds j with ⟨hw_lo, hw_hi, hs_lo, hs_hi⟩
  set cd : ℝ := (-2 * phiGold - 1 / 2 + gGold ^ 2 * E.wEdge j + E.sEdge j / 4) / n5
  set ct : ℝ := (-1 / 2 + (gGold + 1 / 4) * E.wEdge j) / n5
  have hLR : E.w (j - 1) - E.w (j + 2) = cd * E.dEdge j + ct * E.tEdge j := by
    have h := E.n5_mul_L_sub_R j
    have hn : n5 ≠ 0 := ne_of_gt n5_pos
    dsimp only [cd, ct]
    field_simp [hn]
    linarith
  have hcd_hi : cd ≤ -(68 / 100) := by
    dsimp only [cd]
    rw [div_le_iff₀ n5_pos]
    unfold n5 phiGold
    have hgsq := gGold_sq
    nlinarith [gGold_gt, gGold_lt]
  have hct_lo : -(21 / 100) ≤ ct := by
    dsimp only [ct]
    rw [le_div_iff₀ n5_pos]
    unfold n5
    nlinarith [gGold_gt, gGold_lt]
  have hct_hi : ct ≤ 21 / 100 := by
    dsimp only [ct]
    rw [div_le_iff₀ n5_pos]
    unfold n5
    nlinarith [gGold_gt, gGold_lt]
  have hct_abs : |ct| ≤ 21 / 100 := abs_le.mpr ⟨hct_lo, hct_hi⟩
  rw [E.l1_add_l1'_eq j, hLR]
  have hrew : (cd * E.dEdge j + ct * E.tEdge j) * E.dEdge j / 2 =
      (cd / 2) * (E.dEdge j) ^ 2 + (ct / 2) * (E.tEdge j * E.dEdge j) := by ring
  rw [hrew]
  have h1 : (cd / 2) * (E.dEdge j) ^ 2 ≤ -(34 / 100) * (E.dEdge j) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h2 : (ct / 2) * (E.tEdge j * E.dEdge j) ≤ (105 / 1000) * |E.tEdge j * E.dEdge j| := by
    calc
      (ct / 2) * (E.tEdge j * E.dEdge j)
          ≤ |(ct / 2) * (E.tEdge j * E.dEdge j)| := le_abs_self _
      _ = |ct / 2| * |E.tEdge j * E.dEdge j| := abs_mul _ _
      _ = (|ct| / 2) * |E.tEdge j * E.dEdge j| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (105 / 1000) * |E.tEdge j * E.dEdge j| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  linarith

theorem Z_mul_delta'_div_R_le (E : PentagonEars) (j : Fin 5) :
    E.Z j * (max (E.delta' j) 0 / E.w (j + 2)) ≤ 2 / 3 := by
  have hZpos : 0 < E.Z j := E.Z_pos j
  have hRpos : 0 < E.w (j + 2) := lt_trans (by norm_num) (E.w_gt (j + 2))
  rcases le_or_gt (E.delta' j) 0 with hle | hpos
  · rw [max_eq_right hle, zero_div, mul_zero]
    norm_num
  · rw [max_eq_left (le_of_lt hpos)]
    have hu_pos : 0 < 1 + E.α j := E.D_pos j
    have hZeq : E.Z j * (E.delta' j / E.w (j + 2)) =
        (E.α j - E.α (j - 1)) / ((1 + E.α j) * E.w (j + 2)) := by
      unfold delta'
      have hZne : E.Z j ≠ 0 := ne_of_gt hZpos
      field_simp [hZne]
    rw [hZeq]
    set xv : ℝ := E.x j
    have hxv_nn : 0 ≤ xv := E.x_nonneg j
    have hnum : E.α j - E.α (j - 1) ≤ xv := by
      change E.α j - E.α (j - 1) ≤ E.α j + z5
      linarith [E.hz (j - 1)]
    have hden1 : 7 / 10 + xv < 1 + E.α j := by
      change 7 / 10 + (E.α j + z5) < 1 + E.α j
      unfold z5; linarith
    have hR_gt : 3 / 10 + (2 / 3) * xv < E.w (j + 2) := by
      have hw := E.w_gt_linear (j + 2)
      have hna := E.x_add_x_nonadj_lt j
      linarith
    have hden1_pos : 0 < 7 / 10 + xv := by linarith
    have hden2_pos : 0 < 3 / 10 + (2 / 3) * xv := by linarith
    have hden_le : (7 / 10 + xv) * (3 / 10 + (2 / 3) * xv) ≤ (1 + E.α j) * E.w (j + 2) :=
      mul_le_mul (le_of_lt hden1) (le_of_lt hR_gt) (le_of_lt hden2_pos) (le_of_lt hu_pos)
    have hden_pos : 0 < (1 + E.α j) * E.w (j + 2) := mul_pos hu_pos hRpos
    rw [div_le_iff₀ hden_pos]
    have hquad : xv ≤ (2 / 3) * ((7 / 10 + xv) * (3 / 10 + (2 / 3) * xv)) := by
      nlinarith [sq_nonneg (xv - 11 / 20)]
    linarith [mul_le_mul_of_nonneg_left hden_le (by norm_num : (0 : ℝ) ≤ 2 / 3)]

theorem Z_mul_delta_div_L_le (E : PentagonEars) (j : Fin 5) :
    E.Z j * (max (E.delta j) 0 / E.w (j - 1)) ≤ 2 / 3 := by
  have h := (E.rev j).Z_mul_delta'_div_R_le j
  rw [rev_Z, rev_delta', rev_w] at h
  have hsub : 2 * j + 1 - (j + 2) = j - 1 := by fin_cases j <;> decide
  rwa [hsub] at h

theorem corner_quad_le_Dloc (E : PentagonEars) (j : Fin 5) :
    (r5 * E.Z j / 8) *
        max (max (E.delta j) 0 / E.w (j - 1)) (max (E.delta' j) 0 / E.w (j + 2)) *
        (E.w (j - 1) - E.w (j + 2)) ^ 2 ≤ E.Dloc j := by
  have hZpos : 0 < E.Z j := E.Z_pos j
  have hmax : E.Z j *
      max (max (E.delta j) 0 / E.w (j - 1)) (max (E.delta' j) 0 / E.w (j + 2)) ≤ 2 / 3 := by
    rw [mul_max_of_nonneg _ _ (le_of_lt hZpos)]
    exact max_le (E.Z_mul_delta_div_L_le j) (E.Z_mul_delta'_div_R_le j)
  have hrew : (r5 * E.Z j / 8) *
      max (max (E.delta j) 0 / E.w (j - 1)) (max (E.delta' j) 0 / E.w (j + 2)) *
      (E.w (j - 1) - E.w (j + 2)) ^ 2 =
      (r5 / 8) * (E.Z j *
        max (max (E.delta j) 0 / E.w (j - 1)) (max (E.delta' j) 0 / E.w (j + 2))) *
      (E.w (j - 1) - E.w (j + 2)) ^ 2 := by ring
  rw [hrew]
  have hrpos : (0 : ℝ) ≤ r5 / 8 := by unfold r5; norm_num
  have h1 : (r5 / 8) * (E.Z j *
        max (max (E.delta j) 0 / E.w (j - 1)) (max (E.delta' j) 0 / E.w (j + 2))) *
        (E.w (j - 1) - E.w (j + 2)) ^ 2 ≤
      (r5 / 12) * (E.w (j - 1) - E.w (j + 2)) ^ 2 := by
    have ha : (r5 / 8) * (E.Z j *
        max (max (E.delta j) 0 / E.w (j - 1)) (max (E.delta' j) 0 / E.w (j + 2))) ≤ r5 / 12 := by
      have := mul_le_mul_of_nonneg_left hmax hrpos
      linarith
    exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)
  have hLR := E.abs_w_sub_w_le j
  have hsq : (E.w (j - 1) - E.w (j + 2)) ^ 2 ≤
      ((86 / 100) * |E.dEdge j| + (21 / 100) * |E.tEdge j|) ^ 2 := by
    rw [← sq_abs (E.w (j - 1) - E.w (j + 2))]
    exact pow_le_pow_left₀ (abs_nonneg _) hLR 2
  have hcs : ((86 / 100) * |E.dEdge j| + (21 / 100) * |E.tEdge j|) ^ 2 ≤
      ((86 / 100) ^ 2 + (42 / 100) ^ 2) * ((E.dEdge j) ^ 2 + (E.tEdge j) ^ 2 / 4) := by
    have hd2 : |E.dEdge j| ^ 2 = (E.dEdge j) ^ 2 := sq_abs _
    have ht2 : |E.tEdge j| ^ 2 = (E.tEdge j) ^ 2 := sq_abs _
    nlinarith [sq_nonneg ((42 / 100) * |E.dEdge j| - (86 / 100) * (|E.tEdge j| / 2))]
  have hconst : (r5 / 12) * ((86 / 100) ^ 2 + (42 / 100) ^ 2) ≤ 2 / 100 := by
    unfold r5; norm_num
  have hnonneg : 0 ≤ (E.dEdge j) ^ 2 + (E.tEdge j) ^ 2 / 4 := by
    nlinarith [sq_nonneg (E.dEdge j), sq_nonneg (E.tEdge j)]
  have hr12 : (0 : ℝ) ≤ r5 / 12 := by unfold r5; norm_num
  unfold Dloc
  calc
    (r5 / 8) * (E.Z j *
        max (max (E.delta j) 0 / E.w (j - 1)) (max (E.delta' j) 0 / E.w (j + 2))) *
        (E.w (j - 1) - E.w (j + 2)) ^ 2
        ≤ (r5 / 12) * (E.w (j - 1) - E.w (j + 2)) ^ 2 := h1
    _ ≤ (r5 / 12) * (((86 / 100) ^ 2 + (42 / 100) ^ 2) *
          ((E.dEdge j) ^ 2 + (E.tEdge j) ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left (le_trans hsq hcs) hr12
    _ = ((r5 / 12) * ((86 / 100) ^ 2 + (42 / 100) ^ 2)) *
          ((E.dEdge j) ^ 2 + (E.tEdge j) ^ 2 / 4) := by ring
    _ ≤ (2 / 100) * ((E.dEdge j) ^ 2 + (E.tEdge j) ^ 2 / 4) :=
        mul_le_mul_of_nonneg_right hconst hnonneg
    _ = (2 / 100) * (E.dEdge j) ^ 2 + (5 / 1000) * (E.tEdge j) ^ 2 := by ring

theorem edge_phi_bound_u_sub_a (E : PentagonEars) (j : Fin 5) :
    (665 / 1000) * r5 * max (E.α j - E.α (j - 1)) 0 / E.D j ≤
      (32 / 1000) * (E.α j - E.α (j - 1) + 95 / 100) ^ 2 := by
  rcases le_or_gt (E.α j - E.α (j - 1)) 0 with hle | hpos
  · rw [max_eq_right hle, mul_zero, zero_div]
    positivity
  · rw [max_eq_left (le_of_lt hpos)]
    have hden_le : 736 / 1000 + (E.α j - E.α (j - 1)) ≤ E.D j := by
      unfold D
      have h := E.hz (j - 1)
      unfold z5 at h
      linarith
    have hden_pos : 0 < 736 / 1000 + (E.α j - E.α (j - 1)) := by linarith
    have hnum_nn : 0 ≤ (665 / 1000) * r5 * (E.α j - E.α (j - 1)) := by
      unfold r5; nlinarith
    calc
      (665 / 1000) * r5 * (E.α j - E.α (j - 1)) / E.D j
          ≤ (665 / 1000) * r5 * (E.α j - E.α (j - 1)) /
              (736 / 1000 + (E.α j - E.α (j - 1))) :=
        div_le_div_of_nonneg_left hnum_nn hden_pos hden_le
      _ ≤ (32 / 1000) * (E.α j - E.α (j - 1) + 95 / 100) ^ 2 :=
        aux_phi_bound _ (le_of_lt hpos)

theorem edge_phi_bound_v_sub_b (E : PentagonEars) (j : Fin 5) :
    (665 / 1000) * r5 * max (E.α (j + 1) - E.α (j + 2)) 0 / E.D (j + 1) ≤
      (32 / 1000) * (E.α (j + 1) - E.α (j + 2) + 95 / 100) ^ 2 := by
  have h := (E.rev j).edge_phi_bound_u_sub_a j
  rw [rev_D] at h
  unfold rev at h
  have h0 : 2 * j + 1 - j = j + 1 := by fin_cases j <;> decide
  have h1 : 2 * j + 1 - (j - 1) = j + 2 := by fin_cases j <;> decide
  simpa only [h0, h1] using h

private lemma one_add_delta_mul_neg_D_pos (E : PentagonEars) (j : Fin 5) :
    0 < 1 + E.delta j * (-E.D (j + 1)) := by
  have hZpos : 0 < E.Z j := E.Z_pos j
  have hDpos : 0 < E.D (j + 1) := E.D_pos (j + 1)
  have hRp : 0 < E.Rplus (j - 1) := E.Rplus_pos (j - 1)
  have heq : 1 + E.delta j * (-E.D (j + 1)) = E.Rplus (j - 1) / E.Z j := by
    have hZne : E.Z j ≠ 0 := ne_of_gt hZpos
    have hDne : 1 + E.α (j + 1) ≠ 0 := ne_of_gt hDpos
    have hsub : j - 1 + 2 = j + 1 := by fin_cases j <;> decide
    unfold Z phiGold at hZne
    unfold delta Rplus D Z S5 phiGold
    rw [hsub]
    field_simp [hZne, hDne]
    ring
  rw [heq]
  exact div_pos hRp hZpos

private lemma one_add_delta_mul_mPlus_pos (E : PentagonEars) (j : Fin 5) :
    0 < 1 + E.delta j * E.mPlus j := by
  have hZpos : 0 < E.Z j := E.Z_pos j
  have hD1pos : 0 < E.D (j + 1) := E.D_pos (j + 1)
  have hDTpos : 0 < E.D (j + 1) + E.T j := E.D_add_T_pos j
  have hSsub_pos : 0 < S5 - E.D (j + 2) := by
    have hR := E.Rminus_pos (j + 2)
    have hD := E.D_pos j
    unfold Rminus at hR
    have hsub : j + 2 - 2 = j := by abel
    rw [hsub] at hR
    linarith
  have hnum_eq : E.Z j * (E.D (j + 1) + E.T j) + (E.α (j + 1) - E.α (j + 2)) * E.D j =
      (S5 - E.D (j + 2)) * E.D (j + 1) := by
    suffices h : ∀ F : PentagonEars,
        F.Z 0 * (F.D 1 + F.T 0) + (F.α 1 - F.α 2) * F.D 0 = (S5 - F.D 2) * F.D 1 by
      have h0 := h (E.shift j)
      have hZshift : (E.shift j).Z 0 = E.Z j := by
        unfold Z shift
        have h4 : (0 : Fin 5) - 1 + j = j - 1 := by abel
        have h2 : (0 : Fin 5) + 2 + j = j + 2 := by abel
        simp only [h4, h2]
      rw [hZshift, shift_D, shift_D, shift_D, shift_T, zero_add] at h0
      unfold shift at h0
      have h1 : (1 : Fin 5) + j = j + 1 := by abel
      have h2 : (2 : Fin 5) + j = j + 2 := by abel
      simpa only [h1, h2] using h0
    intro F
    have hN := F.N_eq_phiGold_mul_ell
    unfold N ell at hN
    simp only [Fin.sum_univ_five, Fin.isValue] at hN
    have h01 : (0 : Fin 5) + 1 = 1 := by decide
    have h11 : (1 : Fin 5) + 1 = 2 := by decide
    have h21 : (2 : Fin 5) + 1 = 3 := by decide
    have h31 : (3 : Fin 5) + 1 = 4 := by decide
    have h41 : (4 : Fin 5) + 1 = 0 := by decide
    have h0m1 : (0 : Fin 5) - 1 = 4 := by decide
    have h02 : (0 : Fin 5) + 2 = 2 := by decide
    have h0m2 : (0 : Fin 5) - 2 = 3 := by decide
    simp only [h01, h11, h21, h31, h41] at hN
    unfold phiGold at hN
    unfold Z D T S5 phiGold
    simp only [h0m1, h02, h01, h0m2]
    linear_combination hN + gGold_sq
  have heq : 1 + E.delta j * E.mPlus j =
      (S5 - E.D (j + 2)) * E.D (j + 1) / (E.Z j * (E.D (j + 1) + E.T j)) := by
    have hZne : E.Z j ≠ 0 := ne_of_gt hZpos
    have hD1ne : E.D (j + 1) ≠ 0 := ne_of_gt hD1pos
    have hDTne : E.D (j + 1) + E.T j ≠ 0 := ne_of_gt hDTpos
    have hdel : E.delta j = (E.α (j + 1) - E.α (j + 2)) / (E.D (j + 1) * E.Z j) := rfl
    rw [hdel]
    unfold mPlus
    field_simp [hZne, hD1ne, hDTne]
    linarith
  rw [heq]
  exact div_pos (mul_pos hSsub_pos hD1pos) (mul_pos hZpos hDTpos)

theorem one_add_delta_mul_pos (E : PentagonEars) (j : Fin 5) (m : ℝ)
    (hm1 : -E.D (j + 1) ≤ m)
    (hm2 : m ≤ E.D j * E.D (j + 1) / (E.D (j + 1) + E.T j)) :
    0 < 1 + E.delta j * m := by
  rcases le_or_gt 0 (E.delta j) with hnn | hneg
  · have hlo := E.one_add_delta_mul_neg_D_pos j
    have hmul : E.delta j * (-E.D (j + 1)) ≤ E.delta j * m :=
      mul_le_mul_of_nonneg_left hm1 hnn
    linarith
  · have hhi := E.one_add_delta_mul_mPlus_pos j
    have hmul : E.delta j * E.mPlus j ≤ E.delta j * m :=
      mul_le_mul_of_nonpos_left hm2 (le_of_lt hneg)
    linarith

theorem one_add_delta'_mul_pos (E : PentagonEars) (j : Fin 5) (m : ℝ)
    (hm1 : -E.D j ≤ m)
    (hm2 : m ≤ E.D j * E.D (j + 1) / (E.D j + E.T j)) :
    0 < 1 + E.delta' j * m := by
  have h := (E.rev j).one_add_delta_mul_pos j m
  rw [rev_delta, rev_D, rev_D, rev_T] at h
  have h0 : 2 * j + 1 - j = j + 1 := by fin_cases j <;> decide
  have h1 : 2 * j + 1 - (j + 1) = j := by fin_cases j <;> decide
  rw [h0, h1] at h
  exact h hm1 (by simpa [mul_comm] using hm2)

end PentagonEars

end KuperbergArea
