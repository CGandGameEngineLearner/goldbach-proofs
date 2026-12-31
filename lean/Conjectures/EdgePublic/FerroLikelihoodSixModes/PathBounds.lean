import Mathlib

namespace FerroPermCmp

open Finset BigOperators

section GroupAction

variable {X α : Type*} [DecidableEq X] [Fintype α]

structure PermAction (X α : Type*) where
  act : Equiv.Perm X → α → α
  act_one : ∀ w, act 1 w = w
  act_mul : ∀ σ τ w, act (σ * τ) w = act σ (act τ w)

def PermAction.toEquiv (A : PermAction X α) (σ : Equiv.Perm X) : Equiv.Perm α where
  toFun := A.act σ
  invFun := A.act σ⁻¹
  left_inv w := by rw [← A.act_mul, inv_mul_cancel, A.act_one]
  right_inv w := by rw [← A.act_mul, mul_inv_cancel, A.act_one]

noncomputable def hForm (A : PermAction X α) (x y : X) (v : α → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ w : α, (v (A.act (Equiv.swap x y) w) - v w) ^ 2

lemma hForm_nonneg (A : PermAction X α) (x y : X) (v : α → ℝ) : 0 ≤ hForm A x y v := by
  unfold hForm
  positivity

lemma hForm_self (A : PermAction X α) (x : X) (v : α → ℝ) : hForm A x x v = 0 := by
  unfold hForm
  have h1 : ∀ w, A.act (Equiv.swap x x) w = w := fun w => by
    rw [show Equiv.swap x x = 1 from Equiv.swap_self x, A.act_one]
  simp only [h1, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero]

lemma hForm_comm (A : PermAction X α) (x y : X) (v : α → ℝ) : hForm A x y v = hForm A y x v := by
  simp [hForm, Equiv.swap_comm]

omit [DecidableEq X] in
lemma sum_act_eq (A : PermAction X α) (σ : Equiv.Perm X) (g : α → ℝ) :
    ∑ w : α, g (A.act σ w) = ∑ w : α, g w :=
  Equiv.sum_comp (A.toEquiv σ) g

lemma hForm_eq_half_sub (A : PermAction X α) (x y : X) (v : α → ℝ) :
    hForm A x y v = (1 / 2 : ℝ) * ∑ w : α, v w * (v w - v (A.act (Equiv.swap x y) w)) := by
  have hsq : ∑ w : α, (v (A.act (Equiv.swap x y) w)) ^ 2 = ∑ w : α, (v w) ^ 2 :=
    sum_act_eq A (Equiv.swap x y) (fun w => (v w) ^ 2)
  have hexp : ∑ w : α, (v (A.act (Equiv.swap x y) w) - v w) ^ 2 =
      ∑ w : α, (v (A.act (Equiv.swap x y) w)) ^ 2 -
        2 * ∑ w : α, v w * v (A.act (Equiv.swap x y) w) + ∑ w : α, (v w) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    ring
  have hrhs : ∑ w : α, v w * (v w - v (A.act (Equiv.swap x y) w)) =
      ∑ w : α, (v w) ^ 2 - ∑ w : α, v w * v (A.act (Equiv.swap x y) w) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    ring
  unfold hForm
  rw [hexp, hsq, hrhs]
  ring

private lemma swap_mul_swap_of_ne {x y z : X} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    Equiv.swap x y * Equiv.swap x z = Equiv.swap y z * Equiv.swap x y ∧
    Equiv.swap x z * Equiv.swap x y = Equiv.swap x y * Equiv.swap y z ∧
    Equiv.swap y z * Equiv.swap x z = Equiv.swap x y * Equiv.swap y z ∧
    Equiv.swap x z * Equiv.swap y z = Equiv.swap y z * Equiv.swap x y := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext u
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;> simp_all
  · ext u
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;> simp_all
  · ext u
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;> simp_all
  · ext u
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;> simp_all

theorem three_site_resistance (A : PermAction X α) (x y z : X) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (v : α → ℝ) :
    r * s / (r + s) * hForm A x z v ≤ r * hForm A x y v + s * hForm A y z v := by
  by_cases hxz : x = z
  · subst hxz
    rw [hForm_self, mul_zero]
    have h1 := hForm_nonneg A x y v
    have h2 := hForm_nonneg A y x v
    nlinarith
  by_cases hxy : x = y
  · subst hxy
    rw [hForm_self, mul_zero, zero_add]
    have h1 : r * s / (r + s) ≤ s := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    exact mul_le_mul_of_nonneg_right h1 (hForm_nonneg A x z v)
  by_cases hyz : y = z
  · subst hyz
    rw [hForm_self, mul_zero, add_zero]
    have h1 : r * s / (r + s) ≤ r := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    exact mul_le_mul_of_nonneg_right h1 (hForm_nonneg A x y v)
  set c : ℝ := r * s / (r + s)
  set lam : ℝ := (r ^ 2 + r * s + s ^ 2) / (r + s)
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  let s12 := Equiv.swap x y
  let s23 := Equiv.swap y z
  let s13 := Equiv.swap x z
  let hOp : Equiv.Perm X → (α → ℝ) → (α → ℝ) := fun τ u w => (u w - u (A.act τ w)) / 2
  let T : (α → ℝ) → (α → ℝ) := fun u w => r * hOp s12 u w + s * hOp s23 u w - c * hOp s13 u w
  have hs_symm : ∀ (τ : Equiv.Perm X), τ * τ = 1 → ∀ u₁ u₂ : α → ℝ,
      ∑ w : α, u₁ w * hOp τ u₂ w = ∑ w : α, hOp τ u₁ w * u₂ w := by
    intro τ hτ u₁ u₂
    have hswap : ∑ w : α, u₁ w * u₂ (A.act τ w) = ∑ w : α, u₁ (A.act τ w) * u₂ w := by
      have h1 := sum_act_eq A τ (fun w => u₁ w * u₂ (A.act τ w))
      rw [← h1]
      apply Finset.sum_congr rfl
      intro w _
      rw [← A.act_mul, hτ, A.act_one]
    have hL : ∑ w : α, u₁ w * hOp τ u₂ w =
        (∑ w : α, u₁ w * u₂ w - ∑ w : α, u₁ w * u₂ (A.act τ w)) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro w _; dsimp [hOp]; ring
    have hR : ∑ w : α, hOp τ u₁ w * u₂ w =
        (∑ w : α, u₁ w * u₂ w - ∑ w : α, u₁ (A.act τ w) * u₂ w) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro w _; dsimp [hOp]; ring
    rw [hL, hR, hswap]
  have hT_symm : ∀ u₁ u₂ : α → ℝ, ∑ w : α, u₁ w * T u₂ w = ∑ w : α, T u₁ w * u₂ w := by
    intro u₁ u₂
    have h1 := hs_symm s12 (Equiv.swap_mul_self x y) u₁ u₂
    have h2 := hs_symm s23 (Equiv.swap_mul_self y z) u₁ u₂
    have h3 := hs_symm s13 (Equiv.swap_mul_self x z) u₁ u₂
    have hL : ∑ w : α, u₁ w * T u₂ w =
        r * (∑ w : α, u₁ w * hOp s12 u₂ w) + s * (∑ w : α, u₁ w * hOp s23 u₂ w) -
          c * (∑ w : α, u₁ w * hOp s13 u₂ w) := by
      simp only [T, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro w _; ring
    have hR : ∑ w : α, T u₁ w * u₂ w =
        r * (∑ w : α, hOp s12 u₁ w * u₂ w) + s * (∑ w : α, hOp s23 u₁ w * u₂ w) -
          c * (∑ w : α, hOp s13 u₁ w * u₂ w) := by
      simp only [T, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro w _; ring
    rw [hL, hR, h1, h2, h3]
  have hS3 := swap_mul_swap_of_ne hxy hyz hxz
  have hTT : ∀ w : α, T (T v) w = lam * T v w := by
    intro w
    dsimp [T, hOp]
    have h12_12 : A.act s12 (A.act s12 w) = w := by
      rw [← A.act_mul, Equiv.swap_mul_self, A.act_one]
    have h23_23 : A.act s23 (A.act s23 w) = w := by
      rw [← A.act_mul, Equiv.swap_mul_self, A.act_one]
    have h13_13 : A.act s13 (A.act s13 w) = w := by
      rw [← A.act_mul, Equiv.swap_mul_self, A.act_one]
    have h12_13 : A.act s13 (A.act s12 w) = A.act (s12 * s23) w := by
      rw [← A.act_mul, hS3.2.1]
    have h13_12 : A.act s12 (A.act s13 w) = A.act (s23 * s12) w := by
      rw [← A.act_mul, hS3.1]
    have h23_13 : A.act s13 (A.act s23 w) = A.act (s23 * s12) w := by
      rw [← A.act_mul, hS3.2.2.2]
    have h13_23 : A.act s23 (A.act s13 w) = A.act (s12 * s23) w := by
      rw [← A.act_mul, hS3.2.2.1]
    have h12_23 : A.act s23 (A.act s12 w) = A.act (s23 * s12) w := by
      rw [← A.act_mul]
    have h23_12 : A.act s12 (A.act s23 w) = A.act (s12 * s23) w := by
      rw [← A.act_mul]
    rw [h12_12, h23_23, h13_13, h12_13, h13_12, h23_13, h13_23, h12_23, h23_12]
    dsimp [c, lam]
    field_simp [(by linarith : r + s ≠ 0)]
    ring
  have hinner_eq : ∑ w : α, v w * T v w =
      r * hForm A x y v + s * hForm A y z v - c * hForm A x z v := by
    rw [hForm_eq_half_sub A x y v, hForm_eq_half_sub A y z v, hForm_eq_half_sub A x z v]
    simp only [T, hOp, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    ring
  have hlam_mul : lam * (∑ w : α, v w * T v w) = ∑ w : α, (T v w) ^ 2 := by
    calc
      lam * (∑ w : α, v w * T v w) = ∑ w : α, v w * (lam * T v w) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro w _; ring
      _ = ∑ w : α, v w * T (T v) w := by
        apply Finset.sum_congr rfl; intro w _; rw [hTT w]
      _ = ∑ w : α, T v w * T v w := hT_symm v (T v)
      _ = ∑ w : α, (T v w) ^ 2 := by
        apply Finset.sum_congr rfl; intro w _; ring
  have hsq_nn : 0 ≤ ∑ w : α, (T v w) ^ 2 := Finset.sum_nonneg fun w _ => sq_nonneg _
  have hnonneg : 0 ≤ ∑ w : α, v w * T v w := by nlinarith
  linarith

theorem path_hForm_le (A : PermAction X α) {m : ℕ} (hm : 1 ≤ m) (γ : Fin (m + 1) → X) (v : α → ℝ) :
    hForm A (γ 0) (γ ⟨m, Nat.lt_succ_self m⟩) v ≤
      (m : ℝ) * ∑ k : Fin m, hForm A (γ k.castSucc) (γ k.succ) v := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [Nat.cast_one, one_mul, Fin.sum_univ_one]
      exact le_rfl
    | succ j =>
      have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
      let γ' : Fin (j + 2) → X := fun i => γ i.castSucc
      have hih := ih hj1 γ'
      have hres := three_site_resistance A (γ 0) (γ ⟨j + 1, by omega⟩) (γ ⟨j + 2, by omega⟩)
        (r := (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) (s := 1) (by positivity) (by norm_num) v
      have hcoeff : ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) * 1 /
          ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) + 1) = (1 : ℝ) / ((j + 2 : ℕ) : ℝ) := by
        have h1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((j + 2 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [h2]
        field_simp [h1, (by positivity : ((j + 1 : ℕ) : ℝ) + 1 ≠ 0)]
        ring
      rw [hcoeff, one_mul] at hres
      have hsum_split : ∑ i : Fin (j + 2), hForm A (γ i.castSucc) (γ i.succ) v =
          (∑ i : Fin (j + 1), hForm A (γ' i.castSucc) (γ' i.succ) v) +
            hForm A (γ ⟨j + 1, by omega⟩) (γ ⟨j + 2, by omega⟩) v := by
        rw [Fin.sum_univ_castSucc]
        rfl
      have hstep : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) * hForm A (γ 0) (γ ⟨j + 1, by omega⟩) v ≤
          ∑ i : Fin (j + 1), hForm A (γ' i.castSucc) (γ' i.succ) v := by
        have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        rw [one_div, inv_mul_le_iff₀ hpos]
        exact hih
      have hcomb : (1 : ℝ) / ((j + 2 : ℕ) : ℝ) * hForm A (γ 0) (γ ⟨j + 2, by omega⟩) v ≤
          ∑ i : Fin (j + 2), hForm A (γ i.castSucc) (γ i.succ) v := by
        rw [hsum_split]
        linarith
      have hpos2 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
      rwa [one_div, inv_mul_le_iff₀ hpos2] at hcomb

lemma line_hForm_le (A : PermAction X α) {n : ℕ} (f : Fin n → X) (a b : Fin n) (v : α → ℝ) :
    hForm A (f a) (f b) v ≤
      (n : ℝ) * ∑ t : Fin n, if h : t.1 + 1 < n then hForm A (f t) (f ⟨t.1 + 1, h⟩) v else 0 := by
  have hlo : ∀ u w : Fin n, u.1 ≤ w.1 →
      hForm A (f u) (f w) v ≤
        (n : ℝ) * ∑ t : Fin n, if h : t.1 + 1 < n then hForm A (f t) (f ⟨t.1 + 1, h⟩) v else 0 := by
    intro u w huw
    set d := w.1 - u.1
    by_cases hd : d = 0
    · have heq : u = w := Fin.ext (by omega)
      subst heq
      rw [hForm_self]
      have hnn : 0 ≤ ∑ t : Fin n, if h : t.1 + 1 < n then hForm A (f t) (f ⟨t.1 + 1, h⟩) v else 0 :=
        Finset.sum_nonneg fun t _ => by split_ifs <;> [exact hForm_nonneg _ _ _ _; exact le_rfl]
      positivity
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
    let γ : Fin (d + 1) → X := fun i => f ⟨u.1 + i.1, by have := w.2; omega⟩
    have hp := path_hForm_le A hd1 γ v
    have hγ0 : γ 0 = f u := by simp [γ]
    have hγd : γ ⟨d, Nat.lt_succ_self d⟩ = f w := by
      dsimp [γ]
      congr 1
      ext
      dsimp [d]
      omega
    rw [hγ0, hγd] at hp
    have hd_le : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by have := w.2; omega : d ≤ n)
    have hsum_le : ∑ k : Fin d, hForm A (γ k.castSucc) (γ k.succ) v ≤
        ∑ t : Fin n, if h : t.1 + 1 < n then hForm A (f t) (f ⟨t.1 + 1, h⟩) v else 0 := by
      let emb : Fin d ↪ Fin n :=
        { toFun := fun k => ⟨u.1 + k.1, by have := w.2; omega⟩
          inj' := fun k₁ k₂ h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega) }
      have hmap : ∑ k : Fin d, hForm A (γ k.castSucc) (γ k.succ) v =
          ∑ t ∈ Finset.univ.map emb,
            if h : t.1 + 1 < n then hForm A (f t) (f ⟨t.1 + 1, h⟩) v else 0 := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro k _
        have hlt : (emb k).1 + 1 < n := by
          change u.1 + k.1 + 1 < n
          have := w.2; have := k.2; omega
        simp only [hlt, dite_true]
        rfl
      rw [hmap]
      apply Finset.sum_le_univ_sum_of_nonneg
      intro t
      split_ifs <;> [exact hForm_nonneg _ _ _ _; exact le_rfl]
    have hnn1 : 0 ≤ ∑ k : Fin d, hForm A (γ k.castSucc) (γ k.succ) v :=
      Finset.sum_nonneg fun _ _ => hForm_nonneg _ _ _ _
    exact le_trans hp (mul_le_mul hd_le hsum_le hnn1 (Nat.cast_nonneg n))
  by_cases hab : a.1 ≤ b.1
  · exact hlo a b hab
  · rw [hForm_comm]
    exact hlo b a (by omega)

end GroupAction

section Torus

abbrev Torus (l : ℕ) := Fin 3 → ZMod (l + 3)

def unitVec (l : ℕ) (i : Fin 3) : Torus l := fun j => if j = i then 1 else 0

def edgeTip {l : ℕ} (x : Torus l) (i : Fin 3) : Torus l := fun j => x j + if j = i then 1 else 0

lemma edgeTip_eq_add {l : ℕ} (x : Torus l) (i : Fin 3) :
    edgeTip x i = x + unitVec l i := by
  ext j; simp [edgeTip, unitVec]

variable {α : Type*} [Fintype α]

noncomputable def hAvg {l : ℕ} (A : PermAction (Torus l) α) (z : Torus l) (v : α → ℝ) : ℝ :=
  (((l + 3 : ℕ) ^ 3 : ℕ) : ℝ)⁻¹ * ∑ x : Torus l, hForm A x (x + z) v

noncomputable def dDir {l : ℕ} (A : PermAction (Torus l) α) (i : Fin 3) (v : α → ℝ) : ℝ :=
  hAvg A (unitVec l i) v

lemma hAvg_neg {l : ℕ} (A : PermAction (Torus l) α) (z : Torus l) (v : α → ℝ) :
    hAvg A (-z) v = hAvg A z v := by
  unfold hAvg
  congr 1
  have heq : ∑ x : Torus l, hForm A x (x + (-z)) v =
      ∑ y : Torus l, hForm A (y + z) y v := by
    refine Fintype.sum_equiv (Equiv.addRight (-z)) _ _ fun x => ?_
    simp [add_assoc]
  rw [heq]
  apply Finset.sum_congr rfl
  intro y _
  exact hForm_comm A (y + z) y v

lemma hAvg_shift {l : ℕ} (A : PermAction (Torus l) α) (c z : Torus l) (v : α → ℝ) :
    ∑ x : Torus l, hForm A (x + c) (x + c + z) v = ∑ x : Torus l, hForm A x (x + z) v :=
  Fintype.sum_equiv (Equiv.addRight c) _ _ fun _ => rfl

def dispOfInt (l : ℕ) (k : Fin 3 → ℤ) : Torus l := fun i => (k i : ZMod (l + 3))

private def axisStep (l : ℕ) (i : Fin 3) (s : ℤ) : Torus l :=
  if 0 ≤ s then unitVec l i else -unitVec l i

private lemma nsmul_axisStep {l : ℕ} (i : Fin 3) (k : ℤ) :
    (k.natAbs : ℕ) • axisStep l i k = fun j => if j = i then (k : ZMod (l + 3)) else 0 := by
  ext j
  simp only [Pi.smul_apply, nsmul_eq_mul, axisStep]
  by_cases h0 : 0 ≤ k
  · simp only [h0, ite_true]
    by_cases hji : j = i
    · subst hji
      simp only [unitVec, ite_true, mul_one]
      have hk : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg h0
      rw [← Int.cast_natCast (R := ZMod (l + 3)), hk]
    · simp [unitVec, hji]
  · simp only [h0, ite_false, Pi.neg_apply]
    by_cases hji : j = i
    · subst hji
      simp only [unitVec, ite_true, mul_neg, mul_one]
      have hk : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0)
      have hcast : ((k.natAbs : ℕ) : ZMod (l + 3)) = -(k : ZMod (l + 3)) := by
        rw [← Int.cast_natCast (R := ZMod (l + 3)), hk, Int.cast_neg]
      rw [hcast, neg_neg]
    · simp [unitVec, hji]

private lemma dispOfInt_eq_sum_steps {l : ℕ} (k : Fin 3 → ℤ) :
    dispOfInt l k =
      (k 0).natAbs • axisStep l 0 (k 0) +
      (k 1).natAbs • axisStep l 1 (k 1) +
      (k 2).natAbs • axisStep l 2 (k 2) := by
  ext j
  simp only [dispOfInt, Pi.add_apply, nsmul_axisStep]
  fin_cases j <;> simp

theorem torus_disp_bound {l : ℕ} (A : PermAction (Torus l) α) (k : Fin 3 → ℤ) (v : α → ℝ) :
    hAvg A (dispOfInt l k) v ≤
      (((k 0).natAbs + (k 1).natAbs + (k 2).natAbs : ℕ) : ℝ) *
        (((k 0).natAbs : ℝ) * dDir A 0 v + ((k 1).natAbs : ℝ) * dDir A 1 v +
          ((k 2).natAbs : ℝ) * dDir A 2 v) := by
  set n0 := (k 0).natAbs
  set n1 := (k 1).natAbs
  set n2 := (k 2).natAbs
  set m := n0 + n1 + n2
  by_cases hm : m = 0
  · have h0 : n0 = 0 := by omega
    have h1 : n1 = 0 := by omega
    have h2 : n2 = 0 := by omega
    have hdisp : dispOfInt l k = 0 := by
      rw [dispOfInt_eq_sum_steps]
      change n0 • axisStep l 0 (k 0) + n1 • axisStep l 1 (k 1) + n2 • axisStep l 2 (k 2) = 0
      rw [h0, h1, h2]; simp
    rw [hdisp]
    have hzero : hAvg A 0 v = 0 := by simp [hAvg, hForm_self]
    rw [hzero]
    change 0 ≤ (((n0 + n1 + n2 : ℕ) : ℝ)) * _
    rw [h0, h1, h2]
    simp
  have hm_ge1 : 1 ≤ m := Nat.pos_of_ne_zero hm
  set s0 := axisStep l 0 (k 0)
  set s1 := axisStep l 1 (k 1)
  set s2 := axisStep l 2 (k 2)
  let offset : ℕ → Torus l := fun r =>
    if r ≤ n0 then r • s0
    else if r ≤ n0 + n1 then n0 • s0 + (r - n0) • s1
    else n0 • s0 + n1 • s1 + (r - (n0 + n1)) • s2
  have hoff0 : offset 0 = 0 := by simp [offset]
  have hoffm : offset m = dispOfInt l k := by
    rw [dispOfInt_eq_sum_steps]
    change offset m = n0 • s0 + n1 • s1 + n2 • s2
    dsimp [offset, m]
    split_ifs with h1 h2
    · have hn1 : n1 = 0 := by omega
      have hn2 : n2 = 0 := by omega
      simp [hn1, hn2]
    · have hn2 : n2 = 0 := by omega
      simp [hn2]
    · have hsub : n0 + n1 + n2 - (n0 + n1) = n2 := by omega
      rw [hsub]
  have hstep_diff : ∀ r < m,
      offset (r + 1) = offset r +
        (if r < n0 then s0 else if r < n0 + n1 then s1 else s2) := by
    intro r hr
    dsimp [offset]
    by_cases h1 : r < n0
    · have h1a : r ≤ n0 := le_of_lt h1
      have h1b : r + 1 ≤ n0 := h1
      simp only [h1, h1a, h1b, ite_true, succ_nsmul]
    · by_cases h2 : r < n0 + n1
      · have h2b : r + 1 ≤ n0 + n1 := h2
        have h1b : ¬ r + 1 ≤ n0 := by omega
        by_cases heq : r = n0
        · rw [heq]
          have h1' : ¬ n0 < n0 := by omega
          have h2' : n0 < n0 + n1 := by omega
          have h1b' : ¬ n0 + 1 ≤ n0 := by omega
          have h2b' : n0 + 1 ≤ n0 + n1 := by omega
          have hsub : n0 + 1 - n0 = 1 := by omega
          simp only [h1', h2', h1b', h2b', le_refl, ite_true, ite_false, hsub, one_nsmul]
        · have h1a : ¬ r ≤ n0 := by omega
          have h2a : r ≤ n0 + n1 := le_of_lt h2
          have hsub : r + 1 - n0 = (r - n0) + 1 := by omega
          simp only [h1, h2, h1a, h2a, h1b, h2b, ite_true, ite_false, hsub, succ_nsmul, add_assoc]
      · have h1b : ¬ r + 1 ≤ n0 := by omega
        have h2b : ¬ r + 1 ≤ n0 + n1 := by omega
        by_cases heq : r = n0 + n1
        · rw [heq]
          have h1' : ¬ n0 + n1 < n0 := by omega
          have h2' : ¬ n0 + n1 < n0 + n1 := by omega
          have h1b' : ¬ n0 + n1 + 1 ≤ n0 := by omega
          have h2b' : ¬ n0 + n1 + 1 ≤ n0 + n1 := by omega
          have hsub2 : n0 + n1 + 1 - (n0 + n1) = 1 := by omega
          by_cases hn1 : n1 = 0
          · rw [hn1]
            have h1'' : ¬ n0 + 1 ≤ n0 := by omega
            have h2'' : ¬ n0 < n0 := by omega
            have hsub'' : n0 + 1 - n0 = 1 := by omega
            simp only [add_zero, le_refl, h1'', h2'', ite_true, ite_false, hsub'', zero_smul,
              one_nsmul]
          · have h1a : ¬ n0 + n1 ≤ n0 := by omega
            have hsub1 : n0 + n1 - n0 = n1 := by omega
            simp only [h1', h2', h1a, le_refl, h1b', h2b', ite_true, ite_false, hsub1, hsub2,
              one_nsmul]
        · have h1a : ¬ r ≤ n0 := by omega
          have h2a : ¬ r ≤ n0 + n1 := by omega
          have hsub : r + 1 - (n0 + n1) = (r - (n0 + n1)) + 1 := by omega
          simp only [h1, h2, h1a, h2a, h1b, h2b, ite_false, hsub, succ_nsmul, add_assoc]
  have hpoint : ∀ x : Torus l,
      hForm A x (x + dispOfInt l k) v ≤
        (m : ℝ) * ∑ r : Fin m,
          hForm A (x + offset r.1) (x + offset r.1 +
            (if r.1 < n0 then s0 else if r.1 < n0 + n1 then s1 else s2)) v := by
    intro x
    let γ : Fin (m + 1) → Torus l := fun i => x + offset i.1
    have h := path_hForm_le A hm_ge1 γ v
    have h0 : γ 0 = x := by simp [γ, hoff0]
    have hm' : γ ⟨m, Nat.lt_succ_self m⟩ = x + dispOfInt l k := by simp [γ, hoffm]
    rw [h0, hm'] at h
    refine le_trans h (le_of_eq ?_)
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    simp only [γ, Fin.val_castSucc, Fin.val_succ, hstep_diff r.1 r.2, add_assoc]
  have hsum_x : ∑ x : Torus l, hForm A x (x + dispOfInt l k) v ≤
      (m : ℝ) * ∑ r : Fin m,
        ∑ x : Torus l, hForm A x (x + (if r.1 < n0 then s0 else if r.1 < n0 + n1 then s1 else s2)) v := by
    calc
      ∑ x : Torus l, hForm A x (x + dispOfInt l k) v
          ≤ ∑ x : Torus l, (m : ℝ) * ∑ r : Fin m,
              hForm A (x + offset r.1) (x + offset r.1 +
                (if r.1 < n0 then s0 else if r.1 < n0 + n1 then s1 else s2)) v :=
            Finset.sum_le_sum fun x _ => hpoint x
      _ = (m : ℝ) * ∑ r : Fin m, ∑ x : Torus l,
              hForm A (x + offset r.1) (x + offset r.1 +
                (if r.1 < n0 then s0 else if r.1 < n0 + n1 then s1 else s2)) v := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (m : ℝ) * ∑ r : Fin m, ∑ x : Torus l,
              hForm A x (x + (if r.1 < n0 then s0 else if r.1 < n0 + n1 then s1 else s2)) v := by
            congr 1
            apply Finset.sum_congr rfl
            intro r _
            exact hAvg_shift A (offset r.1) _ v
  have hV_pos : (0 : ℝ) < (((l + 3 : ℕ) ^ 3 : ℕ) : ℝ) := by positivity
  have hdiv := mul_le_mul_of_nonneg_left hsum_x (inv_nonneg.mpr hV_pos.le)
  have havg_s : ∀ i : Fin 3, hAvg A (axisStep l i (k i)) v = dDir A i v := by
    intro i
    dsimp [axisStep, dDir]
    split_ifs
    · rfl
    · exact hAvg_neg A (unitVec l i) v
  have hinner_eval :
      (((l + 3 : ℕ) ^ 3 : ℕ) : ℝ)⁻¹ *
        ∑ r : Fin m, ∑ x : Torus l,
          hForm A x (x + (if r.1 < n0 then s0 else if r.1 < n0 + n1 then s1 else s2)) v =
      (n0 : ℝ) * dDir A 0 v + (n1 : ℝ) * dDir A 1 v + (n2 : ℝ) * dDir A 2 v := by
    rw [Finset.mul_sum]
    have hterm : ∀ r : Fin m,
        (((l + 3 : ℕ) ^ 3 : ℕ) : ℝ)⁻¹ *
          ∑ x : Torus l, hForm A x (x + (if r.1 < n0 then s0 else if r.1 < n0 + n1 then s1 else s2)) v =
        if r.1 < n0 then dDir A 0 v else if r.1 < n0 + n1 then dDir A 1 v else dDir A 2 v := by
      intro r
      split_ifs
      · exact havg_s 0
      · exact havg_s 1
      · exact havg_s 2
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun r => if r < n0 then dDir A 0 v else if r < n0 + n1 then dDir A 1 v else dDir A 2 v) m]
    have hsplit : ∀ a b c : ℕ,
        ∑ r ∈ Finset.range (a + b + c),
          (if r < a then dDir A 0 v else if r < a + b then dDir A 1 v else dDir A 2 v) =
        (a : ℝ) * dDir A 0 v + (b : ℝ) * dDir A 1 v + (c : ℝ) * dDir A 2 v := by
      intro a b c
      rw [Finset.sum_range_add, Finset.sum_range_add]
      have hA : ∑ r ∈ Finset.range a,
          (if r < a then dDir A 0 v else if r < a + b then dDir A 1 v else dDir A 2 v) =
          (a : ℝ) * dDir A 0 v := by
        have hc : ∑ r ∈ Finset.range a,
            (if r < a then dDir A 0 v else if r < a + b then dDir A 1 v else dDir A 2 v) =
            ∑ _r ∈ Finset.range a, dDir A 0 v :=
          Finset.sum_congr rfl fun r hr => by simp [Finset.mem_range.mp hr]
        rw [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hB : ∑ r ∈ Finset.range b,
          (if a + r < a then dDir A 0 v else if a + r < a + b then dDir A 1 v else dDir A 2 v) =
          (b : ℝ) * dDir A 1 v := by
        have hc : ∑ r ∈ Finset.range b,
            (if a + r < a then dDir A 0 v else if a + r < a + b then dDir A 1 v else dDir A 2 v) =
            ∑ _r ∈ Finset.range b, dDir A 1 v :=
          Finset.sum_congr rfl fun r hr => by
            have hr' := Finset.mem_range.mp hr
            have h1 : ¬ a + r < a := by omega
            have h2 : a + r < a + b := by omega
            simp [h1, h2]
        rw [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hC : ∑ r ∈ Finset.range c,
          (if a + b + r < a then dDir A 0 v else if a + b + r < a + b then dDir A 1 v else dDir A 2 v) =
          (c : ℝ) * dDir A 2 v := by
        have hc : ∑ r ∈ Finset.range c,
            (if a + b + r < a then dDir A 0 v else if a + b + r < a + b then dDir A 1 v else dDir A 2 v) =
            ∑ _r ∈ Finset.range c, dDir A 2 v :=
          Finset.sum_congr rfl fun r _ => by
            have h1 : ¬ a + b + r < a := by omega
            have h2 : ¬ a + b + r < a + b := by omega
            simp [h1, h2]
        rw [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hA, hB, hC]
    exact hsplit n0 n1 n2
  calc
    hAvg A (dispOfInt l k) v
        = (((l + 3 : ℕ) ^ 3 : ℕ) : ℝ)⁻¹ * ∑ x : Torus l, hForm A x (x + dispOfInt l k) v := rfl
    _ ≤ (((l + 3 : ℕ) ^ 3 : ℕ) : ℝ)⁻¹ *
          ((m : ℝ) * ∑ r : Fin m, ∑ x : Torus l,
            hForm A x (x + (if r.1 < n0 then s0 else if r.1 < n0 + n1 then s1 else s2)) v) := hdiv
    _ = (m : ℝ) * ((((l + 3 : ℕ) ^ 3 : ℕ) : ℝ)⁻¹ *
          ∑ r : Fin m, ∑ x : Torus l,
            hForm A x (x + (if r.1 < n0 then s0 else if r.1 < n0 + n1 then s1 else s2)) v) := by ring
    _ = (m : ℝ) * ((n0 : ℝ) * dDir A 0 v + (n1 : ℝ) * dDir A 1 v + (n2 : ℝ) * dDir A 2 v) := by
          rw [hinner_eval]

end Torus

section BoxBound

abbrev BoxPt (s0 s1 s2 : ℕ) := Fin s0 × Fin s1 × Fin s2

def boxEmb {l : ℕ} (o : Torus l) {s0 s1 s2 : ℕ} (p : BoxPt s0 s1 s2) : Torus l :=
  fun i => o i + match i with
    | 0 => (p.1.1 : ZMod (l + 3))
    | 1 => (p.2.1.1 : ZMod (l + 3))
    | 2 => (p.2.2.1 : ZMod (l + 3))

lemma boxEmb_injective {l : ℕ} (o : Torus l) {s0 s1 s2 : ℕ}
    (h0 : s0 ≤ l + 3) (h1 : s1 ≤ l + 3) (h2 : s2 ≤ l + 3) :
    Function.Injective (boxEmb o (s0 := s0) (s1 := s1) (s2 := s2)) := by
  rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
  have hval0 : a1.1 = a2.1 := by
    have hi := congr_fun h 0
    simp only [boxEmb, add_right_inj] at hi
    have hv := congr_arg ZMod.val hi
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le a1.2 h0),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le a2.2 h0)] at hv
    exact hv
  have hval1 : b1.1 = b2.1 := by
    have hi := congr_fun h 1
    simp only [boxEmb, add_right_inj] at hi
    have hv := congr_arg ZMod.val hi
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le b1.2 h1),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le b2.2 h1)] at hv
    exact hv
  have hval2 : c1.1 = c2.1 := by
    have hi := congr_fun h 2
    simp only [boxEmb, add_right_inj] at hi
    have hv := congr_arg ZMod.val hi
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le c1.2 h2),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le c2.2 h2)] at hv
    exact hv
  exact Prod.ext (Fin.ext hval0) (Prod.ext (Fin.ext hval1) (Fin.ext hval2))

variable {α : Type*} [Fintype α]

noncomputable def boxEnergy {l : ℕ} (A : PermAction (Torus l) α) (o : Torus l)
    (s0 s1 s2 : ℕ) (v : α → ℝ) : ℝ :=
  (∑ a : Fin s0, ∑ b : Fin s1, ∑ c : Fin s2,
      if a.1 + 1 < s0 then hForm A (boxEmb o (a, b, c)) (edgeTip (boxEmb o (a, b, c)) 0) v else 0) +
  (∑ a : Fin s0, ∑ b : Fin s1, ∑ c : Fin s2,
      if b.1 + 1 < s1 then hForm A (boxEmb o (a, b, c)) (edgeTip (boxEmb o (a, b, c)) 1) v else 0) +
  (∑ a : Fin s0, ∑ b : Fin s1, ∑ c : Fin s2,
      if c.1 + 1 < s2 then hForm A (boxEmb o (a, b, c)) (edgeTip (boxEmb o (a, b, c)) 2) v else 0)

theorem box_complete_bound {l : ℕ} (A : PermAction (Torus l) α) (o : Torus l)
    {s0 s1 s2 L : ℕ} (hs0 : s0 ≤ L) (hs1 : s1 ≤ L) (hs2 : s2 ≤ L) (v : α → ℝ) :
    ∑ p₁ : BoxPt s0 s1 s2, ∑ p₂ : BoxPt s0 s1 s2, hForm A (boxEmb o p₁) (boxEmb o p₂) v ≤
      3 * (L : ℝ) ^ 2 * ((s0 * s1 * s2 : ℕ) : ℝ) * boxEnergy A o s0 s1 s2 v := by
  let E0 := ∑ a : Fin s0, ∑ b : Fin s1, ∑ c : Fin s2,
    if a.1 + 1 < s0 then hForm A (boxEmb o (a, b, c)) (edgeTip (boxEmb o (a, b, c)) 0) v else 0
  let E1 := ∑ a : Fin s0, ∑ b : Fin s1, ∑ c : Fin s2,
    if b.1 + 1 < s1 then hForm A (boxEmb o (a, b, c)) (edgeTip (boxEmb o (a, b, c)) 1) v else 0
  let E2 := ∑ a : Fin s0, ∑ b : Fin s1, ∑ c : Fin s2,
    if c.1 + 1 < s2 then hForm A (boxEmb o (a, b, c)) (edgeTip (boxEmb o (a, b, c)) 2) v else 0
  have hE0_nn : 0 ≤ E0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hForm_nonneg _ _ _ _; exact le_rfl]
  have hE1_nn : 0 ≤ E1 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hForm_nonneg _ _ _ _; exact le_rfl]
  have hE2_nn : 0 ≤ E2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact hForm_nonneg _ _ _ _; exact le_rfl]
  have hpair : ∀ (a1 a2 : Fin s0) (b1 b2 : Fin s1) (c1 c2 : Fin s2),
      hForm A (boxEmb o (a1, b1, c1)) (boxEmb o (a2, b2, c2)) v ≤
        3 * ((s0 : ℝ) * (∑ t : Fin s0,
              if t.1 + 1 < s0 then hForm A (boxEmb o (t, b1, c1)) (edgeTip (boxEmb o (t, b1, c1)) 0) v else 0) +
             (s1 : ℝ) * (∑ t : Fin s1,
              if t.1 + 1 < s1 then hForm A (boxEmb o (a2, t, c1)) (edgeTip (boxEmb o (a2, t, c1)) 1) v else 0) +
             (s2 : ℝ) * (∑ t : Fin s2,
              if t.1 + 1 < s2 then hForm A (boxEmb o (a2, b2, t)) (edgeTip (boxEmb o (a2, b2, t)) 2) v else 0)) := by
    intro a1 a2 b1 b2 c1 c2
    let γ : Fin 4 → Torus l := fun k => match k with
      | 0 => boxEmb o (a1, b1, c1)
      | 1 => boxEmb o (a2, b1, c1)
      | 2 => boxEmb o (a2, b2, c1)
      | 3 => boxEmb o (a2, b2, c2)
    have h3 := path_hForm_le A (m := 3) (by norm_num) γ v
    rw [Fin.sum_univ_three] at h3
    have hseg0 : hForm A (boxEmb o (a1, b1, c1)) (boxEmb o (a2, b1, c1)) v ≤
        (s0 : ℝ) * ∑ t : Fin s0,
          if t.1 + 1 < s0 then hForm A (boxEmb o (t, b1, c1)) (edgeTip (boxEmb o (t, b1, c1)) 0) v else 0 := by
      have h := line_hForm_le A (fun t : Fin s0 => boxEmb o (t, b1, c1)) a1 a2 v
      refine le_trans h (le_of_eq ?_)
      congr 1; apply Finset.sum_congr rfl; intro t _
      by_cases ht : t.1 + 1 < s0
      · simp only [ht, dite_true, ite_true]
        congr 1
        ext i; fin_cases i <;> simp [boxEmb, edgeTip, add_assoc]
      · simp [ht]
    have hseg1 : hForm A (boxEmb o (a2, b1, c1)) (boxEmb o (a2, b2, c1)) v ≤
        (s1 : ℝ) * ∑ t : Fin s1,
          if t.1 + 1 < s1 then hForm A (boxEmb o (a2, t, c1)) (edgeTip (boxEmb o (a2, t, c1)) 1) v else 0 := by
      have h := line_hForm_le A (fun t : Fin s1 => boxEmb o (a2, t, c1)) b1 b2 v
      refine le_trans h (le_of_eq ?_)
      congr 1; apply Finset.sum_congr rfl; intro t _
      by_cases ht : t.1 + 1 < s1
      · simp only [ht, dite_true, ite_true]
        congr 1
        ext i; fin_cases i <;> simp [boxEmb, edgeTip, add_assoc]
      · simp [ht]
    have hseg2 : hForm A (boxEmb o (a2, b2, c1)) (boxEmb o (a2, b2, c2)) v ≤
        (s2 : ℝ) * ∑ t : Fin s2,
          if t.1 + 1 < s2 then hForm A (boxEmb o (a2, b2, t)) (edgeTip (boxEmb o (a2, b2, t)) 2) v else 0 := by
      have h := line_hForm_le A (fun t : Fin s2 => boxEmb o (a2, b2, t)) c1 c2 v
      refine le_trans h (le_of_eq ?_)
      congr 1; apply Finset.sum_congr rfl; intro t _
      by_cases ht : t.1 + 1 < s2
      · simp only [ht, dite_true, ite_true]
        congr 1
        ext i; fin_cases i <;> simp [boxEmb, edgeTip, add_assoc]
      · simp [ht]
    dsimp [γ] at h3
    linarith
  have hsum_all :
      ∑ p₁ : BoxPt s0 s1 s2, ∑ p₂ : BoxPt s0 s1 s2, hForm A (boxEmb o p₁) (boxEmb o p₂) v ≤
      3 * ((s0 : ℝ) ^ 2 * ((s0 * s1 * s2 : ℕ) : ℝ) * E0 +
           (s1 : ℝ) ^ 2 * ((s0 * s1 * s2 : ℕ) : ℝ) * E1 +
           (s2 : ℝ) ^ 2 * ((s0 * s1 * s2 : ℕ) : ℝ) * E2) := by
    simp only [Fintype.sum_prod_type]
    have hle :
        ∑ a1 : Fin s0, ∑ b1 : Fin s1, ∑ c1 : Fin s2,
          ∑ a2 : Fin s0, ∑ b2 : Fin s1, ∑ c2 : Fin s2,
            hForm A (boxEmb o (a1, b1, c1)) (boxEmb o (a2, b2, c2)) v ≤
        ∑ a1 : Fin s0, ∑ b1 : Fin s1, ∑ c1 : Fin s2,
          ∑ a2 : Fin s0, ∑ b2 : Fin s1, ∑ c2 : Fin s2,
            3 * ((s0 : ℝ) * (∑ t : Fin s0,
                  if t.1 + 1 < s0 then hForm A (boxEmb o (t, b1, c1)) (edgeTip (boxEmb o (t, b1, c1)) 0) v else 0) +
                 (s1 : ℝ) * (∑ t : Fin s1,
                  if t.1 + 1 < s1 then hForm A (boxEmb o (a2, t, c1)) (edgeTip (boxEmb o (a2, t, c1)) 1) v else 0) +
                 (s2 : ℝ) * (∑ t : Fin s2,
                  if t.1 + 1 < s2 then hForm A (boxEmb o (a2, b2, t)) (edgeTip (boxEmb o (a2, b2, t)) 2) v else 0)) :=
      Finset.sum_le_sum fun a1 _ => Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun c1 _ =>
        Finset.sum_le_sum fun a2 _ => Finset.sum_le_sum fun b2 _ => Finset.sum_le_sum fun c2 _ =>
          hpair a1 a2 b1 b2 c1 c2
    refine le_trans hle (le_of_eq ?_)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    have hs0_eval :
        (s0 : ℝ) * ∑ _a1 : Fin s0, ∑ b1 : Fin s1, ∑ c1 : Fin s2,
          ∑ _a2 : Fin s0, ∑ _b2 : Fin s1, ∑ _c2 : Fin s2,
            ∑ t : Fin s0,
              (if t.1 + 1 < s0 then hForm A (boxEmb o (t, b1, c1)) (edgeTip (boxEmb o (t, b1, c1)) 0) v else 0) =
        (s0 : ℝ) ^ 2 * ((s0 * s1 * s2 : ℕ) : ℝ) * E0 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have hswap : ∑ b1 : Fin s1, ∑ c1 : Fin s2, ∑ t : Fin s0,
          (if t.1 + 1 < s0 then hForm A (boxEmb o (t, b1, c1)) (edgeTip (boxEmb o (t, b1, c1)) 0) v else 0) = E0 := by
        dsimp [E0]
        calc
          ∑ b1 : Fin s1, ∑ c1 : Fin s2, ∑ t : Fin s0,
              (if t.1 + 1 < s0 then hForm A (boxEmb o (t, b1, c1)) (edgeTip (boxEmb o (t, b1, c1)) 0) v else 0)
              = ∑ b1 : Fin s1, ∑ t : Fin s0, ∑ c1 : Fin s2,
                  (if t.1 + 1 < s0 then hForm A (boxEmb o (t, b1, c1)) (edgeTip (boxEmb o (t, b1, c1)) 0) v else 0) :=
                Finset.sum_congr rfl fun b1 _ => Finset.sum_comm
          _ = ∑ t : Fin s0, ∑ b1 : Fin s1, ∑ c1 : Fin s2,
                  (if t.1 + 1 < s0 then hForm A (boxEmb o (t, b1, c1)) (edgeTip (boxEmb o (t, b1, c1)) 0) v else 0) :=
                Finset.sum_comm
      rw [hswap]; push_cast; ring
    have hs1_eval :
        (s1 : ℝ) * ∑ _a1 : Fin s0, ∑ _b1 : Fin s1, ∑ c1 : Fin s2,
          ∑ a2 : Fin s0, ∑ _b2 : Fin s1, ∑ _c2 : Fin s2,
            ∑ t : Fin s1,
              (if t.1 + 1 < s1 then hForm A (boxEmb o (a2, t, c1)) (edgeTip (boxEmb o (a2, t, c1)) 1) v else 0) =
        (s1 : ℝ) ^ 2 * ((s0 * s1 * s2 : ℕ) : ℝ) * E1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have hswap : ∑ c1 : Fin s2, ∑ a2 : Fin s0, ∑ t : Fin s1,
          (if t.1 + 1 < s1 then hForm A (boxEmb o (a2, t, c1)) (edgeTip (boxEmb o (a2, t, c1)) 1) v else 0) = E1 := by
        dsimp [E1]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a2 _
        rw [Finset.sum_comm]
      rw [hswap]; push_cast; ring
    have hs2_eval :
        (s2 : ℝ) * ∑ _a1 : Fin s0, ∑ _b1 : Fin s1, ∑ _c1 : Fin s2,
          ∑ a2 : Fin s0, ∑ b2 : Fin s1, ∑ _c2 : Fin s2,
            ∑ t : Fin s2,
              (if t.1 + 1 < s2 then hForm A (boxEmb o (a2, b2, t)) (edgeTip (boxEmb o (a2, b2, t)) 2) v else 0) =
        (s2 : ℝ) ^ 2 * ((s0 * s1 * s2 : ℕ) : ℝ) * E2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      dsimp [E2]
      push_cast; ring
    rw [hs0_eval, hs1_eval, hs2_eval]
  have hs0R : (s0 : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by
    have : (s0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hs0
    nlinarith [Nat.cast_nonneg (α := ℝ) s0]
  have hs1R : (s1 : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by
    have : (s1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hs1
    nlinarith [Nat.cast_nonneg (α := ℝ) s1]
  have hs2R : (s2 : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by
    have : (s2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hs2
    nlinarith [Nat.cast_nonneg (α := ℝ) s2]
  have hV_nn : (0 : ℝ) ≤ ((s0 * s1 * s2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hc0 : (s0 : ℝ) ^ 2 * ((s0 * s1 * s2 : ℕ) : ℝ) * E0 ≤
      (L : ℝ) ^ 2 * ((s0 * s1 * s2 : ℕ) : ℝ) * E0 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs0R hV_nn) hE0_nn
  have hc1 : (s1 : ℝ) ^ 2 * ((s0 * s1 * s2 : ℕ) : ℝ) * E1 ≤
      (L : ℝ) ^ 2 * ((s0 * s1 * s2 : ℕ) : ℝ) * E1 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs1R hV_nn) hE1_nn
  have hc2 : (s2 : ℝ) ^ 2 * ((s0 * s1 * s2 : ℕ) : ℝ) * E2 ≤
      (L : ℝ) ^ 2 * ((s0 * s1 * s2 : ℕ) : ℝ) * E2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs2R hV_nn) hE2_nn
  have hE_eq : boxEnergy A o s0 s1 s2 v = E0 + E1 + E2 := rfl
  rw [hE_eq]
  linarith

end BoxBound

end FerroPermCmp
