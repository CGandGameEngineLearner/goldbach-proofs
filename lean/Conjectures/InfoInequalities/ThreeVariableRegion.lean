import Mathlib

/-!
# The closure of the three-variable entropy region is the Shannon cone

Task L-info-inequalities-three-variable-region, desk info-inequalities.

Claim: every function on the subsets of a three-point set that is zero on the empty set,
monotone and submodular is approximated, within any positive error, by the entropy function
of a probability distribution on three finite coordinates.

Source of the statement: Z. Zhang and R. W. Yeung, A non-Shannon-type conditional inequality
of information quantities, IEEE Transactions on Information Theory 43 (1997), where the
three-variable case is settled. The proof below is an own construction. No code from other
projects was used. It depends on Mathlib only.

Steps.
* `decomp`: such a function is a nonnegative combination of functions S ↦ [S ∩ T nonempty]
  and of the function S ↦ min (card S) 2.
* `common_exists`: for each T and each t ≥ 0 the function S ↦ t * [S ∩ T nonempty] is the
  entropy function of a distribution (one variable of entropy t, repeated on the coordinates
  in T and constant on the other coordinates).
* `xor_base`: two independent uniform variables on a cyclic group of order m, together with
  their sum, have the entropy function S ↦ min (card S) 2 * log m.
* `mix_exists`: a mixture with a point mass scales an entropy function by the weight lam, up
  to the binary entropy of lam.
* `xor_exists`: hence t * min (card S) 2 is approximated by entropy functions.
* `prod_exists`: entropy functions add under independent products.
* `multi`, `main`: assembly of the parts.

Written with Claude Fable 5.2 in Claude Code. Helper agents proved the six interface lemmas
from my proof plan; the kernel checked the merged file.
-/

namespace ThreeVariableRegionAux

/-- The entropy of the coordinates in `S`, exactly as in the statement. -/
noncomputable def H (n k : ℕ) (p : (Fin n → Fin k) → ℝ) (S : Finset (Fin n)) : ℝ := by
  classical
  exact ∑ x : Fin n → Fin k,
    -(p x * Real.log (∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i), p y))

/-- Probability distributions on the functions `Fin n → Fin k`. -/
def Dist (n k : ℕ) (p : (Fin n → Fin k) → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

theorem H_eq (n k : ℕ) (p : (Fin n → Fin k) → ℝ) (S : Finset (Fin n)) :
    H n k p S = ∑ x : Fin n → Fin k,
      -(p x * Real.log (∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i), p y)) := rfl

/-! Part P1. -/

/-! Part P1: entropy vectors add under independent products. -/

/-- Functions into `Fin (k₁ * k₂)` are pairs of functions into `Fin k₁` and `Fin k₂`. -/
def p1_E (n k₁ k₂ : ℕ) : (Fin n → Fin (k₁ * k₂)) ≃ (Fin n → Fin k₁) × (Fin n → Fin k₂) where
  toFun x := (fun i => (finProdFinEquiv.symm (x i)).1, fun i => (finProdFinEquiv.symm (x i)).2)
  invFun z := fun i => finProdFinEquiv (z.1 i, z.2 i)
  left_inv x := by
    funext i
    exact finProdFinEquiv.apply_symm_apply (x i)
  right_inv z := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · show (finProdFinEquiv.symm (finProdFinEquiv (z.1 i, z.2 i))).1 = z.1 i
      rw [Equiv.symm_apply_apply]
    · show (finProdFinEquiv.symm (finProdFinEquiv (z.1 i, z.2 i))).2 = z.2 i
      rw [Equiv.symm_apply_apply]

theorem p1_E_eq_iff (n k₁ k₂ : ℕ) (x y : Fin n → Fin (k₁ * k₂)) (i : Fin n) :
    y i = x i ↔ (p1_E n k₁ k₂ y).1 i = (p1_E n k₁ k₂ x).1 i
      ∧ (p1_E n k₁ k₂ y).2 i = (p1_E n k₁ k₂ x).2 i := by
  constructor
  · intro h
    constructor
    · show (finProdFinEquiv.symm (y i)).1 = (finProdFinEquiv.symm (x i)).1
      rw [h]
    · show (finProdFinEquiv.symm (y i)).2 = (finProdFinEquiv.symm (x i)).2
      rw [h]
  · rintro ⟨h1, h2⟩
    have h3 : (finProdFinEquiv (m := k₁) (n := k₂)).symm (y i) = finProdFinEquiv.symm (x i) :=
      Prod.ext h1 h2
    exact finProdFinEquiv.symm.injective h3

/-- The marginal mass of a product distribution is the product of the marginal masses. -/
theorem p1_marg (n k₁ k₂ : ℕ) (p₁ : (Fin n → Fin k₁) → ℝ) (p₂ : (Fin n → Fin k₂) → ℝ)
    (S : Finset (Fin n)) (x : Fin n → Fin (k₁ * k₂)) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin (k₁ * k₂) => ∀ i ∈ S, y i = x i),
        p₁ (p1_E n k₁ k₂ y).1 * p₂ (p1_E n k₁ k₂ y).2
      = (∑ y ∈ Finset.univ.filter
            (fun y : Fin n → Fin k₁ => ∀ i ∈ S, y i = (p1_E n k₁ k₂ x).1 i), p₁ y)
        * (∑ y ∈ Finset.univ.filter
            (fun y : Fin n → Fin k₂ => ∀ i ∈ S, y i = (p1_E n k₁ k₂ x).2 i), p₂ y) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_equiv (p1_E n k₁ k₂) (fun y => ?_) (fun y _ => rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  constructor
  · intro h
    exact ⟨fun i hi => ((p1_E_eq_iff n k₁ k₂ x y i).1 (h i hi)).1,
      fun i hi => ((p1_E_eq_iff n k₁ k₂ x y i).1 (h i hi)).2⟩
  · rintro ⟨h1, h2⟩ i hi
    exact (p1_E_eq_iff n k₁ k₂ x y i).2 ⟨h1 i hi, h2 i hi⟩

theorem p1_le_marg (n k : ℕ) (p : (Fin n → Fin k) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (S : Finset (Fin n)) (x : Fin n → Fin k) :
    p x ≤ ∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i), p y := by
  exact Finset.single_le_sum (f := p) (fun y _ => hp y)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun i _ => rfl⟩)

theorem p1_log_split (a b m₁ m₂ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ham : a ≤ m₁) (hbm : b ≤ m₂) :
    -(a * b * Real.log (m₁ * m₂))
      = -(a * Real.log m₁) * b + a * -(b * Real.log m₂) := by
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · rw [← ha0]
    ring
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · rw [← hb0]
    ring
  have h1 : 0 < m₁ := lt_of_lt_of_le ha0 ham
  have h2 : 0 < m₂ := lt_of_lt_of_le hb0 hbm
  rw [Real.log_mul h1.ne' h2.ne']
  ring

theorem p1_sum_split {α β : Type} [Fintype α] [Fintype β] (a g : α → ℝ) (b h : β → ℝ)
    (ha : ∑ x, a x = 1) (hb : ∑ y, b y = 1) :
    ∑ z : α × β, (g z.1 * b z.2 + a z.1 * h z.2) = ∑ x, g x + ∑ y, h y := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ha, hb, mul_one, one_mul]

theorem p1_H_prod (n k₁ k₂ : ℕ) (p₁ : (Fin n → Fin k₁) → ℝ) (p₂ : (Fin n → Fin k₂) → ℝ)
    (h₁ : Dist n k₁ p₁) (h₂ : Dist n k₂ p₂) (S : Finset (Fin n)) :
    H n (k₁ * k₂) (fun x => p₁ (p1_E n k₁ k₂ x).1 * p₂ (p1_E n k₁ k₂ x).2) S
      = H n k₁ p₁ S + H n k₂ p₂ S := by
  rw [H_eq, H_eq, H_eq]
  refine (Fintype.sum_equiv (p1_E n k₁ k₂) _
    (fun z : (Fin n → Fin k₁) × (Fin n → Fin k₂) =>
      -(p₁ z.1 * Real.log (∑ y ∈ Finset.univ.filter
          (fun y : Fin n → Fin k₁ => ∀ i ∈ S, y i = z.1 i), p₁ y)) * p₂ z.2
      + p₁ z.1 * -(p₂ z.2 * Real.log (∑ y ∈ Finset.univ.filter
          (fun y : Fin n → Fin k₂ => ∀ i ∈ S, y i = z.2 i), p₂ y)))
    (fun x => ?_)).trans
    (p1_sum_split p₁
      (fun z₁ : Fin n → Fin k₁ => -(p₁ z₁ * Real.log (∑ y ∈ Finset.univ.filter
          (fun y : Fin n → Fin k₁ => ∀ i ∈ S, y i = z₁ i), p₁ y)))
      p₂
      (fun z₂ : Fin n → Fin k₂ => -(p₂ z₂ * Real.log (∑ y ∈ Finset.univ.filter
          (fun y : Fin n → Fin k₂ => ∀ i ∈ S, y i = z₂ i), p₂ y)))
      h₁.2 h₂.2)
  rw [p1_marg]
  exact p1_log_split _ _ _ _ (h₁.1 _) (h₂.1 _) (p1_le_marg n k₁ p₁ h₁.1 S _)
    (p1_le_marg n k₂ p₂ h₂.1 S _)

-- part P1
theorem prod_exists (k₁ k₂ : ℕ) (p₁ : (Fin 3 → Fin k₁) → ℝ) (p₂ : (Fin 3 → Fin k₂) → ℝ)
    (h₁ : Dist 3 k₁ p₁) (h₂ : Dist 3 k₂ p₂) :
    ∃ (k : ℕ) (p : (Fin 3 → Fin k) → ℝ), Dist 3 k p ∧
      ∀ S : Finset (Fin 3), H 3 k p S = H 3 k₁ p₁ S + H 3 k₂ p₂ S := by
  refine ⟨k₁ * k₂, fun x => p₁ (p1_E 3 k₁ k₂ x).1 * p₂ (p1_E 3 k₁ k₂ x).2, ⟨?_, ?_⟩, ?_⟩
  · intro x
    exact mul_nonneg (h₁.1 _) (h₂.1 _)
  · rw [Fintype.sum_equiv (p1_E 3 k₁ k₂) (fun x => p₁ (p1_E 3 k₁ k₂ x).1 * p₂ (p1_E 3 k₁ k₂ x).2)
      (fun z : (Fin 3 → Fin k₁) × (Fin 3 → Fin k₂) => p₁ z.1 * p₂ z.2) (fun x => rfl),
      Fintype.sum_prod_type, ← Fintype.sum_mul_sum, h₁.2, h₂.2, one_mul]
  · intro S
    exact p1_H_prod 3 k₁ k₂ p₁ p₂ h₁ h₂ S

/-! Part P2. -/

/-- Part P2, general step: entropy of a distribution carried by the points `c a`. -/
theorem p2_H_push (n k m : ℕ) (c : Fin m → (Fin n → Fin k)) (r : Fin m → ℝ)
    (S : Finset (Fin n)) :
    H n k (fun x => ∑ a, if x = c a then r a else 0) S
      = ∑ a, -(r a * Real.log (∑ b, if (∀ i ∈ S, c b i = c a i) then r b else 0)) := by
  have hM : ∀ x : Fin n → Fin k,
      (∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i),
        ∑ b, if y = c b then r b else 0)
        = ∑ b, if (∀ i ∈ S, c b i = x i) then r b else 0 := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hx : ∀ x : Fin n → Fin k,
      -((∑ a, if x = c a then r a else 0)
          * Real.log (∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i),
              ∑ b, if y = c b then r b else 0))
        = ∑ a, if x = c a then
            -(r a * Real.log (∑ b, if (∀ i ∈ S, c b i = c a i) then r b else 0)) else 0 := by
    intro x
    rw [hM x, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : x = c a
    · subst h
      rw [ite_eq_left (rfl : c a = c a), ite_eq_left (rfl : c a = c a)]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul, neg_zero]
  rw [H_eq]
  refine (Finset.sum_congr rfl (fun x _ => hx x)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_ite_eq']
  exact ite_eq_left (Finset.mem_univ _)

/-- Part P2: the weights `r` carried by the points `c a` make a distribution. -/
theorem p2_dist (n k m : ℕ) (c : Fin m → (Fin n → Fin k)) (r : Fin m → ℝ)
    (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1) :
    Dist n k (fun x => ∑ a, if x = c a then r a else 0) := by
  have h1 : ∀ x : Fin n → Fin k, 0 ≤ ∑ a, (if x = c a then r a else 0) := by
    intro x
    refine Finset.sum_nonneg (fun a _ => ?_)
    split_ifs
    · exact hr0 a
    · exact le_rfl
  have h2 : ∑ x : Fin n → Fin k, ∑ a, (if x = c a then r a else 0) = 1 := by
    rw [Finset.sum_comm, ← hr1]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_ite_eq']
    exact ite_eq_left (Finset.mem_univ _)
  exact ⟨h1, h2⟩

/-- Part P2, step B: the coordinates in `T` are equal to one symbol with law `r`,
the other coordinates are constant. -/
theorem p2_ray (m : ℕ) (z : Fin m) (r : Fin m → ℝ) (hr0 : ∀ a, 0 ≤ r a)
    (hr1 : ∑ a, r a = 1) (T : Finset (Fin 3)) :
    ∃ p : (Fin 3 → Fin m) → ℝ, Dist 3 m p ∧
      ∀ S : Finset (Fin 3),
        H 3 m p S = if (S ∩ T).Nonempty then ∑ a, Real.negMulLog (r a) else 0 := by
  obtain ⟨c, hc⟩ : ∃ c : Fin m → Fin 3 → Fin m, ∀ a i, c a i = if i ∈ T then a else z :=
    ⟨_, fun _ _ => rfl⟩
  refine ⟨_, p2_dist 3 m m c r hr0 hr1, fun S => ?_⟩
  rw [p2_H_push 3 m m c r S]
  by_cases hST : (S ∩ T).Nonempty
  · rw [ite_eq_left hST]
    obtain ⟨i0, hi0⟩ := hST
    rw [Finset.mem_inter] at hi0
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hM : (∑ b, if (∀ i ∈ S, c b i = c a i) then r b else 0) = r a := by
      refine (Finset.sum_eq_single a ?_ ?_).trans ?_
      · intro b _ hba
        refine ite_eq_right (fun h => hba ?_)
        have h' := h i0 hi0.1
        rw [hc, hc, ite_eq_left hi0.2, ite_eq_left hi0.2] at h'
        exact h'
      · intro h
        exact absurd (Finset.mem_univ a) h
      · exact ite_eq_left (fun _ _ => rfl)
    rw [hM, Real.negMulLog]
    ring
  · rw [ite_eq_right hST]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    have hM : (∑ b, if (∀ i ∈ S, c b i = c a i) then r b else 0) = 1 := by
      rw [← hr1]
      refine Finset.sum_congr rfl (fun b _ => ite_eq_left (fun i hi => ?_))
      have hiT : i ∉ T := fun h => hST ⟨i, Finset.mem_inter.mpr ⟨hi, h⟩⟩
      rw [hc, hc, ite_eq_right hiT, ite_eq_right hiT]
    rw [hM, Real.log_one, mul_zero, neg_zero]

/-- Part P2, step A: one variable with a prescribed entropy `t`. -/
theorem p2_entropy_exists (t : ℝ) (ht : 0 ≤ t) :
    ∃ (m : ℕ) (_ : Fin m) (r : Fin m → ℝ), (∀ a, 0 ≤ r a) ∧ ∑ a, r a = 1 ∧
      ∑ a, Real.negMulLog (r a) = t := by
  have hN : Real.exp t ≤ (⌈Real.exp t⌉₊ : ℝ) := Nat.le_ceil _
  generalize ⌈Real.exp t⌉₊ = N at hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos t) hN
  have hN0 : 0 < N := by exact_mod_cast hNpos
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  obtain ⟨z, -⟩ : ∃ z : Fin N, z = ⟨0, hN0⟩ := ⟨_, rfl⟩
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℝ, ∀ lam, f lam = ∑ a : Fin N,
      Real.negMulLog ((1 - lam) * (if a = z then (1 : ℝ) else 0) + lam / (N : ℝ)) :=
    ⟨_, fun _ => rfl⟩
  have hf : Continuous f := by
    have hfe : f = fun lam => ∑ a : Fin N,
        Real.negMulLog ((1 - lam) * (if a = z then (1 : ℝ) else 0) + lam / (N : ℝ)) :=
      funext hfdef
    rw [hfe]
    refine continuous_finsetSum _ (fun a _ => ?_)
    exact Real.continuous_negMulLog.comp (by fun_prop)
  have hf0 : f 0 = 0 := by
    rw [hfdef]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [sub_zero, one_mul, zero_div, add_zero]
    split_ifs
    · exact Real.negMulLog_one
    · exact Real.negMulLog_zero
  have hf1 : f 1 = Real.log N := by
    rw [hfdef]
    have h : ∀ a : Fin N,
        Real.negMulLog ((1 - 1) * (if a = z then (1 : ℝ) else 0) + 1 / (N : ℝ))
          = (1 / (N : ℝ)) * Real.log N := by
      intro a
      rw [sub_self, zero_mul, zero_add, Real.negMulLog, one_div, Real.log_inv]
      ring
    rw [Finset.sum_congr rfl (fun a _ => h a), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hNne, one_mul]
  have ht' : t ∈ Set.Icc (f 0) (f 1) := by
    rw [hf0, hf1]
    exact ⟨ht, (Real.le_log_iff_exp_le hNpos).mpr hN⟩
  obtain ⟨lam, ⟨hl0, hl1⟩, hlam⟩ := intermediate_value_Icc zero_le_one hf.continuousOn ht'
  refine ⟨N, z, fun a => (1 - lam) * (if a = z then (1 : ℝ) else 0) + lam / (N : ℝ),
    ?_, ?_, (hfdef lam).symm.trans hlam⟩
  · intro a
    have h1 : (0 : ℝ) ≤ (if a = z then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have h2 : 0 ≤ lam / (N : ℝ) := div_nonneg hl0 hNpos.le
    have h3 : 0 ≤ (1 - lam) * (if a = z then (1 : ℝ) else 0) :=
      mul_nonneg (by linarith) h1
    show 0 ≤ (1 - lam) * (if a = z then (1 : ℝ) else 0) + lam / (N : ℝ)
    linarith
  · show ∑ a : Fin N, ((1 - lam) * (if a = z then (1 : ℝ) else 0) + lam / (N : ℝ)) = 1
    have h4 : (N : ℝ) * (lam / (N : ℝ)) = lam := by field_simp
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, h4]
    ring

-- part P2
theorem common_exists (T : Finset (Fin 3)) (t : ℝ) (ht : 0 ≤ t) :
    ∃ (k : ℕ) (p : (Fin 3 → Fin k) → ℝ), Dist 3 k p ∧
      ∀ S : Finset (Fin 3), H 3 k p S = if (S ∩ T).Nonempty then t else 0 := by
  obtain ⟨m, z, r, hr0, hr1, hrt⟩ := p2_entropy_exists t ht
  obtain ⟨p, hp, hH⟩ := p2_ray m z r hr0 hr1 T
  exact ⟨m, p, hp, fun S => by rw [hH S, hrt]⟩

/-! Part P3A. -/

/-! Part P3A: the uniform distribution on the triples `(a, b, a + b)`. -/

/-- Triples of symbols as functions on `Fin 3`. -/
def p3a_e (m : ℕ) : (Fin m × Fin m × Fin m) ≃ (Fin 3 → Fin m) where
  toFun t := ![t.1, t.2.1, t.2.2]
  invFun x := (x 0, x 1, x 2)
  left_inv _ := rfl
  right_inv x := by
    funext i
    fin_cases i <;> rfl

/-- A sum over the support is a sum over the pairs `(a, b)`. -/
theorem p3a_sum (m : ℕ) (f : (Fin 3 → Fin m) → ℝ) :
    ∑ x : Fin 3 → Fin m, (if x 2 = x 0 + x 1 then f x else 0)
      = ∑ a : Fin m, ∑ b : Fin m, f ![a, b, a + b] := by
  rw [← Equiv.sum_comp (p3a_e m), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  show ∑ c : Fin m, (if c = a + b then f ![a, b, c] else 0) = f ![a, b, a + b]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The eight subsets of `Fin 3`. -/
theorem p3a_cases : ∀ S : Finset (Fin 3), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {0, 1} ∨
    S = {0, 2} ∨ S = {1, 2} ∨ S = {0, 1, 2} := by
  decide

theorem p3a_s0 (m : ℕ) (a : Fin m) (c : ℝ) :
    ∑ a' : Fin m, ∑ _b' : Fin m, (if a' = a then c else 0) = (m : ℝ) * c := by
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

theorem p3a_s1 (m : ℕ) (b : Fin m) (c : ℝ) :
    ∑ _a' : Fin m, ∑ b' : Fin m, (if b' = b then c else 0) = (m : ℝ) * c := by
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

theorem p3a_s2 (m : ℕ) (hm : 0 < m) (d : Fin m) (c : ℝ) :
    ∑ a' : Fin m, ∑ b' : Fin m, (if a' + b' = d then c else 0) = (m : ℝ) * c := by
  have : NeZero m := ⟨by omega⟩
  have h : ∀ a' b' : Fin m, (a' + b' = d) ↔ (b' = d - a') :=
    fun a' b' => eq_sub_iff_add_eq'.symm
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

theorem p3a_s01 (m : ℕ) (a b : Fin m) (c : ℝ) :
    ∑ a' : Fin m, ∑ b' : Fin m, (if b' = b ∧ a' = a then c else 0) = c := by
  simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem p3a_sall (m : ℕ) (c : ℝ) :
    ∑ _a' : Fin m, ∑ _b' : Fin m, c = (m : ℝ) * ((m : ℝ) * c) := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The marginal mass at a support point. -/
theorem p3a_marg (m : ℕ) (hm : 0 < m) (p : (Fin 3 → Fin m) → ℝ)
    (hp : ∀ x, p x = if x 2 = x 0 + x 1 then 1 / (m : ℝ) ^ 2 else 0)
    (S : Finset (Fin 3)) (a b : Fin m) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin m => ∀ i ∈ S, y i = ![a, b, a + b] i), p y
      = 1 / (m : ℝ) ^ (min S.card 2) := by
  have : NeZero m := ⟨by omega⟩
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_filter]
  have h1 : ∀ y : Fin 3 → Fin m,
      (if (∀ i ∈ S, y i = ![a, b, a + b] i) then p y else 0)
        = if y 2 = y 0 + y 1 then
            (if (∀ i ∈ S, y i = ![a, b, a + b] i) then 1 / (m : ℝ) ^ 2 else 0)
          else 0 := by
    intro y
    rw [hp y]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl (fun y _ => h1 y), p3a_sum]
  rcases p3a_cases S with h | h | h | h | h | h | h | h <;> subst h
  · -- the empty set
    have hc : ∀ a' b' : Fin m,
        (∀ i ∈ (∅ : Finset (Fin 3)), ![a', b', a' + b'] i = ![a, b, a + b] i) ↔ True :=
      fun a' b' => iff_true_intro (fun i hi => absurd hi (Finset.notMem_empty i))
    have e : min (∅ : Finset (Fin 3)).card 2 = 0 := by decide
    simp only [hc, ite_true]
    rw [p3a_sall, e]
    field_simp
  · -- {0}
    have hc : ∀ a' b' : Fin m,
        (∀ i ∈ ({0} : Finset (Fin 3)), ![a', b', a' + b'] i = ![a, b, a + b] i) ↔ a' = a := by
      intro a' b'
      constructor
      · intro h
        exact h 0 (Finset.mem_singleton_self 0)
      · rintro rfl i hi
        obtain rfl := Finset.mem_singleton.mp hi
        rfl
    have e : min ({0} : Finset (Fin 3)).card 2 = 1 := by decide
    simp only [hc]
    rw [p3a_s0, e]
    field_simp
  · -- {1}
    have hc : ∀ a' b' : Fin m,
        (∀ i ∈ ({1} : Finset (Fin 3)), ![a', b', a' + b'] i = ![a, b, a + b] i) ↔ b' = b := by
      intro a' b'
      constructor
      · intro h
        exact h 1 (Finset.mem_singleton_self 1)
      · rintro rfl i hi
        obtain rfl := Finset.mem_singleton.mp hi
        rfl
    have e : min ({1} : Finset (Fin 3)).card 2 = 1 := by decide
    simp only [hc]
    rw [p3a_s1, e]
    field_simp
  · -- {2}
    have hc : ∀ a' b' : Fin m,
        (∀ i ∈ ({2} : Finset (Fin 3)), ![a', b', a' + b'] i = ![a, b, a + b] i)
          ↔ a' + b' = a + b := by
      intro a' b'
      constructor
      · intro h
        exact h 2 (Finset.mem_singleton_self 2)
      · intro h i hi
        obtain rfl := Finset.mem_singleton.mp hi
        exact h
    have e : min ({2} : Finset (Fin 3)).card 2 = 1 := by decide
    simp only [hc]
    rw [p3a_s2 m hm, e]
    field_simp
  · -- {0, 1}
    have hc : ∀ a' b' : Fin m,
        (∀ i ∈ ({0, 1} : Finset (Fin 3)), ![a', b', a' + b'] i = ![a, b, a + b] i)
          ↔ b' = b ∧ a' = a := by
      intro a' b'
      constructor
      · intro h
        have h0 : a' = a := h 0 (by decide)
        have h1 : b' = b := h 1 (by decide)
        exact ⟨h1, h0⟩
      · rintro ⟨rfl, rfl⟩ i _
        rfl
    have e : min ({0, 1} : Finset (Fin 3)).card 2 = 2 := by decide
    simp only [hc]
    rw [p3a_s01, e]
  · -- {0, 2}
    have hc : ∀ a' b' : Fin m,
        (∀ i ∈ ({0, 2} : Finset (Fin 3)), ![a', b', a' + b'] i = ![a, b, a + b] i)
          ↔ b' = b ∧ a' = a := by
      intro a' b'
      constructor
      · intro h
        have h0 : a' = a := h 0 (by decide)
        have h2 : a' + b' = a + b := h 2 (by decide)
        subst h0
        exact ⟨add_left_cancel h2, rfl⟩
      · rintro ⟨rfl, rfl⟩ i _
        rfl
    have e : min ({0, 2} : Finset (Fin 3)).card 2 = 2 := by decide
    simp only [hc]
    rw [p3a_s01, e]
  · -- {1, 2}
    have hc : ∀ a' b' : Fin m,
        (∀ i ∈ ({1, 2} : Finset (Fin 3)), ![a', b', a' + b'] i = ![a, b, a + b] i)
          ↔ b' = b ∧ a' = a := by
      intro a' b'
      constructor
      · intro h
        have h1 : b' = b := h 1 (by decide)
        have h2 : a' + b' = a + b := h 2 (by decide)
        subst h1
        exact ⟨rfl, add_right_cancel h2⟩
      · rintro ⟨rfl, rfl⟩ i _
        rfl
    have e : min ({1, 2} : Finset (Fin 3)).card 2 = 2 := by decide
    simp only [hc]
    rw [p3a_s01, e]
  · -- {0, 1, 2}
    have hc : ∀ a' b' : Fin m,
        (∀ i ∈ ({0, 1, 2} : Finset (Fin 3)), ![a', b', a' + b'] i = ![a, b, a + b] i)
          ↔ b' = b ∧ a' = a := by
      intro a' b'
      constructor
      · intro h
        have h0 : a' = a := h 0 (by decide)
        have h1 : b' = b := h 1 (by decide)
        exact ⟨h1, h0⟩
      · rintro ⟨rfl, rfl⟩ i _
        rfl
    have e : min ({0, 1, 2} : Finset (Fin 3)).card 2 = 2 := by decide
    simp only [hc]
    rw [p3a_s01, e]

/-- The uniform weights on the triples `(a, b, a + b)` are a distribution. -/
theorem p3a_dist (m : ℕ) (hm : 0 < m) (p : (Fin 3 → Fin m) → ℝ)
    (hp : ∀ x, p x = if x 2 = x 0 + x 1 then 1 / (m : ℝ) ^ 2 else 0) : Dist 3 m p := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun x => ?_, ?_⟩
  · rw [hp x]
    split_ifs
    · positivity
    · exact le_refl 0
  · rw [Finset.sum_congr rfl (fun x _ => hp x), p3a_sum, p3a_sall]
    field_simp

/-- The entropy vector of the uniform distribution on the triples `(a, b, a + b)`. -/
theorem p3a_entropy (m : ℕ) (hm : 0 < m) (p : (Fin 3 → Fin m) → ℝ)
    (hp : ∀ x, p x = if x 2 = x 0 + x 1 then 1 / (m : ℝ) ^ 2 else 0) (S : Finset (Fin 3)) :
    H 3 m p S = ((min S.card 2 : ℕ) : ℝ) * Real.log (m : ℝ) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [H_eq]
  have h1 : ∀ x : Fin 3 → Fin m,
      -(p x * Real.log (∑ y ∈ Finset.univ.filter
          (fun y : Fin 3 → Fin m => ∀ i ∈ S, y i = x i), p y))
        = if x 2 = x 0 + x 1 then
            -(1 / (m : ℝ) ^ 2 * Real.log (∑ y ∈ Finset.univ.filter
              (fun y : Fin 3 → Fin m => ∀ i ∈ S, y i = x i), p y))
          else 0 := by
    intro x
    rw [hp x]
    split_ifs
    · rfl
    · rw [zero_mul, neg_zero]
  rw [Finset.sum_congr rfl (fun x _ => h1 x), p3a_sum]
  have h2 : ∀ a b : Fin m,
      -(1 / (m : ℝ) ^ 2 * Real.log (∑ y ∈ Finset.univ.filter
          (fun y : Fin 3 → Fin m => ∀ i ∈ S, y i = ![a, b, a + b] i), p y))
        = 1 / (m : ℝ) ^ 2 * (((min S.card 2 : ℕ) : ℝ) * Real.log (m : ℝ)) := by
    intro a b
    rw [p3a_marg m hm p hp S a b, one_div ((m : ℝ) ^ (min S.card 2)), Real.log_inv, Real.log_pow]
    ring
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => h2 a b)), p3a_sall]
  field_simp

theorem xor_base (m : ℕ) (hm : 0 < m) :
    ∃ p : (Fin 3 → Fin m) → ℝ, Dist 3 m p ∧
      ∀ S : Finset (Fin 3), H 3 m p S = ((min S.card 2 : ℕ) : ℝ) * Real.log (m : ℝ) :=
  ⟨fun x => if x 2 = x 0 + x 1 then 1 / (m : ℝ) ^ 2 else 0,
    p3a_dist m hm _ (fun _ => rfl), fun S => p3a_entropy m hm _ (fun _ => rfl) S⟩

/-! Part P3B. -/

/-- The embedding of the old alphabet into the new one, coordinate by coordinate. -/
def p3b_emb (k : ℕ) (x : Fin 3 → Fin k) : Fin 3 → Fin (k + 1) := fun i => Fin.castSucc (x i)

/-- The constant triple at the new symbol. -/
def p3b_star (k : ℕ) : Fin 3 → Fin (k + 1) := fun _ => Fin.last k

/-- The mixture of `p` (weight `lam`) with the point mass at the new symbol (weight `1 - lam`). -/
noncomputable def p3b_mix (k : ℕ) (p : (Fin 3 → Fin k) → ℝ) (lam : ℝ)
    (y : Fin 3 → Fin (k + 1)) : ℝ :=
  (∑ x : Fin 3 → Fin k, if y = p3b_emb k x then lam * p x else 0)
    + (if y = p3b_star k then 1 - lam else 0)

theorem p3b_emb_ne_star (k : ℕ) (x : Fin 3 → Fin k) (i : Fin 3) :
    p3b_emb k x i ≠ p3b_star k i := by
  show Fin.castSucc (x i) ≠ Fin.last k
  exact Fin.castSucc_ne_last (x i)

/-- The general summation rule for the mixture. -/
theorem p3b_sum_rule (k : ℕ) (p : (Fin 3 → Fin k) → ℝ) (lam : ℝ)
    (g : (Fin 3 → Fin (k + 1)) → ℝ) :
    ∑ y, p3b_mix k p lam y * g y
      = lam * ∑ x, p x * g (p3b_emb k x) + (1 - lam) * g (p3b_star k) := by
  unfold p3b_mix
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    ring
  · simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]

/-- The marginal mass of the mixture at an embedded point. -/
theorem p3b_marg_emb (k : ℕ) (p : (Fin 3 → Fin k) → ℝ) (lam : ℝ) (S : Finset (Fin 3))
    (hS : S.Nonempty) (x₀ : Fin 3 → Fin k) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin 3 → Fin (k + 1) => ∀ i ∈ S, w i = p3b_emb k x₀ i),
        p3b_mix k p lam w
      = lam * ∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin k => ∀ i ∈ S, y i = x₀ i), p y := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have h := p3b_sum_rule k p lam (fun w => if ∀ i ∈ S, w i = p3b_emb k x₀ i then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h]
  have hstar : ¬ (∀ i ∈ S, p3b_star k i = p3b_emb k x₀ i) := by
    obtain ⟨i, hi⟩ := hS
    intro hh
    exact p3b_emb_ne_star k x₀ i (hh i hi).symm
  simp only [hstar, ite_false, add_zero]
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hiff : (∀ i ∈ S, p3b_emb k x i = p3b_emb k x₀ i) ↔ (∀ i ∈ S, x i = x₀ i) := by
    constructor
    · intro hh i hi
      exact Fin.castSucc_injective k (hh i hi)
    · intro hh i hi
      show Fin.castSucc (x i) = Fin.castSucc (x₀ i)
      rw [hh i hi]
  simp only [hiff]

/-- The marginal mass of the mixture at the new point. -/
theorem p3b_marg_star (k : ℕ) (p : (Fin 3 → Fin k) → ℝ) (lam : ℝ) (S : Finset (Fin 3))
    (hS : S.Nonempty) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin 3 → Fin (k + 1) => ∀ i ∈ S, w i = p3b_star k i),
        p3b_mix k p lam w = 1 - lam := by
  rw [Finset.sum_filter]
  have h := p3b_sum_rule k p lam (fun w => if ∀ i ∈ S, w i = p3b_star k i then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h]
  have hemb : ∀ x : Fin 3 → Fin k, ¬ (∀ i ∈ S, p3b_emb k x i = p3b_star k i) := by
    intro x hh
    obtain ⟨i, hi⟩ := hS
    exact p3b_emb_ne_star k x i (hh i hi)
  simp [hemb]

theorem mix_exists (k : ℕ) (p : (Fin 3 → Fin k) → ℝ) (hp : Dist 3 k p) (lam : ℝ)
    (h0 : 0 < lam) (h1 : lam < 1) :
    ∃ p' : (Fin 3 → Fin (k + 1)) → ℝ, Dist 3 (k + 1) p' ∧
      ∀ S : Finset (Fin 3), H 3 (k + 1) p' S
        = if S.Nonempty then Real.negMulLog lam + Real.negMulLog (1 - lam) + lam * H 3 k p S
          else 0 := by
  obtain ⟨hp0, hp1⟩ := hp
  have hsum : ∑ y, p3b_mix k p lam y = 1 := by
    have h := p3b_sum_rule k p lam (fun _ => 1)
    simp only [mul_one] at h
    rw [h, hp1]
    ring
  refine ⟨p3b_mix k p lam, ⟨?_, hsum⟩, ?_⟩
  · intro y
    unfold p3b_mix
    refine add_nonneg (Finset.sum_nonneg (fun x _ => ?_)) ?_
    · split_ifs
      · exact mul_nonneg h0.le (hp0 x)
      · exact le_rfl
    · split_ifs
      · linarith
      · exact le_rfl
  · intro S
    split_ifs with hS
    · rw [H_eq, H_eq]
      have h := p3b_sum_rule k p lam (fun y => -(Real.log (∑ w ∈ Finset.univ.filter
        (fun w : Fin 3 → Fin (k + 1) => ∀ i ∈ S, w i = y i), p3b_mix k p lam w)))
      simp only [mul_neg] at h
      rw [h, p3b_marg_star k p lam S hS]
      simp only [p3b_marg_emb k p lam S hS]
      have key : ∀ x : Fin 3 → Fin k,
          -(p x * Real.log (lam * ∑ y ∈ Finset.univ.filter
              (fun y : Fin 3 → Fin k => ∀ i ∈ S, y i = x i), p y))
            = p x * (-(Real.log lam)) + -(p x * Real.log (∑ y ∈ Finset.univ.filter
              (fun y : Fin 3 → Fin k => ∀ i ∈ S, y i = x i), p y)) := by
        intro x
        by_cases hx : p x = 0
        · rw [hx]
          ring
        · have hpos : 0 < ∑ y ∈ Finset.univ.filter
              (fun y : Fin 3 → Fin k => ∀ i ∈ S, y i = x i), p y := by
            have hxpos : 0 < p x := lt_of_le_of_ne (hp0 x) (Ne.symm hx)
            refine lt_of_lt_of_le hxpos ?_
            refine Finset.single_le_sum (f := p) (fun y _ => hp0 y) ?_
            simp
          rw [Real.log_mul h0.ne' hpos.ne']
          ring
      simp only [key, Finset.sum_add_distrib, ← Finset.sum_mul, hp1]
      simp only [Real.negMulLog]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      rw [H_eq]
      simp [hsum]

/-! Part P3C. -/

/-- The binary entropy term is small near zero. -/
theorem p3c_small (δ : ℝ) (hδ : 0 < δ) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ lam0 < 1 ∧
      ∀ lam : ℝ, 0 < lam → lam ≤ lam0 →
        |Real.negMulLog lam + Real.negMulLog (1 - lam)| < δ := by
  have hcont : Continuous (fun lam : ℝ => Real.negMulLog lam + Real.negMulLog (1 - lam)) :=
    Real.continuous_negMulLog.add
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
  have hca : ContinuousAt (fun lam : ℝ => Real.negMulLog lam + Real.negMulLog (1 - lam)) 0 :=
    hcont.continuousAt
  rw [Metric.continuousAt_iff] at hca
  obtain ⟨r, hr, hr'⟩ := hca δ hδ
  refine ⟨min (r / 2) (1 / 2), by positivity, ?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  · intro lam hlam hle
    have h1 : dist lam 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hlam]
      have h3 := min_le_left (r / 2) (1 / 2 : ℝ)
      linarith
    have h2 := hr' h1
    rw [Real.dist_eq] at h2
    simp only [Real.negMulLog_zero, sub_zero, Real.negMulLog_one, add_zero] at h2
    exact h2

/-- A positive natural number `m` with a large logarithm. -/
theorem p3c_choose (y : ℝ) : ∃ m : ℕ, 0 < m ∧ y ≤ Real.log (m : ℝ) := by
  refine ⟨⌈Real.exp y⌉₊ + 2, by omega, ?_⟩
  have h1 : Real.exp y ≤ ((⌈Real.exp y⌉₊ + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil (Real.exp y)]
  have h2 := Real.log_le_log (Real.exp_pos y) h1
  rwa [Real.log_exp] at h2

theorem xor_exists (t : ℝ) (ht : 0 ≤ t) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (k : ℕ) (p : (Fin 3 → Fin k) → ℝ), Dist 3 k p ∧
      ∀ S : Finset (Fin 3), |H 3 k p S - t * ((min S.card 2 : ℕ) : ℝ)| < δ := by
  rcases ht.eq_or_lt with ht0 | htpos
  · obtain ⟨p, hp, hH⟩ := xor_base 1 Nat.one_pos
    refine ⟨1, p, hp, fun S => ?_⟩
    rw [hH S, ← ht0, Nat.cast_one, Real.log_one, mul_zero, zero_mul, sub_zero, abs_zero]
    exact hδ
  · obtain ⟨lam0, hl0, hl1, hsmall⟩ := p3c_small δ hδ
    obtain ⟨m, hmpos, hlog⟩ := p3c_choose (t / lam0)
    have hlogpos : 0 < Real.log (m : ℝ) := lt_of_lt_of_le (div_pos htpos hl0) hlog
    have hlampos : 0 < t / Real.log (m : ℝ) := div_pos htpos hlogpos
    have hlamle : t / Real.log (m : ℝ) ≤ lam0 := by
      rw [div_le_iff₀ hlogpos]
      rw [div_le_iff₀ hl0] at hlog
      linarith [mul_comm lam0 (Real.log (m : ℝ))]
    have hlam1 : t / Real.log (m : ℝ) < 1 := lt_of_le_of_lt hlamle hl1
    have hlamlog : t / Real.log (m : ℝ) * Real.log (m : ℝ) = t :=
      div_mul_cancel₀ t hlogpos.ne'
    obtain ⟨p, hp, hH⟩ := xor_base m hmpos
    obtain ⟨p', hp', hH'⟩ := mix_exists m p hp (t / Real.log (m : ℝ)) hlampos hlam1
    refine ⟨m + 1, p', hp', fun S => ?_⟩
    rcases Finset.eq_empty_or_nonempty S with hS | hS
    · subst hS
      rw [hH' ∅, ite_eq_right Finset.not_nonempty_empty, Finset.card_empty, Nat.zero_min,
        Nat.cast_zero, mul_zero, sub_zero, abs_zero]
      exact hδ
    · rw [hH' S, ite_eq_left hS, hH S]
      have hrew : Real.negMulLog (t / Real.log (m : ℝ))
            + Real.negMulLog (1 - t / Real.log (m : ℝ))
            + t / Real.log (m : ℝ) * (((min S.card 2 : ℕ) : ℝ) * Real.log (m : ℝ))
            - t * ((min S.card 2 : ℕ) : ℝ)
          = Real.negMulLog (t / Real.log (m : ℝ))
            + Real.negMulLog (1 - t / Real.log (m : ℝ)) := by
        linear_combination ((min S.card 2 : ℕ) : ℝ) * hlamlog
      rw [hrew]
      exact hsmall _ hlampos hlamle

/-! Part P4. -/

/-- Every subset of the three-element ground set is one of eight explicit sets. -/
theorem p4_cases : ∀ S : Finset (Fin 3), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {0, 1} ∨
    S = {0, 2} ∨ S = {1, 2} ∨ S = {0, 1, 2} := by decide

theorem decomp (h : Finset (Fin 3) → ℝ) (h0 : h ∅ = 0) (hmono : ∀ S T, S ⊆ T → h S ≤ h T)
    (hsub : ∀ S T, h (S ∪ T) + h (S ∩ T) ≤ h S + h T) :
    ∃ (L : List (Finset (Fin 3) × ℝ)) (tx : ℝ), (∀ a ∈ L, 0 ≤ a.2) ∧ 0 ≤ tx ∧
      ∀ S : Finset (Fin 3), h S
        = (L.map (fun a => if (S ∩ a.1).Nonempty then a.2 else 0)).sum
          + tx * ((min S.card 2 : ℕ) : ℝ) := by
  -- monotonicity
  have m0 : h {1, 2} ≤ h {0, 1, 2} := hmono _ _ (by decide)
  have m1 : h {0, 2} ≤ h {0, 1, 2} := hmono _ _ (by decide)
  have m2 : h {0, 1} ≤ h {0, 1, 2} := hmono _ _ (by decide)
  -- submodularity for two pairs
  have s01 : h {0, 1, 2} + h {2} ≤ h {0, 2} + h {1, 2} := by
    have key := hsub {0, 2} {1, 2}
    rwa [show ({0, 2} : Finset (Fin 3)) ∪ {1, 2} = {0, 1, 2} by decide,
      show ({0, 2} : Finset (Fin 3)) ∩ {1, 2} = {2} by decide] at key
  have s02 : h {0, 1, 2} + h {1} ≤ h {0, 1} + h {1, 2} := by
    have key := hsub {0, 1} {1, 2}
    rwa [show ({0, 1} : Finset (Fin 3)) ∪ {1, 2} = {0, 1, 2} by decide,
      show ({0, 1} : Finset (Fin 3)) ∩ {1, 2} = {1} by decide] at key
  have s12 : h {0, 1, 2} + h {0} ≤ h {0, 1} + h {0, 2} := by
    have key := hsub {0, 1} {0, 2}
    rwa [show ({0, 1} : Finset (Fin 3)) ∪ {0, 2} = {0, 1, 2} by decide,
      show ({0, 1} : Finset (Fin 3)) ∩ {0, 2} = {0} by decide] at key
  -- submodularity for two singletons
  have t01 : h {0, 1} ≤ h {0} + h {1} := by
    have key := hsub {0} {1}
    rwa [show ({0} : Finset (Fin 3)) ∪ {1} = {0, 1} by decide,
      show ({0} : Finset (Fin 3)) ∩ {1} = ∅ by decide, h0, add_zero] at key
  have t02 : h {0, 2} ≤ h {0} + h {2} := by
    have key := hsub {0} {2}
    rwa [show ({0} : Finset (Fin 3)) ∪ {2} = {0, 2} by decide,
      show ({0} : Finset (Fin 3)) ∩ {2} = ∅ by decide, h0, add_zero] at key
  have t12 : h {1, 2} ≤ h {1} + h {2} := by
    have key := hsub {1} {2}
    rwa [show ({1} : Finset (Fin 3)) ∪ {2} = {1, 2} by decide,
      show ({1} : Finset (Fin 3)) ∩ {2} = ∅ by decide, h0, add_zero] at key
  -- the values of the minimum
  have c0 : (min (∅ : Finset (Fin 3)).card 2 : ℕ) = 0 := by decide
  have c1 : (min ({0} : Finset (Fin 3)).card 2 : ℕ) = 1 := by decide
  have c2 : (min ({1} : Finset (Fin 3)).card 2 : ℕ) = 1 := by decide
  have c3 : (min ({2} : Finset (Fin 3)).card 2 : ℕ) = 1 := by decide
  have c4 : (min ({0, 1} : Finset (Fin 3)).card 2 : ℕ) = 2 := by decide
  have c5 : (min ({0, 2} : Finset (Fin 3)).card 2 : ℕ) = 2 := by decide
  have c6 : (min ({1, 2} : Finset (Fin 3)).card 2 : ℕ) = 2 := by decide
  have c7 : (min ({0, 1, 2} : Finset (Fin 3)).card 2 : ℕ) = 2 := by decide
  by_cases hc : 0 ≤ h {0} + h {1} + h {2} - h {0, 1} - h {0, 2} - h {1, 2} + h {0, 1, 2}
  · refine ⟨[({0}, h {0, 1, 2} - h {1, 2}), ({1}, h {0, 1, 2} - h {0, 2}),
        ({2}, h {0, 1, 2} - h {0, 1}),
        ({0, 1}, h {0, 2} + h {1, 2} - h {0, 1, 2} - h {2}),
        ({0, 2}, h {0, 1} + h {1, 2} - h {0, 1, 2} - h {1}),
        ({1, 2}, h {0, 1} + h {0, 2} - h {0, 1, 2} - h {0}),
        ({0, 1, 2}, h {0} + h {1} + h {2} - h {0, 1} - h {0, 2} - h {1, 2} + h {0, 1, 2})],
      0, ?_, le_refl 0, ?_⟩
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> linarith
    · intro S
      rcases p4_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [c0]
        simp +decide only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          ite_false]
        push_cast
        linarith
      · rw [c1]
        simp +decide only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          ite_true, ite_false]
        push_cast
        ring
      · rw [c2]
        simp +decide only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          ite_true, ite_false]
        push_cast
        ring
      · rw [c3]
        simp +decide only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          ite_true, ite_false]
        push_cast
        ring
      · rw [c4]
        simp +decide only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          ite_true, ite_false]
        push_cast
        ring
      · rw [c5]
        simp +decide only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          ite_true, ite_false]
        push_cast
        ring
      · rw [c6]
        simp +decide only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          ite_true, ite_false]
        push_cast
        ring
      · rw [c7]
        simp +decide only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          ite_true]
        push_cast
        ring
  · have hc' : h {0} + h {1} + h {2} - h {0, 1} - h {0, 2} - h {1, 2} + h {0, 1, 2} < 0 :=
      not_le.mp hc
    refine ⟨[({0}, h {0, 1, 2} - h {1, 2}), ({1}, h {0, 1, 2} - h {0, 2}),
        ({2}, h {0, 1, 2} - h {0, 1}),
        ({0, 1}, h {0} + h {1} - h {0, 1}),
        ({0, 2}, h {0} + h {2} - h {0, 2}),
        ({1, 2}, h {1} + h {2} - h {1, 2})],
      -(h {0} + h {1} + h {2} - h {0, 1} - h {0, 2} - h {1, 2} + h {0, 1, 2}), ?_, ?_, ?_⟩
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> linarith
    · linarith
    · intro S
      rcases p4_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [c0]
        simp +decide only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          ite_false]
        push_cast
        linarith
      · rw [c1]
        simp +decide only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          ite_true, ite_false]
        push_cast
        ring
      · rw [c2]
        simp +decide only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          ite_true, ite_false]
        push_cast
        ring
      · rw [c3]
        simp +decide only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          ite_true, ite_false]
        push_cast
        ring
      · rw [c4]
        simp +decide only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          ite_true, ite_false]
        push_cast
        ring
      · rw [c5]
        simp +decide only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          ite_true, ite_false]
        push_cast
        ring
      · rw [c6]
        simp +decide only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          ite_true, ite_false]
        push_cast
        ring
      · rw [c7]
        simp +decide only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          ite_true]
        push_cast
        ring

/-! Assembly. -/

theorem multi (L : List (Finset (Fin 3) × ℝ)) (hL : ∀ a ∈ L, 0 ≤ a.2) :
    ∃ (k : ℕ) (p : (Fin 3 → Fin k) → ℝ), Dist 3 k p ∧
      ∀ S : Finset (Fin 3), H 3 k p S
        = (L.map (fun a => if (S ∩ a.1).Nonempty then a.2 else 0)).sum := by
  induction L with
  | nil =>
    obtain ⟨k, p, hd, hH⟩ := common_exists ∅ 0 le_rfl
    refine ⟨k, p, hd, fun S => ?_⟩
    rw [hH S]
    simp
  | cons a L ih =>
    obtain ⟨k₁, p₁, hd₁, hH₁⟩ := ih (fun b hb => hL b (List.mem_cons_of_mem a hb))
    obtain ⟨k₂, p₂, hd₂, hH₂⟩ := common_exists a.1 a.2 (hL a List.mem_cons_self)
    obtain ⟨k, p, hd, hH⟩ := prod_exists k₂ k₁ p₂ p₁ hd₂ hd₁
    refine ⟨k, p, hd, fun S => ?_⟩
    rw [hH S, hH₁ S, hH₂ S, List.map_cons, List.sum_cons]

theorem main (h : Finset (Fin 3) → ℝ) (h0 : h ∅ = 0) (hmono : ∀ S T, S ⊆ T → h S ≤ h T)
    (hsub : ∀ S T, h (S ∪ T) + h (S ∩ T) ≤ h S + h T) (ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (p : (Fin 3 → Fin k) → ℝ), Dist 3 k p ∧ ∀ S, |H 3 k p S - h S| < ε := by
  obtain ⟨L, tx, hL, htx, hdec⟩ := decomp h h0 hmono hsub
  obtain ⟨k₁, p₁, hd₁, hH₁⟩ := multi L hL
  obtain ⟨k₂, p₂, hd₂, hH₂⟩ := xor_exists tx htx ε hε
  obtain ⟨k, p, hd, hH⟩ := prod_exists k₁ k₂ p₁ p₂ hd₁ hd₂
  refine ⟨k, p, hd, fun S => ?_⟩
  have e : H 3 k p S - h S = H 3 k₂ p₂ S - tx * ((min S.card 2 : ℕ) : ℝ) := by
    rw [hH S, hH₁ S, hdec S]
    ring
  rw [e]
  exact hH₂ S

end ThreeVariableRegionAux

theorem Conjectures.InfoInequalities.ThreeVariableRegion : (by
  classical
  exact
    let H : (n k : ℕ) → ((Fin n → Fin k) → ℝ) → Finset (Fin n) → ℝ :=
      fun n k p S => ∑ x : Fin n → Fin k,
        -(p x * Real.log (∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i), p y))
    let Dist : (n k : ℕ) → ((Fin n → Fin k) → ℝ) → Prop :=
      fun n k p => (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1
    ∀ h : Finset (Fin 3) → ℝ, h ∅ = 0 → (∀ S T, S ⊆ T → h S ≤ h T) → (∀ S T, h (S ∪ T) + h (S ∩ T) ≤ h S + h T) → ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (p : (Fin 3 → Fin k) → ℝ), Dist 3 k p ∧ ∀ S, |H 3 k p S - h S| < ε) := by
  intro H Dist h h0 hmono hsub ε hε
  exact ThreeVariableRegionAux.main h h0 hmono hsub ε hε
