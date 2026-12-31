import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothJointBridgesEndPieces.SinglePathComp

/-!
# Continuous-Time RW Kernel Bridge, Green Truncation, and Heat Kernel Shift

Connects the continuous-time rate-1 random walk `(Ξ, ν, N, rw)` and Green kernel `G` to
`TothGreen.kernel`, and proves:
- `q_conv`: semigroup convolution identity for `TothHeatLine.q`.
- `rw_prob_eq_kernel`: `(ν {ξ | rw x ξ t = y}).toReal = TothGreen.kernel t (y - x)`.
- `prod_green_trunc_err`: truncating `∏ a ∈ A, G a (φ a)` to `lapTuples A N_ent` loses
  `≤ C_{d,m} * β^(-|A|*s) * N_ent^(1-s)`.
- `kernel_shift_bound`: pointwise time+space shift bound for `TothGreen.kernel` via
  `TothGreen.approx`.
-/

namespace TothJBE

open scoped Classical

noncomputable section

/-! ## Section 1: Poisson Weights, `q` Convolution, and `rw_prob_eq_kernel` -/

/-- Single-direction Poisson weight `e^{-t} t^k / k!`. -/
def poissonW (t : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-t) * t ^ k / (k.factorial : ℝ)

lemma poissonW_nonneg {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : 0 ≤ poissonW t k := by
  unfold poissonW; positivity

lemma summable_poissonW (t : ℝ) : Summable (poissonW t) := by
  have h := (Real.summable_pow_div_factorial t).mul_left (Real.exp (-t))
  exact h.congr (fun k => by unfold poissonW; ring)

lemma tsum_poissonW (t : ℝ) : (∑' k : ℕ, poissonW t k) = 1 := by
  have h1 : HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial t).hasSum
  have h2 := h1.mul_left (Real.exp (-t))
  have heq : (fun k : ℕ => Real.exp (-t) * (t ^ k / (k.factorial : ℝ))) = poissonW t := by
    funext k; unfold poissonW; ring
  rw [heq, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  exact h2.tsum_eq

/-- Product of two Poisson weights on `ℕ × ℕ`. -/
def poissonP (t : ℝ) (p : ℕ × ℕ) : ℝ := poissonW t p.1 * poissonW t p.2

private lemma poissonP_nonneg {t : ℝ} (ht : 0 ≤ t) (p : ℕ × ℕ) : 0 ≤ poissonP t p :=
  mul_nonneg (poissonW_nonneg ht _) (poissonW_nonneg ht _)

private lemma summable_poissonP {t : ℝ} (ht : 0 ≤ t) : Summable (poissonP t) :=
  (summable_poissonW t).mul_of_nonneg (summable_poissonW t)
    (poissonW_nonneg ht) (poissonW_nonneg ht)

private lemma summable_poissonW_pair {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    Summable (fun p : ℕ × ℕ => poissonW t₁ p.1 * poissonW t₂ p.2) :=
  (summable_poissonW t₁).mul_of_nonneg (summable_poissonW t₂)
    (poissonW_nonneg ht₁) (poissonW_nonneg ht₂)

private lemma summable_poissonP_pair {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    Summable (fun q : (ℕ × ℕ) × (ℕ × ℕ) => poissonP t₁ q.1 * poissonP t₂ q.2) :=
  (summable_poissonP ht₁).mul_of_nonneg (summable_poissonP ht₂)
    (poissonP_nonneg ht₁) (poissonP_nonneg ht₂)

private lemma poissonW_conv (t₁ t₂ : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), poissonW t₁ j * poissonW t₂ (n - j) =
      poissonW (t₁ + t₂) n := by
  unfold poissonW
  have hbin : (t₁ + t₂) ^ n = ∑ j ∈ Finset.range (n + 1),
      t₁ ^ j * t₂ ^ (n - j) * (n.choose j : ℝ) := add_pow t₁ t₂ n
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hbin, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl; intro j hj
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hjn)
  have hjne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnjne : ((n - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have hexp : Real.exp (-(t₁ + t₂)) = Real.exp (-t₁) * Real.exp (-t₂) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  field_simp [hfac_ne, hjne, hnjne]
  rw [← hch]; ring

/-- General fiber-sum identity for summable functions. -/
private lemma tsum_fiber_eq {α β : Type*} [DecidableEq β] (f : α → β) (g : α → ℝ) (hg : Summable g) :
    (∑' b : β, ∑' a : α, if f a = b then g a else 0) = ∑' a : α, g a := by
  let e := Equiv.sigmaFiberEquiv f
  have hsig : Summable (fun x : Σ b : β, {a : α // f a = b} => g x.2.1) :=
    (Equiv.summable_iff e).mpr hg
  have hfib : ∀ b : β, Summable (fun c : {a : α // f a = b} => g c.1) := fun b =>
    hsig.comp_injective (sigma_mk_injective (i := b))
  have hrew : ∀ b : β, (∑' a : α, if f a = b then g a else 0) =
      ∑' c : {a : α // f a = b}, g c.1 := by
    intro b
    have hsub := tsum_subtype {a : α | f a = b} g
    change (∑' a : α, if f a = b then g a else 0) = ∑' c : ↑{a : α | f a = b}, g c.1
    rw [hsub]
    apply tsum_congr; intro a
    by_cases h : f a = b <;> simp [Set.indicator, h]
  simp_rw [hrew]
  rw [← Summable.tsum_sigma' hfib hsig]
  exact e.tsum_eq g

/-- General fiber summability for summable functions. -/
private lemma summable_fiber_tsum {α β : Type*} [DecidableEq β] (f : α → β) (g : α → ℝ) (hg : Summable g) :
    Summable (fun b : β => ∑' a : α, if f a = b then g a else 0) := by
  let e := Equiv.sigmaFiberEquiv f
  have hsig : Summable (fun x : Σ b : β, {a : α // f a = b} => g x.2.1) :=
    (Equiv.summable_iff e).mpr hg
  refine hsig.sigma.congr (fun b => ?_)
  have hsub := tsum_subtype {a : α | f a = b} g
  change (∑' c : ↑{a : α | f a = b}, g c.1) = ∑' a : α, if f a = b then g a else 0
  rw [hsub]
  apply tsum_congr; intro a
  by_cases h : f a = b <;> simp [Set.indicator, h]

/-- Pair-of-Poissons difference representation of `TothHeatLine.q t |z|`. -/
lemma q_eq_tsum_pair {t : ℝ} (_ht : 0 ≤ t) (z : ℤ) :
    TothHeatLine.q t z.natAbs =
      ∑' p : ℕ × ℕ, if (p.1 : ℤ) - (p.2 : ℤ) = z then
        poissonW t p.1 * poissonW t p.2 else 0 := by
  have hq_eq : TothHeatLine.q t z.natAbs =
      ∑' k : ℕ, poissonW t (k + z.natAbs) * poissonW t k := by
    unfold TothHeatLine.q poissonW
    rw [← tsum_mul_left]
    apply tsum_congr; intro k
    have hexp : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpow : t ^ (2 * k + z.natAbs) = t ^ (k + z.natAbs) * t ^ k := by
      rw [← pow_add]; congr 1; omega
    rw [hexp, hpow]; ring
  rw [hq_eq]
  let emb : ℕ → ℕ × ℕ := fun k =>
    if 0 ≤ z then (k + z.natAbs, k) else (k, k + z.natAbs)
  have hemb_inj : Function.Injective emb := by
    intro a b hab; dsimp only [emb] at hab
    split_ifs at hab
    · exact congrArg Prod.snd hab
    · exact congrArg Prod.fst hab
  have hemb_ran : ∀ p : ℕ × ℕ, ((p.1 : ℤ) - (p.2 : ℤ) = z) ↔ p ∈ Set.range emb := by
    intro p; constructor
    · intro h
      by_cases hz : 0 ≤ z
      · refine ⟨p.2, ?_⟩; dsimp only [emb]; rw [ite_eq_left_iff.mpr (fun hn => absurd hz hn)]
        ext
        · dsimp only; omega
        · rfl
      · refine ⟨p.1, ?_⟩; dsimp only [emb]; rw [ite_eq_right_iff.mpr (fun hy => absurd hy hz)]
        ext
        · rfl
        · dsimp only; omega
    · rintro ⟨k, rfl⟩; dsimp only [emb]; split_ifs <;> omega
  have htsum_emb : (∑' p : ℕ × ℕ, if (p.1 : ℤ) - (p.2 : ℤ) = z then
        poissonW t p.1 * poissonW t p.2 else 0) =
      ∑' k : ℕ, poissonW t (emb k).1 * poissonW t (emb k).2 := by
    rw [← tsum_range (f := fun p : ℕ × ℕ => poissonW t p.1 * poissonW t p.2) hemb_inj,
        tsum_subtype (Set.range emb) (fun p : ℕ × ℕ => poissonW t p.1 * poissonW t p.2)]
    apply tsum_congr; intro p
    by_cases hp : p ∈ Set.range emb
    · simp [Set.indicator, hp, (hemb_ran p).mpr hp]
    · simp [Set.indicator, hp, mt (hemb_ran p).mp hp]
  rw [htsum_emb]
  apply tsum_congr; intro k
  dsimp only [emb]; split_ifs <;> ring

lemma summable_q_int {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun z : ℤ => TothHeatLine.q t z.natAbs) := by
  have h := summable_fiber_tsum (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
    (fun p => poissonW t p.1 * poissonW t p.2) (summable_poissonW_pair ht ht)
  exact h.congr (fun z => (q_eq_tsum_pair ht z).symm)

lemma tsum_q_int {t : ℝ} (ht : 0 ≤ t) :
    (∑' z : ℤ, TothHeatLine.q t z.natAbs) = 1 := by
  have hs_pair := summable_poissonW_pair ht ht
  simp_rw [q_eq_tsum_pair ht]
  rw [tsum_fiber_eq (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ)) _ hs_pair,
      ← (summable_poissonW t).tsum_mul_tsum (summable_poissonW t) hs_pair,
      tsum_poissonW, mul_one]

private lemma q_conv_lhs {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (m : ℤ) :
    (∑' k : ℤ, TothHeatLine.q t₁ k.natAbs * TothHeatLine.q t₂ (m - k).natAbs) =
      ∑' q : (ℕ × ℕ) × (ℕ × ℕ),
        if ((q.1.1 : ℤ) + q.2.1) - ((q.1.2 : ℤ) + q.2.2) = m then
          poissonP t₁ q.1 * poissonP t₂ q.2
        else 0 := by
  have hprod4 := summable_poissonP_pair ht₁ ht₂
  have hf4_nn : ∀ q : (ℕ × ℕ) × (ℕ × ℕ), 0 ≤ poissonP t₁ q.1 * poissonP t₂ q.2 :=
    fun q => mul_nonneg (poissonP_nonneg ht₁ _) (poissonP_nonneg ht₂ _)
  have h4_sub : Summable (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      if ((q.1.1 : ℤ) + q.2.1) - ((q.1.2 : ℤ) + q.2.2) = m then poissonP t₁ q.1 * poissonP t₂ q.2 else 0) :=
    hprod4.of_nonneg_of_le (fun q => by split_ifs; exact hf4_nn q; exact le_rfl)
      (fun q => by split_ifs; exact le_rfl; exact hf4_nn q)
  have hsub : ∀ k : ℤ, TothHeatLine.q t₁ k.natAbs * TothHeatLine.q t₂ (m - k).natAbs =
      ∑' q : (ℕ × ℕ) × (ℕ × ℕ),
        if (q.1.1 : ℤ) - q.1.2 = k then
          (if ((q.1.1 : ℤ) + q.2.1) - ((q.1.2 : ℤ) + q.2.2) = m then poissonP t₁ q.1 * poissonP t₂ q.2 else 0) else 0 := by
    intro k
    rw [q_eq_tsum_pair ht₁ k, q_eq_tsum_pair ht₂ (m - k)]
    let g1 : ℕ × ℕ → ℝ := fun p => if (p.1 : ℤ) - p.2 = k then poissonP t₁ p else 0
    let g2 : ℕ × ℕ → ℝ := fun p => if (p.1 : ℤ) - p.2 = m - k then poissonP t₂ p else 0
    have hs1 : Summable g1 := (summable_poissonP ht₁).of_nonneg_of_le
      (fun p => by dsimp only [g1]; split_ifs; exact poissonP_nonneg ht₁ p; exact le_rfl)
      (fun p => by dsimp only [g1]; split_ifs; exact le_rfl; exact poissonP_nonneg ht₁ p)
    have hs2 : Summable g2 := (summable_poissonP ht₂).of_nonneg_of_le
      (fun p => by dsimp only [g2]; split_ifs; exact poissonP_nonneg ht₂ p; exact le_rfl)
      (fun p => by dsimp only [g2]; split_ifs; exact le_rfl; exact poissonP_nonneg ht₂ p)
    have hs12 : Summable (fun q : (ℕ × ℕ) × (ℕ × ℕ) => g1 q.1 * g2 q.2) :=
      hs1.mul_of_nonneg hs2
        (fun p => by dsimp only [g1]; split_ifs; exact poissonP_nonneg ht₁ p; exact le_rfl)
        (fun p => by dsimp only [g2]; split_ifs; exact poissonP_nonneg ht₂ p; exact le_rfl)
    change (∑' p : ℕ × ℕ, g1 p) * (∑' p : ℕ × ℕ, g2 p) = _
    rw [hs1.tsum_mul_tsum hs2 hs12]
    apply tsum_congr; intro q
    dsimp only [g1, g2]
    by_cases h1 : (q.1.1 : ℤ) - q.1.2 = k
    · have hiff : ((q.1.1 : ℤ) + q.2.1) - ((q.1.2 : ℤ) + q.2.2) = m ↔ (q.2.1 : ℤ) - q.2.2 = m - k := by omega
      by_cases h2 : (q.2.1 : ℤ) - q.2.2 = m - k
      · simp [h1, h2, hiff.mpr h2]
      · simp [h1, h2, mt hiff.mp h2]
    · simp [h1]
  simp_rw [hsub]
  exact tsum_fiber_eq (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1 : ℤ) - q.1.2) _ h4_sub

/-- Semigroup convolution identity for the 1D continuous-time RW kernel `TothHeatLine.q`. -/
lemma q_conv {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (m : ℤ) :
    (∑' k : ℤ, TothHeatLine.q t₁ k.natAbs * TothHeatLine.q t₂ (m - k).natAbs) =
      TothHeatLine.q (t₁ + t₂) m.natAbs := by
  have hprod4 := summable_poissonP_pair ht₁ ht₂
  have hf4_nn : ∀ q : (ℕ × ℕ) × (ℕ × ℕ), 0 ≤ poissonP t₁ q.1 * poissonP t₂ q.2 :=
    fun q => mul_nonneg (poissonP_nonneg ht₁ _) (poissonP_nonneg ht₂ _)
  have h4_sub : Summable (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      if ((q.1.1 : ℤ) + q.2.1) - ((q.1.2 : ℤ) + q.2.2) = m then poissonP t₁ q.1 * poissonP t₂ q.2 else 0) :=
    hprod4.of_nonneg_of_le (fun q => by split_ifs; exact hf4_nn q; exact le_rfl)
      (fun q => by split_ifs; exact le_rfl; exact hf4_nn q)
  rw [q_conv_lhs ht₁ ht₂ m, q_eq_tsum_pair (add_nonneg ht₁ ht₂) m,
      ← tsum_fiber_eq (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (q.1.1 + q.2.1, q.1.2 + q.2.2)) _ h4_sub]
  apply tsum_congr; intro p
  let S : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1)).image (fun ij => ((ij.1, ij.2), (p.1 - ij.1, p.2 - ij.2)))
  have hsupp : ∀ q : (ℕ × ℕ) × (ℕ × ℕ), q ∉ S →
      (if (q.1.1 + q.2.1, q.1.2 + q.2.2) = p then
        (if ((q.1.1 : ℤ) + q.2.1) - ((q.1.2 : ℤ) + q.2.2) = m then poissonP t₁ q.1 * poissonP t₂ q.2 else 0) else 0) = 0 := by
    intro q hq
    have hne : (q.1.1 + q.2.1, q.1.2 + q.2.2) ≠ p := by
      intro heq; apply hq
      have h1 : q.1.1 + q.2.1 = p.1 := congrArg Prod.fst heq
      have h2 : q.1.2 + q.2.2 = p.2 := congrArg Prod.snd heq
      refine Finset.mem_image.mpr ⟨(q.1.1, q.1.2), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
      apply Prod.ext
      · rfl
      · apply Prod.ext <;> dsimp only <;> omega
    simp [hne]
  rw [tsum_eq_sum hsupp]
  have himg : ∀ ij ∈ Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1),
      ((ij.1 + (p.1 - ij.1), ij.2 + (p.2 - ij.2)) : ℕ × ℕ) = p := by
    intro ij hij
    have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hij).1)
    have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hij).2)
    exact Prod.ext (Nat.add_sub_cancel' h1) (Nat.add_sub_cancel' h2)
  have hsum_img : ∑ q ∈ S, (if (q.1.1 + q.2.1, q.1.2 + q.2.2) = p then
        (if ((q.1.1 : ℤ) + q.2.1) - ((q.1.2 : ℤ) + q.2.2) = m then poissonP t₁ q.1 * poissonP t₂ q.2 else 0) else 0) =
      ∑ ij ∈ Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1),
        if (p.1 : ℤ) - (p.2 : ℤ) = m then
          (poissonW t₁ ij.1 * poissonW t₂ (p.1 - ij.1)) * (poissonW t₁ ij.2 * poissonW t₂ (p.2 - ij.2))
        else 0 := by
    dsimp only [S]
    rw [Finset.sum_image (fun a _ b _ h => by
      have h1 := congrArg (fun x => x.1.1) h
      have h2 := congrArg (fun x => x.1.2) h
      exact Prod.ext h1 h2)]
    apply Finset.sum_congr rfl; intro ij hij
    have hp_eq := himg ij hij
    have h1 : ij.1 + (p.1 - ij.1) = p.1 := congrArg Prod.fst hp_eq
    have h2 : ij.2 + (p.2 - ij.2) = p.2 := congrArg Prod.snd hp_eq
    have hcond : ((ij.1 : ℤ) + (p.1 - ij.1 : ℕ)) - ((ij.2 : ℤ) + (p.2 - ij.2 : ℕ)) = (p.1 : ℤ) - (p.2 : ℤ) := by
      omega
    simp only [hp_eq, ite_true, hcond, poissonP]; split_ifs <;> ring
  rw [hsum_img]
  by_cases hm : (p.1 : ℤ) - (p.2 : ℤ) = m
  · simp only [hm, ite_true]
    rw [Finset.sum_product]; dsimp only
    rw [← Finset.sum_mul_sum, poissonW_conv t₁ t₂ p.1, poissonW_conv t₁ t₂ p.2]
  · simp only [hm, ite_false, Finset.sum_const_zero]

private lemma summable_pi_prod_nat {d : ℕ} (f : Fin d → ℕ → ℝ)
    (hnn : ∀ i n, 0 ≤ f i n) (hsum : ∀ i, Summable (f i)) :
    Summable (fun k : Fin d → ℕ => ∏ i : Fin d, f i (k i)) := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    let e : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) :=
      { toFun := fun k => (k 0, fun i => k i.succ)
        invFun := fun p => Fin.cons (α := fun _ => ℕ) p.1 p.2
        left_inv := fun k => by funext i; cases i using Fin.cases <;> simp
        right_inv := fun p => by ext <;> simp }
    let tailFn : (Fin d → ℕ) → ℝ := fun k' => ∏ i : Fin d, f i.succ (k' i)
    have htail : Summable tailFn :=
      ih (fun i => f i.succ) (fun i n => hnn i.succ n) (fun i => hsum i.succ)
    have hmul : Summable (fun p : ℕ × (Fin d → ℕ) => f 0 p.1 * tailFn p.2) :=
      Summable.mul_of_nonneg (hsum 0) htail (fun n => hnn 0 n)
        (fun k' => Finset.prod_nonneg (fun i _ => hnn i.succ _))
    have hcomp : Summable (fun p : ℕ × (Fin d → ℕ) => ∏ i : Fin (d + 1), f i (e.symm p i)) :=
      hmul.congr (fun p => by
        change f 0 p.1 * (∏ i : Fin d, f i.succ (p.2 i)) =
          ∏ i : Fin (d + 1), f i (Fin.cons (α := fun _ => ℕ) p.1 p.2 i)
        rw [Fin.prod_univ_succ]; simp)
    exact (Equiv.summable_iff e.symm).mp hcomp

private lemma tsum_pi_prod_nat {d : ℕ} (f : Fin d → ℕ → ℝ)
    (hnn : ∀ i n, 0 ≤ f i n) (hsum : ∀ i, Summable (f i)) :
    (∑' k : Fin d → ℕ, ∏ i : Fin d, f i (k i)) = ∏ i : Fin d, ∑' n : ℕ, f i n := by
  induction d with
  | zero => simp
  | succ d ih =>
    let e : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) :=
      { toFun := fun k => (k 0, fun i => k i.succ)
        invFun := fun p => Fin.cons (α := fun _ => ℕ) p.1 p.2
        left_inv := fun k => by funext i; cases i using Fin.cases <;> simp
        right_inv := fun p => by ext <;> simp }
    let tailFn : (Fin d → ℕ) → ℝ := fun k' => ∏ i : Fin d, f i.succ (k' i)
    have hs_tail : Summable tailFn := summable_pi_prod_nat (fun i : Fin d => f i.succ)
      (fun i n => hnn i.succ n) (fun i => hsum i.succ)
    have hprod_sum : Summable (fun p : ℕ × (Fin d → ℕ) => f 0 p.1 * tailFn p.2) :=
      Summable.mul_of_nonneg (hsum 0) hs_tail (fun n => hnn 0 n)
        (fun k' => Finset.prod_nonneg (fun i _ => hnn i.succ _))
    rw [← e.symm.tsum_eq]
    have hrew : (fun p : ℕ × (Fin d → ℕ) => ∏ i : Fin (d + 1), f i (e.symm p i)) =
        (fun p : ℕ × (Fin d → ℕ) => f 0 p.1 * tailFn p.2) := by
      funext p
      change (∏ i : Fin (d + 1), f i (Fin.cons (α := fun _ => ℕ) p.1 p.2 i)) =
        f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i)
      rw [Fin.prod_univ_succ]; simp
    rw [hrew, ← (hsum 0).tsum_mul_tsum hs_tail hprod_sum,
      ih (fun i => f i.succ) (fun i n => hnn i.succ n) (fun i => hsum i.succ),
      Fin.prod_univ_succ]

/-- Exact identity between the problem's continuous-time Poisson RW transition probability and
`TothGreen.kernel`. -/
theorem rw_prob_eq_kernel {d : ℕ}
    (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
    (N : (Fin d × Bool) → ℝ → Ξ → ℕ)
    (hNm : ∀ i t, Measurable (N i t))
    (hN0 : ∀ i ξ, N i 0 ξ = 0)
    (hNlaw : ∀ (n : ℕ) (e : Fin n → Fin d × Bool) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    (x y : Fin d → ℤ) {t : ℝ} (ht : 0 < t) :
    let rw := fun (x : Fin d → ℤ) ξ t i => x i + (N (i, true) t ξ : ℤ) - (N (i, false) t ξ : ℤ)
    (ν {ξ | rw x ξ t = y}).toReal = TothGreen.kernel t (fun i => y i - x i) := by
  intro rw
  let z : Fin d → ℤ := fun i => y i - x i
  let nT : (Fin d → ℕ) → Fin d → ℕ := fun k i => if 0 ≤ z i then k i + (z i).natAbs else k i
  let nF : (Fin d → ℕ) → Fin d → ℕ := fun k i => if 0 ≤ z i then k i else k i + (z i).natAbs
  let C : (Fin d → ℕ) → Set Ξ := fun k =>
    {ξ | ∀ i : Fin d, N (i, true) t ξ = nT k i ∧ N (i, false) t ξ = nF k i}
  have hCm : ∀ k : Fin d → ℕ, MeasurableSet (C k) := by
    intro k
    have heq : C k = ⋂ i : Fin d, ((N (i, true) t) ⁻¹' {nT k i}) ∩ ((N (i, false) t) ⁻¹' {nF k i}) := by
      ext ξ; simp [C]
    rw [heq]
    exact MeasurableSet.iInter (fun i =>
      ((hNm (i, true) t) (MeasurableSet.singleton _)).inter
      ((hNm (i, false) t) (MeasurableSet.singleton _)))
  have hCdisj : Pairwise (Function.onFun Disjoint C) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2
    apply hne; funext i
    have ha := h1 i; have hb := h2 i
    dsimp only [nT, nF] at ha hb
    split_ifs at ha hb <;> omega
  have hUnion : {ξ | rw x ξ t = y} = ⋃ k : Fin d → ℕ, C k := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, C]
    constructor
    · intro hrw
      refine ⟨fun i => if 0 ≤ z i then N (i, false) t ξ else N (i, true) t ξ, fun i => ?_⟩
      have hi := congrFun hrw i; dsimp only [rw] at hi
      dsimp only [nT, nF, z] at *
      split_ifs <;> omega
    · rintro ⟨k, hk⟩; funext i
      have hi := hk i; dsimp only [rw, nT, nF, z] at hi ⊢
      split_ifs at hi <;> omega
  have hCprob : ∀ k : Fin d → ℕ, (ν (C k)).toReal =
      ∏ i : Fin d, poissonW t (k i + (z i).natAbs) * poissonW t (k i) := by
    intro k
    let eDir : Fin (2 * d) → Fin d × Bool := fun j =>
      (⟨j.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩, decide (j.val % 2 = 0))
    have heInj : Function.Injective eDir := by
      intro a b h
      have h1 := congrArg (fun p => p.1.val) h
      have h2 := congrArg Prod.snd h
      dsimp only [eDir] at h1 h2
      have hmod : a.val % 2 = b.val % 2 := by
        have ha : a.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have hb : b.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
        by_cases ha0 : a.val % 2 = 0 <;> by_cases hb0 : b.val % 2 = 0 <;> simp_all
      exact Fin.ext (by omega)
    let kval : Fin (2 * d) → ℕ := fun j =>
      if (eDir j).2 then nT k (eDir j).1 else nF k (eDir j).1
    have hset : C k = {ξ | ∀ j : Fin (2 * d), N (eDir j) t ξ - N (eDir j) 0 ξ = kval j} := by
      ext ξ; simp only [C, Set.mem_ofPred_eq, hN0, Nat.sub_zero]
      constructor
      · intro h j
        dsimp only [kval]; cases hb : (eDir j).2
        · have heq : eDir j = ((eDir j).1, false) := Prod.ext rfl hb
          simp only [Bool.false_eq_true, ite_false]; rw [heq]; exact (h (eDir j).1).2
        · have heq : eDir j = ((eDir j).1, true) := Prod.ext rfl hb
          simp only [ite_true]; rw [heq]; exact (h (eDir j).1).1
      · intro h i
        have hT := h ⟨2 * i.val, by omega⟩
        have hF := h ⟨2 * i.val + 1, by omega⟩
        have heT : eDir ⟨2 * i.val, by omega⟩ = (i, true) := by
          apply Prod.ext
          · apply Fin.ext; dsimp only [eDir]; omega
          · dsimp only [eDir]; simp
        have heF : eDir ⟨2 * i.val + 1, by omega⟩ = (i, false) := by
          apply Prod.ext
          · apply Fin.ext; dsimp only [eDir]; omega
          · dsimp only [eDir]; simp
        dsimp only [kval] at hT hF
        rw [heT] at hT; rw [heF] at hF
        exact ⟨by simpa using hT, by simpa using hF⟩
    rw [hset]
    have hlaw := hNlaw (2 * d) eDir (fun _ => 0) (fun _ => t) kval
      (fun _ => ⟨le_rfl, ht⟩) (fun a b hne heq => False.elim (hne (heInj heq)))
    rw [hlaw]; simp only [sub_zero]
    let ePair : Fin d × Bool ≃ Fin (2 * d) :=
      { toFun := fun p => ⟨2 * p.1.val + (if p.2 then 0 else 1), by cases p.2 <;> simp; omega⟩
        invFun := eDir
        left_inv := fun p => by
          cases hb : p.2
          · apply Prod.ext
            · apply Fin.ext; dsimp only [eDir]; simp [hb]; omega
            · dsimp only [eDir]; simp [hb]
          · apply Prod.ext
            · apply Fin.ext; dsimp only [eDir]; simp [hb]
            · dsimp only [eDir]; simp [hb]
        right_inv := fun j => by
          apply Fin.ext; dsimp only [eDir]
          have hlt : j.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
          by_cases h0 : j.val % 2 = 0 <;> simp [h0] <;> omega }
    rw [← Equiv.prod_comp ePair, Fintype.prod_prod_type]
    apply Finset.prod_congr rfl; intro i _
    rw [Fintype.prod_bool]
    have h1 : eDir (ePair (i, true)) = (i, true) := ePair.left_inv (i, true)
    have h2 : eDir (ePair (i, false)) = (i, false) := ePair.left_inv (i, false)
    dsimp only [kval]; rw [h1, h2]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    change poissonW t (nT k i) * poissonW t (nF k i) =
      poissonW t (k i + (z i).natAbs) * poissonW t (k i)
    dsimp only [nT, nF]; split_ifs <;> ring
  rw [hUnion, MeasureTheory.measure_iUnion hCdisj hCm]
  have hsum_i : ∀ i : Fin d, Summable (fun n : ℕ =>
      poissonW t (n + (z i).natAbs) * poissonW t n) := fun i =>
    (summable_poissonW_pair ht.le ht.le).comp_injective
      (i := fun n : ℕ => (n + (z i).natAbs, n)) (fun _ _ h => congrArg Prod.snd h)
  rw [ENNReal.tsum_toReal_eq (fun k => MeasureTheory.measure_ne_top ν _)]
  simp_rw [hCprob]
  rw [tsum_pi_prod_nat _ (fun _ _ => mul_nonneg (poissonW_nonneg ht.le _) (poissonW_nonneg ht.le _)) hsum_i]
  unfold TothGreen.kernel
  apply Finset.prod_congr rfl; intro i _
  unfold TothHeatLine.q poissonW
  rw [← tsum_mul_left]
  apply tsum_congr; intro n
  have hexp : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow : t ^ (2 * n + (z i).natAbs) = t ^ (n + (z i).natAbs) * t ^ n := by
    rw [← pow_add]; congr 1; omega
  rw [hexp, hpow]; ring

/-! ## Section 2: Green Kernel Truncation on `lapTuples` -/

/-- Finite set of positive lap tuples `j : ↥A → ℕ` with total lap count `∑ j ≤ N_ent`. -/
def lapTuples {α : Type*} (A : Finset α) (N_ent : ℕ) : Finset (↥A → ℕ) :=
  (Fintype.piFinset (fun _ : ↥A => Finset.Icc 1 N_ent)).filter (fun j => ∑ a : ↥A, j a ≤ N_ent)

lemma mem_lapTuples {α : Type*} {A : Finset α} {N_ent : ℕ} {j : ↥A → ℕ} :
    j ∈ lapTuples A N_ent ↔ (∀ a : ↥A, 1 ≤ j a ∧ j a ≤ N_ent) ∧ ∑ a : ↥A, j a ≤ N_ent := by
  unfold lapTuples
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]

/-- Infinite tail of `k^(-s)` bounded by `(s - 1)⁻¹ * n^(1 - s)` for `s > 1`, `n ≥ 1`. -/
lemma tsum_rpow_neg_tail_le {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : 1 ≤ n) :
    (∑' j : ℕ, if n < j + 1 then ((j : ℝ) + 1) ^ (-s) else 0) ≤
      (s - 1)⁻¹ * (n : ℝ) ^ (1 - s) := by
  have hsum_all : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-s)) := TothGreen.powers (by linarith)
  have hsum : Summable (fun j : ℕ => if n < j + 1 then ((j : ℝ) + 1) ^ (-s) else 0) :=
    hsum_all.of_nonneg_of_le
      (fun j => by split_ifs; exact Real.rpow_nonneg (by positivity) _; exact le_rfl)
      (fun j => by split_ifs; exact le_rfl; exact Real.rpow_nonneg (by positivity) _)
  have htend := hsum.hasSum.tendsto_sum_nat
  refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨n + 1, fun M hM => ?_⟩)
  have hrew : ∑ j ∈ Finset.range M, (if n < j + 1 then ((j : ℝ) + 1) ^ (-s) else 0) =
      ∑ k ∈ Finset.Icc (n + 1) M, (k : ℝ) ^ (-s) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ => j + 1)
      (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h => by omega)
      (fun k hk => ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega),
        by have := (Finset.mem_Icc.mp hk).1; omega⟩, by have := (Finset.mem_Icc.mp hk).1; omega⟩)
      (fun j _ => by push_cast; rfl)
  rw [hrew]
  exact sum_rpow_neg_tail_le hs n M hn

private lemma green_single_tail {d : ℕ} (hd3 : 3 ≤ d) {β : ℝ} (hβ1 : 1 ≤ β)
    (x y : Fin d → ℤ) (n : ℕ) (hn : 1 ≤ n) :
    let s : ℝ := (d : ℝ) / 2
    (∑' i : ℕ, TothGreen.kernel (((i : ℝ) + 1) * β) (fun j => y j - x j)) -
      ∑ k ∈ Finset.Icc 1 n, TothGreen.kernel ((k : ℝ) * β) (fun j => y j - x j) ≤
      β ^ (-s) * (s - 1)⁻¹ * (n : ℝ) ^ (1 - s) := by
  intro s
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hs_gt1 : 1 < s := by unfold s; linarith
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hs_sum : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-s)) := TothGreen.powers (by linarith)
  let Kxy : ℕ → ℝ := fun i => TothGreen.kernel (((i : ℝ) + 1) * β) (fun j => y j - x j)
  have hKsum : Summable Kxy := by
    refine (hs_sum.mul_left (β ^ (-s))).of_nonneg_of_le
      (fun i => TothGreen.kernel_nn (by positivity) _) (fun i => ?_)
    have hle := TothGreen.kernel_le (TothGreen.mesh_lower hβ1 i) (fun j => y j - x j)
    rw [show -(d : ℝ) / 2 = -s by unfold s; ring, Real.mul_rpow (by positivity) hβpos.le] at hle
    dsimp only [Kxy]; linarith only [hle]
  have h1 := hKsum.sum_add_tsum_nat_add n
  have hsum_eq : ∑ i ∈ Finset.range n, Kxy i =
      ∑ k ∈ Finset.Icc 1 n, TothGreen.kernel ((k : ℝ) * β) (fun j => y j - x j) := by
    refine Finset.sum_bij (fun i _ => i + 1)
      (fun i hi => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
      (fun _ _ _ _ h => by omega)
      (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by have h1 := (Finset.mem_Icc.mp hk).1; have h2 := (Finset.mem_Icc.mp hk).2; omega),
        by have := (Finset.mem_Icc.mp hk).1; omega⟩)
      (fun i _ => by dsimp only [Kxy]; push_cast; rfl)
  have hdiff : (∑' i : ℕ, Kxy i) -
      ∑ k ∈ Finset.Icc 1 n, TothGreen.kernel ((k : ℝ) * β) (fun j => y j - x j) =
      ∑' i : ℕ, Kxy (i + n) := by linarith only [h1, hsum_eq]
  change (∑' i : ℕ, Kxy i) - _ ≤ _
  rw [hdiff]
  have hsum_shift : Summable (fun i : ℕ => Kxy (i + n)) :=
    hKsum.comp_injective (i := fun i : ℕ => i + n) (fun _ _ h => by dsimp only at h; omega)
  have hs_shift : Summable (fun i : ℕ => (((i + n : ℕ) : ℝ) + 1) ^ (-s)) :=
    hs_sum.comp_injective (i := fun i : ℕ => i + n) (fun _ _ h => by dsimp only at h; omega)
  have hsum_ind : Summable (fun i : ℕ => if n < i + 1 then ((i : ℝ) + 1) ^ (-s) else 0) :=
    hs_sum.of_nonneg_of_le
      (fun i => by split_ifs; exact Real.rpow_nonneg (by positivity) _; exact le_rfl)
      (fun i => by split_ifs; exact le_rfl; exact Real.rpow_nonneg (by positivity) _)
  have hshift_eq : (∑' i : ℕ, (((i + n : ℕ) : ℝ) + 1) ^ (-s)) =
      ∑' i : ℕ, if n < i + 1 then ((i : ℝ) + 1) ^ (-s) else 0 := by
    have h2 := hsum_ind.sum_add_tsum_nat_add n
    have hzero : ∑ i ∈ Finset.range n, (if n < i + 1 then ((i : ℝ) + 1) ^ (-s) else 0) = 0 :=
      Finset.sum_eq_zero (fun i hi => by have := Finset.mem_range.mp hi; simp [show ¬ n < i + 1 by omega])
    rw [hzero, zero_add] at h2
    rw [← h2]; apply tsum_congr; intro i; simp [show n < i + n + 1 by omega]
  have hts : (∑' i : ℕ, Kxy (i + n)) ≤ ∑' i : ℕ, β ^ (-s) * (((i + n : ℕ) : ℝ) + 1) ^ (-s) := by
    apply hsum_shift.tsum_le_tsum _ (hs_shift.mul_left _)
    intro i
    have hle := TothGreen.kernel_le (TothGreen.mesh_lower hβ1 (i + n)) (fun j => y j - x j)
    rw [show -(d : ℝ) / 2 = -s by unfold s; ring, Real.mul_rpow (by positivity) hβpos.le] at hle
    dsimp only [Kxy]; linarith only [hle]
  rw [tsum_mul_left, hshift_eq] at hts
  exact hts.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (tsum_rpow_neg_tail_le hs_gt1 n hn) (Real.rpow_nonneg hβpos.le _))

private def greenKernelSum {d : ℕ} (β : ℝ) (x y : Fin d → ℤ) : ℝ :=
  ∑' i : ℕ, TothGreen.kernel (((i : ℝ) + 1) * β) (fun j => y j - x j)

private def greenKernelTrunc {d : ℕ} (β : ℝ) (N_ent : ℕ) (x y : Fin d → ℤ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N_ent, TothGreen.kernel ((k : ℝ) * β) (fun i => y i - x i)

/-- Helper for Step 2 of `prod_green_trunc_err`: bounding the sum over `P_all \ lapTuples`
via pigeonhole on `q₀ = N_ent / A.card`. -/
private lemma green_prod_pigeonhole_tail {d : ℕ} (hd3 : 3 ≤ d) {m : ℕ} (hm1 : 1 ≤ m)
    {β Z : ℝ} (hβ1 : 1 ≤ β) (hZ1 : 1 ≤ Z)
    (A : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → (Fin d → ℤ))
    (hAne : A.Nonempty) (hAm : A.card ≤ m) (N_ent : ℕ) (hNm : m ≤ N_ent)
    (hG_le : ∀ x y : Fin d → ℤ, greenKernelSum β x y ≤ Z * β ^ (-((d : ℝ) / 2)))
    (hGtr_le_G : ∀ a : Fin d → ℤ, greenKernelTrunc β N_ent a (φ a) ≤ greenKernelSum β a (φ a)) :
    (∏ a ∈ A, greenKernelTrunc β N_ent a (φ a)) -
      ∑ j ∈ lapTuples A N_ent, ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i) ≤
      (m : ℝ) * Z ^ m * ((d : ℝ) / 2 - 1)⁻¹ * (2 * (m : ℝ)) ^ ((d : ℝ) / 2 - 1) *
        β ^ (-((A.card : ℝ) * ((d : ℝ) / 2))) * (N_ent : ℝ) ^ (1 - (d : ℝ) / 2) := by
  set s : ℝ := (d : ℝ) / 2
  let P_all : Finset (↥A → ℕ) := Fintype.piFinset (fun _ : ↥A => Finset.Icc 1 N_ent)
  have hprod_expand : (∏ a ∈ A, greenKernelTrunc β N_ent a (φ a)) =
      ∑ j ∈ P_all, ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i) := by
    rw [← Finset.prod_coe_sort A (fun a => greenKernelTrunc β N_ent a (φ a))]
    dsimp only [greenKernelTrunc, P_all]
    rw [Finset.prod_univ_sum]
  have hlap_sub : lapTuples A N_ent ⊆ P_all := by
    intro j hj
    exact Fintype.mem_piFinset.mpr (fun a => Finset.mem_Icc.mpr ((mem_lapTuples.mp hj).1 a))
  rw [hprod_expand, ← Finset.sum_sdiff hlap_sub, add_sub_cancel_right]
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hs_gt1 : 1 < s := by dsimp only [s]; linarith
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hN1 : 1 ≤ N_ent := hm1.trans hNm
  have hNpos : (0 : ℝ) < (N_ent : ℝ) := Nat.cast_pos.mpr hN1
  have hAcard_pos : 0 < A.card := Finset.card_pos.mpr hAne
  let q₀ : ℕ := N_ent / A.card
  have hq₀1 : 1 ≤ q₀ := Nat.div_pos (hAm.trans hNm) hAcard_pos
  have hN_le_q₀ : (N_ent : ℝ) ≤ 2 * (m : ℝ) * (q₀ : ℝ) := by
    have hdiv : N_ent < (q₀ + 1) * A.card := by
      have h1 := Nat.div_add_mod N_ent A.card
      have h2 := Nat.mod_lt N_ent hAcard_pos
      dsimp only [q₀]; nlinarith
    have hq2 : q₀ + 1 ≤ 2 * q₀ := by omega
    have hNle : N_ent ≤ 2 * m * q₀ := by nlinarith
    exact_mod_cast hNle
  have hq₀_rpow : (q₀ : ℝ) ^ (1 - s) ≤ (2 * (m : ℝ)) ^ (s - 1) * (N_ent : ℝ) ^ (1 - s) := by
    have h1 : (N_ent : ℝ) / (2 * (m : ℝ)) ≤ (q₀ : ℝ) := by
      rw [div_le_iff₀ (show (0 : ℝ) < 2 * (m : ℝ) by positivity)]; linarith
    have h2 := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < (N_ent : ℝ) / (2 * (m : ℝ)) by positivity) h1 (by linarith : 1 - s ≤ 0)
    rw [Real.div_rpow hNpos.le (by positivity)] at h2
    have hinv : ((2 * (m : ℝ)) ^ (1 - s))⁻¹ = (2 * (m : ℝ)) ^ (s - 1) := by
      rw [← Real.rpow_neg (by positivity)]; congr 1; ring
    rw [div_eq_mul_inv, hinv, mul_comm] at h2
    exact h2
  have hpigeon : ∀ j ∈ P_all \ lapTuples A N_ent, ∃ a₀ : ↥A, q₀ < j a₀ := by
    intro j hj
    have hjP : j ∈ P_all := (Finset.mem_sdiff.mp hj).1
    have hjnot : j ∉ lapTuples A N_ent := (Finset.mem_sdiff.mp hj).2
    have hgt : N_ent < ∑ a : ↥A, j a := by
      by_contra hle; push Not at hle
      exact hjnot (mem_lapTuples.mpr ⟨fun a => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hjP a), hle⟩)
    by_contra hall; push Not at hall
    have hsum_le : ∑ a : ↥A, j a ≤ A.card * q₀ := by
      calc ∑ a : ↥A, j a ≤ ∑ _a : ↥A, q₀ := Finset.sum_le_sum (fun a _ => hall a)
        _ = Fintype.card ↥A * q₀ := by simp
        _ = A.card * q₀ := by rw [Fintype.card_coe]
    have hmul_le : A.card * q₀ ≤ N_ent := Nat.mul_div_le N_ent A.card
    omega
  let term : (↥A → ℕ) → ℝ := fun j => ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i)
  have hterm_nn : ∀ j, 0 ≤ term j := fun j =>
    Finset.prod_nonneg (fun _ _ => TothGreen.kernel_nn (by positivity) _)
  have hunion : ∑ j ∈ P_all \ lapTuples A N_ent, term j ≤
      ∑ a₀ : ↥A, ∑ j ∈ P_all.filter (fun j => q₀ < j a₀), term j := by
    calc ∑ j ∈ P_all \ lapTuples A N_ent, term j
        = ∑ j ∈ P_all \ lapTuples A N_ent, term j * 1 := by simp
      _ ≤ ∑ j ∈ P_all \ lapTuples A N_ent, ∑ a₀ : ↥A, if q₀ < j a₀ then term j else 0 := by
          apply Finset.sum_le_sum; intro j hj
          obtain ⟨a₀, ha₀⟩ := hpigeon j hj
          rw [mul_one]
          calc term j = if q₀ < j a₀ then term j else 0 := by simp [ha₀]
            _ ≤ ∑ a : ↥A, if q₀ < j a then term j else 0 :=
                Finset.single_le_sum (f := fun a : ↥A => if q₀ < j a then term j else 0)
                  (fun a _ => by split_ifs; exact hterm_nn j; exact le_rfl) (Finset.mem_univ a₀)
      _ = ∑ a₀ : ↥A, ∑ j ∈ P_all \ lapTuples A N_ent, if q₀ < j a₀ then term j else 0 := Finset.sum_comm
      _ ≤ ∑ a₀ : ↥A, ∑ j ∈ P_all, if q₀ < j a₀ then term j else 0 := by
          apply Finset.sum_le_sum; intro a₀ _
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            (fun j _ _ => by split_ifs; exact hterm_nn j; exact le_rfl)
      _ = ∑ a₀ : ↥A, ∑ j ∈ P_all.filter (fun j => q₀ < j a₀), term j := by
          apply Finset.sum_congr rfl; intro a₀ _; rw [Finset.sum_filter]
  have hfact : ∀ a₀ : ↥A,
      ∑ j ∈ P_all.filter (fun j => q₀ < j a₀), term j ≤
        Z ^ m * (s - 1)⁻¹ * (2 * (m : ℝ)) ^ (s - 1) * β ^ (-((A.card : ℝ) * s)) * (N_ent : ℝ) ^ (1 - s) := by
    intro a₀
    let S_a : ↥A → Finset ℕ := fun a =>
      if a = a₀ then (Finset.Icc 1 N_ent).filter (fun k => q₀ < k) else Finset.Icc 1 N_ent
    have hset_eq : P_all.filter (fun j => q₀ < j a₀) = Fintype.piFinset S_a := by
      ext j; simp only [Finset.mem_filter, P_all, Fintype.mem_piFinset, S_a]
      constructor
      · rintro ⟨h1, h2⟩ a; split_ifs with ha
        · subst ha; exact Finset.mem_filter.mpr ⟨h1 a, h2⟩
        · exact h1 a
      · intro h
        refine ⟨fun a => ?_, ?_⟩
        · have ha := h a; split_ifs at ha
          · exact (Finset.mem_filter.mp ha).1
          · exact ha
        · have ha := h a₀; simp only [ite_true] at ha
          exact (Finset.mem_filter.mp ha).2
    rw [hset_eq]
    have hprod_sum : (∑ j ∈ Fintype.piFinset S_a, term j) =
        ∏ a : ↥A, ∑ k ∈ S_a a, TothGreen.kernel ((k : ℝ) * β) (fun i => φ a.1 i - a.1 i) :=
      (Finset.prod_univ_sum (t := S_a) (f := fun (a : ↥A) (k : ℕ) =>
        TothGreen.kernel ((k : ℝ) * β) (fun i => φ a.1 i - a.1 i))).symm
    rw [hprod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀)]
    have htail_a₀ : ∑ k ∈ S_a a₀, TothGreen.kernel ((k : ℝ) * β) (fun i => φ a₀.1 i - a₀.1 i) ≤
        β ^ (-s) * (s - 1)⁻¹ * (q₀ : ℝ) ^ (1 - s) := by
      dsimp only [S_a]; simp only [ite_true]
      have hdisj : Disjoint (Finset.Icc 1 q₀) ((Finset.Icc 1 N_ent).filter (fun k => q₀ < k)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        have := (Finset.mem_Icc.mp hk1).2
        have := (Finset.mem_filter.mp hk2).2
        omega
      have hsub : Finset.Icc 1 q₀ ∪ (Finset.Icc 1 N_ent).filter (fun k => q₀ < k) ⊆ Finset.Icc 1 N_ent := by
        intro k hk; rcases Finset.mem_union.mp hk with h1 | h2
        · exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, (Finset.mem_Icc.mp h1).2.trans (Nat.div_le_self _ _)⟩
        · exact (Finset.mem_filter.mp h2).1
      have hle_tr : (∑ k ∈ Finset.Icc 1 q₀, TothGreen.kernel ((k : ℝ) * β) (fun i => φ a₀.1 i - a₀.1 i)) +
          (∑ k ∈ (Finset.Icc 1 N_ent).filter (fun k => q₀ < k), TothGreen.kernel ((k : ℝ) * β) (fun i => φ a₀.1 i - a₀.1 i)) ≤
          ∑ k ∈ Finset.Icc 1 N_ent, TothGreen.kernel ((k : ℝ) * β) (fun i => φ a₀.1 i - a₀.1 i) := by
        rw [← Finset.sum_union hdisj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => TothGreen.kernel_nn (by positivity) _)
      have hle_G : (∑ k ∈ Finset.Icc 1 q₀, TothGreen.kernel ((k : ℝ) * β) (fun i => φ a₀.1 i - a₀.1 i)) +
          (∑ k ∈ (Finset.Icc 1 N_ent).filter (fun k => q₀ < k), TothGreen.kernel ((k : ℝ) * β) (fun i => φ a₀.1 i - a₀.1 i)) ≤
          ∑' i : ℕ, TothGreen.kernel (((i : ℝ) + 1) * β) (fun j => φ a₀.1 j - a₀.1 j) :=
        hle_tr.trans (hGtr_le_G a₀.1)
      have htail := green_single_tail hd3 hβ1 a₀.1 (φ a₀.1) q₀ hq₀1
      linarith only [hle_G, htail]
    have hrest : ∏ a ∈ Finset.univ.erase a₀, ∑ k ∈ S_a a, TothGreen.kernel ((k : ℝ) * β) (fun i => φ a.1 i - a.1 i) ≤
        (Z * β ^ (-s)) ^ (A.card - 1) := by
      have hcard_er : (Finset.univ.erase a₀).card = A.card - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_coe]
      rw [← hcard_er, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun a _ => Finset.sum_nonneg (fun _ _ => TothGreen.kernel_nn (by positivity) _)) ?_
      intro a ha
      have hne : a ≠ a₀ := (Finset.mem_erase.mp ha).1
      dsimp only [S_a]; simp only [hne, ite_false]
      exact (hGtr_le_G a.1).trans (hG_le a.1 (φ a.1))
    calc (∑ k ∈ S_a a₀, TothGreen.kernel ((k : ℝ) * β) (fun i => φ a₀.1 i - a₀.1 i)) *
          ∏ a ∈ Finset.univ.erase a₀, ∑ k ∈ S_a a, TothGreen.kernel ((k : ℝ) * β) (fun i => φ a.1 i - a.1 i)
        ≤ (β ^ (-s) * (s - 1)⁻¹ * (q₀ : ℝ) ^ (1 - s)) * (Z * β ^ (-s)) ^ (A.card - 1) :=
          mul_le_mul htail_a₀ hrest
            (Finset.prod_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => TothGreen.kernel_nn (by positivity) _)))
            (by positivity)
      _ = Z ^ (A.card - 1) * (β ^ (-s) * (β ^ (-s)) ^ (A.card - 1)) * (s - 1)⁻¹ * (q₀ : ℝ) ^ (1 - s) := by
          rw [mul_pow]; ring
      _ = Z ^ (A.card - 1) * β ^ (-((A.card : ℝ) * s)) * (s - 1)⁻¹ * (q₀ : ℝ) ^ (1 - s) := by
          congr 3
          rw [← pow_succ', Nat.sub_add_cancel hAcard_pos, ← Real.rpow_mul_natCast hβpos.le]
          congr 1; ring
      _ ≤ Z ^ m * β ^ (-((A.card : ℝ) * s)) * (s - 1)⁻¹ * ((2 * (m : ℝ)) ^ (s - 1) * (N_ent : ℝ) ^ (1 - s)) := by
          apply mul_le_mul _ hq₀_rpow (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hZ1 (by omega)) (Real.rpow_nonneg hβpos.le _)
      _ = Z ^ m * (s - 1)⁻¹ * (2 * (m : ℝ)) ^ (s - 1) * β ^ (-((A.card : ℝ) * s)) * (N_ent : ℝ) ^ (1 - s) := by ring
  calc ∑ j ∈ P_all \ lapTuples A N_ent, term j
      ≤ ∑ a₀ : ↥A, ∑ j ∈ P_all.filter (fun j => q₀ < j a₀), term j := hunion
    _ ≤ ∑ _a₀ : ↥A, (Z ^ m * (s - 1)⁻¹ * (2 * (m : ℝ)) ^ (s - 1) * β ^ (-((A.card : ℝ) * s)) * (N_ent : ℝ) ^ (1 - s)) :=
        Finset.sum_le_sum (fun a₀ _ => hfact a₀)
    _ = (A.card : ℝ) * (Z ^ m * (s - 1)⁻¹ * (2 * (m : ℝ)) ^ (s - 1) * β ^ (-((A.card : ℝ) * s)) * (N_ent : ℝ) ^ (1 - s)) := by
        simp
    _ ≤ (m : ℝ) * (Z ^ m * (s - 1)⁻¹ * (2 * (m : ℝ)) ^ (s - 1) * β ^ (-((A.card : ℝ) * s)) * (N_ent : ℝ) ^ (1 - s)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hAm) (by positivity)
    _ = (m : ℝ) * Z ^ m * (s - 1)⁻¹ * (2 * (m : ℝ)) ^ (s - 1) * β ^ (-((A.card : ℝ) * s)) * (N_ent : ℝ) ^ (1 - s) := by ring

private lemma summable_greenKernel {d : ℕ} (hd3 : 3 ≤ d) {β : ℝ} (hβ1 : 1 ≤ β)
    (x y : Fin d → ℤ) :
    Summable (fun i : ℕ => TothGreen.kernel (((i : ℝ) + 1) * β) (fun j => y j - x j)) := by
  set s : ℝ := (d : ℝ) / 2
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hs_sum : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-s)) := TothGreen.powers (by dsimp only [s]; linarith)
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  refine (hs_sum.mul_left (β ^ (-s))).of_nonneg_of_le
    (fun i => TothGreen.kernel_nn (by positivity) _) (fun i => ?_)
  have hle := TothGreen.kernel_le (TothGreen.mesh_lower hβ1 i) (fun j => y j - x j)
  rw [show -(d : ℝ) / 2 = -s by dsimp only [s]; ring, Real.mul_rpow (by positivity) hβpos.le] at hle
  linarith only [hle]

private lemma greenKernelSum_le {d : ℕ} (hd3 : 3 ≤ d) {β Z : ℝ} (hβ1 : 1 ≤ β)
    (hZ_ge : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-((d : ℝ) / 2))) ≤ Z) (x y : Fin d → ℤ) :
    greenKernelSum β x y ≤ Z * β ^ (-((d : ℝ) / 2)) := by
  set s : ℝ := (d : ℝ) / 2
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hs_sum : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-s)) := TothGreen.powers (by dsimp only [s]; linarith)
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  unfold greenKernelSum
  have h1 : (∑' i : ℕ, TothGreen.kernel (((i : ℝ) + 1) * β) (fun j => y j - x j)) ≤
      ∑' i : ℕ, β ^ (-s) * ((i : ℝ) + 1) ^ (-s) := by
    apply (summable_greenKernel hd3 hβ1 x y).tsum_le_tsum _ (hs_sum.mul_left _)
    intro i
    have hle := TothGreen.kernel_le (TothGreen.mesh_lower hβ1 i) (fun j => y j - x j)
    rw [show -(d : ℝ) / 2 = -s by dsimp only [s]; ring, Real.mul_rpow (by positivity) hβpos.le] at hle
    linarith only [hle]
  rw [tsum_mul_left] at h1
  calc (∑' i : ℕ, TothGreen.kernel (((i : ℝ) + 1) * β) (fun j => y j - x j))
      ≤ β ^ (-s) * (∑' i : ℕ, ((i : ℝ) + 1) ^ (-s)) := h1
    _ ≤ β ^ (-s) * Z := mul_le_mul_of_nonneg_left hZ_ge (Real.rpow_nonneg hβpos.le _)
    _ = Z * β ^ (-s) := mul_comm _ _

private lemma greenKernelTrunc_le_sum {d : ℕ} (hd3 : 3 ≤ d) {β : ℝ} (hβ1 : 1 ≤ β)
    (N_ent : ℕ) (x y : Fin d → ℤ) :
    greenKernelTrunc β N_ent x y ≤ greenKernelSum β x y := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  unfold greenKernelTrunc greenKernelSum
  have h1 := (summable_greenKernel hd3 hβ1 x y).sum_add_tsum_nat_add N_ent
  have hsum_eq : ∑ i ∈ Finset.range N_ent, TothGreen.kernel (((i : ℝ) + 1) * β) (fun j => y j - x j) =
      ∑ k ∈ Finset.Icc 1 N_ent, TothGreen.kernel ((k : ℝ) * β) (fun i => y i - x i) := by
    refine Finset.sum_bij (fun i _ => i + 1)
      (fun i hi => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
      (fun _ _ _ _ h => by omega)
      (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by have h1 := (Finset.mem_Icc.mp hk).1; have h2 := (Finset.mem_Icc.mp hk).2; omega),
        by have := (Finset.mem_Icc.mp hk).1; omega⟩)
      (fun i _ => by push_cast; rfl)
  have htail_nn : 0 ≤ ∑' i : ℕ, TothGreen.kernel ((((i + N_ent : ℕ) : ℝ) + 1) * β) (fun j => y j - x j) :=
    tsum_nonneg (fun _ => TothGreen.kernel_nn (by positivity) _)
  linarith only [h1, hsum_eq, htail_nn]

private lemma prod_green_trunc_err_of_Z {d : ℕ} (hd3 : 3 ≤ d) {m : ℕ} (hm1 : 1 ≤ m)
    {β Z : ℝ} (hβ1 : 1 ≤ β) (hZ1 : 1 ≤ Z)
    (hZ_ge : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-((d : ℝ) / 2))) ≤ Z)
    (A : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → (Fin d → ℤ))
    (hAne : A.Nonempty) (hAm : A.card ≤ m) (N_ent : ℕ) (hNm : m ≤ N_ent) :
    0 ≤ (∏ a ∈ A, greenKernelSum β a (φ a)) -
          ∑ j ∈ lapTuples A N_ent, ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i) ∧
    (∏ a ∈ A, greenKernelSum β a (φ a)) -
          ∑ j ∈ lapTuples A N_ent, ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i) ≤
      (2 * (m : ℝ) * Z ^ m * ((d : ℝ) / 2 - 1)⁻¹ * (2 * (m : ℝ)) ^ ((d : ℝ) / 2 - 1)) *
        β ^ (-((A.card : ℝ) * ((d : ℝ) / 2))) * (N_ent : ℝ) ^ (1 - (d : ℝ) / 2) := by
  set s : ℝ := (d : ℝ) / 2
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hs_gt1 : 1 < s := by dsimp only [s]; linarith
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hN1 : 1 ≤ N_ent := hm1.trans hNm
  have hG_le : ∀ x y : Fin d → ℤ, greenKernelSum β x y ≤ Z * β ^ (-s) :=
    fun x y => greenKernelSum_le hd3 hβ1 hZ_ge x y
  have hGtr_le_G : ∀ a : Fin d → ℤ, greenKernelTrunc β N_ent a (φ a) ≤ greenKernelSum β a (φ a) :=
    fun a => greenKernelTrunc_le_sum hd3 hβ1 N_ent a (φ a)
  have hGtr_nn : ∀ a, 0 ≤ greenKernelTrunc β N_ent a (φ a) := fun a =>
    Finset.sum_nonneg (fun _ _ => TothGreen.kernel_nn (by positivity) _)
  let P_all : Finset (↥A → ℕ) := Fintype.piFinset (fun _ : ↥A => Finset.Icc 1 N_ent)
  have hprod_expand : (∏ a ∈ A, greenKernelTrunc β N_ent a (φ a)) =
      ∑ j ∈ P_all, ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i) := by
    rw [← Finset.prod_coe_sort A (fun a => greenKernelTrunc β N_ent a (φ a))]
    dsimp only [greenKernelTrunc, P_all]
    rw [Finset.prod_univ_sum]
  have hlap_sub : lapTuples A N_ent ⊆ P_all := by
    intro j hj
    exact Fintype.mem_piFinset.mpr (fun a => Finset.mem_Icc.mpr ((mem_lapTuples.mp hj).1 a))
  have hprod_ge : ∑ j ∈ lapTuples A N_ent, ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i) ≤
      ∏ a ∈ A, greenKernelSum β a (φ a) := by
    have h1 : ∑ j ∈ lapTuples A N_ent, ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i) ≤
        ∏ a ∈ A, greenKernelTrunc β N_ent a (φ a) := by
      rw [hprod_expand]
      exact Finset.sum_le_sum_of_subset_of_nonneg hlap_sub
        (fun _ _ _ => Finset.prod_nonneg (fun _ _ => TothGreen.kernel_nn (by positivity) _))
    have h2 : ∏ a ∈ A, greenKernelTrunc β N_ent a (φ a) ≤ ∏ a ∈ A, greenKernelSum β a (φ a) :=
      Finset.prod_le_prod₀ (fun a _ => hGtr_nn a) (fun a _ => hGtr_le_G a)
    exact h1.trans h2
  constructor
  · exact sub_nonneg.mpr hprod_ge
  · have hpow_beta : (Z * β ^ (-s)) ^ A.card ≤ Z ^ m * β ^ (-((A.card : ℝ) * s)) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hβpos.le]
      have hexp : -s * (A.card : ℝ) = -((A.card : ℝ) * s) := by ring
      rw [hexp]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hZ1 hAm) (Real.rpow_nonneg hβpos.le _)
    have hstep1 : (∏ a ∈ A, greenKernelSum β a (φ a)) - (∏ a ∈ A, greenKernelTrunc β N_ent a (φ a)) ≤
        (m : ℝ) * Z ^ m * (s - 1)⁻¹ * (2 * (m : ℝ)) ^ (s - 1) * β ^ (-((A.card : ℝ) * s)) * (N_ent : ℝ) ^ (1 - s) := by
      have hpe := TothGreen.product_error A (f := fun a => greenKernelSum β a (φ a))
        (g := fun a => greenKernelTrunc β N_ent a (φ a))
        (a := Z * β ^ (-s)) (c := (s - 1)⁻¹ * (N_ent : ℝ) ^ (1 - s))
        (by positivity) (by positivity)
        (fun a => by
          have hG_nn : 0 ≤ greenKernelSum β a (φ a) :=
            tsum_nonneg (fun _ => TothGreen.kernel_nn (by positivity) _)
          rw [abs_of_nonneg hG_nn]; exact hG_le a (φ a))
        (fun a => by rw [abs_of_nonneg (hGtr_nn a)]; exact (hGtr_le_G a).trans (hG_le a (φ a)))
        (fun a => by
          rw [abs_of_nonneg (sub_nonneg.mpr (hGtr_le_G a))]
          calc greenKernelSum β a (φ a) - greenKernelTrunc β N_ent a (φ a)
              ≤ β ^ (-s) * (s - 1)⁻¹ * (N_ent : ℝ) ^ (1 - s) := green_single_tail hd3 hβ1 a (φ a) N_ent hN1
            _ = ((s - 1)⁻¹ * (N_ent : ℝ) ^ (1 - s)) * (1 * β ^ (-s)) := by ring
            _ ≤ ((s - 1)⁻¹ * (N_ent : ℝ) ^ (1 - s)) * (Z * β ^ (-s)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hZ1 (Real.rpow_nonneg hβpos.le _)) (by positivity))
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have h2m1 : (1 : ℝ) ≤ (2 * (m : ℝ)) ^ (s - 1) :=
        Real.one_le_rpow (by linarith) (by linarith)
      calc (∏ a ∈ A, greenKernelSum β a (φ a)) - (∏ a ∈ A, greenKernelTrunc β N_ent a (φ a))
          ≤ (A.card : ℝ) * ((s - 1)⁻¹ * (N_ent : ℝ) ^ (1 - s)) * (Z * β ^ (-s)) ^ A.card := (le_abs_self _).trans hpe
        _ ≤ (m : ℝ) * ((s - 1)⁻¹ * (N_ent : ℝ) ^ (1 - s)) * (Z ^ m * β ^ (-((A.card : ℝ) * s))) := by
            apply mul_le_mul _ hpow_beta (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hAm) (by positivity)
        _ = ((m : ℝ) * Z ^ m * (s - 1)⁻¹ * 1) * (β ^ (-((A.card : ℝ) * s)) * (N_ent : ℝ) ^ (1 - s)) := by ring
        _ ≤ ((m : ℝ) * Z ^ m * (s - 1)⁻¹ * (2 * (m : ℝ)) ^ (s - 1)) * (β ^ (-((A.card : ℝ) * s)) * (N_ent : ℝ) ^ (1 - s)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2m1 (by positivity)) (by positivity)
        _ = (m : ℝ) * Z ^ m * (s - 1)⁻¹ * (2 * (m : ℝ)) ^ (s - 1) * β ^ (-((A.card : ℝ) * s)) * (N_ent : ℝ) ^ (1 - s) := by ring
    have hstep2 := green_prod_pigeonhole_tail hd3 hm1 hβ1 hZ1 A φ hAne hAm N_ent hNm hG_le hGtr_le_G
    linarith only [hstep1, hstep2]

/-- Product Green kernel truncation error on `lapTuples A N_ent`. -/
theorem prod_green_trunc_err {d : ℕ} (hd3 : 3 ≤ d) (m : ℕ) (hm1 : 1 ≤ m) :
    ∃ C_tr : ℝ, 0 < C_tr ∧
      ∀ {β : ℝ}, 1 ≤ β → ∀ (A : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → (Fin d → ℤ)),
        A.Nonempty → A.card ≤ m →
        ∀ (N_ent : ℕ), m ≤ N_ent →
        let s : ℝ := (d : ℝ) / 2
        let G : (Fin d → ℤ) → (Fin d → ℤ) → ℝ :=
          fun x y => ∑' i : ℕ, TothGreen.kernel (((i : ℝ) + 1) * β) (fun j => y j - x j)
        0 ≤ (∏ a ∈ A, G a (φ a)) -
              ∑ j ∈ lapTuples A N_ent, ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i) ∧
        (∏ a ∈ A, G a (φ a)) -
              ∑ j ∈ lapTuples A N_ent, ∏ a : ↥A, TothGreen.kernel ((j a : ℝ) * β) (fun i => φ a.1 i - a.1 i) ≤
          C_tr * β ^ (-((A.card : ℝ) * s)) * (N_ent : ℝ) ^ (1 - s) := by
  let s : ℝ := (d : ℝ) / 2
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hs_gt1 : 1 < s := by unfold s; linarith
  let Z : ℝ := max 1 (∑' j : ℕ, ((j : ℝ) + 1) ^ (-s))
  have hZ1 : 1 ≤ Z := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  refine ⟨2 * (m : ℝ) * Z ^ m * (s - 1)⁻¹ * (2 * (m : ℝ)) ^ (s - 1), by positivity, ?_⟩
  intro β hβ1 A φ hAne hAm N_ent hNm
  exact prod_green_trunc_err_of_Z hd3 hm1 hβ1 hZ1 (le_max_right _ _) A φ hAne hAm N_ent hNm

/-! ## Section 3: Pointwise Time+Space Shift Bound for `TothGreen.kernel` -/

private lemma radius_triangle {d : ℕ} (z z' : Fin d → ℤ) :
    |TothGreen.radius z' - TothGreen.radius z| ≤ TothGreen.radius (fun i => z' i - z i) := by
  have hsub : ∀ a b : Fin d → ℤ, TothGreen.radius a ≤ TothGreen.radius b + TothGreen.radius (fun i => a i - b i) := by
    intro a b
    have hnn_rhs : 0 ≤ TothGreen.radius b + TothGreen.radius (fun i => a i - b i) := by
      unfold TothGreen.radius; positivity
    apply le_of_sq_le_sq _ hnn_rhs
    rw [TothGreen.r_sq, add_sq, TothGreen.r_sq, TothGreen.r_sq]
    have hdecomp : ∑ i : Fin d, (a i : ℝ) ^ 2 =
        (∑ i : Fin d, (b i : ℝ) ^ 2) + 2 * (∑ i : Fin d, (b i : ℝ) * ((a i - b i : ℤ) : ℝ)) +
        (∑ i : Fin d, ((a i - b i : ℤ) : ℝ) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; push_cast; ring
    have hcs : ∑ i : Fin d, (b i : ℝ) * ((a i - b i : ℤ) : ℝ) ≤
        TothGreen.radius b * TothGreen.radius (fun i => a i - b i) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin d => (b i : ℝ))
        (fun i : Fin d => ((a i - b i : ℤ) : ℝ))
      have hr : (TothGreen.radius b * TothGreen.radius (fun i => a i - b i)) ^ 2 =
          (∑ i : Fin d, (b i : ℝ) ^ 2) * (∑ i : Fin d, ((a i - b i : ℤ) : ℝ) ^ 2) := by
        rw [mul_pow, TothGreen.r_sq, TothGreen.r_sq]
      rw [← hr] at hsq
      exact le_of_sq_le_sq hsq (by unfold TothGreen.radius; positivity)
    linarith only [hdecomp, hcs]
  have h1 := hsub z' z
  have h2 := hsub z z'
  have hsym : TothGreen.radius (fun i => z i - z' i) = TothGreen.radius (fun i => z' i - z i) := by
    unfold TothGreen.radius; congr 1
    apply Finset.sum_congr rfl; intro i _; push_cast; ring
  rw [hsym] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_exp_neg_sq_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-(u ^ 2)) - Real.exp (-(v ^ 2))| ≤ 2 * |u - v| := by
  have hord : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → Real.exp (-(a ^ 2)) - Real.exp (-(b ^ 2)) ≤ 2 * (b - a) := by
    intro a b ha hab
    by_cases h1 : 1 ≤ b - a
    · have hle1 : Real.exp (-(a ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hnn2 : 0 ≤ Real.exp (-(b ^ 2)) := (Real.exp_pos _).le
      linarith
    · push Not at h1
      have hexp_diff : Real.exp (-(a ^ 2)) - Real.exp (-(b ^ 2)) =
          Real.exp (-(a ^ 2)) * (1 - Real.exp (-(b ^ 2 - a ^ 2))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      have h1sub : 1 - Real.exp (-(b ^ 2 - a ^ 2)) ≤ b ^ 2 - a ^ 2 := by
        linarith [Real.add_one_le_exp (-(b ^ 2 - a ^ 2))]
      have hfac : b ^ 2 - a ^ 2 = (b + a) * (b - a) := by ring
      have hba : b + a ≤ 2 * a + 1 := by linarith
      have hexp_a : 2 * a + 1 ≤ 2 * Real.exp (a ^ 2) := by
        have hpoly : 2 * a + 1 ≤ 2 * (a ^ 2 + 1) := by nlinarith [sq_nonneg (a - 1 / 2)]
        have hexp1 : a ^ 2 + 1 ≤ Real.exp (a ^ 2) := Real.add_one_le_exp (a ^ 2)
        linarith
      have hmul_exp : Real.exp (-(a ^ 2)) * (2 * a + 1) ≤ 2 := by
        calc Real.exp (-(a ^ 2)) * (2 * a + 1)
            ≤ Real.exp (-(a ^ 2)) * (2 * Real.exp (a ^ 2)) :=
              mul_le_mul_of_nonneg_left hexp_a (Real.exp_pos _).le
          _ = 2 * (Real.exp (-(a ^ 2)) * Real.exp (a ^ 2)) := by ring
          _ = 2 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      calc Real.exp (-(a ^ 2)) - Real.exp (-(b ^ 2))
          = Real.exp (-(a ^ 2)) * (1 - Real.exp (-(b ^ 2 - a ^ 2))) := hexp_diff
        _ ≤ Real.exp (-(a ^ 2)) * ((b + a) * (b - a)) := by
            rw [← hfac]; exact mul_le_mul_of_nonneg_left h1sub (Real.exp_pos _).le
        _ ≤ Real.exp (-(a ^ 2)) * ((2 * a + 1) * (b - a)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hba (sub_nonneg.mpr hab)) (Real.exp_pos _).le
        _ = (Real.exp (-(a ^ 2)) * (2 * a + 1)) * (b - a) := by ring
        _ ≤ 2 * (b - a) := mul_le_mul_of_nonneg_right hmul_exp (sub_nonneg.mpr hab)
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))),
        abs_of_nonpos (sub_nonpos.mpr huv)]
    linarith [hord hu huv]
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith))),
        abs_of_nonneg (sub_nonneg.mpr hvu)]
    linarith [hord hv hvu]

private lemma gaussian_pref_diff_le {s t' t : ℝ} (hs : 0 < s) (ht'pos : 0 < t')
    (ht't : t' ≤ t) (ht2 : t ≤ 2 * t') :
    |(4 * Real.pi * t') ^ (-s) - (4 * Real.pi * t) ^ (-s)| ≤
      s * (2 : ℝ) ^ (s + 1) * t ^ (-s) * ((t - t') / t) := by
  have htpos : 0 < t := lt_of_lt_of_le ht'pos ht't
  have hpi : 1 ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
  have hpref_le : (4 * Real.pi * t) ^ (-s) ≤ t ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos htpos (le_mul_of_one_le_left htpos.le hpi) (by linarith)
  have hge : (4 * Real.pi * t) ^ (-s) ≤ (4 * Real.pi * t') ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_gt_three]) (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  have hratio : (4 * Real.pi * t') ^ (-s) = (4 * Real.pi * t) ^ (-s) * (t / t') ^ s := by
    rw [Real.div_rpow htpos.le ht'pos.le,
        Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) ht'pos.le,
        Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) htpos.le,
        Real.rpow_neg htpos.le, Real.rpow_neg ht'pos.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos htpos s), ne_of_gt (Real.rpow_pos_of_pos ht'pos s)]
  rw [hratio, show (4 * Real.pi * t) ^ (-s) * (t / t') ^ s - (4 * Real.pi * t) ^ (-s) =
      (4 * Real.pi * t) ^ (-s) * ((t / t') ^ s - 1) by ring]
  have hx1 : 1 ≤ t / t' := (one_le_div ht'pos).mpr ht't
  have hx2 : t / t' ≤ 2 := (div_le_iff₀ ht'pos).mpr (by linarith)
  have hlog_nn : 0 ≤ Real.log (t / t') := Real.log_nonneg hx1
  have hlog_le : Real.log (t / t') ≤ t / t' - 1 := Real.log_le_sub_one_of_pos (div_pos htpos ht'pos)
  have hrpow_exp : (t / t') ^ s = Real.exp (s * Real.log (t / t')) := by
    rw [Real.rpow_def_of_pos (div_pos htpos ht'pos), mul_comm]
  have hpow2 : (t / t') ^ s ≤ (2 : ℝ) ^ s := Real.rpow_le_rpow (by positivity) hx2 hs.le
  have hxs_sub : (t / t') ^ s - 1 ≤ s * (2 : ℝ) ^ (s + 1) * ((t - t') / t) := by
    have h1 : (t / t') ^ s - 1 = (t / t') ^ s * (1 - Real.exp (-(s * Real.log (t / t')))) := by
      rw [hrpow_exp, mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : 1 - Real.exp (-(s * Real.log (t / t'))) ≤ s * Real.log (t / t') := by
      linarith [Real.add_one_le_exp (-(s * Real.log (t / t')))]
    have h3 : t / t' - 1 = (t - t') / t' := by field_simp [ht'pos.ne']
    have h4 : (t - t') / t' ≤ 2 * ((t - t') / t) := by
      rw [div_le_iff₀ ht'pos]
      have : 2 * ((t - t') / t) * t' = (t - t') * (2 * t' / t) := by ring
      rw [this]
      exact le_mul_of_one_le_right (sub_nonneg.mpr ht't) ((one_le_div htpos).mpr ht2)
    calc (t / t') ^ s - 1
        = (t / t') ^ s * (1 - Real.exp (-(s * Real.log (t / t')))) := h1
      _ ≤ (2 : ℝ) ^ s * (s * (2 * ((t - t') / t))) := by
          apply mul_le_mul hpow2 _ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) (by positivity)
          exact h2.trans ((mul_le_mul_of_nonneg_left hlog_le hs.le).trans
            (by rw [h3]; exact mul_le_mul_of_nonneg_left h4 hs.le))
      _ = s * ((2 : ℝ) ^ s * (2 : ℝ) ^ (1 : ℝ)) * ((t - t') / t) := by rw [Real.rpow_one]; ring
      _ = s * (2 : ℝ) ^ (s + 1) * ((t - t') / t) := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  calc (4 * Real.pi * t) ^ (-s) * ((t / t') ^ s - 1)
      ≤ t ^ (-s) * (s * (2 : ℝ) ^ (s + 1) * ((t - t') / t)) :=
        mul_le_mul hpref_le hxs_sub (sub_nonneg.mpr (Real.one_le_rpow hx1 hs.le)) (Real.rpow_nonneg htpos.le _)
    _ = s * (2 : ℝ) ^ (s + 1) * t ^ (-s) * ((t - t') / t) := by ring

private lemma gaussian_time_exp_diff_le {r' t' t : ℝ} (ht'pos : 0 < t')
    (ht't : t' ≤ t) (ht2 : t ≤ 2 * t') :
    |Real.exp (-(r' ^ 2) / (4 * t')) - Real.exp (-(r' ^ 2) / (4 * t))| ≤ 2 * ((t - t') / t) := by
  have htpos : 0 < t := lt_of_lt_of_le ht'pos ht't
  let a : ℝ := r' ^ 2 / (4 * t)
  let b : ℝ := r' ^ 2 / (4 * t')
  have hab : a ≤ b := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hrew1 : -(r' ^ 2) / (4 * t') = -b := by dsimp only [b]; ring
  have hrew2 : -(r' ^ 2) / (4 * t) = -a := by dsimp only [a]; ring
  rw [hrew1, hrew2, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg hab)))]
  have hdiff : -(Real.exp (-b) - Real.exp (-a)) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    have heq : -a + -(b - a) = -b := by ring
    rw [heq]; ring
  have h1sub : 1 - Real.exp (-(b - a)) ≤ b - a := by linarith [Real.add_one_le_exp (-(b - a))]
  have hba_eq : b - a = a * ((t - t') / t') := by
    dsimp only [a, b]; field_simp [htpos.ne', ht'pos.ne']
  have ha_exp : Real.exp (-a) * a ≤ 1 := by
    have h1 : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    calc Real.exp (-a) * a ≤ Real.exp (-a) * Real.exp a := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hrat : (t - t') / t' ≤ 2 * ((t - t') / t) := by
    rw [div_le_iff₀ ht'pos]
    have : 2 * ((t - t') / t) * t' = (t - t') * (2 * t' / t) := by ring
    rw [this]
    exact le_mul_of_one_le_right (sub_nonneg.mpr ht't) ((one_le_div htpos).mpr ht2)
  calc -(Real.exp (-b) - Real.exp (-a))
      = Real.exp (-a) * (1 - Real.exp (-(b - a))) := hdiff
    _ ≤ Real.exp (-a) * (b - a) := mul_le_mul_of_nonneg_left h1sub (Real.exp_pos _).le
    _ = (Real.exp (-a) * a) * ((t - t') / t') := by rw [hba_eq]; ring
    _ ≤ 1 * (2 * ((t - t') / t)) :=
        mul_le_mul ha_exp hrat (div_nonneg (sub_nonneg.mpr ht't) ht'pos.le) zero_le_one
    _ = 2 * ((t - t') / t) := one_mul _

/-- Pointwise time+space shift bound for `TothGreen.kernel` derived directly from `TothGreen.approx`. -/
theorem kernel_shift_bound {d : ℕ} (hd : 0 < d) {t' t : ℝ} (ht'1 : 1 ≤ t') (ht't : t' ≤ t) (ht2 : t ≤ 2 * t')
    (z z' : Fin d → ℤ) :
    let s : ℝ := (d : ℝ) / 2
    |TothGreen.kernel t' z' - TothGreen.kernel t z| ≤
      (2 : ℝ) ^ (s + 2) * (11 * (d : ℝ) + s + 2) * t ^ (-s) *
        (t⁻¹ + (t - t') / t + TothGreen.radius (fun i => z' i - z i) / Real.sqrt t) := by
  intro s
  have ht'pos : 0 < t' := by linarith
  have ht1 : 1 ≤ t := ht'1.trans ht't
  have htpos : 0 < t := by linarith
  have hs_pos : 0 < s := by unfold s; positivity
  have hpi : 1 ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
  have hpref_le : (4 * Real.pi * t) ^ (-s) ≤ t ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos htpos (le_mul_of_one_le_left htpos.le hpi) (by linarith)
  have hap' := TothGreen.approx ht'1 z'
  have hap := TothGreen.approx ht1 z
  rw [show -(d : ℝ) / 2 = -s by unfold s; ring] at hap' hap
  have hpow_t' : (t') ^ (-s - 1) ≤ (2 : ℝ) ^ (s + 1) * t ^ (-s) * t⁻¹ := by
    have h1 : (t / 2) ≤ t' := by linarith
    have h2 := Real.rpow_le_rpow_of_nonpos (show 0 < t / 2 by positivity) h1 (by linarith : -s - 1 ≤ 0)
    rw [Real.div_rpow htpos.le (by norm_num : (0 : ℝ) ≤ 2)] at h2
    have hinv : ((2 : ℝ) ^ (-s - 1))⁻¹ = (2 : ℝ) ^ (s + 1) := by
      rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    rw [div_eq_mul_inv, hinv, mul_comm, Real.rpow_sub htpos, Real.rpow_one, div_eq_mul_inv] at h2
    linarith only [h2]
  have hpow_t : t ^ (-s - 1) = t ^ (-s) * t⁻¹ := by
    rw [Real.rpow_sub htpos, Real.rpow_one, div_eq_mul_inv]
  let r' : ℝ := TothGreen.radius z'
  let r : ℝ := TothGreen.radius z
  have hexp_space : |Real.exp (-(r' ^ 2) / (4 * t)) - Real.exp (-(r ^ 2) / (4 * t))| ≤
      TothGreen.radius (fun i => z' i - z i) / Real.sqrt t := by
    let u : ℝ := r' / (2 * Real.sqrt t)
    let v : ℝ := r / (2 * Real.sqrt t)
    have hu_sq : -(u ^ 2) = -(r' ^ 2) / (4 * t) := by
      dsimp only [u]; rw [div_pow, mul_pow, Real.sq_sqrt htpos.le]; ring
    have hv_sq : -(v ^ 2) = -(r ^ 2) / (4 * t) := by
      dsimp only [v]; rw [div_pow, mul_pow, Real.sq_sqrt htpos.le]; ring
    rw [← hu_sq, ← hv_sq]
    calc |Real.exp (-(u ^ 2)) - Real.exp (-(v ^ 2))|
        ≤ 2 * |u - v| := abs_exp_neg_sq_sub_le (by dsimp only [u, r']; unfold TothGreen.radius; positivity)
          (by dsimp only [v, r]; unfold TothGreen.radius; positivity)
      _ = |r' - r| / Real.sqrt t := by
          dsimp only [u, v]
          rw [← sub_div, abs_div, abs_of_pos (show 0 < 2 * Real.sqrt t by positivity)]
          ring
      _ ≤ TothGreen.radius (fun i => z' i - z i) / Real.sqrt t :=
          div_le_div_of_nonneg_right (radius_triangle z z') (Real.sqrt_nonneg _)
  let G' : ℝ := (4 * Real.pi * t') ^ (-s) * Real.exp (-(r' ^ 2) / (4 * t'))
  let G1 : ℝ := (4 * Real.pi * t) ^ (-s) * Real.exp (-(r' ^ 2) / (4 * t'))
  let G2 : ℝ := (4 * Real.pi * t) ^ (-s) * Real.exp (-(r' ^ 2) / (4 * t))
  let G0 : ℝ := (4 * Real.pi * t) ^ (-s) * Real.exp (-(r ^ 2) / (4 * t))
  have htri : |TothGreen.kernel t' z' - TothGreen.kernel t z| ≤
      |TothGreen.kernel t' z' - G'| + |G' - G1| + |G1 - G2| + |G2 - G0| + |G0 - TothGreen.kernel t z| := by
    have h1 := abs_sub_le (TothGreen.kernel t' z') G' (TothGreen.kernel t z)
    have h2 := abs_sub_le G' G1 (TothGreen.kernel t z)
    have h3 := abs_sub_le G1 G2 (TothGreen.kernel t z)
    have h4 := abs_sub_le G2 G0 (TothGreen.kernel t z)
    linarith only [h1, h2, h3, h4]
  have hG1 : |G' - G1| ≤ s * (2 : ℝ) ^ (s + 1) * t ^ (-s) * ((t - t') / t) := by
    dsimp only [G', G1]
    rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |(4 * Real.pi * t') ^ (-s) - (4 * Real.pi * t) ^ (-s)| * Real.exp (-(r' ^ 2) / (4 * t'))
        ≤ |(4 * Real.pi * t') ^ (-s) - (4 * Real.pi * t) ^ (-s)| * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))) (abs_nonneg _)
      _ = |(4 * Real.pi * t') ^ (-s) - (4 * Real.pi * t) ^ (-s)| := mul_one _
      _ ≤ s * (2 : ℝ) ^ (s + 1) * t ^ (-s) * ((t - t') / t) := gaussian_pref_diff_le hs_pos ht'pos ht't ht2
  have hG2 : |G1 - G2| ≤ 2 * t ^ (-s) * ((t - t') / t) := by
    dsimp only [G1, G2]
    rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
    calc (4 * Real.pi * t) ^ (-s) * |Real.exp (-(r' ^ 2) / (4 * t')) - Real.exp (-(r' ^ 2) / (4 * t))|
        ≤ t ^ (-s) * (2 * ((t - t') / t)) :=
          mul_le_mul hpref_le (gaussian_time_exp_diff_le ht'pos ht't ht2) (abs_nonneg _) (Real.rpow_nonneg htpos.le _)
      _ = 2 * t ^ (-s) * ((t - t') / t) := by ring
  have hG3 : |G2 - G0| ≤ t ^ (-s) * (TothGreen.radius (fun i => z' i - z i) / Real.sqrt t) := by
    dsimp only [G2, G0]
    rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
    exact mul_le_mul hpref_le hexp_space (abs_nonneg _) (Real.rpow_nonneg htpos.le _)
  have hA1 : |TothGreen.kernel t' z' - G'| ≤ 11 * (d : ℝ) * (2 : ℝ) ^ (s + 1) * t ^ (-s) * t⁻¹ := by
    have h1 := hap'.trans (mul_le_mul_of_nonneg_left hpow_t' (by positivity))
    dsimp only [G', r']; linarith only [h1]
  have hA2 : |G0 - TothGreen.kernel t z| ≤ 11 * (d : ℝ) * t ^ (-s) * t⁻¹ := by
    dsimp only [G0, r]; rw [abs_sub_comm]
    rw [hpow_t] at hap; linarith only [hap]
  have h2sp1_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (s + 1) := Real.one_le_rpow (by norm_num) (by linarith)
  have h2sp2_eq : (2 : ℝ) ^ (s + 2) = 2 * (2 : ℝ) ^ (s + 1) := by
    rw [show s + 2 = (s + 1) + 1 by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm]
  let Csh : ℝ := (2 : ℝ) ^ (s + 2) * (11 * (d : ℝ) + s + 2)
  have hc1 : 11 * (d : ℝ) * (2 : ℝ) ^ (s + 1) + 11 * (d : ℝ) ≤ Csh := by
    dsimp only [Csh]; rw [h2sp2_eq]; nlinarith [h2sp1_ge1, hs_pos]
  have hc2 : s * (2 : ℝ) ^ (s + 1) + 2 ≤ Csh := by
    dsimp only [Csh]; rw [h2sp2_eq]; nlinarith [h2sp1_ge1, hs_pos]
  have hc3 : (1 : ℝ) ≤ Csh := by
    dsimp only [Csh]; rw [h2sp2_eq]; nlinarith [h2sp1_ge1, hs_pos]
  have h1 := mul_le_mul_of_nonneg_right hc1 (show 0 ≤ t ^ (-s) * t⁻¹ by positivity)
  have h2 := mul_le_mul_of_nonneg_right hc2 (show 0 ≤ t ^ (-s) * ((t - t') / t) by exact mul_nonneg (Real.rpow_nonneg htpos.le _) (div_nonneg (sub_nonneg.mpr ht't) htpos.le))
  have h3 := mul_le_mul_of_nonneg_right hc3 (show 0 ≤ t ^ (-s) * (TothGreen.radius (fun i => z' i - z i) / Real.sqrt t) by unfold TothGreen.radius; positivity)
  have hcomb : |TothGreen.kernel t' z' - TothGreen.kernel t z| ≤
      Csh * (t ^ (-s) * t⁻¹) + Csh * (t ^ (-s) * ((t - t') / t)) +
      Csh * (t ^ (-s) * (TothGreen.radius (fun i => z' i - z i) / Real.sqrt t)) := by
    linarith only [htri, hA1, hA2, hG1, hG2, hG3, h1, h2, h3]
  have hfac : Csh * (t ^ (-s) * t⁻¹) + Csh * (t ^ (-s) * ((t - t') / t)) +
      Csh * (t ^ (-s) * (TothGreen.radius (fun i => z' i - z i) / Real.sqrt t)) =
      Csh * t ^ (-s) * (t⁻¹ + (t - t') / t + TothGreen.radius (fun i => z' i - z i) / Real.sqrt t) := by ring
  rw [hfac] at hcomb
  exact hcomb

end
end TothJBE
