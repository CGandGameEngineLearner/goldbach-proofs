import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Basic
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Tail

noncomputable section
namespace BH04
open Finset Filter Topology Complex
open scoped Classical

private lemma log_one_sub_bounds' {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) :
    -x - 2 * x ^ 2 ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ -x := by
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
    have hpos : 0 < 1 - x := by linarith
    have hrat : -x - 2 * x ^ 2 ≤ 1 - (1 - x)⁻¹ := by
      rw [show 1 - (1 - x)⁻¹ = -x / (1 - x) by field_simp; ring]
      rw [le_div_iff₀ hpos]
      nlinarith
    linarith
  · linarith [Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith)]

private lemma one_sub_exp_neg_le {y : ℝ} (h0 : 0 < y) :
    y - y ^ 2 / 2 ≤ 1 - Real.exp (-y) ∧ 1 - Real.exp (-y) ≤ y := by
  constructor
  · have hmono : ∀ t ∈ Set.Icc (0 : ℝ) y,
        HasDerivAt (fun u => 1 - u + u ^ 2 / 2 - Real.exp (-u)) (-1 + t + Real.exp (-t)) t := by
      intro t _
      have h1' : HasDerivAt (fun u : ℝ => 1 - u + u ^ 2 / 2) (-1 + t) t := by
        have ha : HasDerivAt (fun u : ℝ => (1 : ℝ) - u) (0 - 1) t :=
          (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        have hb : HasDerivAt (fun u : ℝ => u ^ 2 / 2) (2 * t / 2) t := by
          simpa using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        exact (ha.add hb).congr_deriv (by ring)
      have h2' : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t :=
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
      exact (h1'.sub h2').congr_deriv (by ring)
    have hmn := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) y) (by fun_prop)
      (fun t ht => (hmono t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hmono t (interior_subset ht)).deriv]
        linarith [Real.add_one_le_exp (-t)])
    have hle := hmn (Set.left_mem_Icc.mpr h0.le) (Set.right_mem_Icc.mpr h0.le) h0.le
    simp at hle; linarith
  · linarith [Real.add_one_le_exp (-y)]

lemma geo_sum_le_exp {m : ℕ} {σ : ℝ} (hm : 4 ≤ m) (hσ : 1 / 100 ≤ σ)
    (hsmall : (m : ℝ) ^ (-σ) ≤ 1 / 2) :
    ∑' k : ℕ, ((m ^ k : ℕ) : ℝ) ^ (-σ) ≤ Real.exp (2 * (m : ℝ) ^ (-σ)) := by
  have hm0 : (0 : ℝ) < m := by positivity
  let r : ℝ := (m : ℝ) ^ (-σ)
  have hr0 : 0 ≤ r := Real.rpow_nonneg hm0.le _
  have hrlt : r < 1 := by linarith
  have heq : ∀ k : ℕ, ((m ^ k : ℕ) : ℝ) ^ (-σ) = r ^ k := by
    intro k; unfold r; push_cast
    rw [← Real.rpow_natCast (m : ℝ) k, ← Real.rpow_mul hm0.le,
        ← Real.rpow_natCast ((m : ℝ) ^ (-σ)) k, ← Real.rpow_mul hm0.le]
    congr 1; ring
  simp_rw [heq, tsum_geometric_of_lt_one hr0 hrlt]
  have h1 : (1 - r)⁻¹ ≤ 1 + 2 * r := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  exact h1.trans (by linarith [Real.add_one_le_exp (2 * r)])

def tailProd (m : ℕ → ℕ) (K : ℕ) : ArithmeticFunction ℝ :=
  ∏ j ∈ Finset.range K, geoAF (m j)

lemma tailProd_nonneg (m : ℕ → ℕ) (K n : ℕ) : 0 ≤ tailProd m K n := by
  induction K generalizing n with
  | zero =>
    change 0 ≤ (1 : ArithmeticFunction ℝ) n
    rw [ArithmeticFunction.one_apply]; split_ifs <;> norm_num
  | succ K ih =>
    rw [tailProd, Finset.prod_range_succ, ArithmeticFunction.mul_apply]
    refine Finset.sum_nonneg fun x _ => mul_nonneg (ih x.1) ?_
    rw [geoAF_apply]; split_ifs <;> norm_num

lemma tailProd_one {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) (K : ℕ) : tailProd m K 1 = 1 := by
  induction K with
  | zero => simp [tailProd]
  | succ K ih =>
    rw [tailProd, Finset.prod_range_succ, ArithmeticFunction.mul_apply]
    have : (1 : ℕ).divisorsAntidiagonal = {(1, 1)} := by decide
    rw [this, Finset.sum_singleton, show (∏ x ∈ range K, geoAF (m x)) = tailProd m K from rfl, ih, geoAF_apply]
    simp

lemma tailProd_eq_succ_of_lt {m : ℕ → ℕ} {K n : ℕ} (hn : n < m K) :
    tailProd m (K + 1) n = tailProd m K n := by
  rw [tailProd, Finset.prod_range_succ, ArithmeticFunction.mul_apply]
  by_cases hn0 : n = 0
  · subst hn0; simp
  have h1 : ∀ x ∈ n.divisorsAntidiagonal,
      tailProd m K x.1 * geoAF (m K) x.2 = if x.2 = 1 then tailProd m K x.1 else 0 := by
    intro x hx
    rw [geoAF_apply]
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have hx2_le : x.2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ⟨x.1, by rw [← hx.1, mul_comm]⟩
    have hx2_ne : x.2 ≠ 0 := fun h0 => hn0 (by rw [← hx.1, h0, mul_zero])
    by_cases h2 : x.2 = 1
    · simp [h2]
    · have hnpow : ¬∃ k : ℕ, m K ^ k = x.2 := by
        rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk; exact h2 hk.symm
        | succ k =>
          have hdvd : m K ∣ x.2 := ⟨m K ^ k, by rw [← hk, pow_succ, mul_comm]⟩
          have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hx2_ne) hdvd
          omega
      simp [hx2_ne, h2, hnpow]
  change ∑ x ∈ n.divisorsAntidiagonal, tailProd m K x.1 * geoAF (m K) x.2 = tailProd m K n
  rw [Finset.sum_congr rfl h1, Finset.sum_ite]
  have hcard : n.divisorsAntidiagonal.filter (fun x => x.2 = 1) = {(n, 1)} := by
    ext ⟨a, b⟩
    simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hab, _⟩, rfl⟩; exact ⟨by simpa using hab, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨⟨by simp, hn0⟩, rfl⟩
  simp [hcard]

lemma tailProd_stable {m : ℕ → ℕ} (hmono : ∀ j, m j < m (j + 1))
    {K1 K2 n : ℕ} (h1 : K1 ≤ K2) (hn : n < m K1) :
    tailProd m K2 n = tailProd m K1 n := by
  have hm_mono : Monotone m := monotone_nat_of_le_succ fun j => (hmono j).le
  induction K2, h1 using Nat.le_induction with
  | base => rfl
  | succ K hle ih =>
    have hnK : n < m K := lt_of_lt_of_le hn (hm_mono hle)
    rw [tailProd_eq_succ_of_lt hnK, ih]

def hTail (m : ℕ → ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => tailProd m n n, by simp [tailProd]⟩

lemma hTail_eq_tailProd {m : ℕ → ℕ} (hmono : ∀ j, m j < m (j + 1)) (hm0 : 1 ≤ m 0)
    {K n : ℕ} (hn : n < m K) : hTail m n = tailProd m K n := by
  change tailProd m n n = tailProd m K n
  have hge : ∀ j : ℕ, j < m j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih => have := hmono j; omega
  by_cases hle : n ≤ K
  · exact (tailProd_stable hmono hle (hge n)).symm
  · push Not at hle
    exact tailProd_stable hmono hle.le hn

lemma hTail_nonneg (m : ℕ → ℕ) (n : ℕ) : 0 ≤ hTail m n := tailProd_nonneg m n n

lemma hTail_one {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) : hTail m 1 = 1 := tailProd_one hm 1

lemma hTail_eq_one_or_zero_of_lt {m : ℕ → ℕ} (hmono : ∀ j, m j < m (j + 1))
    (hm0 : 2 ≤ m 0) {n : ℕ} (hn : n < m 0) :
    hTail m n = if n = 1 then 1 else 0 := by
  rw [hTail_eq_tailProd hmono (by omega) hn]
  change (1 : ArithmeticFunction ℝ) n = _
  exact ArithmeticFunction.one_apply

lemma tailProd_weighted_sum_le {m : ℕ → ℕ} {σ : ℝ} (hσ : 0 < σ)
    (hm : ∀ j, 2 ≤ m j) (K M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, tailProd m K n / (n : ℝ) ^ σ ≤
      ∏ j ∈ Finset.range K, (1 - (m j : ℝ) ^ (-σ))⁻¹ := by
  have hmul : ∀ (f g : ArithmeticFunction ℝ), (∀ n, 0 ≤ f n) → (∀ n, 0 ≤ g n) →
      ∑ n ∈ Finset.Icc 1 M, (f * g) n / (n : ℝ) ^ σ ≤
      (∑ a ∈ Finset.Icc 1 M, f a / (a : ℝ) ^ σ) *
      (∑ b ∈ Finset.Icc 1 M, g b / (b : ℝ) ^ σ) := by
    intro f g hf hg
    have hL : ∑ n ∈ Finset.Icc 1 M, (f * g) n / (n : ℝ) ^ σ =
        ∑ n ∈ Finset.Icc 1 M, ∑ p ∈ n.divisorsAntidiagonal,
          (f p.1 / (p.1 : ℝ) ^ σ) * (g p.2 / (p.2 : ℝ) ^ σ) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [ArithmeticFunction.mul_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Nat.mem_divisorsAntidiagonal] at hp
      rw [← hp.1, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      ring
    rw [hL]
    calc ∑ n ∈ Finset.Icc 1 M, ∑ p ∈ n.divisorsAntidiagonal,
            (f p.1 / (p.1 : ℝ) ^ σ) * (g p.2 / (p.2 : ℝ) ^ σ)
        = ∑ x ∈ (Finset.Icc 1 M).sigma Nat.divisorsAntidiagonal,
            (f x.2.1 / (x.2.1 : ℝ) ^ σ) * (g x.2.2 / (x.2.2 : ℝ) ^ σ) := Finset.sum_sigma' _ _ _
      _ ≤ ∑ y ∈ (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M),
            (f y.1 / (y.1 : ℝ) ^ σ) * (g y.2 / (y.2 : ℝ) ^ σ) := by
          have heq_img : ∑ x ∈ (Finset.Icc 1 M).sigma Nat.divisorsAntidiagonal,
              (f x.2.1 / (x.2.1 : ℝ) ^ σ) * (g x.2.2 / (x.2.2 : ℝ) ^ σ) =
              ∑ y ∈ ((Finset.Icc 1 M).sigma Nat.divisorsAntidiagonal).image (fun x => x.2),
                (f y.1 / (y.1 : ℝ) ^ σ) * (g y.2 / (y.2 : ℝ) ^ σ) := by
            rw [Finset.sum_image]
            intro ⟨n1, a1, b1⟩ h1 ⟨n2, a2, b2⟩ h2 heq
            have hp1 : a1 * b1 = n1 := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp h1).2).1
            have hp2 : a2 * b2 = n2 := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp h2).2).1
            have ha : a1 = a2 := congrArg Prod.fst heq
            have hb : b1 = b2 := congrArg Prod.snd heq
            subst ha; subst hb
            have hn : n1 = n2 := by rw [← hp1, ← hp2]
            subst hn; rfl
          rw [heq_img]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ =>
            mul_nonneg (div_nonneg (hf _) (by positivity)) (div_nonneg (hg _) (by positivity)))
          intro ⟨a, b⟩ hy
          rcases Finset.mem_image.mp hy with ⟨⟨n, p1, p2⟩, hx, heq⟩
          have ha : p1 = a := congrArg Prod.fst heq
          have hb : p2 = b := congrArg Prod.snd heq
          subst ha; subst hb
          have ⟨hn, hd⟩ := Finset.mem_sigma.mp hx
          have ⟨_, hn2⟩ := Finset.mem_Icc.mp hn
          have ⟨hp, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hd
          have ha0 : 0 < p1 := Nat.pos_of_ne_zero (fun h0 => hne (by rw [← hp, h0, zero_mul]))
          have hb0 : 0 < p2 := Nat.pos_of_ne_zero (fun h0 => hne (by rw [← hp, h0, mul_zero]))
          exact Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨ha0, le_trans (Nat.le_mul_of_pos_right p1 hb0) (hp.symm ▸ hn2)⟩,
             Finset.mem_Icc.mpr ⟨hb0, le_trans (Nat.le_mul_of_pos_left p2 ha0) (hp.symm ▸ hn2)⟩⟩
      _ = (∑ a ∈ Finset.Icc 1 M, f a / (a : ℝ) ^ σ) *
          (∑ b ∈ Finset.Icc 1 M, g b / (b : ℝ) ^ σ) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by
            simpa using (Finset.mul_sum (Finset.Icc 1 M) (fun b => g b / (b : ℝ) ^ σ) (f a / (a : ℝ) ^ σ)).symm
  induction K with
  | zero =>
    simp only [tailProd, Finset.prod_range_zero]
    by_cases hM : 1 ≤ M
    · rw [Finset.sum_eq_single 1]
      · simp
      · intro n _ hne; simp [ArithmeticFunction.one_apply, hne]
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩) h
    · have : Finset.Icc 1 M = ∅ := Finset.Icc_eq_empty (by omega)
      simp [this]
  | succ K ih =>
    rw [tailProd, Finset.prod_range_succ, Finset.prod_range_succ]
    refine (hmul _ _ (tailProd_nonneg m K) (fun n => by rw [geoAF_apply]; split_ifs <;> norm_num)).trans ?_
    refine mul_le_mul ih ?_ (Finset.sum_nonneg fun n _ => by
      rw [geoAF_apply]; split_ifs <;> positivity) (Finset.prod_nonneg fun j _ => ?_)
    · have hr0 : 0 ≤ (m K : ℝ) ^ (-σ) := by positivity
      have hr1 : (m K : ℝ) ^ (-σ) < 1 := by
        have hm1 : (1 : ℝ) < m K := by exact_mod_cast (by have := hm K; omega : 1 < m K)
        exact Real.rpow_lt_one_of_one_lt_of_neg hm1 (by linarith)
      have hsub : ∑ b ∈ Finset.Icc 1 M, geoAF (m K) b / (b : ℝ) ^ σ ≤
          ∑ k ∈ Finset.range (M + 1), ((m K : ℝ) ^ (-σ)) ^ k := by
        have hfilt : ∑ b ∈ Finset.Icc 1 M, geoAF (m K) b / (b : ℝ) ^ σ =
            ∑ b ∈ (Finset.Icc 1 M).filter (fun b => ∃ k, m K ^ k = b), (b : ℝ) ^ (-σ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun b hb => ?_
          have hb1 : b ≠ 0 := by have := (Finset.mem_Icc.mp hb).1; omega
          rw [geoAF_apply]; simp only [hb1, ne_eq, not_false_eq_true, true_and]
          split_ifs
          · rw [one_div, Real.rpow_neg (Nat.cast_nonneg _)]
          · simp
        rw [hfilt]
        have hinj : ∀ k1 k2 : ℕ, m K ^ k1 = m K ^ k2 → k1 = k2 :=
          fun _ _ h => Nat.pow_right_injective (by have := hm K; omega : 1 < m K) h
        refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
          (s := ((Finset.Icc 1 M).filter (fun b => ∃ k, m K ^ k = b)).image
            (fun b => if h : ∃ k, m K ^ k = b then Classical.choose h else 0))
          (t := Finset.range (M + 1)) ?_ (fun _ _ _ => by positivity))
        · rw [Finset.sum_image]
          · refine Finset.sum_le_sum fun b hb => ?_
            have hex : ∃ k, m K ^ k = b := (Finset.mem_filter.mp hb).2
            rw [dite_eq_left hex]
            have hspec : m K ^ Classical.choose hex = b := Classical.choose_spec hex
            have hb_cast : (b : ℝ) = ((m K : ℝ) ^ (Classical.choose hex : ℕ)) := by
              have h1 : ((m K ^ Classical.choose hex : ℕ) : ℝ) = (b : ℝ) := congrArg Nat.cast hspec
              push_cast at h1; exact h1.symm
            rw [hb_cast, ← Real.rpow_natCast (m K : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _),
                ← Real.rpow_natCast ((m K : ℝ) ^ (-σ)), ← Real.rpow_mul (Nat.cast_nonneg _)]
            ring_nf; exact le_rfl
          · intro b1 hb1 b2 hb2 heq
            have h1 := (Finset.mem_filter.mp hb1).2
            have h2 := (Finset.mem_filter.mp hb2).2
            dsimp only at heq
            rw [dite_eq_left h1, dite_eq_left h2] at heq
            rw [← Classical.choose_spec h1, ← Classical.choose_spec h2, heq]
        · intro k hk
          rcases Finset.mem_image.mp hk with ⟨b, hb, rfl⟩
          have hex := (Finset.mem_filter.mp hb).2
          rw [dite_eq_left hex, Finset.mem_range]
          have hle : m K ^ Classical.choose hex ≤ M :=
            (Classical.choose_spec hex).symm ▸ (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
          have h2 : 2 ^ Classical.choose hex ≤ m K ^ Classical.choose hex :=
            Nat.pow_le_pow_left (hm K) _
          have hlt := Nat.lt_two_pow_self (n := Classical.choose hex)
          omega
      refine hsub.trans ?_
      rw [geom_sum_eq hr1.ne]
      have hnum : ((m K : ℝ) ^ (-σ)) ^ (M + 1) ≤ 1 := pow_le_one₀ hr0 hr1.le
      rw [show (((m K : ℝ) ^ (-σ)) ^ (M + 1) - 1) / ((m K : ℝ) ^ (-σ) - 1) =
          (1 - ((m K : ℝ) ^ (-σ)) ^ (M + 1)) / (1 - (m K : ℝ) ^ (-σ)) by
            have hne1 : (m K : ℝ) ^ (-σ) - 1 ≠ 0 := by linarith
            have hne2 : 1 - (m K : ℝ) ^ (-σ) ≠ 0 := by linarith
            field_simp; ring]
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 (M + 1)]) (by linarith)
    · have hm1 : (1 : ℝ) < m j := by exact_mod_cast (by have := hm j; omega : 1 < m j)
      have : (m j : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hm1 (by linarith)
      exact inv_nonneg.mpr (by linarith)

set_option maxHeartbeats 600000 in
lemma exists_tail_seq {k N : ℕ} {avoid : ℕ → Prop} {δ0 : ℝ}
    (hN : 100000000 * (k + 1) ^ 8 ≤ N)
    (havoid : ∀ L : ℕ, 2 * k + 2 ≤ L → ((Finset.Icc L (L + 2 * k + 1)).filter avoid).card ≤ k)
    (hδ0_neg : δ0 < 0) (hδ0_lb : -(N : ℝ) ^ (-(3:ℝ)/4) ≤ δ0) :
    ∃ m : ℕ → ℕ,
      (∀ j, Even (m j) ∧ 4 ≤ m j ∧ ¬avoid (m j)) ∧
      ((N : ℝ) ^ ((3:ℝ)/4) ≤ (m 0 : ℝ)) ∧
      (∀ j, 2 * m j ≤ m (j + 1)) ∧
      HasSum (fun j => -Real.log (1 - 1 / (m j : ℝ))) (-δ0) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by
    have : 0 < (k + 1) ^ 8 := by positivity
    omega : 0 < N)
  have hN34_ge : (1000 * (k + 1) ^ 2 : ℝ) ≤ (N : ℝ) ^ ((3:ℝ)/4) := by
    have h4 : (1000 * (k + 1) ^ 2 : ℝ) ^ (4 : ℕ) ≤ (N : ℝ) ^ (3 : ℕ) := by
      have hN' : (100000000 * (k + 1) ^ 8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hN_ge : (100000000 : ℝ) ≤ (N : ℝ) := by
        have : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 8 := one_le_pow₀ hk1
        nlinarith
      calc (1000 * (k + 1) ^ 2 : ℝ) ^ (4 : ℕ)
          = (1000000000000 : ℝ) * (k + 1 : ℝ) ^ 8 := by ring
        _ = (10000 : ℝ) * (100000000 * (k + 1 : ℝ) ^ 8) := by ring
        _ ≤ (10000 : ℝ) * (N : ℝ) := by linarith
        _ ≤ (N : ℝ) ^ (3 : ℕ) := by
          have hN2 : (10000 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
          have := mul_le_mul_of_nonneg_right hN2 hNpos.le
          linarith [show (N : ℝ) ^ 2 * (N : ℝ) = (N : ℝ) ^ 3 by ring]
    have hr := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hL : ((1000 * (k + 1) ^ 2 : ℝ) ^ (4 : ℕ)) ^ ((1:ℝ)/4) = 1000 * (k + 1) ^ 2 := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; norm_num
    have hR : ((N : ℝ) ^ (3 : ℕ)) ^ ((1:ℝ)/4) = (N : ℝ) ^ ((3:ℝ)/4) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hNpos.le]; norm_num
    linarith
  let step (δ : ℝ) : ℕ × ℝ :=
    if h : δ < 0 ∧ 2 * k + 2 ≤ ⌈1 / (1 - Real.exp δ)⌉₊ + 2 then
      let L : ℕ := ⌈1 / (1 - Real.exp δ)⌉₊ + 2
      let m := Classical.choose (exists_even_avoiding (havoid L h.2))
      (m, δ - Real.log (1 - 1 / (m : ℝ)))
    else (4, 0)
  let seq : ℕ → ℕ × ℝ := fun j => Nat.rec (step δ0) (fun _ p => step p.2) j
  let m : ℕ → ℕ := fun j => (seq j).1
  let δ : ℕ → ℝ := fun j => (seq j).2
  have hstep_prop : ∀ d : ℝ, d < 0 → -(1 / 2 : ℝ) ≤ d →
      4 * (k + 1) + 20 ≤ ⌈1 / (1 - Real.exp d)⌉₊ →
      Even (step d).1 ∧ ¬avoid (step d).1 ∧
      1 / (-d) + 2 ≤ ((step d).1 : ℝ) ∧
      ((step d).1 : ℝ) ≤ 1 / (-d) + 2 * k + 6 ∧
      (step d).2 < 0 ∧
      -(step d).2 ≤ (2 * (2 * k + 6 : ℝ)) / ((step d).1 : ℝ) ^ 2 := by
    intro d hd hdlb hbig
    have hcond : d < 0 ∧ 2 * k + 2 ≤ ⌈1 / (1 - Real.exp d)⌉₊ + 2 := ⟨hd, by omega⟩
    simp only [step, dite_eq_left hcond]
    set L : ℕ := ⌈1 / (1 - Real.exp d)⌉₊ + 2
    have hm_spec := Classical.choose_spec (exists_even_avoiding (havoid L hcond.2))
    set mv := Classical.choose (exists_even_avoiding (havoid L hcond.2))
    have h1e_pos : 0 < 1 - Real.exp d := by
      have : Real.exp d < 1 := Real.exp_lt_one_iff.mpr hd
      linarith
    have h1e_b := one_sub_exp_neg_le (y := -d) (by linarith)
    rw [neg_neg] at h1e_b
    have hinv_lo : 1 / (-d) ≤ 1 / (1 - Real.exp d) :=
      div_le_div_of_nonneg_left (by norm_num) h1e_pos h1e_b.2
    have hinv_hi : 1 / (1 - Real.exp d) ≤ 1 / (-d) + 1 := by
      rw [div_le_iff₀ h1e_pos]
      have hpos : 0 < -d := by linarith
      have : (1 / (-d) + 1) * (1 - Real.exp d) ≥ (1 / (-d) + 1) * (-d - (-d) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left h1e_b.1 (by positivity)
      have heq : (1 / (-d) + 1) * (-d - (-d) ^ 2 / 2) = 1 + (-d) / 2 - (-d) ^ 2 / 2 := by
        have hdn : d ≠ 0 := by linarith
        field_simp; ring
      nlinarith
    have hmv_lo : (L : ℝ) ≤ (mv : ℝ) := by exact_mod_cast hm_spec.2.1
    have hmv_hi : (mv : ℝ) ≤ (L : ℝ) + 2 * k + 1 := by exact_mod_cast hm_spec.2.2.1
    have hceil_lo : 1 / (1 - Real.exp d) ≤ (⌈1 / (1 - Real.exp d)⌉₊ : ℝ) := Nat.le_ceil _
    have hceil_hi : (⌈1 / (1 - Real.exp d)⌉₊ : ℝ) ≤ 1 / (1 - Real.exp d) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hmv_ge : 1 / (-d) + 2 ≤ (mv : ℝ) := by
      have : (L : ℝ) = (⌈1 / (1 - Real.exp d)⌉₊ : ℝ) + 2 := by push_cast [L]; rfl
      linarith
    have hmv_le : (mv : ℝ) ≤ 1 / (-d) + 2 * k + 6 := by
      have : (L : ℝ) = (⌈1 / (1 - Real.exp d)⌉₊ : ℝ) + 2 := by push_cast [L]; rfl
      linarith
    have hmv_pos : (0 : ℝ) < mv := by
      have : (0 : ℝ) < 1 / (-d) := div_pos (by norm_num) (by linarith)
      linarith
    have hmv_big : (4 * (k + 1) + 20 : ℝ) ≤ (mv : ℝ) := by
      have : (L : ℝ) = (⌈1 / (1 - Real.exp d)⌉₊ : ℝ) + 2 := by push_cast [L]; rfl
      have hc : (4 * (k + 1) + 20 : ℝ) ≤ (⌈1 / (1 - Real.exp d)⌉₊ : ℝ) := by exact_mod_cast hbig
      linarith
    have hinv_lt : 1 / (mv : ℝ) < 1 - Real.exp d := by
      have : 1 / (1 - Real.exp d) < (mv : ℝ) := by
        have : (L : ℝ) = (⌈1 / (1 - Real.exp d)⌉₊ : ℝ) + 2 := by push_cast [L]; rfl
        linarith
      rw [div_lt_iff₀ hmv_pos]
      have := (div_lt_iff₀ h1e_pos).mp this
      linarith
    have hlog_gt : d < Real.log (1 - 1 / (mv : ℝ)) := by
      have : Real.exp d < 1 - 1 / (mv : ℝ) := by linarith
      calc d = Real.log (Real.exp d) := (Real.log_exp d).symm
        _ < Real.log (1 - 1 / (mv : ℝ)) := Real.log_lt_log (Real.exp_pos d) this
    have hlog_le : Real.log (1 - 1 / (mv : ℝ)) ≤ -1 / (mv : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 - 1 / (mv : ℝ) by linarith)
      have hneg : -1 / (mv : ℝ) = -(1 / (mv : ℝ)) := by ring
      linarith
    have hd_ub : -d ≤ 2 / (mv : ℝ) := by
      have h1 : (mv : ℝ) - (2 * k + 6) ≤ 1 / (-d) := by linarith
      have h2 : (mv : ℝ) / 2 ≤ (mv : ℝ) - (2 * k + 6) := by linarith
      have h3 : (mv : ℝ) / 2 ≤ 1 / (-d) := by linarith
      have h4 := (le_div_iff₀ (show 0 < -d by linarith)).mp h3
      rw [le_div_iff₀ hmv_pos]; linarith
    refine ⟨hm_spec.1, hm_spec.2.2.2, hmv_ge, hmv_le, by linarith, ?_⟩
    have hsub : -(d - Real.log (1 - 1 / (mv : ℝ))) ≤ -d - 1 / (mv : ℝ) := by
      have hneg : -1 / (mv : ℝ) = -(1 / (mv : ℝ)) := by ring
      linarith
    have hrat : -d - 1 / (mv : ℝ) ≤ (2 * k + 6 : ℝ) * (-d) / (mv : ℝ) := by
      rw [le_div_iff₀ hmv_pos]
      have hmul : ((mv : ℝ) - 1 / (-d)) * (-d) ≤ (2 * k + 6 : ℝ) * (-d) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have hneg_ne : -d ≠ 0 := by linarith
      have hlhs : ((mv : ℝ) - 1 / (-d)) * (-d) = (-d) * (mv : ℝ) - 1 := by
        have hdn : d ≠ 0 := by linarith
        field_simp; ring
      rw [show (-d - 1 / (mv : ℝ)) * (mv : ℝ) = (-d) * (mv : ℝ) - 1 by field_simp]
      linarith
    calc -(d - Real.log (1 - 1 / (mv : ℝ)))
        ≤ (2 * k + 6 : ℝ) * (-d) / (mv : ℝ) := hsub.trans hrat
      _ ≤ (2 * k + 6 : ℝ) * (2 / (mv : ℝ)) / (mv : ℝ) := by gcongr
      _ = (2 * (2 * k + 6 : ℝ)) / (mv : ℝ) ^ 2 := by ring
  have hind : ∀ j : ℕ,
      Even (m j) ∧ 4 ≤ m j ∧ ¬avoid (m j) ∧
      (N : ℝ) ^ ((3:ℝ)/4) * (2 : ℝ) ^ j ≤ (m j : ℝ) ∧
      δ j < 0 ∧ -(1 / 2 : ℝ) ≤ δ j ∧
      -δ j ≤ (2 * (2 * k + 6 : ℝ)) / (m j : ℝ) ^ 2 := by
    intro j
    induction j with
    | zero =>
      have h1e_b := one_sub_exp_neg_le (y := -δ0) (by linarith)
      rw [neg_neg] at h1e_b
      have h1e_pos : 0 < 1 - Real.exp δ0 := by
        linarith [Real.exp_lt_one_iff.mpr hδ0_neg]
      have hinv_ge : (N : ℝ) ^ ((3:ℝ)/4) ≤ 1 / (1 - Real.exp δ0) := by
        calc (N : ℝ) ^ ((3:ℝ)/4) = 1 / (N : ℝ) ^ (-(3:ℝ)/4) := by
              rw [show (-(3:ℝ)/4 : ℝ) = -((3:ℝ)/4) by ring, Real.rpow_neg hNpos.le, one_div, inv_inv]
          _ ≤ 1 / (-δ0) := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
          _ ≤ 1 / (1 - Real.exp δ0) := div_le_div_of_nonneg_left (by norm_num) h1e_pos h1e_b.2
      have hbig : 4 * (k + 1) + 20 ≤ ⌈1 / (1 - Real.exp δ0)⌉₊ := by
        have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have : (4 * (k + 1) + 20 : ℝ) ≤ 1000 * (k + 1 : ℝ) ^ 2 := by nlinarith
        exact_mod_cast (this.trans (hN34_ge.trans (hinv_ge.trans (Nat.le_ceil _))))
      have hδ0_half : -(1 / 2 : ℝ) ≤ δ0 := by
        have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have h2 : (2 : ℝ) ≤ (N : ℝ) ^ ((3:ℝ)/4) := by nlinarith
        have h3 : (N : ℝ) ^ (-(3:ℝ)/4) ≤ 1 / 2 := by
          rw [show (-(3:ℝ)/4 : ℝ) = -((3:ℝ)/4) by ring, Real.rpow_neg hNpos.le,
            inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hNpos _)]
          linarith
        linarith
      have hp := hstep_prop δ0 hδ0_neg hδ0_half hbig
      have hm0_ge : (N : ℝ) ^ ((3:ℝ)/4) ≤ (m 0 : ℝ) := by
        have h1 : (N : ℝ) ^ ((3:ℝ)/4) ≤ 1 / (-δ0) := by
          calc (N : ℝ) ^ ((3:ℝ)/4) = 1 / (N : ℝ) ^ (-(3:ℝ)/4) := by
                rw [show (-(3:ℝ)/4 : ℝ) = -((3:ℝ)/4) by ring, Real.rpow_neg hNpos.le, one_div, inv_inv]
            _ ≤ 1 / (-δ0) := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
        have h2 : 1 / (-δ0) + 2 ≤ (m 0 : ℝ) := hp.2.2.1
        linarith
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hm0_4 : 4 ≤ m 0 := by
        have : (4 : ℝ) ≤ (m 0 : ℝ) := by nlinarith
        exact_mod_cast this
      have hδ1_half : -(1 / 2 : ℝ) ≤ δ 0 := by
        have hm0_big : (2 * k + 6 : ℝ) ≤ (m 0 : ℝ) := by nlinarith
        have h1 : (2 * (2 * k + 6 : ℝ)) / (m 0 : ℝ) ^ 2 ≤ 2 / (m 0 : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hm0p : (0 : ℝ) ≤ m 0 := by positivity
          calc 2 * (2 * (k : ℝ) + 6) * (m 0 : ℝ) ≤ 2 * (m 0 : ℝ) * (m 0 : ℝ) := by nlinarith
            _ = 2 * (m 0 : ℝ) ^ 2 := by ring
        have h2 : 2 / (m 0 : ℝ) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by
          have h4r : (4 : ℝ) ≤ (m 0 : ℝ) := by exact_mod_cast hm0_4
          linarith)
        have hδeq : -δ 0 ≤ (2 * (2 * k + 6 : ℝ)) / (m 0 : ℝ) ^ 2 := hp.2.2.2.2.2
        linarith
      exact ⟨hp.1, hm0_4, hp.2.1, by simpa using hm0_ge, hp.2.2.2.2.1, hδ1_half, hp.2.2.2.2.2⟩
    | succ j ih =>
      obtain ⟨_, hm4, _, hmj_ge, hδj_neg, hδj_half, hδj_sq⟩ := ih
      have hstep_m : m (j + 1) = (step (δ j)).1 := rfl
      have hstep_d : δ (j + 1) = (step (δ j)).2 := rfl
      rw [hstep_m, hstep_d]
      generalize m j = mj at hm4 hmj_ge hδj_sq
      generalize δ j = dj at hδj_neg hδj_half hδj_sq ⊢
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hmj_pos : (0 : ℝ) < (mj : ℝ) := by exact_mod_cast (by omega : 0 < mj)
      have hmj_big : (1000 * (k + 1) ^ 2 : ℝ) ≤ (mj : ℝ) := by
        have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have hmul : (N : ℝ) ^ ((3:ℝ)/4) ≤ (N : ℝ) ^ ((3:ℝ)/4) * (2 : ℝ) ^ j :=
          le_mul_of_one_le_right (by positivity) h2j
        exact hN34_ge.trans (hmul.trans hmj_ge)
      have h2mj : 2 * (mj : ℝ) ≤ 1 / (-dj) := by
        have h1 : (mj : ℝ) ^ 2 / (2 * (2 * k + 6 : ℝ)) ≤ 1 / (-dj) := by
          rw [div_le_div_iff₀ (by positivity) (by linarith)]
          have hsq := (le_div_iff₀ (show 0 < (mj : ℝ) ^ 2 by positivity)).mp hδj_sq
          linarith
        have h2 : 2 * (mj : ℝ) ≤ (mj : ℝ) ^ 2 / (2 * (2 * k + 6 : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hlin : 2 * (2 * (2 * (k : ℝ) + 6)) ≤ (mj : ℝ) := by
            have : (8 * (k : ℝ) + 24) ≤ 1000 * ((k : ℝ) + 1) ^ 2 := by nlinarith
            linarith
          calc 2 * (mj : ℝ) * (2 * (2 * (k : ℝ) + 6))
              = (mj : ℝ) * (2 * (2 * (2 * (k : ℝ) + 6))) := by ring
            _ ≤ (mj : ℝ) * (mj : ℝ) := mul_le_mul_of_nonneg_left hlin hmj_pos.le
            _ = (mj : ℝ) ^ 2 := by ring
        exact h2.trans h1
      have h1e_b := one_sub_exp_neg_le (y := -dj) (neg_pos.mpr hδj_neg)
      rw [neg_neg] at h1e_b
      have h1e_pos : 0 < 1 - Real.exp dj := by
        have hexp : Real.exp dj < 1 := Real.exp_lt_one_iff.mpr hδj_neg
        linarith only [hexp]
      have hinv1 : 1 / (-dj) ≤ 1 / (1 - Real.exp dj) :=
        div_le_div_of_nonneg_left (by norm_num) h1e_pos h1e_b.2
      have hbig1 : 4 * (k + 1) + 20 ≤ ⌈1 / (1 - Real.exp dj)⌉₊ := by
        have hlin : (4 * ((k : ℝ) + 1) + 20) ≤ 2 * (mj : ℝ) := by
          have h1 : 4 * ((k : ℝ) + 1) + 20 ≤ 24 * ((k : ℝ) + 1) := by linarith only [hk1]
          have h2 : 24 * ((k : ℝ) + 1) ≤ 1000 * ((k : ℝ) + 1) ^ 2 := by
            calc 24 * ((k : ℝ) + 1) ≤ 1000 * ((k : ℝ) + 1) := by linarith only [hk1]
              _ = 1000 * ((k : ℝ) + 1) * 1 := by ring
              _ ≤ 1000 * ((k : ℝ) + 1) * ((k : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_left hk1 (by linarith only [hk1])
              _ = 1000 * ((k : ℝ) + 1) ^ 2 := by ring
          linarith only [h1, h2, hmj_big]
        have hceil := Nat.le_ceil (1 / (1 - Real.exp dj))
        have hcomb : ((4 * (k + 1) + 20 : ℕ) : ℝ) ≤ (⌈1 / (1 - Real.exp dj)⌉₊ : ℝ) := by
          push_cast; linarith only [hlin, h2mj, hinv1, hceil]
        exact Nat.cast_le.mp hcomb
      have hp := hstep_prop dj hδj_neg hδj_half hbig1
      have hmj1_ge_2 : 2 * (mj : ℝ) ≤ ((step dj).1 : ℝ) :=
        h2mj.trans (by linarith only [hp.2.2.1])
      have hmj1_ge : (N : ℝ) ^ ((3:ℝ)/4) * (2 : ℝ) ^ (j + 1) ≤ ((step dj).1 : ℝ) := by
        calc (N : ℝ) ^ ((3:ℝ)/4) * (2 : ℝ) ^ (j + 1)
            = 2 * ((N : ℝ) ^ ((3:ℝ)/4) * (2 : ℝ) ^ j) := by ring
          _ ≤ 2 * (mj : ℝ) := by linarith only [hmj_ge]
          _ ≤ ((step dj).1 : ℝ) := hmj1_ge_2
      have hmj1_4 : 4 ≤ (step dj).1 := by
        have h4m : (4 : ℝ) ≤ (mj : ℝ) := by exact_mod_cast hm4
        have h4s : (4 : ℝ) ≤ ((step dj).1 : ℝ) := by linarith only [h4m, hmj1_ge_2]
        exact_mod_cast h4s
      have hδ1_half : -(1 / 2 : ℝ) ≤ (step dj).2 := by
        have hm1_big : (2 * k + 6 : ℝ) ≤ ((step dj).1 : ℝ) := by
          have hq : (2 * (k : ℝ) + 6) ≤ 1000 * ((k : ℝ) + 1) ^ 2 := by nlinarith only [hk1]
          linarith only [hq, hmj_big, hmj1_ge_2]
        have h1 : (2 * (2 * k + 6 : ℝ)) / ((step dj).1 : ℝ) ^ 2 ≤ 2 / ((step dj).1 : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hp1 : (0 : ℝ) ≤ ((step dj).1 : ℝ) := Nat.cast_nonneg _
          calc 2 * (2 * (k : ℝ) + 6) * ((step dj).1 : ℝ)
              ≤ 2 * ((step dj).1 : ℝ) * ((step dj).1 : ℝ) := by nlinarith only [hm1_big, hp1]
            _ = 2 * ((step dj).1 : ℝ) ^ 2 := by ring
        have h2 : 2 / ((step dj).1 : ℝ) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by
          have h4r : (4 : ℝ) ≤ ((step dj).1 : ℝ) := by exact_mod_cast hmj1_4
          linarith only [h4r])
        linarith only [hp.2.2.2.2.2, h1, h2]
      exact ⟨hp.1, hmj1_4, hp.2.1, hmj1_ge, hp.2.2.2.2.1, hδ1_half, hp.2.2.2.2.2⟩
  have hdouble : ∀ j : ℕ, 2 * m j ≤ m (j + 1) := by
    intro j
    have ⟨_, _, _, hmj_ge, hδj_neg, hδj_half, hδj_sq⟩ := hind j
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hmj_pos : (0 : ℝ) < m j := by positivity
    have hmj_big : (1000 * (k + 1) ^ 2 : ℝ) ≤ (m j : ℝ) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have h2mj : 2 * (m j : ℝ) ≤ 1 / (-δ j) := by
      have h1 : (m j : ℝ) ^ 2 / (2 * (2 * k + 6 : ℝ)) ≤ 1 / (-δ j) := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]
        have := (le_div_iff₀ (show 0 < (m j : ℝ) ^ 2 by positivity)).mp hδj_sq
        linarith
      have h2 : 2 * (m j : ℝ) ≤ (m j : ℝ) ^ 2 / (2 * (2 * k + 6 : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hlin : 2 * (2 * (2 * (k : ℝ) + 6)) ≤ (m j : ℝ) := by
          have : 2 * (2 * (2 * (k : ℝ) + 6)) ≤ 1000 * ((k : ℝ) + 1) ^ 2 := by nlinarith
          linarith
        calc 2 * (m j : ℝ) * (2 * (2 * (k : ℝ) + 6))
            = (m j : ℝ) * (2 * (2 * (2 * (k : ℝ) + 6))) := by ring
          _ ≤ (m j : ℝ) * (m j : ℝ) := mul_le_mul_of_nonneg_left hlin hmj_pos.le
          _ = (m j : ℝ) ^ 2 := by ring
      exact h2.trans h1
    have h1e_b := one_sub_exp_neg_le (y := -δ j) (by linarith)
    rw [neg_neg] at h1e_b
    have h1e_pos : 0 < 1 - Real.exp (δ j) := by linarith [Real.exp_lt_one_iff.mpr hδj_neg]
    have hinv1 : 1 / (-δ j) ≤ 1 / (1 - Real.exp (δ j)) :=
      div_le_div_of_nonneg_left (by norm_num) h1e_pos h1e_b.2
    have hbig1 : 4 * (k + 1) + 20 ≤ ⌈1 / (1 - Real.exp (δ j))⌉₊ := by
      have : (4 * (k + 1) + 20 : ℝ) ≤ 2 * (m j : ℝ) := by nlinarith
      exact_mod_cast (this.trans (h2mj.trans (hinv1.trans (Nat.le_ceil _))))
    have hp := hstep_prop (δ j) hδj_neg hδj_half hbig1
    have hR : 2 * (m j : ℝ) ≤ (m (j + 1) : ℝ) := h2mj.trans (by linarith [hp.2.2.1])
    exact_mod_cast hR
  refine ⟨m, fun j => ⟨(hind j).1, (hind j).2.1, (hind j).2.2.1⟩,
    by simpa using (hind 0).2.2.2.1, hdouble, ?_⟩
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => by
    have h4 : (4 : ℝ) ≤ (m j : ℝ) := by exact_mod_cast (hind j).2.1
    have : Real.log (1 - 1 / (m j : ℝ)) ≤ 0 :=
      Real.log_nonpos (by
        have : 1 / (m j : ℝ) ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4
        linarith) (by linarith [show (0 : ℝ) < 1 / (m j : ℝ) by positivity])
    linarith)]
  have hbig0 : 4 * (k + 1) + 20 ≤ ⌈1 / (1 - Real.exp δ0)⌉₊ := by
    have h1e_b := one_sub_exp_neg_le (y := -δ0) (by linarith)
    rw [neg_neg] at h1e_b
    have h1e_pos : 0 < 1 - Real.exp δ0 := by
      linarith [Real.exp_lt_one_iff.mpr hδ0_neg]
    have hinv_ge : (N : ℝ) ^ ((3:ℝ)/4) ≤ 1 / (1 - Real.exp δ0) := by
      calc (N : ℝ) ^ ((3:ℝ)/4) = 1 / (N : ℝ) ^ (-(3:ℝ)/4) := by
            rw [show (-(3:ℝ)/4 : ℝ) = -((3:ℝ)/4) by ring, Real.rpow_neg hNpos.le, one_div, inv_inv]
        _ ≤ 1 / (-δ0) := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
        _ ≤ 1 / (1 - Real.exp δ0) := div_le_div_of_nonneg_left (by norm_num) h1e_pos h1e_b.2
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have : (4 * (k + 1) + 20 : ℝ) ≤ 1000 * (k + 1 : ℝ) ^ 2 := by nlinarith
    exact_mod_cast (this.trans (hN34_ge.trans (hinv_ge.trans (Nat.le_ceil _))))
  have hpart : ∀ J : ℕ, ∑ j ∈ Finset.range J, -Real.log (1 - 1 / (m j : ℝ)) =
      -δ0 + (if J = 0 then δ0 else δ (J - 1)) := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, ih]
      cases J with
      | zero =>
        have hcond0 : δ0 < 0 ∧ 2 * k + 2 ≤ ⌈1 / (1 - Real.exp δ0)⌉₊ + 2 := ⟨hδ0_neg, by omega⟩
        simp only [↓reduceIte, Nat.add_sub_cancel]
        change -δ0 + δ0 + -Real.log (1 - 1 / ((step δ0).1 : ℝ)) = -δ0 + (step δ0).2
        simp only [step, dite_eq_left hcond0]; ring
      | succ J =>
        have ⟨_, _, _, hmj_ge, hδj_neg, _, hδj_sq⟩ := hind J
        have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hmj_pos : (0 : ℝ) < m J := by positivity
        have hmj_big : (1000 * (k + 1) ^ 2 : ℝ) ≤ (m J : ℝ) := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num)
          nlinarith
        have h2mj : 2 * (m J : ℝ) ≤ 1 / (-δ J) := by
          have h1 : (m J : ℝ) ^ 2 / (2 * (2 * k + 6 : ℝ)) ≤ 1 / (-δ J) := by
            rw [div_le_div_iff₀ (by positivity) (by linarith)]
            have := (le_div_iff₀ (show 0 < (m J : ℝ) ^ 2 by positivity)).mp hδj_sq
            linarith
          have h2 : 2 * (m J : ℝ) ≤ (m J : ℝ) ^ 2 / (2 * (2 * k + 6 : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]
            have hlin : 2 * (2 * (2 * (k : ℝ) + 6)) ≤ (m J : ℝ) := by
              have : 2 * (2 * (2 * (k : ℝ) + 6)) ≤ 1000 * ((k : ℝ) + 1) ^ 2 := by nlinarith
              linarith
            calc 2 * (m J : ℝ) * (2 * (2 * (k : ℝ) + 6))
                = (m J : ℝ) * (2 * (2 * (2 * (k : ℝ) + 6))) := by ring
              _ ≤ (m J : ℝ) * (m J : ℝ) := mul_le_mul_of_nonneg_left hlin hmj_pos.le
              _ = (m J : ℝ) ^ 2 := by ring
          exact h2.trans h1
        have h1e_b := one_sub_exp_neg_le (y := -δ J) (by linarith)
        rw [neg_neg] at h1e_b
        have h1e_pos : 0 < 1 - Real.exp (δ J) := by linarith [Real.exp_lt_one_iff.mpr hδj_neg]
        have hinv1 : 1 / (-δ J) ≤ 1 / (1 - Real.exp (δ J)) :=
          div_le_div_of_nonneg_left (by norm_num) h1e_pos h1e_b.2
        have hbigJ : 4 * (k + 1) + 20 ≤ ⌈1 / (1 - Real.exp (δ J))⌉₊ := by
          have : (4 * (k + 1) + 20 : ℝ) ≤ 2 * (m J : ℝ) := by nlinarith
          exact_mod_cast (this.trans (h2mj.trans (hinv1.trans (Nat.le_ceil _))))
        have hcondJ : δ J < 0 ∧ 2 * k + 2 ≤ ⌈1 / (1 - Real.exp (δ J))⌉₊ + 2 := ⟨hδj_neg, by omega⟩
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        change -δ0 + δ J + -Real.log (1 - 1 / ((step (δ J)).1 : ℝ)) = -δ0 + (step (δ J)).2
        simp only [step, dite_eq_left hcondJ]; ring
  have hlim : Tendsto (fun J : ℕ => -δ0 + (if J = 0 then δ0 else δ (J - 1))) atTop (𝓝 (-δ0)) := by
    have hz : Tendsto (fun J : ℕ => if J = 0 then δ0 else δ (J - 1)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun J : ℕ => 2 / ((N : ℝ) ^ ((3:ℝ)/4) * (2 : ℝ) ^ (J - 1))) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with J hJ
        simp only [show J ≠ 0 by omega, ↓reduceIte, Real.norm_eq_abs]
        have ⟨_, _, _, hmg, hneg, _, hsq⟩ := hind (J - 1)
        have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hmj_big : (2 * k + 6 : ℝ) ≤ (m (J - 1) : ℝ) := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ (J - 1) := one_le_pow₀ (by norm_num)
          nlinarith
        have hub : -δ (J - 1) ≤ 2 / (m (J - 1) : ℝ) := by
          have : (2 * (2 * k + 6 : ℝ)) / (m (J - 1) : ℝ) ^ 2 ≤ 2 / (m (J - 1) : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          exact hsq.trans this
        rw [abs_of_neg hneg]
        exact hub.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hmg)
      · have : Tendsto (fun J : ℕ => (2 : ℝ)⁻¹ ^ (J - 1)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (tendsto_sub_atTop_nat 1)
        have hmul : Tendsto (fun J : ℕ => 2 / (N : ℝ) ^ ((3:ℝ)/4) * (2 : ℝ)⁻¹ ^ (J - 1)) atTop (𝓝 0) := by
          simpa using this.const_mul (2 / (N : ℝ) ^ ((3:ℝ)/4))
        exact hmul.congr fun J => by rw [inv_pow]; ring
    simpa using hz.const_add (-δ0)
  exact hlim.congr fun J => (hpart J).symm

end BH04
end
