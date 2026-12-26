import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Balance

/-
Two-stage error budgets, truncation and products of independent meters.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Twin.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed

open scoped Classical

variable {m n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {μ : ι → Meter} {ν : κ → Meter} {f : ι → ℚ} {g : κ → ℚ}

namespace Side

variable {L H : ℕ}

theorem mono (h : Side L H m μ f) (le : m ≤ n) :
    Side L H n μ f where
  low t c r := (h.low t c r).trans (pow2_zmono (by omega))
  high t c r := (h.high t c r).mono (by gcongr)

theorem transfer (h : Side L H m μ f)
    (eq : ∀ t : Meter → ℚ,
      ∑ j, g j * t (ν j) = ∑ i, f i * t (μ i)) :
    Side L H m ν g where
  low t c r := by
    rw [eq (fun a => t (a false) (a true false))]
    exact h.low t c r
  high t c r := by
    rw [eq (fun a => t (a false) (a true false) (a true true))]
    exact h.high t c r

theorem fixed (h : BalanceV3 L H m (fun i => μ i true false) (fun i => μ i true true) f)
    (k : Ticks) (cst : ∀ i, μ i false = k) : Side L H m μ f where
  low t c r := by simp only [cst]; exact h.low _ _ (r k)
  high t c r := by simp only [cst]; exact h.high _ _ (r k)

/-- Thus we can filter first by earlier counters, then by the new ones. -/
theorem filter (h : Side L H m μ f) (P : Ticks → Prop) [DecidablePred P] :
    BalanceV3 L H m (fun i => μ i true false) (fun i => μ i true true)
      (fun i => if P (μ i false) then f i else 0) where
  low t c r := by
    simpa [mul_ite, ite_mul] using h.low
      (fun k l => if P k then t l else 0) c
      (by
        intro k l
        split
        · exact r _
        · rw [abs_zero]; positivity)
  high t c r := by
    simpa [mul_ite, ite_mul] using h.high
      (fun k l u => if P k then t l u else 0) c
      (by
        intro k l u
        split
        · exact r _ _
        · exact EntV3.zero)

theorem pair (hf : Side L H m μ f) (hg : Side L H n ν g) :
    Side L H (m + n) (fun p : ι × κ => μ p.1 + ν p.2)
      (fun p => f p.1 * g p.2) := by
  constructor
  · intro t c ht
    let t' k l := ∑ j, g j * t (k + ν j false) (l + ν j true false)
    have hu k l : |t' k l| ≤ 2 ^ (c + n + ↑(L * l)) := by
      rw [add_right_comm]
      apply hg.low (fun z b => t (k + z) (l + b))
      intro z b; simpa only [Nat.mul_add, Nat.cast_add, add_assoc] using ht (k + z) (l + b)
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [show c + ↑(m + n) = c + n + m by omega]
    exact hf.low t' _ hu
  · intro t c ht
    let t' k l u :=
      ∑ j, g j * t (k + ν j false) (l + ν j true false) (u + ν j true true)
    have hu k l u : EntV3 (c - ↑(L * n) - ↑(H * u)) (t' k l u) := by
      rw [sub_right_comm]
      apply hg.high (fun z a b => t (k + z) (l + a) (u + b))
      intro z a b
      simpa only [Nat.mul_add, Nat.cast_add, sub_add_eq_sub_sub] using ht (k + z) (l + a) (u + b)
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [show c - ↑(L * (m + n)) = c - ↑(L * n) - ↑(L * m) by rw [Nat.mul_add]; omega]
    exact hf.high t' _ hu

theorem sigma {J : ι → Type} [∀ i, Fintype (J i)]
    {f : ∀ i, J i → ℚ} {t : ∀ i, J i → Meter}
    (h : ∀ i, Side L H m (t i) (f i))
    (le : Nat.clog 2 (Nat.card ι) + m ≤ n) :
    Side L H n (fun p : Σ i, J i => t p.1 p.2)
      (fun p => f p.1 p.2) := by
  constructor
  · intro r c hr
    rw [Fintype.sum_sigma]
    exact abs_sum_bits_int (fun i => (h i).low r c hr) (by omega)
  · intro r c hr
    rw [Fintype.sum_sigma]
    exact EntV3.sum fun i => ((h i).mono (show m ≤ n by omega)).high r c hr

end Side

lemma r0_pos (c : Scale) : 0 < c.r0 := by rw [c.r0_eq]; positivity

lemma boost_pos (c : Scale) : 0 < boost c := pow_pos (lt_of_lt_of_le (by decide : 0 < 16) c.r_large) _

lemma L1_pos (c : Scale) : 0 < L1 c := pow_pos (r0_pos _) _

lemma L2_pos (c : Scale) : 0 < L2 c :=
  pow_pos (lt_of_lt_of_le (by decide : 0 < 16) c.r_large) _

private theorem twoBounds {a b d L H m z : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hL : 2 * (d * a) ≤ L) (hH : L * L ≤ H) (h : z + m ≤ a * (b + 1)) :
    z + 1 + d * m ≤ L * (b + 1) ∧ z + 1 + L * (d * m) ≤ H * (b + 1) := by
  have p : 0 < d * a * (b + 1) := by positivity
  have e := Nat.mul_le_mul_left d h
  rw [mul_add, ← mul_assoc] at e
  have e' : z ≤ d * z := Nat.le_mul_of_pos_left _ hd
  have low : z + 1 + d * m ≤ L * (b + 1) := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ hL)
    rw [mul_assoc]
    omega
  have pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  refine ⟨low, ?_⟩
  have top := (Nat.mul_le_mul_left L low)
  rw [mul_add, ← mul_assoc L L] at top
  exact (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ pos) _).trans
    (top.trans (Nat.mul_le_mul_right _ hH))

namespace Twin
variable {c : Scale}

theorem transfer (h : Twin c m μ f)
    (eq : ∀ t : Meter → ℚ, ∑ j, g j * t (ν j) = ∑ i, f i * t (μ i)) :
    Twin c m ν g :=
  ⟨h.first.transfer (fun t => eq (fun a => t (a false false) (a false true))),
    h.second.transfer eq⟩

theorem zero : Twin c m μ (fun _ => 0) where
  first := BalanceV3.zero
  second := {
    low _ _ _ := by
      simp only [zero_mul, Finset.sum_const_zero, abs_zero]
      positivity
    high _ _ _ := by simp [EntV3.zero]
  }

theorem pair (hf : Twin c m μ f) (hg : Twin c n ν g) :
    Twin c (m + n) (fun p : ι × κ => μ p.1 + ν p.2)
      (fun p => f p.1 * g p.2) where
  first := hf.first.pair hg.first
  second := by rw [mul_add]; exact hf.second.pair hg.second

theorem unit [Unique ι] {x : ℚ} (b : |x| ≤ 2 ^ m) (e : EntV3 (-↑m) x) :
    Twin c m (fun _ : ι => 0) (fun _ => x) where
  first := BalanceV3.unit b (e.mono (by exact neg_le_neg (by exact_mod_cast Nat.le_mul_of_pos_left m (L1_pos c))))
  second := by
    apply Side.fixed _ 0 fun _ => rfl
    apply BalanceV3.mono _ (Nat.le_mul_of_pos_left m (boost_pos c))
    exact BalanceV3.unit b (e.mono (by exact neg_le_neg (by exact_mod_cast Nat.le_mul_of_pos_left m (L2_pos c))))

theorem scalar (h : Twin c m μ f) {x : ℚ}
    (b : |x| ≤ 2 ^ n) (e : EntV3 (-↑n) x) :
    Twin c (n + m) μ (fun i => x * f i) := by
  apply ((unit (ι := Unit) b e).pair h).transfer
  intro t; simp [Fintype.sum_prod_type]

theorem sigma {J : ι → Type} [∀ i, Fintype (J i)]
    {f : ∀ i, J i → ℚ} {t : ∀ i, J i → Meter}
    (h : ∀ i, Twin c m (t i) (f i))
    (le : Nat.clog 2 (Nat.card ι) + m ≤ n) :
    Twin c n (fun p : Σ i, J i => t p.1 p.2)
      (fun p => f p.1 p.2) where
  first := BalanceV3.sigma (fun i => (h i).first) le
  second := by
    apply Side.sigma (fun i => (h i).second)
    refine le_trans ?_ (Nat.mul_le_mul_left (boost c) le)
    rw [mul_add]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (boost_pos c)) _

theorem sum {f : κ → ι → ℚ} (h : ∀ j, Twin c m μ (f j))
    (le : Nat.clog 2 (Nat.card κ) + m ≤ n) :
    Twin c n μ (fun i => ∑ j, f j i) := by
  apply (sigma h le).transfer
  intro t
  rw [Fintype.sum_sigma, Finset.sum_comm (f := fun j i => f j i * t (μ i))]
  simp [Finset.sum_mul]

theorem pi {ι : Type} [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]
    {f : ∀ i, J i → ℚ} {mass : ι → ℕ} {μ : ∀ i, J i → Meter}
    (h : ∀ i, Twin c (mass i) (μ i) (f i))
    [Fintype (∀ i, J i)] :
    Twin c (∑ i, mass i) (fun x : ∀ i, J i => ∑ i, μ i (x i))
      (fun x => ∏ i, f i (x i)) := by
  cases isEmpty_or_nonempty ι
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty]
    exact unit (by norm_num) (by simpa using EntV3.one)
  · let i : ι := Classical.ofNonempty
    have tail := pi (fun j : {j // j ≠ i} => h j.val)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
    apply ((h i).pair tail).transfer
    intro t
    apply Fintype.sum_equiv (Equiv.piSplitAt i J)
    intro x
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i,
      Fintype.sum_eq_add_sum_subtype_ne (fun j => μ j (x j)) i]
    rfl
termination_by Fintype.card ι
decreasing_by
  exact Fintype.card_subtype_lt (x := i) (by simp)

/-- Truncate high aggregate counters (of any of the four kinds). -/
theorem cut (h : Twin c m μ f) (b : ℕ) {z : ℕ}
    (le : z + m ≤ c.r0 ^ shield 500000000 * (b + 1)) :
    NearV3 z (∑ i, f i) (∑ i, if ∀ p q, μ i p q ≤ b then f i else 0) := by
  have ha : 0 < c.r0 ^ shield 500000000 := pow_pos (r0_pos c) _
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  have l₁ : 2 * (1 * c.r0 ^ shield 500000000) ≤ L1 c := by
    rw [L1, one_mul, c.r0_eq, shield_eq, shield_eq, ← pow_mul, ← pow_mul, mul_comm 2,
      ← pow_succ]
    exact expLe (by omega)
  have l₂ : 2 * (boost c * c.r0 ^ shield 500000000) ≤ L2 c := by
    rw [L2, boost, c.r0_eq, c.r_eq, shield_eq, shield_eq, shield_eq, ← pow_mul,
      ← pow_mul, ← pow_mul, ← pow_add, mul_comm 2, ← pow_succ]
    exact expLe (by omega)
  have g₁ : L1 c * L1 c ≤ H1 c := by
    rw [L1, H1, c.r0_eq, shield_eq, shield_eq, ← pow_mul, ← pow_mul, ← pow_add]
    exact expLe (by omega)
  have g₂ : L2 c * L2 c ≤ H2 c := by
    rw [L2, H2, c.r_eq, shield_eq, shield_eq, ← pow_mul, ← pow_mul, ← pow_add]
    exact expLe (by omega)
  have i := twoBounds ha (by decide : 0 < 1) l₁ g₁ le
  rw [one_mul] at i
  have j := twoBounds ha (boost_pos c) l₂ g₂ le
  have h₀ := h.first.cut (z := z + 1) b i.1 i.2
  have h₁ := (h.second.filter (fun t => t false ≤ b ∧ t true ≤ b)).cut (z := z + 1) b
    j.1 j.2
  simpa [← ite_and, Bool.forall_bool, and_comm, and_left_comm, and_assoc]
    using h₀.trans (r := z) h₁ (by omega)

end Twin

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed
