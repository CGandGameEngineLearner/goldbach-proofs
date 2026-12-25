import Mathlib
import Conjectures.Bsd.ClosureUpperAirSubsV1

/-!
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license (Apache-2.0).
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2:
- OAI/NumberTheory/RankCircuits/Crystal/Radius.lean
- OAI/NumberTheory/RankCircuits/Crystal/Series.lean
- OAI/NumberTheory/RankCircuits/Crystal/Hull.lean
- OAI/NumberTheory/RankCircuits/Crystal/Pull.lean
- OAI/NumberTheory/RankCircuits/Crystal/Descent.lean
-/

noncomputable section

namespace Conjectures.Bsd.UpperAirSubsP373CrystalHullPullDescentAux

open Conjectures.Bsd.UpperAirSubsV1.Crystal

section FogHelpers

variable {p : Fog}

private lemma fog_r_zero : p.r 0 = 1 := by
  simp [Fog.r]

private lemma fog_r_pos (i : ℤ) : 0 < p.r i := by
  exact zpow_pos p.pos i

private lemma fog_r_mono {i j : ℤ} (h : i ≤ j) : p.r j ≤ p.r i := by
  exact zpow_le_zpow_right_of_le_one₀ p.pos p.lt.le h

private lemma fog_r_add (i j : ℤ) : p.r (i + j) = p.r i * p.r j := by
  exact zpow_add₀ p.pos.ne' i j

private lemma fog_r_nat (n : ℕ) : p.r (n : ℤ) = p.v p.s ^ n := by
  simp [Fog.r]

private lemma fog_b0_iff {a : ℂ} : p.B 0 a ↔ p.v a ≤ 1 := by
  simp [Fog.B, fog_r_zero]

private lemma fog_t0_iff {a : ℂ} : p.Tight 0 a ↔ p.v a = 1 := by
  simp [Fog.Tight, fog_r_zero]

private lemma fog_B_zero {i : ℤ} : p.B i 0 := by
  change p.v 0 ≤ p.r i
  rw [map_zero]
  exact (fog_r_pos i).le

private lemma fog_B_one : p.B 0 1 := by
  rw [fog_b0_iff, map_one]

private lemma fog_T_one : p.Tight 0 1 := by
  rw [fog_t0_iff, map_one]

private lemma fog_B_mono {i j : ℤ} {a : ℂ} (ha : p.B j a) (h : i ≤ j) : p.B i a :=
  ha.trans (fog_r_mono h)

private lemma fog_B_neg {i : ℤ} {a : ℂ} (ha : p.B i a) : p.B i (-a) := by
  change p.v (-a) ≤ p.r i
  rwa [p.v.map_neg]

private lemma fog_B_add {i : ℤ} {a b : ℂ} (ha : p.B i a) (hb : p.B i b) : p.B i (a + b) :=
  (p.nonarch a b).trans (max_le ha hb)

private lemma fog_B_sub {i : ℤ} {a b : ℂ} (ha : p.B i a) (hb : p.B i b) : p.B i (a - b) := by
  rw [sub_eq_add_neg]; exact fog_B_add ha (fog_B_neg hb)

private lemma fog_B_mul {i j : ℤ} {a b : ℂ} (ha : p.B i a) (hb : p.B j b) :
    p.B (i + j) (a * b) := by
  change p.v (a * b) ≤ p.r (i + j)
  rw [map_mul, fog_r_add]
  exact mul_le_mul ha hb (p.v.nonneg _) (fog_r_pos i).le

private lemma fog_B_lmul {i : ℤ} {a b : ℂ} (ha : p.B 0 a) (hb : p.B i b) : p.B i (a * b) := by
  simpa using fog_B_mul ha hb

private lemma fog_B_pow {i : ℤ} {a : ℂ} (ha : p.B i a) (n : ℕ) : p.B (n * i) (a ^ n) := by
  induction n with
  | zero => simpa using fog_B_one
  | succ n ih =>
    have hmul : ((n + 1 : ℕ) : ℤ) * i = (n : ℤ) * i + i := by push_cast; ring
    rw [pow_succ, hmul]
    exact fog_B_mul ih ha

private lemma fog_T_mul0 {a b : ℂ} (ha : p.Tight 0 a) (hb : p.Tight 0 b) :
    p.Tight 0 (a * b) := by
  rw [fog_t0_iff, map_mul, fog_t0_iff.mp ha, fog_t0_iff.mp hb, mul_one]

private lemma fog_T_pow0 {a : ℂ} (ha : p.Tight 0 a) (n : ℕ) : p.Tight 0 (a ^ n) := by
  induction n with
  | zero => simpa using fog_T_one
  | succ n ih => rw [pow_succ]; exact fog_T_mul0 ih ha

private lemma fog_same_refl {i : ℤ} (a : ℂ) : p.Same i a a := by
  change p.B i (a - a); rw [sub_self]; exact fog_B_zero

private lemma fog_same_from {i : ℤ} {a b : ℂ} (ha : p.B i a) (hb : p.B i b) :
    p.Same i a b :=
  fog_B_sub ha hb

private lemma fog_same_trans {i : ℤ} {a b c : ℂ} (h1 : p.Same i a b) (h2 : p.Same i b c) :
    p.Same i a c := by
  change p.B i (a - c)
  have : a - c = (a - b) + (b - c) := by ring
  rw [this]; exact fog_B_add h1 h2

private lemma fog_same_add {i : ℤ} {a b c d : ℂ} (h1 : p.Same i a b) (h2 : p.Same i c d) :
    p.Same i (a + c) (b + d) := by
  change p.B i ((a + c) - (b + d))
  have : (a + c) - (b + d) = (a - b) + (c - d) := by ring
  rw [this]; exact fog_B_add h1 h2

private lemma fog_same_smul {i : ℤ} {a b c : ℂ} (ha : p.B 0 a) (h : p.Same i b c) :
    p.Same i (a * b) (a * c) := by
  change p.B i (a * b - a * c)
  rw [← mul_sub]; exact fog_B_lmul ha h

private lemma fog_same_mul {i : ℤ} {a b c d : ℂ}
    (ha : p.B 0 a) (hd : p.B 0 d) (h1 : p.Same i a b) (h2 : p.Same i c d) :
    p.Same i (a * c) (b * d) := by
  change p.B i (a * c - b * d)
  have : a * c - b * d = a * (c - d) + (a - b) * d := by ring
  rw [this]
  exact fog_B_add (fog_B_lmul ha h2) (by rw [mul_comm]; exact fog_B_lmul hd h1)

private lemma tight_pick {a b c : ℂ} (ha : p.B 0 a) (hb : p.B 0 b) (hc : p.B 0 c)
    (h : p.Tight 0 (a + b * c)) : p.Tight 0 a ∨ p.Tight 0 b := by
  have ht := p.nonarch a (b * c)
  rw [h] at ht
  rcases le_max_iff.mp ht with h1 | h2
  · exact .inl (le_antisymm ha h1)
  · refine .inr (le_antisymm hb (h2.trans ?_))
    rw [map_mul]
    exact mul_le_of_le_one_right (p.v.nonneg _) (fog_b0_iff.mp hc)

private lemma choose_shift {J R : Type*} [Fintype J] [Fintype R]
    (hcard : Fintype.card J < Fintype.card R)
    (s : R → ℂ) (sb : ∀ t, p.B 0 (s t)) (sep : ∀ t t', t ≠ t' → p.Tight 0 (s t - s t'))
    (a b : J → ℂ) (ha : ∀ j, p.B 0 (a j)) (hb : ∀ j, p.B 0 (b j)) :
    ∃ t, ∀ j, p.Tight 0 (a j) ∨ p.Tight 0 (b j) →
      p.Tight 0 (a j + b j * s t) := by
  by_contra! H
  choose j h1 h2 using H
  obtain ⟨t, t', hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt j hcard
  have E := h2 t'
  rw [← he] at E
  let u := j t
  let F : R → ℂ := fun x => a u + b u * s x
  have fb (x : R) : p.B 0 (F x) := fog_B_add (ha u) (fog_B_lmul (hb u) (sb x))
  have nb : ¬ p.Tight 0 (b u) := by
    intro hbu
    have ht : p.Tight 0 (F t - F t') := by
      dsimp [F]
      rw [add_sub_add_left_eq_sub, ← mul_sub]
      exact fog_T_mul0 hbu (sep t t' hne)
    have hi := p.nonarch (F t) (-(F t'))
    rw [← sub_eq_add_neg, ht, p.v.map_neg] at hi
    rcases le_max_iff.mp hi with hi1 | hi2
    · exact h2 t (le_antisymm (fb t) hi1)
    · exact E (le_antisymm (fb t') hi2)
  have ht : p.Tight 0 (F t + b u * (-s t)) := by
    dsimp [F]
    rw [mul_neg, add_neg_cancel_right]
    exact (h1 t).resolve_right nb
  exact h2 t ((tight_pick (fb t) (hb u) (fog_B_neg (sb t)) ht).resolve_right nb)

end FogHelpers

section SeriesHelpers

variable {p : Fog} {X Y D E : Type*}
  [AddCommMonoid D] [Preorder D] [CanonicallyOrderedAdd D] [IsOrderedAddMonoid D]
  [AddCommMonoid E] [Preorder E] [CanonicallyOrderedAdd E] [IsOrderedAddMonoid E]

private lemma series_at_zero (S : Series p X D) {d : D} : S.At d 0 := by
  exact S.inflate (S.constAt fog_B_zero) (zero_le')

private lemma series_at_one (S : Series p X D) {d : D} : S.At d 1 := by
  exact S.inflate (S.constAt fog_B_one) (zero_le')

private lemma series_at_smul {S : Series p X D} {d : D} {f : X → ℂ} {a : ℂ}
    (hf : S.At d f) (ha : p.B 0 a) : S.At d (a • f) := by
  have h1 : S.At 0 (fun _ => a) := S.constAt ha
  have h2 : S.At (0 + d) ((fun _ => a) * f) := S.mulAt h1 hf
  simpa only [zero_add, Pi.smul_def, Pi.mul_def, smul_eq_mul] using h2

private lemma series_at_sub {S : Series p X D} {d : D} {f g : X → ℂ}
    (hf : S.At d f) (hg : S.At d g) : S.At d (f - g) := by
  have hneg : S.At d ((-1 : ℂ) • g) := series_at_smul hg (fog_B_neg fog_B_one)
  rw [show f - g = f + (-1 : ℂ) • g by funext x; simp [sub_eq_add_neg]]
  exact S.addAt hf hneg

private lemma soft_valid {S : Series p X D} {n : ℕ} {d : D} {f : X → ℂ}
    (hf : S.softAt n d f) (x : X) : p.B 0 (f x) := by
  obtain ⟨g, hg, hsame⟩ := hf
  have h1 : p.B 0 (f x - g x) := fog_B_mono (hsame x) (Int.natCast_nonneg n)
  have : f x = (f x - g x) + g x := by ring
  rw [this]
  exact fog_B_add h1 (S.valid hg x)

private lemma soft_zero {S : Series p X D} {n : ℕ} {d : D} : S.softAt n d 0 :=
  ⟨0, series_at_zero S, fun _ => fog_same_refl _⟩

private lemma soft_one {S : Series p X D} {n : ℕ} {d : D} : S.softAt n d 1 :=
  ⟨1, series_at_one S, fun _ => fog_same_refl _⟩

private lemma soft_tiny {S : Series p X D} {n : ℕ} {d : D} {f : X → ℂ}
    (hf : ∀ x, p.B (n : ℤ) (f x)) : S.softAt n d f :=
  ⟨0, series_at_zero S, fun x => fog_same_from (hf x) fog_B_zero⟩

private lemma soft_add {S : Series p X D} {n : ℕ} {d : D} {f g : X → ℂ}
    (hf : S.softAt n d f) (hg : S.softAt n d g) : S.softAt n d (f + g) := by
  obtain ⟨f', hf', h1⟩ := hf
  obtain ⟨g', hg', h2⟩ := hg
  exact ⟨f' + g', S.addAt hf' hg', fun x => fog_same_add (h1 x) (h2 x)⟩

private lemma soft_smul {S : Series p X D} {n : ℕ} {d : D} {f : X → ℂ} {a : ℂ}
    (hf : S.softAt n d f) (ha : p.B 0 a) : S.softAt n d (a • f) := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨a • g, series_at_smul hg ha, fun x => fog_same_smul ha (h x)⟩

private lemma soft_mul {S : Series p X D} {n : ℕ} {d e : D} {f g : X → ℂ}
    (hf : S.softAt n d f) (hg : S.softAt n e g) : S.softAt n (d + e) (f * g) := by
  have hv : ∀ x, p.B 0 (f x) := soft_valid hf
  obtain ⟨f', hf', h1⟩ := hf
  obtain ⟨g', hg', h2⟩ := hg
  exact ⟨f' * g', S.mulAt hf' hg', fun x => fog_same_mul (hv x) (S.valid hg' x) (h1 x) (h2 x)⟩

private lemma soft_pow {S : Series p X D} {n : ℕ} {d : D} {f : X → ℂ}
    (hf : S.softAt n d f) (k : ℕ) : S.softAt n (k • d) (f ^ k) := by
  induction k with
  | zero => simpa using (soft_one (S := S) (n := n) (d := 0))
  | succ k ih =>
    rw [pow_succ, succ_nsmul]
    exact soft_mul ih hf

private lemma soft_near {S : Series p X D} {n : ℕ} {d : D} {f g : X → ℂ}
    (hf : S.softAt n d f) (h : ∀ x, p.Same (n : ℤ) (g x) (f x)) : S.softAt n d g := by
  obtain ⟨u, hu, hfu⟩ := hf
  exact ⟨u, hu, fun x => fog_same_trans (h x) (hfu x)⟩

private lemma soft_inflate {S : Series p X D} {n : ℕ} {d e : D} {f : X → ℂ}
    (hf : S.softAt n d f) (h : d ≤ e) : S.softAt n e f := by
  obtain ⟨g, hg, hs⟩ := hf
  exact ⟨g, S.inflate hg h, hs⟩

private lemma pack_add {At : D → (X → ℂ) → Prop}
    (hadd : ∀ {d f g}, At d f → At d g → At d (f + g))
    {d : D} {b f g : X → ℂ}
    (hf : PackAt p At d b f) (hg : PackAt p At d b g) : PackAt p At d b (f + g) :=
  ⟨hf.1, hf.2.1, by rw [mul_add]; exact hadd hf.2.2 hg.2.2⟩

private lemma pack_smul {At : D → (X → ℂ) → Prop}
    (hsmul : ∀ {d f} {a : ℂ}, At d f → p.B 0 a → At d (a • f))
    {d : D} {b f : X → ℂ} {a : ℂ}
    (hf : PackAt p At d b f) (ha : p.B 0 a) : PackAt p At d b (a • f) :=
  ⟨hf.1, hf.2.1, by rw [mul_smul_comm]; exact hsmul hf.2.2 ha⟩

private lemma pack_zero {At : D → (X → ℂ) → Prop}
    (hsmul : ∀ {d f} {a : ℂ}, At d f → p.B 0 a → At d (a • f))
    {d : D} {b : X → ℂ} (h0 : PackAt p At d b 1) : PackAt p At d b 0 := by
  have := pack_smul hsmul h0 fog_B_zero
  simpa using this

private lemma pack_mul {At : D → (X → ℂ) → Prop}
    (hmul : ∀ {d e f g}, At d f → At e g → At (d + e) (f * g))
    {d e : D} {a b f g : X → ℂ}
    (hf : PackAt p At d a f) (hg : PackAt p At e b g) :
    PackAt p At (d + e) (a * b) (f * g) :=
  ⟨fun x => fog_T_mul0 (hf.1 x) (hg.1 x), hmul hf.2.1 hg.2.1,
    by
      have heq : (a * b) * (f * g) = (a * f) * (b * g) := by funext x; dsimp; ring
      rw [heq]; exact hmul hf.2.2 hg.2.2⟩

private lemma pack_one_of {At : D → (X → ℂ) → Prop} {d : D} {b f : X → ℂ}
    (hf : PackAt p At d b f) : PackAt p At d b 1 :=
  ⟨hf.1, hf.2.1, by simpa using hf.2.1⟩

private lemma pack_pow_soft {S : Series p X D} {n : ℕ} {d : D} {b f : X → ℂ}
    (hf : PackAt p (S.softAt n) d b f) (k : ℕ) :
    PackAt p (S.softAt n) (k • d) (b ^ k) (f ^ k) := by
  induction k with
  | zero =>
    refine ⟨fun _ => fog_T_one, soft_one, ?_⟩
    simpa using (soft_one (S := S) (n := n) (d := 0))
  | succ k ih =>
    rw [pow_succ, pow_succ, succ_nsmul]
    exact pack_mul soft_mul ih hf

private lemma pack_pow_of_le_soft {S : Series p X D} {n : ℕ} {d : D} {b f : X → ℂ}
    (hf : PackAt p (S.softAt n) d b f) {i k : ℕ} (hi : i ≤ k) :
    PackAt p (S.softAt n) (k • d) (b ^ k) (f ^ i) := by
  have h1 : PackAt p (S.softAt n) (i • d) (b ^ i) (f ^ i) := pack_pow_soft hf i
  have h2 : PackAt p (S.softAt n) ((k - i) • d) (b ^ (k - i)) 1 := by
    have := pack_pow_soft (pack_one_of hf) (k - i)
    simpa using this
  have hmul := pack_mul soft_mul h1 h2
  have hb : b ^ i * b ^ (k - i) = b ^ k := by rw [← pow_add, Nat.add_sub_cancel' hi]
  have hd : i • d + (k - i) • d = k • d := by rw [← add_nsmul, Nat.add_sub_cancel' hi]
  rw [hb, hd, mul_one] at hmul
  exact hmul

private lemma hull_pack_pull {M : (X → ℂ) → Prop} {f : X → ℂ} (hf : Hull p M f)
    (k : Y → X) {At : E → (Y → ℂ) → Prop}
    (hadd : ∀ {e u v}, At e u → At e v → At e (u + v))
    (hsmul : ∀ {e u} {a : ℂ}, At e u → p.B 0 a → At e (a • u))
    {e : E} {b : Y → ℂ} (h0 : PackAt p At e b 1)
    (step : ∀ {a}, M a → PackAt p At e b (a ∘ k)) : PackAt p At e b (f ∘ k) := by
  induction hf with
  | zero => exact pack_zero hsmul h0
  | basic h => exact step h
  | add _ _ ih1 ih2 => exact pack_add hadd ih1 ih2
  | smul _ ha ih => exact pack_smul hsmul ih ha

private lemma hull_decode {M : (X → ℂ) → Prop} {f : X → ℂ} (hf : Hull p M f)
    [Fintype Y] (k : Y → X → ℂ)
    (step : ∀ a, M a → ∃ c : Y → ℂ, (∀ y, p.B 0 (c y)) ∧ a = ∑ y, c y • k y) :
    ∃ c : Y → ℂ, (∀ y, p.B 0 (c y)) ∧ f = ∑ y, c y • k y := by
  induction hf with
  | zero => exact ⟨0, fun _ => fog_B_zero, by simp⟩
  | basic h => exact step _ h
  | add _ _ ih1 ih2 =>
    obtain ⟨a, ha, rfl⟩ := ih1
    obtain ⟨b, hb, rfl⟩ := ih2
    exact ⟨a + b, fun y => fog_B_add (ha y) (hb y), by simp [add_smul, Finset.sum_add_distrib]⟩
  | @smul _ b _ hb ih =>
    obtain ⟨a, ha, rfl⟩ := ih
    exact ⟨fun y => b * a y, fun y => fog_B_lmul hb (ha y), by simp [Finset.smul_sum, mul_smul]⟩

private lemma tensor_of_row_column [Finite X] [Finite Y]
    (S : Series p X D) (T : Series p Y E) (d : D) (e : E) (m : X × Y → ℂ)
    (sat : ∀ (f : X → ℂ) (a : ℂ), S.At d f → (∀ x, p.B 0 (a * f x)) → S.At d (a • f))
    (row : ∀ x, T.At e (fun y => m (x, y)))
    (col : ∀ y, S.At d (fun x => m (x, y))) :
    tensorAt S T (d, e) m := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  suffices ∀ z : Finset X, (∀ x ∉ z, ∀ y, m (x, y) = 0) → tensorAt S T (d, e) m from
    this Finset.univ (by simp)
  intro z
  induction z using Finset.strongInductionOn generalizing m with
  | _ z ih =>
    intro van
    by_cases h : m = 0
    · rw [h]; exact Hull.zero
    obtain ⟨j, hj⟩ : ∃ t, m t ≠ 0 := by by_contra! k; exact h (funext k)
    obtain ⟨⟨a, b⟩, _, mx⟩ := Finset.exists_max_image Finset.univ
      (fun i => p.v (m i)) ⟨j, Finset.mem_univ _⟩
    have pos : 0 < p.v (m (a, b)) := lt_of_lt_of_le (p.v.pos hj) (mx _ (Finset.mem_univ _))
    have nz : m (a, b) ≠ 0 := fun heq => pos.ne (by rw [heq, map_zero])
    have az : a ∈ z := by by_contra hna; exact nz (van a hna _)
    let f : X → ℂ := (m (a, b))⁻¹ • fun x => m (x, b)
    let g : Y → ℂ := fun y => m (a, y)
    have hg : T.At e g := row a
    have hf : S.At d f := sat (fun x => m (x, b)) (m (a, b))⁻¹ (col b) fun x => by
      rw [fog_b0_iff, map_mul, map_inv₀]
      exact (inv_mul_le_one₀ pos).mpr (mx _ (Finset.mem_univ _))
    let c : X × Y → ℂ := fun t => f t.1 * g t.2
    rw [← sub_add_cancel m c]
    refine Hull.add (ih (z.erase a) (Finset.erase_ssubset az) (m - c) ?_ ?_ ?_)
      (Hull.basic ⟨f, g, hf, hg, rfl⟩)
    · intro x
      have hsub : (fun y => (m - c) (x, y)) = (fun y => m (x, y)) - f x • g := by
        funext y; simp [c, smul_eq_mul]
      rw [hsub]
      have hfval : p.B 0 (f x) := by
        have hfx := S.valid hf x; exact hfx
      exact series_at_sub (row x) (series_at_smul hg hfval)
    · intro y
      have hsub : (fun x => (m - c) (x, y)) = (fun x => m (x, y)) - g y • f := by
        funext x; simp [c, smul_eq_mul, mul_comm]
      rw [hsub]
      exact series_at_sub (col y) (series_at_smul hf (T.valid hg y))
    · intro x hx y
      simp only [Finset.mem_erase, not_and_or, not_not] at hx
      rcases hx with hxa | hxz
      · simp [c, f, g, hxa, nz]
      · simp [c, f, van x hxz]

end SeriesHelpers

private lemma descend_proof {p : Fog} {J R I : Type*} [Fintype J] [Fintype R]
    (K : Subfield ℂ) (hcard : Fintype.card J < Fintype.card R)
    (s : R → ℂ) (sb : ∀ t, p.B 0 (s t)) (sk : ∀ t, s t ∈ K)
    (sep : ∀ t t', t ≠ t' → p.Tight 0 (s t - s t'))
    (S : Finset I) (A : J → I → ℂ) (hA : ∀ j i, A j i ∈ K)
    (x : I → ℂ) (hx : ∀ j, p.B 0 (∑ i ∈ S, A j i * x i)) :
    ∃ y : I → ℂ, (∀ i, y i ∈ K) ∧
      (∀ j, p.B 0 (∑ i ∈ S, A j i * y i)) ∧
      (∀ j, p.Tight 0 (∑ i ∈ S, A j i * x i) → p.Tight 0 (∑ i ∈ S, A j i * y i)) := by
  classical
  induction S using Finset.induction_on generalizing A with
  | empty => exact ⟨0, fun _ => K.zero_mem, by simpa using (fun _ => fog_B_zero), by simp⟩
  | @insert k S hk ih =>
    by_cases h : ∀ j, A j k = 0
    · simp only [Finset.sum_insert hk, h, zero_mul, zero_add] at hx ⊢
      exact ih A hA hx
    push Not at h
    obtain ⟨j, hj⟩ := h
    obtain ⟨r, _, hr⟩ := Finset.exists_max_image Finset.univ
      (fun t => p.v (A t k)) ⟨j, Finset.mem_univ _⟩
    have vr : 0 < p.v (A r k) := lt_of_lt_of_le (p.v.pos hj) (hr _ (Finset.mem_univ _))
    have er : A r k ≠ 0 := fun heq => vr.ne (by rw [heq, map_zero])
    let b : J → ℂ := fun t => A t k / A r k
    have vb (t : J) : p.B 0 (b t) := by
      rw [fog_b0_iff]; dsimp [b]; rw [map_div₀]
      exact (div_le_one vr).2 (hr _ (Finset.mem_univ _))
    let C : J → I → ℂ := fun t i => A t i - b t * A r i
    let L : J → (I → ℂ) → ℂ := fun t z => ∑ i ∈ insert k S, A t i * z i
    let R' : J → (I → ℂ) → ℂ := fun t z => ∑ i ∈ S, C t i * z i
    have eqn (t : J) (z : I → ℂ) : L t z = R' t z + b t * L r z := by
      have van : C t k = 0 := by dsimp [C, b]; rw [div_mul_cancel₀ _ er, sub_self]
      have hsum : R' t z = ∑ i ∈ insert k S, C t i * z i := by
        simp [Finset.sum_insert hk, van, R']
      rw [hsum]
      simp only [C, L, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sub_add_cancel]
    have vx (t : J) : p.B 0 (R' t x) := by
      rw [eq_sub_of_add_eq (eqn t x).symm]
      exact fog_B_sub (hx t) (fog_B_lmul (vb t) (hx r))
    obtain ⟨z, kz, vz, ez⟩ := ih C
      (fun t i => K.sub_mem (hA t i) (K.mul_mem (K.div_mem (hA t k) (hA r k)) (hA r i))) vx
    obtain ⟨u, ok⟩ := choose_shift hcard s sb sep (fun t => R' t z) b vz vb
    let r0 : ℂ := ∑ i ∈ S, A r i * z i
    have hr0 : r0 ∈ K := K.sum_mem fun i _ => K.mul_mem (hA r i) (kz i)
    let y : I → ℂ := fun i => if i = k then (s u - r0) / A r k else z i
    have py (t : J) : L t y = R' t z + b t * s u := by
      rw [eqn]
      have hsh {f : I → ℂ} : ∑ i ∈ S, f i * y i = ∑ i ∈ S, f i * z i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [y, show i ≠ k from fun e => hk (e ▸ hi)]
      have hLr : L r y = s u := by
        unfold L
        rw [Finset.sum_insert hk, hsh]
        rw [show y k = (s u - r0) / A r k by simp [y], mul_div_cancel₀ _ er]
        exact sub_add_cancel _ _
      rw [hLr]; unfold R'; rw [hsh]
    refine ⟨y, ?_, ?_, ?_⟩
    · intro i
      dsimp [y]
      split_ifs
      · exact K.div_mem (K.sub_mem (sk u) hr0) (hA r k)
      · exact kz i
    · intro t
      change p.B 0 (L t y)
      rw [py]
      exact fog_B_add (vz t) (fog_B_lmul (vb t) (sb u))
    · intro t
      change p.Tight 0 (L t x) → p.Tight 0 (L t y)
      rw [py, eqn t x]
      intro hlt
      exact ok t ((tight_pick (vx t) (vb t) (hx r) hlt).imp_left (ez t))

end Conjectures.Bsd.UpperAirSubsP373CrystalHullPullDescentAux

theorem Conjectures.Bsd.UpperAirSubsP373CrystalHullPullDescent :
    Conjectures.Bsd.UpperAirSubsV1.Crystal.CrystalHullPullDescentProp := by
  open Conjectures.Bsd.UpperAirSubsV1.Crystal
    Conjectures.Bsd.UpperAirSubsP373CrystalHullPullDescentAux in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p X Y _ M k f hf step
    exact hull_decode hf k step
  · intro p X Y D E _ _ _ _ _ _ _ _ _ _ S T d e m sat row col
    exact tensor_of_row_column S T d e m sat row col
  · intro p X Y Z D E F _ _ _ _ _ _ _ _ _ _ _ _ S T U d e x y i j h1 h2
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    refine ⟨a * b, fun f hf => ?_⟩
    have h0 : PackAt p U.At (i + j) (a * b) 1 := by
      have := pack_mul U.mulAt (ha 1 (series_at_one S)) (hb 1 (series_at_one T))
      simpa using this
    refine hull_pack_pull hf (fun t => (x t, y t)) U.addAt
      (fun hu hca => series_at_smul hu hca) h0 ?_
    rintro _ ⟨g1, g2, hg1, hg2, rfl⟩
    exact pack_mul U.mulAt (ha g1 hg1) (hb g2 hg2)
  · intro p X Y D E _ _ _ _ _ _ _ _ S T d e e' k n u hpull hlow hu
    obtain ⟨a, ha⟩ := hpull
    obtain ⟨b, hb_t, hb_mem, hb_mul⟩ := hu
    have hpack_u : PackAt p (T.softAt n) e' b (u ∘ k) := ⟨hb_t, hb_mem, hb_mul⟩
    have hall (i : ℕ) : PackAt p (T.softAt n) (n • e') (b ^ n) ((u ∘ k) ^ i) := by
      rcases le_total i n with hi | hi
      · exact pack_pow_of_le_soft hpack_u hi
      · have hz := pack_pow_soft hpack_u n
        refine ⟨hz.1, hz.2.1, soft_tiny fun x => ?_⟩
        have hbn : p.B 0 ((b ^ n) x) := fog_B_mono (le_of_eq (hz.1 x)) le_rfl
        have hu_pow : p.B (i * 1) ((u (k x)) ^ i) := fog_B_pow (hlow (k x)) i
        have hi_ge : (n : ℤ) ≤ (i : ℤ) * 1 := by omega
        exact fog_B_lmul hbn (fog_B_mono hu_pow hi_ge)
    refine ⟨a * b ^ n, fun g hg => ?_⟩
    have h0 : PackAt p (T.softAt n) (e + n • e') (a * b ^ n) 1 := by
      have := pack_mul soft_mul (ha 1 (series_at_one S)) (hall 0)
      simpa using this
    refine hull_pack_pull hg k soft_add (fun hw hca => soft_smul hw hca) h0 ?_
    rintro _ ⟨f, i, hf, rfl⟩
    exact pack_mul soft_mul (ha f hf) (hall i)
  · intro p J R I _ _ K hcard s sb sk sep S A hA x hx
    exact descend_proof K hcard s sb sk sep S A hA x hx
