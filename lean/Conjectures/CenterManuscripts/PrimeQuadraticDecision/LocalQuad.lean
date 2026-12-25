import Mathlib
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.QuadRank

/-!
# LocalQuad

1. 1-variable Hensel lifting for integer quadratics modulo arbitrary powers `q^m`.
2. Local solvability at primes `q ∤ 2 * Δ * N` (via pigeonhole on squares in `ZMod q`).
3. Lifting a local solution modulo `q^(4 * v_q(M₀) + 1)` to modulo arbitrary `q^m`.
4. Weak approximation via stereographic projection from a `ℚ`-point + CRT:
   given a `ℚ`-solution and solutions mod `q^m` for all `q ∈ P`, produces a `ℚ`-solution
   whose denominator is coprime to every `q ∈ P`.
-/

namespace PrimeQuadraticDecision

section Hensel

/-- 1-variable Hensel lifting for `a t^2 + b t + c ≡ 0 (mod q^m)`:
if `q^(2k+1) ∣ c` and `¬ q^(k+1) ∣ b`, then for every `m`, there is `t : ℤ` with
`q^(k+1) ∣ t` and `q^m ∣ (a * t^2 + b * t + c)`. -/
lemma hensel_quad_int {q : ℕ} (hq : q.Prime) (a b c : ℤ) (k : ℕ)
    (hc : ((q : ℤ) ^ (2 * k + 1)) ∣ c) (hb : ¬ ((q : ℤ) ^ (k + 1)) ∣ b) :
    ∀ m : ℕ, ∃ t : ℤ, ((q : ℤ) ^ (k + 1)) ∣ t ∧ ((q : ℤ) ^ m) ∣ (a * t ^ 2 + b * t + c) := by
  -- Find the exact exponent e ≤ k with q^e ∣ b and ¬ q^(e+1) ∣ b
  have hex : ∃ e : ℕ, e ≤ k ∧ ((q : ℤ) ^ e) ∣ b ∧ ¬ ((q : ℤ) ^ (e + 1)) ∣ b := by
    have h0 : ((q : ℤ) ^ 0) ∣ b := by simp
    -- Induct on k
    induction k with
    | zero => exact ⟨0, le_rfl, h0, hb⟩
    | succ k' ih =>
      by_cases h1 : ((q : ℤ) ^ (k' + 1)) ∣ b
      · exact ⟨k' + 1, le_rfl, h1, hb⟩
      · obtain ⟨e, he, hd1, hd2⟩ := ih (dvd_trans (pow_dvd_pow (q : ℤ) (by omega)) hc) h1
        exact ⟨e, by omega, hd1, hd2⟩
  obtain ⟨e, he_le, hb_dvd, hb_ndvd⟩ := hex
  obtain ⟨b', hb'⟩ := hb_dvd
  have hqb'_cop : IsCoprime (q : ℤ) b' := by
    have hnd : ¬ (q : ℤ) ∣ b' := by
      intro hd
      apply hb_ndvd
      obtain ⟨r, hr⟩ := hd
      refine ⟨r, ?_⟩
      rw [hb', hr, pow_succ]; ring
    have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    exact hqp.coprime_iff_not_dvd.mpr hnd
  -- Induct on n to get t_n with q^(k+1) ∣ t_n and q^(2k + 1 + n) ∣ f(t_n)
  have hstep : ∀ n : ℕ, ∃ t : ℤ, ((q : ℤ) ^ (k + 1)) ∣ t ∧
      ((q : ℤ) ^ (2 * k + 1 + n)) ∣ (a * t ^ 2 + b * t + c) := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, dvd_zero _, ?_⟩
      simpa using hc
    | succ n ih =>
      obtain ⟨t, ht_dvd, hf_dvd⟩ := ih
      obtain ⟨r, hr⟩ := hf_dvd
      -- Choose s : ℤ such that b' * s + r ≡ 0 (mod q)
      obtain ⟨u, v, huv⟩ := hqb'_cop
      let s : ℤ := -(v * r)
      have hbs : (q : ℤ) ∣ (b' * s + r) := by
        refine ⟨u * r, ?_⟩
        dsimp [s]
        linear_combination r * huv.symm
      obtain ⟨w, hw⟩ := hbs
      let t' : ℤ := t + s * (q : ℤ) ^ (2 * k + 1 + n - e)
      have hexp1 : k + 1 ≤ 2 * k + 1 + n - e := by omega
      have ht'_dvd : ((q : ℤ) ^ (k + 1)) ∣ t' := by
        refine dvd_add ht_dvd (dvd_mul_of_dvd_right (pow_dvd_pow (q : ℤ) hexp1) s)
      refine ⟨t', ht'_dvd, ?_⟩
      have hpow_e : (q : ℤ) ^ e * (q : ℤ) ^ (2 * k + 1 + n - e) = (q : ℤ) ^ (2 * k + 1 + n) := by
        rw [← pow_add]; congr 1; omega
      have hpow_sq : (q : ℤ) ^ (2 * k + 1 + (n + 1)) ∣ ((q : ℤ) ^ (2 * k + 1 + n - e)) ^ 2 := by
        rw [← pow_mul]
        exact pow_dvd_pow (q : ℤ) (by omega)
      have hpow_cross : (q : ℤ) ^ (2 * k + 1 + (n + 1)) ∣ (t * (q : ℤ) ^ (2 * k + 1 + n - e)) := by
        obtain ⟨t₀, ht₀⟩ := ht_dvd
        rw [ht₀]
        have hmul : (q : ℤ) ^ (k + 1) * t₀ * (q : ℤ) ^ (2 * k + 1 + n - e) =
            t₀ * (q : ℤ) ^ ((k + 1) + (2 * k + 1 + n - e)) := by rw [pow_add]; ring
        rw [hmul]
        exact dvd_mul_of_dvd_right (pow_dvd_pow (q : ℤ) (by omega)) t₀
      have hexp_f : a * t' ^ 2 + b * t' + c =
          (a * t ^ 2 + b * t + c) + b * (s * (q : ℤ) ^ (2 * k + 1 + n - e)) +
          2 * a * s * (t * (q : ℤ) ^ (2 * k + 1 + n - e)) +
          a * s ^ 2 * ((q : ℤ) ^ (2 * k + 1 + n - e)) ^ 2 := by
        dsimp [t']; ring
      rw [hexp_f]
      have hmain : (q : ℤ) ^ (2 * k + 1 + (n + 1)) ∣
          ((a * t ^ 2 + b * t + c) + b * (s * (q : ℤ) ^ (2 * k + 1 + n - e))) := by
        rw [hr, hb']
        have heq : (q : ℤ) ^ (2 * k + 1 + n) * r +
            (q : ℤ) ^ e * b' * (s * (q : ℤ) ^ (2 * k + 1 + n - e)) =
            (q : ℤ) ^ (2 * k + 1 + n) * (b' * s + r) := by
          linear_combination b' * s * hpow_e
        rw [heq, hw]
        refine ⟨w, ?_⟩
        rw [show 2 * k + 1 + (n + 1) = (2 * k + 1 + n) + 1 by omega, pow_succ]
        ring
      exact dvd_add (dvd_add hmain (dvd_mul_of_dvd_right hpow_cross _))
        (dvd_mul_of_dvd_right hpow_sq _)
  intro m
  obtain ⟨t, ht, hf⟩ := hstep m
  exact ⟨t, ht, dvd_trans (pow_dvd_pow (q : ℤ) (by omega)) hf⟩

/-- Varying coordinate `j` of `quadEvalInt p x`:
`quadEvalInt p (x + t • e_j) = a * t^2 + b * t + quadEvalInt p x`, where
`2 * b = 2 * (∑ k, quadMat p j k * x k + quadLin p j)`. -/
lemma quadEvalInt_shift_coord (p : QuadInput) (x : Fin p.1 → ℤ) (j : Fin p.1) (t : ℤ) :
    2 * quadEvalInt p (fun i => x i + if i = j then t else 0) =
      quadMat p j j * t ^ 2 +
      2 * (∑ k : Fin p.1, quadMat p j k * x k + quadLin p j) * t +
      2 * quadEvalInt p x := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [quadEvalInt_cast, quadEvalInt_cast, quadEval_one_eq, quadEval_one_eq]
  have h1 := two_mul_quadEval_zero p (fun i => ((x i + if i = j then t else 0 : ℤ) : ℚ))
  have h2 := two_mul_quadEval_zero p (fun i => (x i : ℚ))
  have hq_diff :
      (∑ i : Fin p.1, ∑ k : Fin p.1,
        (quadMat p i k : ℚ) * ((x i : ℚ) + if i = j then (t : ℚ) else 0) *
          ((x k : ℚ) + if k = j then (t : ℚ) else 0)) -
      (∑ i : Fin p.1, ∑ k : Fin p.1, (quadMat p i k : ℚ) * (x i : ℚ) * (x k : ℚ)) =
      (quadMat p j j : ℚ) * (t : ℚ) ^ 2 +
      2 * (∑ k : Fin p.1, (quadMat p j k : ℚ) * (x k : ℚ)) * (t : ℚ) := by
    have hsp : ∀ i k : Fin p.1,
        (quadMat p i k : ℚ) * ((x i : ℚ) + if i = j then (t : ℚ) else 0) *
          ((x k : ℚ) + if k = j then (t : ℚ) else 0) =
        (quadMat p i k : ℚ) * (x i : ℚ) * (x k : ℚ) +
        (if i = j then (quadMat p j k : ℚ) * (x k : ℚ) * (t : ℚ) else 0) +
        (if k = j then (quadMat p j i : ℚ) * (x i : ℚ) * (t : ℚ) else 0) +
        (if i = j ∧ k = j then (quadMat p j j : ℚ) * (t : ℚ) ^ 2 else 0) := by
      intro i k
      by_cases hi : i = j <;> by_cases hk : k = j
      · subst hi hk; simp; ring
      · subst hi; simp [hk]; ring
      · subst hk; simp [hi]; rw [quadMat_symm p i k]; ring
      · simp [hi, hk]
    simp_rw [hsp, Finset.sum_add_distrib]
    have ht1 : ∑ i : Fin p.1, ∑ k : Fin p.1,
        (if i = j then (quadMat p j k : ℚ) * (x k : ℚ) * (t : ℚ) else 0) =
        (∑ k : Fin p.1, (quadMat p j k : ℚ) * (x k : ℚ)) * (t : ℚ) := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ j) h
    have ht2 : ∑ i : Fin p.1, ∑ k : Fin p.1,
        (if k = j then (quadMat p j i : ℚ) * (x i : ℚ) * (t : ℚ) else 0) =
        (∑ i : Fin p.1, (quadMat p j i : ℚ) * (x i : ℚ)) * (t : ℚ) := by
      rw [Finset.sum_comm, Finset.sum_eq_single j]
      · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ j) h
    have ht3 : ∑ i : Fin p.1, ∑ k : Fin p.1,
        (if i = j ∧ k = j then (quadMat p j j : ℚ) * (t : ℚ) ^ 2 else 0) =
        (quadMat p j j : ℚ) * (t : ℚ) ^ 2 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [ht1, ht2, ht3]; ring
  have hl_diff :
      (∑ i : Fin p.1, (quadLin p i : ℚ) * ((x i : ℚ) + if i = j then (t : ℚ) else 0)) -
      (∑ i : Fin p.1, (quadLin p i : ℚ) * (x i : ℚ)) = (quadLin p j : ℚ) * (t : ℚ) := by
    have hsp : ∀ i : Fin p.1,
        (quadLin p i : ℚ) * ((x i : ℚ) + if i = j then (t : ℚ) else 0) =
        (quadLin p i : ℚ) * (x i : ℚ) + (if i = j then (quadLin p j : ℚ) * (t : ℚ) else 0) := by
      intro i; by_cases hi : i = j
      · subst hi; simp; ring
      · simp [hi]
    simp_rw [hsp, Finset.sum_add_distrib]
    simp
  have hcast_pt : ∀ i, ((x i + if i = j then t else 0 : ℤ) : ℚ) =
      (x i : ℚ) + if i = j then (t : ℚ) else 0 := fun i => by split_ifs <;> simp
  simp_rw [hcast_pt] at h1 ⊢
  linarith

/-- Integer quadratic coefficient `quadMat p j j` is always even (sum of `2 * w` on diagonal),
so `quadEvalInt p (x + t • e_j) = a_j * t^2 + b_j * t + quadEvalInt p x` in `ℤ`. -/
lemma two_dvd_quadMat_diag (p : QuadInput) (j : Fin p.1) : 2 ∣ quadMat p j j := by
  unfold quadMat
  have h : (p.2.map (fun t =>
      (if t.2.1 = j.1 + 1 ∧ t.2.2 = j.1 + 1 then t.1 else 0) +
      (if t.2.1 = j.1 + 1 ∧ t.2.2 = j.1 + 1 then t.1 else 0))).sum =
      2 * (p.2.map (fun t => if t.2.1 = j.1 + 1 ∧ t.2.2 = j.1 + 1 then t.1 else 0)).sum := by
    induction p.2 with
    | nil => simp
    | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [h]
  exact dvd_mul_right 2 _

/-- Multivariable Hensel lifting for `quadEvalInt p`:
if `x₀ : Fin p.1 → ℤ` satisfies `q^(2k+1) ∣ quadEvalInt p x₀` and some coordinate `j` has
`¬ q^(k+1) ∣ (∑ r, quadMat p j r * x₀ r + quadLin p j)`, then for every `m`, there is
`x : Fin p.1 → ℤ` with `q^m ∣ quadEvalInt p x` and `∀ i, q^(k+1) ∣ (x i - x₀ i)`. -/
lemma hensel_quad_multi {q : ℕ} (hq : q.Prime) (p : QuadInput) (x₀ : Fin p.1 → ℤ)
    (j : Fin p.1) (k : ℕ)
    (hc : ((q : ℤ) ^ (2 * k + 1)) ∣ quadEvalInt p x₀)
    (hb : ¬ ((q : ℤ) ^ (k + 1)) ∣ (∑ r : Fin p.1, quadMat p j r * x₀ r + quadLin p j)) :
    ∀ m : ℕ, ∃ x : Fin p.1 → ℤ,
      ((q : ℤ) ^ m) ∣ quadEvalInt p x ∧ ∀ i, ((q : ℤ) ^ (k + 1)) ∣ (x i - x₀ i) := by
  obtain ⟨a, ha⟩ := two_dvd_quadMat_diag p j
  let b : ℤ := ∑ r : Fin p.1, quadMat p j r * x₀ r + quadLin p j
  intro m
  obtain ⟨t, ht_dvd, hf_dvd⟩ := hensel_quad_int hq a b (quadEvalInt p x₀) k hc hb m
  refine ⟨fun i => x₀ i + if i = j then t else 0, ?_, ?_⟩
  · have h2 := quadEvalInt_shift_coord p x₀ j t
    have heq : quadEvalInt p (fun i => x₀ i + if i = j then t else 0) =
        a * t ^ 2 + b * t + quadEvalInt p x₀ := by
      dsimp [b]
      rw [ha] at h2
      linarith
    rwa [heq]
  · intro i
    by_cases hi : i = j
    · subst hi; simpa using ht_dvd
    · simp [hi]

end Hensel

section UnramifiedLocal

/-- Pigeonhole on `ZMod q` (`q` odd prime): `c₁ y₁^2 + c₂ y₂^2 = N` always has a solution
when `c₁ ≠ 0` and `c₂ ≠ 0` in `ZMod q`. -/
lemma zmod_two_squares_sol {q : ℕ} (hq : q.Prime) (hodd : Odd q)
    (c₁ c₂ N : ZMod q) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    ∃ y₁ y₂ : ZMod q, c₁ * y₁ ^ 2 + c₂ * y₂ ^ 2 = N := by
  have : Fact q.Prime := ⟨hq⟩
  -- Map `y ↦ y^2` on `ZMod q` is 2-to-1 on nonzero elements, so its image has card `(q + 1) / 2`
  have hsq_card : (Finset.univ.image (fun y : ZMod q => y ^ 2)).card = (q + 1) / 2 := by
    let S := Finset.univ.image (fun y : ZMod q => y ^ 2)
    have h0 : (0 : ZMod q) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
    let S' := S.erase 0
    have hcard_S : S.card = S'.card + 1 := (Finset.card_erase_add_one h0).symm
    -- Every nonzero element of S has exactly 2 preimages in (ZMod q) \ {0}
    have hfib : ∀ s ∈ S', (Finset.univ.filter (fun y : ZMod q => y ^ 2 = s)).card = 2 := by
      intro s hs
      have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hs).2
      have hy0 : y ≠ 0 := fun h => hs0 (by rw [← hy, h]; simp)
      have hne : y ≠ -y := by
        intro heq
        have h2y : (2 : ZMod q) * y = 0 := by linear_combination heq
        have h2ne : (2 : ZMod q) ≠ 0 := by
          intro h20
          have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h20
          have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2dvd
          subst hq2; exact (Nat.not_odd_iff_even.mpr even_two) hodd
        exact hy0 ((mul_eq_zero.mp h2y).resolve_left h2ne)
      have hset : Finset.univ.filter (fun z : ZMod q => z ^ 2 = s) = {y, -y} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, ← hy, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hset, Finset.card_pair hne]
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fun y : ZMod q => y ^ 2)
      (s := Finset.univ.erase (0 : ZMod q)) (t := S') (by
        intro y hy
        have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
        refine Finset.mem_erase.mpr ⟨pow_ne_zero 2 hy0,
          Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩⟩)
    have hsum2 : ∑ s ∈ S', ({y ∈ Finset.univ.erase (0 : ZMod q) | y ^ 2 = s}).card = 2 * S'.card := by
      have hcongr : ∀ s ∈ S', ({y ∈ Finset.univ.erase (0 : ZMod q) | y ^ 2 = s}).card = 2 := by
        intro s hs
        trans (Finset.univ.filter (fun y : ZMod q => y ^ 2 = s)).card
        · congr 1
          ext y
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
          exact ⟨fun h => h.2, fun h => ⟨fun h0 => hs0 (by rw [← h, h0]; simp), h⟩⟩
        · exact hfib s hs
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hsum
    obtain ⟨m, hm⟩ := hodd
    change S.card = (q + 1) / 2
    omega
  let A := (Finset.univ.image (fun y : ZMod q => y ^ 2)).image (fun s => c₁ * s)
  let B := (Finset.univ.image (fun y : ZMod q => y ^ 2)).image (fun s => N - c₂ * s)
  have hA : A.card = (q + 1) / 2 := by
    rw [Finset.card_image_of_injective _ (mul_right_injective₀ hc₁), hsq_card]
  have hB : B.card = (q + 1) / 2 := by
    have hinj : Function.Injective (fun s : ZMod q => N - c₂ * s) := fun s₁ s₂ h => by
      have : c₂ * s₁ = c₂ * s₂ := by linear_combination -h
      exact mul_left_cancel₀ hc₂ this
    rw [Finset.card_image_of_injective _ hinj, hsq_card]
  have hnot_disj : ¬ Disjoint A B := by
    intro hdisj
    have hle : (A ∪ B).card ≤ Fintype.card (ZMod q) := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hA, hB, ZMod.card] at hle
    obtain ⟨k, hk⟩ := hodd
    omega
  obtain ⟨z, hzA, hzB⟩ := Finset.not_disjoint_iff.mp hnot_disj
  obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hzA
  obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp hs₁
  obtain ⟨s₂, hs₂, hzB'⟩ := Finset.mem_image.mp hzB
  obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp hs₂
  exact ⟨y₁, y₂, by linear_combination -hzB'⟩

/-- Any nondegenerate symmetric matrix `A : Fin r → Fin r → ZMod q` (`r ≥ 2`, `q` odd prime,
`det A ≠ 0`) represents every `N : ZMod q`. -/
lemma zmod_quad_surj {q r : ℕ} (hq : q.Prime) (hodd : Odd q) (hr : 2 ≤ r)
    (A : Matrix (Fin r) (Fin r) (ZMod q)) (hAsym : ∀ i j, A i j = A j i) (hdet : A.det ≠ 0)
    (N : ZMod q) :
    ∃ y : Fin r → ZMod q, ∑ i, ∑ j, A i j * y i * y j = N := by
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h20
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h20
    have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2dvd
    subst hq2; exact (Nat.not_odd_iff_even.mpr even_two) hodd
  by_cases hdiag : ∃ i : Fin r, A i i ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hdiag
    -- Since det A ≠ 0 and r ≥ 2, the Schur complement at i₀ is nonzero:
    -- ∃ j ≠ i₀, A i₀ i₀ * A j j - (A i₀ j)^2 ≠ 0 OR ∃ j k ≠ i₀, A i₀ i₀ * A j k - A i₀ j * A i₀ k ≠ 0
    let S : Fin r → Fin r → ZMod q := fun j k => A i₀ i₀ * A j k - A i₀ j * A i₀ k
    have hS_ne : ∃ j k : Fin r, S j k ≠ 0 := by
      by_contra hall
      push Not at hall
      -- Every row j is (A i₀ j / A i₀ i₀) * row i₀, so A has rank ≤ 1, contradicting det A ≠ 0!
      have hrow : ∀ j k : Fin r, A j k = (A i₀ j / A i₀ i₀) * A i₀ k := by
        intro j k
        have hjk := hall j k
        dsimp [S] at hjk
        field_simp [hi₀]
        linear_combination hjk
      -- Pick j₀ ≠ i₀ (exists since r ≥ 2)
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin r, j₀ ≠ i₀ := by
        by_cases h0 : (⟨0, by omega⟩ : Fin r) = i₀
        · exact ⟨⟨1, by omega⟩, fun h => by
            rw [← h0] at h
            have h1 := congrArg Fin.val h
            simp at h1⟩
        · exact ⟨⟨0, by omega⟩, h0⟩
      -- Construct nonzero v ∈ ker(A) with v j₀ = 1, v i₀ = -(A i₀ j₀ / A i₀ i₀), else 0
      let v : Fin r → ZMod q := fun k =>
        if k = j₀ then 1 else if k = i₀ then -(A i₀ j₀ / A i₀ i₀) else 0
      have hv_ne : v ≠ 0 := by
        intro hv0
        have := congrFun hv0 j₀
        simp [v] at this
      have hv_ker : A.mulVec v = 0 := by
        funext j
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        have hsub : ∑ k : Fin r, A j k * v k = A j j₀ * v j₀ + A j i₀ * v i₀ := by
          have h1 : ∑ k : Fin r, A j k * v k = ∑ k ∈ ({j₀, i₀} : Finset (Fin r)), A j k * v k := by
            symm; apply Finset.sum_subset (Finset.subset_univ _)
            intro k _ hk
            have h1 : k ≠ j₀ := fun h => hk (h ▸ Finset.mem_insert_self _ _)
            have h2 : k ≠ i₀ := fun h => hk (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
            simp [v, h1, h2]
          rw [h1, Finset.sum_pair hj₀]
        rw [hsub]
        simp only [v, ↓reduceIte, hj₀.symm]
        rw [hrow j j₀, hrow j i₀]
        field_simp [hi₀]
        ring
      exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv_ker⟩)
    -- If some S j j ≠ 0, we have a nondegenerate 2x2 diagonalization on (i₀, j)!
    -- If all S j j = 0, pick j, k with S j k ≠ 0; then on (i₀, j, k), replacing e_j by e_j + e_k gives S(e_j+e_k) = 2 S j k ≠ 0!
    have hex_vec : ∃ u : Fin r → ZMod q, u i₀ = 0 ∧
        A i₀ i₀ * (∑ j, ∑ k, A j k * u j * u k) - (∑ j, A i₀ j * u j) ^ 2 ≠ 0 := by
      by_cases hjj : ∃ j : Fin r, S j j ≠ 0
      · obtain ⟨j, hj⟩ := hjj
        have hji : j ≠ i₀ := by
          intro h; subst h; simp [S] at hj
        refine ⟨fun l => if l = j then 1 else 0, by simp [hji.symm], ?_⟩
        have h1 : ∑ a : Fin r, ∑ b : Fin r, A a b * (if a = j then 1 else 0) * (if b = j then 1 else 0) = A j j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro a _ ha; simp [ha]
          · intro h; exact absurd (Finset.mem_univ j) h
        have h2 : ∑ a : Fin r, A i₀ a * (if a = j then 1 else 0) = A i₀ j := by simp
        rw [h1, h2]; simpa [S, sq] using hj
      · push Not at hjj
        obtain ⟨j, k, hjk⟩ := hS_ne
        have hji : j ≠ i₀ := fun h => by subst h; simp [S] at hjk
        have hki : k ≠ i₀ := fun h => by subst h; dsimp [S] at hjk; rw [hAsym k j] at hjk; simp [mul_comm] at hjk
        have hjk_ne : j ≠ k := fun h => by subst h; exact hjk (hjj j)
        refine ⟨fun l => (if l = j then 1 else 0) + (if l = k then 1 else 0), by simp [hji.symm, hki.symm], ?_⟩
        have h1 : ∑ a : Fin r, ∑ b : Fin r, A a b *
            ((if a = j then (1 : ZMod q) else 0) + (if a = k then 1 else 0)) *
            ((if b = j then (1 : ZMod q) else 0) + (if b = k then 1 else 0)) =
            A j j + 2 * A j k + A k k := by
          have hsub : ∀ f : Fin r → ZMod q, (∀ l, l ≠ j → l ≠ k → f l = 0) →
              ∑ l : Fin r, f l = f j + f k := by
            intro f hf
            rw [show ∑ l : Fin r, f l = ∑ l ∈ ({j, k} : Finset (Fin r)), f l from
              (Finset.sum_subset (Finset.subset_univ _) (fun l _ hl =>
                hf l (fun h => hl (h ▸ Finset.mem_insert_self _ _))
                     (fun h => hl (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))))).symm,
              Finset.sum_pair hjk_ne]
          rw [hsub _ (fun a ha1 ha2 => by simp [ha1, ha2])]
          rw [hsub _ (fun b hb1 hb2 => by simp [hb1, hb2])]
          rw [hsub _ (fun b hb1 hb2 => by simp [hb1, hb2])]
          simp [hjk_ne, hjk_ne.symm, hAsym k j]; ring
        have h2 : ∑ a : Fin r, A i₀ a * ((if a = j then (1 : ZMod q) else 0) + (if a = k then 1 else 0)) =
            A i₀ j + A i₀ k := by
          simp_rw [mul_add, Finset.sum_add_distrib]; simp
        rw [h1, h2]
        have hSj := hjj j; have hSk := hjj k
        dsimp [S] at hSj hSk hjk
        have heq : A i₀ i₀ * (A j j + 2 * A j k + A k k) - (A i₀ j + A i₀ k) ^ 2 =
            2 * (A i₀ i₀ * A j k - A i₀ j * A i₀ k) := by
          linear_combination hSj + hSk
        rw [heq]
        exact mul_ne_zero h2ne hjk
    obtain ⟨u, _, hu_det⟩ := hex_vec
    let a0 : ZMod q := A i₀ i₀
    let b0 : ZMod q := ∑ j : Fin r, A i₀ j * u j
    let c0 : ZMod q := ∑ j : Fin r, ∑ k : Fin r, A j k * u j * u k
    let D0 : ZMod q := a0 * c0 - b0 ^ 2
    have hD0 : D0 ≠ 0 := hu_det
    obtain ⟨t₁, t₂, ht⟩ := zmod_two_squares_sol hq hodd 1 D0 (a0 * N) one_ne_zero hD0
    -- Set y = ((t₁ - b0 * t₂) / a0) • e_{i₀} + t₂ • u
    let s₁ : ZMod q := (t₁ - b0 * t₂) / a0
    refine ⟨fun l => (if l = i₀ then s₁ else 0) + t₂ * u l, ?_⟩
    have hQ : ∑ a : Fin r, ∑ b : Fin r, A a b *
        ((if a = i₀ then s₁ else 0) + t₂ * u a) *
        ((if b = i₀ then s₁ else 0) + t₂ * u b) =
        a0 * s₁ ^ 2 + 2 * b0 * s₁ * t₂ + c0 * t₂ ^ 2 := by
      have hsp : ∀ a b : Fin r,
          A a b * ((if a = i₀ then s₁ else 0) + t₂ * u a) *
                  ((if b = i₀ then s₁ else 0) + t₂ * u b) =
          (if a = i₀ ∧ b = i₀ then a0 * s₁ ^ 2 else 0) +
          (if a = i₀ then A i₀ b * u b * (s₁ * t₂) else 0) +
          (if b = i₀ then A i₀ a * u a * (s₁ * t₂) else 0) +
          t₂ ^ 2 * (A a b * u a * u b) := by
        intro a b
        by_cases ha : a = i₀ <;> by_cases hb : b = i₀
        · subst ha hb; simp [a0]; ring
        · subst ha; simp [hb]; ring
        · subst hb; simp [ha, hAsym a b]; ring
        · simp [ha, hb]; ring
      simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
      have ht1 : ∑ a : Fin r, ∑ b : Fin r, (if a = i₀ ∧ b = i₀ then a0 * s₁ ^ 2 else 0) = a0 * s₁ ^ 2 := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      have ht2 : ∑ a : Fin r, ∑ b : Fin r, (if a = i₀ then A i₀ b * u b * (s₁ * t₂) else 0) = b0 * (s₁ * t₂) := by
        rw [Finset.sum_eq_single i₀]
        · simp [b0, Finset.sum_mul]
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      have ht3 : ∑ a : Fin r, ∑ b : Fin r, (if b = i₀ then A i₀ a * u a * (s₁ * t₂) else 0) = b0 * (s₁ * t₂) := by
        rw [Finset.sum_comm, Finset.sum_eq_single i₀]
        · simp [b0, Finset.sum_mul]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [ht1, ht2, ht3]
      change a0 * s₁ ^ 2 + b0 * (s₁ * t₂) + b0 * (s₁ * t₂) + t₂ ^ 2 * c0 = _
      ring
    rw [hQ]
    have ha0 : a0 ≠ 0 := hi₀
    apply mul_left_cancel₀ ha0
    have hmul : a0 * (a0 * s₁ ^ 2 + 2 * b0 * s₁ * t₂ + c0 * t₂ ^ 2) =
        (a0 * s₁ + b0 * t₂) ^ 2 + D0 * t₂ ^ 2 := by dsimp [D0]; ring
    rw [hmul]
    have hs1 : a0 * s₁ + b0 * t₂ = t₁ := by dsimp [s₁]; field_simp [ha0]; ring
    rw [hs1]
    simpa using ht
  · -- All diagonal entries are 0; since det A ≠ 0 and r ≥ 2, some A i j ≠ 0 (i ≠ j)!
    push Not at hdiag
    have hoff : ∃ i j : Fin r, A i j ≠ 0 := by
      by_contra hall
      push Not at hall
      have hA0 : A = 0 := by ext i j; exact hall i j
      have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
      rw [hA0, Matrix.det_zero] at hdet
      exact hdet rfl
    obtain ⟨i, j, hij⟩ := hoff
    have hij_ne : i ≠ j := fun h => by subst h; exact hij (hdiag i)
    let s : ZMod q := N / (2 * A i j)
    refine ⟨fun l => (if l = i then 1 else 0) + (if l = j then s else 0), ?_⟩
    have hsub : ∀ f : Fin r → ZMod q, (∀ l, l ≠ i → l ≠ j → f l = 0) →
        ∑ l : Fin r, f l = f i + f j := by
      intro f hf
      rw [show ∑ l : Fin r, f l = ∑ l ∈ ({i, j} : Finset (Fin r)), f l from
        (Finset.sum_subset (Finset.subset_univ _) (fun l _ hl =>
          hf l (fun h => hl (h ▸ Finset.mem_insert_self _ _))
               (fun h => hl (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))))).symm,
        Finset.sum_pair hij_ne]
    rw [hsub _ (fun a ha1 ha2 => by simp [ha1, ha2])]
    rw [hsub _ (fun b hb1 hb2 => by simp [hb1, hb2])]
    rw [hsub _ (fun b hb1 hb2 => by simp [hb1, hb2])]
    simp [hij_ne, hij_ne.symm, hdiag i, hdiag j, hAsym j i]
    dsimp [s]
    have h2A : 2 * A i j ≠ 0 := mul_ne_zero h2ne hij
    field_simp [h2A]
    ring

/-- For any odd prime `q ∤ 2 * Δ * N` (with `I.card ≥ 2`, `ℓ ∈ col(M)`), `quadEvalInt p x`
has a smooth solution mod `q`, hence a solution mod `q^m` for every `m`! -/
lemma unramified_local_sol {q : ℕ} (hq : q.Prime) (hodd : Odd q)
    (p : QuadInput) (I : Finset (Fin p.1)) (hr : 2 ≤ I.card)
    (hker : ∀ k : Fin p.1, ∀ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * kerVec (quadMat p) I k j = 0)
    (hin : ∀ k : Fin p.1, ∑ j : Fin p.1, quadLin p j * kerVec (quadMat p) I k j = 0)
    (hΔq : ¬ (q : ℤ) ∣ minorDet (quadMat p) I)
    (hNq : ¬ (q : ℤ) ∣ (matQ (quadMat p) (centerVec (quadMat p) (quadLin p) I) -
      2 * (minorDet (quadMat p) I) ^ 2 * quadConst p)) :
    ∀ m : ℕ, ∃ x : Fin p.1 → ℤ, ((q : ℤ) ^ m) ∣ quadEvalInt p x := by
  have : Fact q.Prime := ⟨hq⟩
  let Δ : ℤ := minorDet (quadMat p) I
  let u₀ : Fin p.1 → ℤ := centerVec (quadMat p) (quadLin p) I
  let N : ℤ := matQ (quadMat p) u₀ - 2 * Δ ^ 2 * quadConst p
  let e := I.equivFin
  let A : Matrix (Fin I.card) (Fin I.card) (ZMod q) :=
    fun a b => (quadMat p (e.symm a).1 (e.symm b).1 : ZMod q)
  have hAsym : ∀ a b, A a b = A b a := fun a b => by
    simp only [A]; exact congrArg (Int.cast (R := ZMod q)) (quadMat_symm p _ _)
  have hAdet : A.det ≠ 0 := by
    have hcast : A.det = (Δ : ZMod q) := by
      have h1 : A = ((Int.castRingHom (ZMod q)).mapMatrix (minorMat (quadMat p) I)).reindex e e := by
        ext a b; simp [A, minorMat]
      rw [h1, Matrix.det_reindex_self, ← RingHom.map_det]
      rfl
    rw [hcast]
    intro h0
    exact hΔq ((ZMod.intCast_zmod_eq_zero_iff_dvd Δ q).mp h0)
  obtain ⟨y, hy⟩ := zmod_quad_surj hq hodd hr A hAsym hAdet (N : ZMod q)
  have hΔne : (Δ : ZMod q) ≠ 0 := fun h0 => hΔq ((ZMod.intCast_zmod_eq_zero_iff_dvd Δ q).mp h0)
  let xZ : Fin p.1 → ZMod q := fun i =>
    ((if hi : i ∈ I then y (e ⟨i, hi⟩) else 0) + (u₀ i : ZMod q)) * (Δ : ZMod q)⁻¹
  let x₀ : Fin p.1 → ℤ := fun i => ((xZ i).val : ℤ)
  have hx₀_mod : ∀ i, (x₀ i : ZMod q) = xZ i := fun i => by simp [x₀]
  -- Check that q ∣ quadEvalInt p x₀ using complete_square mod q
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h20
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h20
    have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2dvd
    subst hq2; exact (Nat.not_odd_iff_even.mpr even_two) hodd
  have hcs_int : 2 * Δ ^ 2 * quadEvalInt p x₀ =
      (∑ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * (Δ * x₀ i - u₀ i) * (Δ * x₀ j - u₀ j)) - N := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [quadEvalInt_cast]
    exact two_mul_quadEval_complete_square p I hker hin (fun i => (x₀ i : ℚ))
  have hcs_mod : (2 * Δ ^ 2 * quadEvalInt p x₀ : ZMod q) = 0 := by
    have h := congrArg (Int.cast (R := ZMod q)) hcs_int
    push_cast at h
    rw [h]
    have hdx : ∀ i : Fin p.1, (Δ : ZMod q) * (x₀ i : ZMod q) - (u₀ i : ZMod q) =
        if hi : i ∈ I then y (e ⟨i, hi⟩) else 0 := by
      intro i
      rw [hx₀_mod i]
      dsimp [xZ]
      rw [mul_comm (Δ : ZMod q), mul_assoc, inv_mul_cancel₀ hΔne, mul_one, add_sub_cancel_right]
    simp_rw [hdx]
    have hsum_I : ∑ i : Fin p.1, ∑ j : Fin p.1,
        (quadMat p i j : ZMod q) * (if hi : i ∈ I then y (e ⟨i, hi⟩) else 0) *
          (if hj : j ∈ I then y (e ⟨j, hj⟩) else 0) =
        ∑ a : Fin I.card, ∑ b : Fin I.card, A a b * y a * y b := by
      have hsub : ∀ f : Fin p.1 → ZMod q, (∀ j, j ∉ I → f j = 0) →
          ∑ j : Fin p.1, f j = ∑ a : Fin I.card, f (e.symm a).1 := by
        intro f hf
        rw [show ∑ j : Fin p.1, f j = ∑ j ∈ I, f j from
          (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hf j hj)).symm,
          ← Finset.sum_coe_sort I]
        exact (Equiv.sum_comp e.symm (fun j : I => f j.1)).symm
      rw [hsub _ (fun i hi => by simp [hi])]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hsub _ (fun j hj => by simp [hj])]
      refine Finset.sum_congr rfl fun b _ => by simp [A, (e.symm a).2, (e.symm b).2]
    rw [hsum_I, hy, sub_self]
  have hq_dvd_f : (q : ℤ) ∣ quadEvalInt p x₀ := by
    have h0 : (quadEvalInt p x₀ : ZMod q) = 0 := by
      have h2Δ : (2 : ZMod q) * (Δ : ZMod q) ^ 2 ≠ 0 := mul_ne_zero h2ne (pow_ne_zero 2 hΔne)
      rw [show (2 * Δ ^ 2 * quadEvalInt p x₀ : ZMod q) = (2 * (Δ : ZMod q) ^ 2) * (quadEvalInt p x₀ : ZMod q) by push_cast; ring] at hcs_mod
      exact (mul_eq_zero.mp hcs_mod).resolve_left h2Δ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0
  -- Check that some coordinate j has ¬ q ∣ (∑ r, quadMat p j r * x₀ r + quadLin p j)
  have hgrad : ∃ j : Fin p.1, ¬ (q : ℤ) ∣ (∑ r : Fin p.1, quadMat p j r * x₀ r + quadLin p j) := by
    by_contra hall
    push Not at hall
    have hgrad_mod : ∀ j : Fin p.1, (∑ r : Fin p.1, (quadMat p j r : ZMod q) * (x₀ r : ZMod q) + (quadLin p j : ZMod q)) = 0 := by
      intro j
      have hj := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (hall j)
      simpa using hj
    have hMu : ∀ j : Fin p.1, ∑ r : Fin p.1, (quadMat p j r : ZMod q) * (u₀ r : ZMod q) =
        -((Δ : ZMod q) * (quadLin p j : ZMod q)) := by
      intro j
      have hj := congrArg (Int.cast (R := ZMod q)) (mat_mul_centerVec (quadMat_symm p) (quadLin p) I hker hin j)
      simpa using hj
    have hMy : ∀ j : Fin p.1, ∑ r : Fin p.1, (quadMat p j r : ZMod q) * ((Δ : ZMod q) * (x₀ r : ZMod q) - (u₀ r : ZMod q)) = 0 := by
      intro j
      have h1 : ∑ r : Fin p.1, (quadMat p j r : ZMod q) * ((Δ : ZMod q) * (x₀ r : ZMod q) - (u₀ r : ZMod q)) =
          (Δ : ZMod q) * (∑ r : Fin p.1, (quadMat p j r : ZMod q) * (x₀ r : ZMod q) + (quadLin p j : ZMod q)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hMu j, mul_add, Finset.mul_sum]
        have h2 : ∑ r : Fin p.1, (quadMat p j r : ZMod q) * ((Δ : ZMod q) * (x₀ r : ZMod q)) =
            ∑ r : Fin p.1, (Δ : ZMod q) * ((quadMat p j r : ZMod q) * (x₀ r : ZMod q)) :=
          Finset.sum_congr rfl fun r _ => by ring
        rw [h2]; ring
      rw [h1, hgrad_mod j, mul_zero]
    -- Therefore (Δ x₀ - u₀)^T M (Δ x₀ - u₀) = 0 in ZMod q, so N = 0 in ZMod q, contradicting hNq!
    have hQ0 : ∑ j : Fin p.1, ∑ r : Fin p.1,
        (quadMat p j r : ZMod q) * ((Δ : ZMod q) * (x₀ j : ZMod q) - (u₀ j : ZMod q)) *
          ((Δ : ZMod q) * (x₀ r : ZMod q) - (u₀ r : ZMod q)) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      have h1 : ∑ r : Fin p.1, (quadMat p j r : ZMod q) * ((Δ : ZMod q) * (x₀ j : ZMod q) - (u₀ j : ZMod q)) *
          ((Δ : ZMod q) * (x₀ r : ZMod q) - (u₀ r : ZMod q)) =
          ((Δ : ZMod q) * (x₀ j : ZMod q) - (u₀ j : ZMod q)) *
          ∑ r : Fin p.1, (quadMat p j r : ZMod q) * ((Δ : ZMod q) * (x₀ r : ZMod q) - (u₀ r : ZMod q)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [h1, hMy j, mul_zero]
    have h := congrArg (Int.cast (R := ZMod q)) hcs_int
    push_cast at h
    rw [hQ0, zero_sub] at h
    have hf0 : (quadEvalInt p x₀ : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hq_dvd_f
    rw [hf0, mul_zero] at h
    have hN0 : (N : ZMod q) = 0 := by linear_combination h
    exact hNq ((ZMod.intCast_zmod_eq_zero_iff_dvd N q).mp hN0)
  obtain ⟨j, hj⟩ := hgrad
  intro m
  obtain ⟨x, hx, _⟩ := hensel_quad_multi hq p x₀ j 0 (by simpa using hq_dvd_f) (by simpa using hj) m
  exact ⟨x, hx⟩

end UnramifiedLocal

section RamifiedLocal

/-- For any prime `q` and `p` with `I.card ≥ 2`, `ℓ ∈ col(M)`, `N ≠ 0`:
if `k = padicValNat q (2 * Δ * N).natAbs` (or any `k` with `¬ q^(k+1) ∣ 2 * Δ * N`),
then ANY solution `x₀` mod `q^(2*k + 1)` lifts to a solution mod `q^m` for every `m`! -/
lemma ramified_local_lift {q : ℕ} (hq : q.Prime)
    (p : QuadInput) (I : Finset (Fin p.1))
    (hker : ∀ k : Fin p.1, ∀ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * kerVec (quadMat p) I k j = 0)
    (hin : ∀ k : Fin p.1, ∑ j : Fin p.1, quadLin p j * kerVec (quadMat p) I k j = 0)
    (k : ℕ)
    (hN_ndvd : ¬ ((q : ℤ) ^ (k + 1)) ∣
      (matQ (quadMat p) (centerVec (quadMat p) (quadLin p) I) -
        2 * (minorDet (quadMat p) I) ^ 2 * quadConst p))
    (x₀ : Fin p.1 → ℤ)
    (hx₀ : ((q : ℤ) ^ (2 * k + 1)) ∣ quadEvalInt p x₀) :
    ∀ m : ℕ, ∃ x : Fin p.1 → ℤ,
      ((q : ℤ) ^ m) ∣ quadEvalInt p x ∧ ∀ i, ((q : ℤ) ^ (k + 1)) ∣ (x i - x₀ i) := by
  let Δ : ℤ := minorDet (quadMat p) I
  let u₀ : Fin p.1 → ℤ := centerVec (quadMat p) (quadLin p) I
  let N : ℤ := matQ (quadMat p) u₀ - 2 * Δ ^ 2 * quadConst p
  have hgrad : ∃ j : Fin p.1, ¬ ((q : ℤ) ^ (k + 1)) ∣
      (∑ r : Fin p.1, quadMat p j r * x₀ r + quadLin p j) := by
    by_contra hall
    push Not at hall
    have hcs_int : 2 * Δ ^ 2 * quadEvalInt p x₀ =
        (∑ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * (Δ * x₀ i - u₀ i) * (Δ * x₀ j - u₀ j)) - N := by
      apply Int.cast_injective (α := ℚ)
      push_cast; rw [quadEvalInt_cast]
      exact two_mul_quadEval_complete_square p I hker hin (fun i => (x₀ i : ℚ))
    have hMu : ∀ j : Fin p.1, ∑ r : Fin p.1, quadMat p j r * u₀ r = -(Δ * quadLin p j) :=
      mat_mul_centerVec (quadMat_symm p) (quadLin p) I hker hin
    have hMy : ∀ j : Fin p.1, ((q : ℤ) ^ (k + 1)) ∣
        (∑ r : Fin p.1, quadMat p j r * (Δ * x₀ r - u₀ r)) := by
      intro j
      have h1 : ∑ r : Fin p.1, quadMat p j r * (Δ * x₀ r - u₀ r) =
          Δ * (∑ r : Fin p.1, quadMat p j r * x₀ r + quadLin p j) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hMu j, mul_add, Finset.mul_sum]
        have h2 : ∑ r : Fin p.1, quadMat p j r * (Δ * x₀ r) =
            ∑ r : Fin p.1, Δ * (quadMat p j r * x₀ r) :=
          Finset.sum_congr rfl fun r _ => by ring
        rw [h2]; ring
      rw [h1]
      exact dvd_mul_of_dvd_right (hall j) Δ
    have hQ_dvd : ((q : ℤ) ^ (k + 1)) ∣
        (∑ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * (Δ * x₀ i - u₀ i) * (Δ * x₀ j - u₀ j)) := by
      apply Finset.dvd_sum; intro i _
      have h1 : ∑ j : Fin p.1, quadMat p i j * (Δ * x₀ i - u₀ i) * (Δ * x₀ j - u₀ j) =
          (Δ * x₀ i - u₀ i) * ∑ j : Fin p.1, quadMat p i j * (Δ * x₀ j - u₀ j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1]
      exact dvd_mul_of_dvd_right (hMy i) _
    have hf_dvd : ((q : ℤ) ^ (k + 1)) ∣ (2 * Δ ^ 2 * quadEvalInt p x₀) :=
      dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (q : ℤ) (by omega)) hx₀) _
    have hN_eq : N = (∑ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * (Δ * x₀ i - u₀ i) * (Δ * x₀ j - u₀ j)) -
        2 * Δ ^ 2 * quadEvalInt p x₀ := by linarith
    have hN_dvd : ((q : ℤ) ^ (k + 1)) ∣ N := hN_eq ▸ dvd_sub hQ_dvd hf_dvd
    exact hN_ndvd hN_dvd
  obtain ⟨j, hj⟩ := hgrad
  exact hensel_quad_multi hq p x₀ j k hx₀ hj

end RamifiedLocal

end PrimeQuadraticDecision
