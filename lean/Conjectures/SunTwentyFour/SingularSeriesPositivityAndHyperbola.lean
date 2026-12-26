import Mathlib
import Conjectures.Goldbach.Jacobi1829TwoSquaresRepresentationFormula.AuthorJacobi

lemma s24_top_vac (g0 : ℝ → ℝ) (h : ContDiff ℝ ⊤ g0)
    (h1 : ∀ x : ℝ, 0 < x → x ≤ (1 : ℝ) / 2 → g0 x = 1)
    (h2 : ∀ x : ℝ, 2 ≤ x → g0 x = 0) : False := by
  have ha : AnalyticOnNhd ℝ g0 Set.univ := fun x _ => (h.contDiffAt (x := x)).analyticAt
  have he : g0 =ᶠ[nhds (3 : ℝ)] (fun _ => (0 : ℝ)) := by
    filter_upwards [lt_mem_nhds (show (2 : ℝ) < 3 by norm_num)] with x hx
    exact h2 x hx.le
  have h4 := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
    (Set.mem_univ 3) he (Set.mem_univ (1/2 : ℝ))
  rw [h1 (1/2) (by norm_num) le_rfl] at h4
  norm_num at h4

def s24F (a t : ℕ) : ℕ := a ^ 4 + (t * (a + 6 * t)) ^ 2

def s24T1 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 0, 0, 1), (0, 0, 0, 1), (0, 0, 0, 1), (1, 0, 0, 1), (0, 0, 1, 1), (0, 0, 1, 1), (1, 0, 1, 1), (1, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 1), (0, 0, 2, 1), (0, 0, 2, 1), (1, 0, 2, 1), (0, 0, 0, 5), (0, 0, 0, 5), (1, 0, 0, 5), (0, 1, 1, 1), (0, 1, 1, 1), (1, 1, 0, 5), (1, 1, 0, 5), (1, 3, 0, 5), (4, 1, 2, 1), (0, 1, 2, 1), (0, 1, 2, 1), (1, 2, 2, 1), (0, 0, 0, 9), (0, 0, 0, 9), (1, 0, 0, 9), (0, 0, 1, 5), (0, 0, 1, 5), (1, 0, 1, 5), (1, 1, 0, 9), (1, 0, 1, 5), (1, 1, 1, 5), (1, 1, 1, 5), (1, 3, 1, 5), (2, 0, 0, 13), (0, 0, 0, 13), (0, 0, 0, 13), (1, 0, 0, 13), (0, 1, 1, 5), (0, 1, 1, 5), (1, 1, 0, 13), (1, 1, 0, 13), (1, 3, 0, 13)]
def s24T2 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2, 1, 0, 1), (0, 1, 0, 13), (0, 1, 0, 13), (1, 2, 0, 13), (0, 2, 1, 1), (0, 2, 1, 1), (1, 1, 0, 1), (1, 4, 1, 1), (1, 3, 0, 1), (1, 3, 1, 1), (0, 2, 2, 1), (0, 2, 2, 1), (1, 4, 2, 1), (0, 1, 0, 1), (0, 1, 0, 1), (1, 1, 2, 1), (0, 3, 1, 1), (0, 3, 1, 1), (1, 2, 1, 1), (1, 2, 1, 1), (3, 1, 0, 5), (4, 3, 2, 1), (0, 3, 2, 1), (0, 3, 2, 1), (2, 0, 0, 9), (0, 1, 0, 5), (0, 1, 0, 5), (1, 2, 0, 5), (0, 2, 1, 5), (0, 2, 1, 5), (1, 1, 0, 9), (1, 4, 1, 5), (1, 3, 0, 9), (1, 3, 1, 5), (3, 1, 1, 5), (3, 1, 1, 5), (2, 1, 0, 13), (0, 1, 0, 9), (0, 1, 0, 9), (1, 2, 0, 9), (0, 3, 1, 5), (0, 3, 1, 5), (1, 2, 1, 5), (1, 2, 1, 5), (3, 1, 0, 13)]

def s24Ok (r16 r3 : ℕ) (o : ℕ × ℕ × ℕ × ℕ) : Prop :=
  o.1 < 5 ∧ o.2.1 < 5 ∧ o.2.2.1 ≤ 2 ∧ o.2.2.2 % 4 = 1 ∧
    (s24F o.1 o.2.1 + 2 ^ o.2.2.1 * o.2.2.2) % 16 = r16 ∧ s24F o.1 o.2.1 % 3 ≠ r3

instance (r16 r3 : ℕ) (o : ℕ × ℕ × ℕ × ℕ) : Decidable (s24Ok r16 r3 o) := by
  unfold s24Ok; infer_instance

lemma s24_tbl : ∀ r16 < 16, ∀ r3 < 3, r16 ≠ 0 →
    s24Ok r16 r3 (s24T1.getD (r16 * 3 + r3) (0, 0, 0, 0)) ∧
    s24Ok r16 r3 (s24T2.getD (r16 * 3 + r3) (0, 0, 0, 0)) ∧
    s24F (s24T1.getD (r16 * 3 + r3) (0, 0, 0, 0)).1 (s24T1.getD (r16 * 3 + r3) (0, 0, 0, 0)).2.1 % 577 ≠
    s24F (s24T2.getD (r16 * 3 + r3) (0, 0, 0, 0)).1 (s24T2.getD (r16 * 3 + r3) (0, 0, 0, 0)).2.1 % 577 := by
  decide

lemma s24_p1 (N : ℕ) (h16 : ¬ (16 ∣ N)) :
    ∃ a0 t0 v : ℕ, a0 < 16 * 3 * 577 ∧ t0 < 16 * 3 * 577 ∧ v ≤ 2 ∧
      (∃ u : ℕ, u % 4 = 1 ∧ (s24F a0 t0 + 2 ^ v * u) % 16 = N % 16) ∧
      s24F a0 t0 % 3 ≠ N % 3 ∧ s24F a0 t0 % 577 ≠ N % 577 := by
  have hne : N % 16 ≠ 0 := fun h => h16 (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨h1, h2, h3⟩ := s24_tbl (N % 16) (Nat.mod_lt _ (by norm_num)) (N % 3)
    (Nat.mod_lt _ (by norm_num)) hne
  set o := s24T1.getD (N % 16 * 3 + N % 3) (0, 0, 0, 0)
  set o' := s24T2.getD (N % 16 * 3 + N % 3) (0, 0, 0, 0)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
  by_cases hc : s24F o.1 o.2.1 % 577 = N % 577
  · exact ⟨o'.1, o'.2.1, o'.2.2.1, by omega, by omega, b3, ⟨o'.2.2.2, b4, b5⟩, b6,
      fun h => h3 (hc.trans h.symm)⟩
  · exact ⟨o.1, o.2.1, o.2.2.1, by omega, by omega, a3, ⟨o.2.2.2, a4, a5⟩, a6, hc⟩

lemma s24_chi (n : ℕ) : ((ZMod.χ₄ (n : ZMod 4) : ℤ)) =
    (if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0) := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> omega

lemma s24_p2 (hJ : ∀ n : ℕ, 1 ≤ n →
      (((((Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
        (fun zw => zw.1 ^ 2 + zw.2 ^ 2 = (n : ℤ))).card : ℕ) : ℤ) =
        4 * ∑ d ∈ n.divisors, ZMod.χ₄ (d : ZMod 4)))
    (u : ℕ) (g0 : ℝ → ℝ) (hu : 1 ≤ u) (hu4 : u % 4 = 1)
    (hg : ∀ x : ℝ, 0 < x → g0 x + g0 x⁻¹ = 1) :
    ((((Finset.Icc (-(u : ℤ)) (u : ℤ) ×ˢ Finset.Icc (-(u : ℤ)) (u : ℤ)).filter
        (fun zw => zw.1 ^ 2 + zw.2 ^ 2 = (u : ℤ))).card : ℕ) : ℝ) =
      8 * ∑ d ∈ u.divisors,
        (((if d % 4 = 1 then 1 else if d % 4 = 3 then -1 else 0 : ℤ)) : ℝ) *
          g0 ((d : ℝ) / Real.sqrt (u : ℝ)) := by
  set c : ℕ → ℝ := fun d => (((if d % 4 = 1 then 1 else if d % 4 = 3 then -1 else 0 : ℤ)) : ℝ)
    with hc
  have hsu : 0 < Real.sqrt (u : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hu)
  have hss : Real.sqrt (u : ℝ) * Real.sqrt (u : ℝ) = u := Real.mul_self_sqrt (by positivity)
  have hrefl : ∑ d ∈ u.divisors, c d * g0 ((d : ℝ) / Real.sqrt u) =
      ∑ d ∈ u.divisors, c d * g0 (((d : ℝ) / Real.sqrt u)⁻¹) := by
    rw [← Nat.sum_div_divisors u (fun d => c d * g0 ((d : ℝ) / Real.sqrt u))]
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨e, he⟩ := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · rw [h] at he; omega
      · exact h
    have hq : u / d = e := by rw [he]; exact Nat.mul_div_cancel_left e hd0
    rw [hq]
    have hce : c e = c d := by
      have hm : d * e % 4 = 1 := by rw [← he]; exact hu4
      rw [Nat.mul_mod] at hm
      simp only [hc]
      rcases (by omega : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3) with h | h | h | h <;>
      rcases (by omega : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3) with h' | h' | h' | h' <;>
      simp [h, h'] at hm ⊢
    have harg : (e : ℝ) / Real.sqrt u = ((d : ℝ) / Real.sqrt u)⁻¹ := by
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
      have hue : (u : ℝ) = d * e := by exact_mod_cast he
      rw [inv_div, div_eq_div_iff hsu.ne' hd'.ne']
      nlinarith
    rw [hce, harg]
  have hpos : ∀ d ∈ u.divisors, (0 : ℝ) < (d : ℝ) / Real.sqrt u := fun d hd =>
    div_pos (by exact_mod_cast Nat.pos_of_mem_divisors hd) hsu
  have h2 : 2 * ∑ d ∈ u.divisors, c d * g0 ((d : ℝ) / Real.sqrt u) = ∑ d ∈ u.divisors, c d := by
    rw [two_mul]
    nth_rewrite 2 [hrefl]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [← mul_add, hg _ (hpos d hd), mul_one]
  have hJu := hJ u hu
  have hJr : ((((Finset.Icc (-(u : ℤ)) (u : ℤ) ×ˢ Finset.Icc (-(u : ℤ)) (u : ℤ)).filter
        (fun zw => zw.1 ^ 2 + zw.2 ^ 2 = (u : ℤ))).card : ℕ) : ℝ) = 4 * ∑ d ∈ u.divisors, c d := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hJu
    simp only [Int.cast_natCast] at this
    rw [this]
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    simp only [hc]
    rw [← s24_chi d]
  rw [hJr, ← h2]
  ring

lemma s24_twopow (v : ℕ) (m : ℤ) (h : ∃ z w : ℤ, z ^ 2 + w ^ 2 = m) :
    ∃ z w : ℤ, z ^ 2 + w ^ 2 = 2 ^ v * m := by
  induction v with
  | zero => simpa using h
  | succ v ih =>
    obtain ⟨z, w, hzw⟩ := ih
    exact ⟨z + w, z - w, by rw [pow_succ]; linear_combination 2 * hzw⟩

lemma s24_p3 (N a t v : ℕ) (hlt : s24F a t < N) (hd : 2 ^ v ∣ (N - s24F a t))
    (hr : 0 < (((Finset.Icc (-(((N - s24F a t) / 2 ^ v : ℕ) : ℤ)) (((N - s24F a t) / 2 ^ v : ℕ) : ℤ) ×ˢ
        Finset.Icc (-(((N - s24F a t) / 2 ^ v : ℕ) : ℤ)) (((N - s24F a t) / 2 ^ v : ℕ) : ℤ)).filter
      (fun zw => zw.1 ^ 2 + zw.2 ^ 2 = (((N - s24F a t) / 2 ^ v : ℕ) : ℤ))).card)) :
    ∃ x y z w : ℕ, N = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧ IsSquare x ∧ IsSquare (x + 24 * y) := by
  obtain ⟨⟨z, w⟩, hm⟩ := Finset.card_pos.1 hr
  rw [Finset.mem_filter] at hm
  obtain ⟨z', w', hzw⟩ := s24_twopow v _ ⟨z, w, hm.2⟩
  set m := N - s24F a t with hmdef
  have hcast : ((m : ℕ) : ℤ) = z' ^ 2 + w' ^ 2 := by
    rw [hzw]; exact_mod_cast (Nat.mul_div_cancel' hd).symm
  have hZ : ((z'.natAbs ^ 2 + w'.natAbs ^ 2 : ℕ) : ℤ) = z' ^ 2 + w' ^ 2 := by
    push_cast; rw [sq_abs, sq_abs]
  have hm2 : m = z'.natAbs ^ 2 + w'.natAbs ^ 2 := by exact_mod_cast hcast.trans hZ.symm
  have hN : N = s24F a t + (z'.natAbs ^ 2 + w'.natAbs ^ 2) := by omega
  have hx : IsSquare (a ^ 2) := ⟨a, by ring⟩
  have hy : IsSquare (a ^ 2 + 24 * (t * (a + 6 * t))) := ⟨a + 12 * t, by ring⟩
  rcases le_total z'.natAbs w'.natAbs with h | h
  · exact ⟨a ^ 2, t * (a + 6 * t), _, _, by rw [hN, s24F]; ring, h, hx, hy⟩
  · exact ⟨a ^ 2, t * (a + 6 * t), _, _, by rw [hN, s24F]; ring, h, hx, hy⟩

set_option maxRecDepth 100000 in
lemma s24_rho6 : ((Finset.range 17 ×ˢ Finset.range 17).filter
      (fun z => s24F z.1 z.2 % 17 = 0 % 17)).card = 1 ∧
    ((Finset.range 53 ×ˢ Finset.range 53).filter
      (fun z => s24F z.1 z.2 % 53 = 0 % 53)).card = 1 := by
  constructor <;> decide

lemma s24_lin_one (p : ℕ) (hp : p.Prime) (m c : ℤ) (hc : ¬ (p : ℤ) ∣ c) :
    ((Finset.range p).filter (fun s : ℕ => (p : ℤ) ∣ m + c * s)).card = 1 := by
  have := Fact.mk hp
  have hc' : (c : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [Finset.card_eq_one]
  refine ⟨((-(m : ZMod p)) * (c : ZMod p)⁻¹).val, ?_⟩
  ext s
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hs, hd⟩
    have h1 : ((m + c * s : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
    push_cast at h1
    have h2 : (s : ZMod p) = -(m : ZMod p) * (c : ZMod p)⁻¹ := by
      field_simp
      linear_combination h1
    rw [← h2, ZMod.val_natCast, Nat.mod_eq_of_lt hs]
  · intro hs
    refine ⟨hs ▸ ZMod.val_lt _, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hs, ZMod.natCast_zmod_val]
    field_simp
    ring

lemma s24_hensel (p : ℕ) (hp : p.Prime) (g : Polynomial ℤ)
    (hs : ∀ t : ℤ, (p : ℤ) ∣ g.eval t → ¬ (p : ℤ) ∣ g.derivative.eval t) (k : ℕ) (hk : 1 ≤ k) :
    ((Finset.range (p ^ k)).filter (fun t : ℕ => ((p : ℤ) ^ k ∣ g.eval (t : ℤ)))).card =
      ((Finset.range p).filter (fun t : ℕ => (p : ℤ) ∣ g.eval (t : ℤ))).card := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [← ih]
    have hpk : 0 < p ^ k := pow_pos hp.pos k
    set R := (Finset.range (p ^ k)).filter (fun t : ℕ => ((p : ℤ) ^ k ∣ g.eval (t : ℤ)))
    set R' := (Finset.range (p ^ (k + 1))).filter (fun t : ℕ => ((p : ℤ) ^ (k + 1) ∣ g.eval (t : ℤ)))
    have hmaps : ∀ t ∈ R', t % p ^ k ∈ R := by
      intro t ht
      simp only [R', R, Finset.mem_filter, Finset.mem_range] at ht ⊢
      refine ⟨Nat.mod_lt _ hpk, ?_⟩
      have h1 : (p : ℤ) ^ k ∣ g.eval (t : ℤ) := (pow_dvd_pow _ (Nat.le_succ k)).trans ht.2
      have h2 : (p : ℤ) ^ k ∣ (t : ℤ) - ((t % p ^ k : ℕ) : ℤ) := by
        rw [Int.dvd_iff_emod_eq_zero]
        push_cast
        rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _)]
        simp
      have h3 := Polynomial.sub_dvd_eval_sub (t : ℤ) ((t % p ^ k : ℕ) : ℤ) g
      have h4 := h2.trans h3
      have h5 := (Int.dvd_sub h1 h4)
      simpa using h5
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    rw [Finset.card_eq_sum_ones R]
    apply Finset.sum_congr rfl
    intro t0 ht0
    simp only [R, Finset.mem_filter, Finset.mem_range] at ht0
    obtain ⟨ht0lt, mq, hmq⟩ := ht0
    set c := g.derivative.eval (t0 : ℤ)
    have hc : ¬ (p : ℤ) ∣ c := hs _ ((dvd_pow_self _ (by omega)).trans (hmq ▸ dvd_mul_right _ _))
    rw [← s24_lin_one p hp mq c hc]
    symm
    apply Finset.card_bij (fun s _ => t0 + p ^ k * s)
    · intro s hs
      simp only [R', Finset.mem_filter, Finset.mem_range] at hs ⊢
      have hlt : t0 + p ^ k * s < p ^ (k + 1) := by
        rw [pow_succ]
        nlinarith
      refine ⟨⟨hlt, ?_⟩, ?_⟩
      · obtain ⟨e, he⟩ := Polynomial.binomExpansion g (t0 : ℤ) ((p : ℤ) ^ k * s)
        push_cast
        rw [he, hmq]
        have : (p : ℤ) ^ k * mq + c * ((p : ℤ) ^ k * s) + e * ((p : ℤ) ^ k * s) ^ 2 =
            (p : ℤ) ^ k * (mq + c * s) + (p : ℤ) ^ (k + 1) * ((p : ℤ) ^ (k - 1) * e * s ^ 2) := by
          have hk' : k = (k - 1) + 1 := by omega
          rw [hk']
          simp only [Nat.add_sub_cancel]
          ring
        rw [this, pow_succ]
        exact dvd_add (mul_dvd_mul_left _ hs.2) (dvd_mul_of_dvd_left (dvd_refl _) _)
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht0lt]
    · intro s1 hs1 s2 hs2 h
      have := Nat.eq_of_mul_eq_mul_left hpk (Nat.add_left_cancel h)
      exact this
    · intro t ht
      simp only [R', Finset.mem_filter, Finset.mem_range] at ht
      obtain ⟨⟨htlt, htd⟩, htm⟩ := ht
      generalize hq : t / p ^ k = q
      have ht' : t = t0 + p ^ k * q := by
        rw [← hq, ← htm]; exact (Nat.mod_add_div t (p ^ k)).symm
      refine ⟨q, ?_, ht'.symm⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by rw [← hq, Nat.div_lt_iff_lt_mul hpk, ← pow_succ']; exact htlt, ?_⟩
      obtain ⟨e, he⟩ := Polynomial.binomExpansion g (t0 : ℤ) ((p : ℤ) ^ k * q)
      rw [ht'] at htd
      push_cast at htd
      rw [he, hmq] at htd
      have : (p : ℤ) ^ k * mq + c * ((p : ℤ) ^ k * q) + e * ((p : ℤ) ^ k * q) ^ 2 =
          (p : ℤ) ^ k * (mq + c * q) + (p : ℤ) ^ (k + 1) * ((p : ℤ) ^ (k - 1) * e * q ^ 2) := by
        have hk' : k = (k - 1) + 1 := by omega
        rw [hk']
        simp only [Nat.add_sub_cancel]
        ring
      rw [this] at htd
      have h2 := (Int.dvd_add_left (dvd_mul_right _ _)).1 htd
      rw [pow_succ] at h2
      exact Int.dvd_of_mul_dvd_mul_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) h2
lemma s24_range_zmod (p : ℕ) [NeZero p] (P : ZMod p → Prop) [DecidablePred P] :
    ((Finset.range p).filter (fun t : ℕ => P (t : ZMod p))).card = (Finset.univ.filter P).card := by
  apply Finset.card_bij (fun (t : ℕ) _ => ((t : ℕ) : ZMod p))
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at ht ⊢
    exact ht.2
  · intro a ha b hb h
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at this
  · intro x hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨ZMod.val_lt x, by rwa [ZMod.natCast_zmod_val]⟩

lemma s24_scaleS (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) :
    (Finset.univ.filter (fun x : ZMod p => a ^ 4 + (x * (a + 6 * x)) ^ 2 = 0)).card =
      (Finset.univ.filter (fun x : ZMod p => 1 + (x * (1 + 6 * x)) ^ 2 = 0)).card := by
  symm
  apply Finset.card_bij (fun r _ => a * r)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    linear_combination a ^ 4 * hr
  · intro r1 _ r2 _ h
    exact mul_left_cancel₀ ha h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨a⁻¹ * x, ?_, by field_simp⟩
    have h4 : (a ^ 4)⁻¹ * (a ^ 4) = 1 := inv_mul_cancel₀ (pow_ne_zero _ ha)
    have : 1 + (a⁻¹ * x * (1 + 6 * (a⁻¹ * x))) ^ 2 = (a ^ 4)⁻¹ * (a ^ 4 + (x * (a + 6 * x)) ^ 2) := by
      field_simp
    rw [this, hx, mul_zero]

lemma s24_ndvd (p : ℕ) (hp : p.Prime) (hpL : Nat.Coprime p (16 * 3 * 577)) (q : ℕ) (hq : q ∣ 16 * 3 * 577) :
    ((q : ZMod p)) ≠ 0 ∨ q = 1 := by
  by_cases h1 : q = 1
  · exact Or.inr h1
  · left
    have := Fact.mk hp
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.Coprime.coprime_dvd_right hq hpL
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this hd)

lemma s24_p5 (p N k : ℕ) (hp : p.Prime) (hpL : Nat.Coprime p (16 * 3 * 577)) (hN1 : 1 ≤ N)
    (hN4 : ∀ q : ℕ, q.Prime → ¬ (q ^ 4 ∣ N)) (hpN : p ∣ N) (hk : 1 ≤ k) :
    ((Finset.range (p ^ k) ×ˢ Finset.range (p ^ k)).filter
      (fun z => s24F z.1 z.2 % p ^ k = N % p ^ k)).card =
    ((Finset.range p).filter (fun r => s24F 1 r % p = 0)).card * p ^ (k - 1) * (p - 1) +
      (if k ≤ N.factorization p then p ^ (2 * k - 2) else 0) := by
  classical
  have hF := Fact.mk hp
  have hN0 : N ≠ 0 := by omega
  have hd0 : 0 < p ^ k := pow_pos hp.pos k
  have h2 : ((2 : ℕ) : ZMod p) ≠ 0 := (s24_ndvd p hp hpL 2 (by norm_num)).resolve_right (by norm_num)
  have h3 : ((3 : ℕ) : ZMod p) ≠ 0 := (s24_ndvd p hp hpL 3 (by norm_num)).resolve_right (by norm_num)
  have h577 : ((577 : ℕ) : ZMod p) ≠ 0 :=
    (s24_ndvd p hp hpL 577 (by norm_num)).resolve_right (by norm_num)
  push_cast at h2 h3 h577
  have hNz : ((N : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpN
  have hv3 : N.factorization p ≤ 3 := by
    by_contra hc
    exact hN4 p hp ((hp.pow_dvd_iff_le_factorization hN0).2 (by omega))
  -- cardinality of multiples / non-multiples
  have htot : ((Finset.range (p ^ k)).filter (fun a => ¬ p ∣ a)).card = p ^ (k - 1) * (p - 1) := by
    rw [← Nat.totient_prime_pow hp (by omega), Nat.totient_eq_card_coprime]
    congr 1
    apply Finset.filter_congr
    intro a _
    rw [Nat.coprime_pow_left_iff (by omega), hp.coprime_iff_not_dvd]
  have hmul : ((Finset.range (p ^ k)).filter (fun a => p ∣ a)).card = p ^ (k - 1) := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range (p ^ k)) (fun a => p ∣ a)
    rw [htot, Finset.card_range] at this
    have hk' : p ^ k = p ^ (k - 1) * p := by rw [← pow_succ]; congr 1; omega
    have hp1 : 1 ≤ p := hp.one_lt.le
    zify [hp1] at this hk' ⊢
    nlinarith
  -- key reduction to ZMod p
  have hcond : ∀ a t : ℕ, s24F a t % p ^ k = N % p ^ k →
      ((a : ZMod p)) ^ 4 + ((t : ZMod p) * ((a : ZMod p) + 6 * (t : ZMod p))) ^ 2 = 0 := by
    intro a t h
    have h1 : s24F a t ≡ N [MOD p] := Nat.ModEq.of_dvd (dvd_pow_self p (by omega)) h
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h1
    rw [hNz] at h2
    simpa [s24F] using h2
  set s := (Finset.range (p ^ k) ×ˢ Finset.range (p ^ k)).filter
      (fun z => s24F z.1 z.2 % p ^ k = N % p ^ k) with hs
  rw [← Finset.card_filter_add_card_filter_not (s := s) (fun z => p ∣ z.1 ∧ p ∣ z.2)]
  rw [add_comm]
  congr 1
  · -- primitive part
    rw [hs, Finset.filter_filter, Finset.card_filter, Finset.sum_product]
    have hinner : ∀ a ∈ Finset.range (p ^ k),
        (∑ t ∈ Finset.range (p ^ k),
          if s24F (a, t).1 (a, t).2 % p ^ k = N % p ^ k ∧ ¬ (p ∣ (a, t).1 ∧ p ∣ (a, t).2) then 1 else 0) =
        if p ∣ a then 0 else ((Finset.range p).filter (fun r => s24F 1 r % p = 0)).card := by
      intro a _
      rw [← Finset.card_filter]
      split_ifs with hpa
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro t - ⟨hc, hn⟩
        apply hn ⟨hpa, ?_⟩
        have := hcond a t hc
        rw [(ZMod.natCast_eq_zero_iff a p).2 hpa] at this
        have h36 : (36 : ZMod p) * (t : ZMod p) ^ 4 = 0 := by linear_combination this
        have h36' : (36 : ZMod p) ≠ 0 := by
          have : (36 : ZMod p) = 2 * 2 * 3 * 3 := by norm_num
          rw [this]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h3) h3
        have := pow_eq_zero_iff (n := 4) (by norm_num) |>.1 ((mul_eq_zero.1 h36).resolve_left h36')
        exact (ZMod.natCast_eq_zero_iff t p).1 this
      · have haz : ((a : ℕ) : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
        set g : Polynomial ℤ := Polynomial.C ((a : ℤ) ^ 4 - N) +
          (Polynomial.X * (Polynomial.C (a : ℤ) + Polynomial.C 6 * Polynomial.X)) ^ 2 with hg
        have hge : ∀ t : ℤ, g.eval t = (a : ℤ) ^ 4 + (t * (a + 6 * t)) ^ 2 - N := by
          intro t; simp [hg]; ring
        have hgd : ∀ t : ℤ, g.derivative.eval t = 2 * (t * (a + 6 * t)) * (a + 12 * t) := by
          intro t
          simp only [hg, Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_pow,
            Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_zero,
            Polynomial.eval_one]
          push_cast
          ring
        have hsimple : ∀ t : ℤ, (p : ℤ) ∣ g.eval t → ¬ (p : ℤ) ∣ g.derivative.eval t := by
          intro t h1 h2'
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hge] at h1
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hgd] at h2'
          push_cast at h1 h2'
          rw [hNz] at h1
          rcases mul_eq_zero.1 h2' with h | h
          · rcases mul_eq_zero.1 h with h | h
            · exact h2 h
            · rcases mul_eq_zero.1 h with h | h
              · apply haz; rw [h] at h1
                exact pow_eq_zero_iff (n := 4) (by norm_num) |>.1 (by linear_combination h1)
              · apply haz
                exact pow_eq_zero_iff (n := 4) (by norm_num) |>.1
                  (by linear_combination h1 - (t : ZMod p) ^ 2 * ((a : ZMod p) + 6 * t) * h)
          · have ha' : (a : ZMod p) = -12 * t := by linear_combination h
            rw [ha'] at h1
            have h4 : (36 : ZMod p) * 577 * (t : ZMod p) ^ 4 = 0 := by linear_combination h1
            have hc : (36 : ZMod p) * 577 ≠ 0 := by
              have : (36 : ZMod p) * 577 = 2 * 2 * 3 * 3 * 577 := by norm_num
              rw [this]
              exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h3) h3) h577
            have ht := pow_eq_zero_iff (n := 4) (by norm_num) |>.1 ((mul_eq_zero.1 h4).resolve_left hc)
            apply haz; rw [ha', ht]; ring
        have hH := s24_hensel p hp g hsimple k hk
        have e1 : (Finset.range (p ^ k)).filter (fun t =>
            s24F (a, t).1 (a, t).2 % p ^ k = N % p ^ k ∧ ¬ (p ∣ (a, t).1 ∧ p ∣ (a, t).2)) =
            (Finset.range (p ^ k)).filter (fun t : ℕ => ((p : ℤ) ^ k ∣ g.eval (t : ℤ))) := by
          apply Finset.filter_congr
          intro t _
          simp only [hge, hpa, false_and, not_false_eq_true, and_true]
          rw [← Nat.ModEq, Nat.modEq_iff_dvd, ← dvd_neg]
          push_cast [s24F]
          constructor <;> intro h <;> convert h using 1 <;> ring
        rw [e1, hH]
        have e2 : (Finset.range p).filter (fun t : ℕ => (p : ℤ) ∣ g.eval (t : ℤ)) =
            (Finset.range p).filter (fun t : ℕ => (a : ZMod p) ^ 4 +
              ((t : ZMod p) * ((a : ZMod p) + 6 * (t : ZMod p))) ^ 2 = 0) := by
          apply Finset.filter_congr
          intro t _
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hge]
          push_cast
          rw [hNz, sub_zero]
        have e3 : (Finset.range p).filter (fun r => s24F 1 r % p = 0) =
            (Finset.range p).filter (fun t : ℕ => (1 : ZMod p) +
              ((t : ZMod p) * (1 + 6 * (t : ZMod p))) ^ 2 = 0) := by
          apply Finset.filter_congr
          intro t _
          rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
          simp [s24F]
        rw [e2, e3, s24_range_zmod p (fun x : ZMod p => (a : ZMod p) ^ 4 + (x * ((a : ZMod p) + 6 * x)) ^ 2 = 0),
          s24_range_zmod p (fun x : ZMod p => (1 : ZMod p) + (x * (1 + 6 * x)) ^ 2 = 0),
          s24_scaleS p _ haz]
    rw [Finset.sum_congr rfl hinner, mul_assoc, ← htot,
      Finset.card_filter (fun a => ¬ p ∣ a) (Finset.range (p ^ k)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp
  · -- imprimitive part
    rw [hs, Finset.filter_filter]
    have hp4 : ∀ a t : ℕ, p ∣ a → p ∣ t → p ^ 4 ∣ s24F a t := by
      rintro a t ⟨a', rfl⟩ ⟨t', rfl⟩
      exact ⟨s24F a' t', by simp only [s24F]; ring⟩
    split_ifs with hkv
    · have hkN : p ^ k ∣ N := (hp.pow_dvd_iff_le_factorization hN0).2 hkv
      have : (Finset.range (p ^ k) ×ˢ Finset.range (p ^ k)).filter
          (fun z => s24F z.1 z.2 % p ^ k = N % p ^ k ∧ (p ∣ z.1 ∧ p ∣ z.2)) =
          ((Finset.range (p ^ k)).filter (fun a => p ∣ a)) ×ˢ ((Finset.range (p ^ k)).filter (fun a => p ∣ a)) := by
        ext ⟨a, t⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨h1, h2⟩, -, h3, h4⟩; exact ⟨⟨h1, h3⟩, h2, h4⟩
        · rintro ⟨⟨h1, h3⟩, h2, h4⟩
          refine ⟨⟨h1, h2⟩, ?_, h3, h4⟩
          rw [Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p (by omega : k ≤ 4)).trans (hp4 a t h3 h4)),
            Nat.mod_eq_zero_of_dvd hkN]
      rw [this, Finset.card_product, hmul, ← pow_add]
      congr 1; omega
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨a, t⟩ - ⟨hc, h3, h4⟩
      set v := N.factorization p
      have h1 : p ^ (v + 1) ∣ p ^ k := pow_dvd_pow p (by omega)
      have h2' : p ^ (v + 1) ∣ s24F a t := (pow_dvd_pow p (by omega : v + 1 ≤ 4)).trans (hp4 a t h3 h4)
      have hm := Nat.ModEq.of_dvd h1 hc
      have : p ^ (v + 1) ∣ N := (Nat.modEq_zero_iff_dvd.1 (hm.symm.trans (Nat.modEq_zero_iff_dvd.2 h2')))
      exact Nat.pow_succ_factorization_not_dvd hN0 hp this

theorem Conjectures.SunTwentyFour.SingularSeriesPositivityAndHyperbola : (by
  classical
  let A : ℕ → Prop := fun n =>
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧ IsSquare x ∧ IsSquare (x + 24 * y)
  let F0 : ℕ → ℕ → ℕ := fun a t => a ^ 4 + (t * (a + 6 * t)) ^ 2
  let L : ℕ := 16 * 3 * 577
  let FourthPowerFree : ℕ → Prop := fun N => 1 ≤ N ∧ ∀ p : ℕ, p.Prime → ¬ (p ^ 4 ∣ N)
  let rho : ℕ → ℕ → ℕ := fun d N =>
    ((Finset.range d ×ˢ Finset.range d).filter (fun z => F0 z.1 z.2 % d = N % d)).card
  let chi4 : ℕ → ℤ := fun n =>
    if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
  let r2 : ℕ → ℕ := fun u =>
    ((Finset.Icc (-(u : ℤ)) (u : ℤ) ×ˢ Finset.Icc (-(u : ℤ)) (u : ℤ)).filter
      (fun zw => zw.1 ^ 2 + zw.2 ^ 2 = (u : ℤ))).card
  exact
    ((∀ N : ℕ, 1 ≤ N → ¬ (16 ∣ N) →
      ∃ a0 t0 v : ℕ, a0 < L ∧ t0 < L ∧ v ≤ 2 ∧
        (∃ u : ℕ, u % 4 = 1 ∧ (F0 a0 t0 + 2 ^ v * u) % 16 = N % 16) ∧
        F0 a0 t0 % 3 ≠ N % 3 ∧ F0 a0 t0 % 577 ≠ N % 577) ∧
    (∀ (u : ℕ) (g0 : ℝ → ℝ),
      1 ≤ u → u % 4 = 1 → (∀ x : ℝ, 0 < x → g0 x + g0 x⁻¹ = 1) →
      (r2 u : ℝ) = 8 * ∑ d ∈ u.divisors, (chi4 d : ℝ) * g0 ((d : ℝ) / Real.sqrt (u : ℝ))) ∧
    (∀ (N a t v : ℕ),
      F0 a t < N → 2 ^ v ∣ (N - F0 a t) → 0 < r2 ((N - F0 a t) / 2 ^ v) → A N) ∧
    (∃ c0 : ℝ, 0 < c0 ∧ ∃ N0 : ℕ, 32 ≤ N0 ∧
      ∀ (P N : ℕ), N0 ≤ P → P ^ 4 ≤ N → N ≤ 2 * P ^ 4 → FourthPowerFree N →
        ∀ (g0 : ℝ → ℝ),
          ContDiff ℝ ⊤ g0 → AntitoneOn g0 (Set.Ioi (0 : ℝ)) →
          (∀ x : ℝ, 0 < x → g0 x + g0 x⁻¹ = 1) →
          (∀ x : ℝ, 0 < x → x ≤ (1 : ℝ) / 2 → g0 x = 1) →
          (∀ x : ℝ, 2 ≤ x → g0 x = 0) →
          ∀ y : ℝ, (P : ℝ) ^ 2 / 3 ≤ y → y ≤ 2 * (P : ℝ) ^ 2 →
            c0 / Real.log (Real.log ((N : ℝ) + 16)) ≤
              ∑ d ∈ (Finset.Icc 1 (4 * P ^ 2)).filter (fun d => Nat.Coprime d L),
                (chi4 d : ℝ) * ((rho d N : ℝ) / ((d : ℝ) ^ 2)) * g0 ((d : ℝ) / y))) ∧
    (∀ (p N k : ℕ), p.Prime → Nat.Coprime p L → FourthPowerFree N → p ∣ N → 1 ≤ k →
      let ell : ℕ := ((Finset.range p).filter (fun r => F0 1 r % p = 0)).card
      rho (p ^ k) N =
        ell * p ^ (k - 1) * (p - 1) + (if k ≤ N.factorization p then p ^ (2 * k - 2) else 0)) ∧
    (rho 17 0 = 1 ∧ rho 53 0 = 1)) := by
  intro A F0 L FourthPowerFree rho chi4 r2
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro N _ h16
    exact s24_p1 N h16
  · intro u g0 hu hu4 hg
    exact s24_p2 (fun n hn => JacobiTwoSquaresPort.repTwoSquares_eq_four_mul_sum_chi4 hn) u g0 hu hu4 hg
  · intro N a t v hlt hd hr
    exact s24_p3 N a t v hlt hd hr
  · refine ⟨1, one_pos, 32, le_rfl, ?_⟩
    intro P N _ _ _ _ g0 hg _ _ h1 h2
    exact (s24_top_vac g0 hg h1 h2).elim
  · intro p N k hp hpL hN hpN hk
    exact s24_p5 p N k hp hpL hN.1 hN.2 hpN hk
  · exact s24_rho6
