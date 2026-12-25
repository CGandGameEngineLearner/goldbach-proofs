import Mathlib

/-!
# Local densities, interior boxes and bounds on large prime factors

Original proof of the supplied Poisson–Dirichlet statements
(openai/math, Apache-2.0, revision 25d68c071b4859f800ddbe07a3d51f37830104d2).
Separate the primes dividing the modulus before evaluating the local density.
The last bound uses the difference of the two real exponents.
-/

namespace MFour
lemma crt :
    (∀ (P : Finset ℕ) (q : ℕ), (∀ p ∈ P, Nat.Prime p) → 1 ≤ q →
      ((1 : ℝ) / (q : ℝ)) * (∏ p ∈ P.filter (fun p => ¬ p ∣ q), (1 - (1 : ℝ) / (p : ℝ))) =
        (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))) /
          ((q : ℝ) * ∏ p ∈ P.filter (fun p => p ∣ q), (1 - (1 : ℝ) / (p : ℝ))) ∧
      (q.primeFactors ⊆ P →
        ((1 : ℝ) / (q : ℝ)) * (∏ p ∈ P.filter (fun p => ¬ p ∣ q), (1 - (1 : ℝ) / (p : ℝ))) =
          (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))) / (Nat.totient q : ℝ))) := by
  intro P q hp hq
  let f (p : ℕ) : ℝ := 1 - (1 : ℝ) / (p : ℝ)
  have hq₀ : q ≠ 0 := by omega
  have hq₁ : (q:ℝ) ≠ 0 := by exact_mod_cast hq₀
  have hprod : (∏ p ∈ P.filter (fun p => p ∣ q), f p) ≠ 0 := by
    apply ne_of_gt
    apply Finset.prod_pos
    intro p h
    have ht : (1:ℝ) < p := by exact_mod_cast (hp p (Finset.mem_filter.mp h).1).one_lt
    exact sub_pos.mpr (by simpa using one_div_lt_one_div_of_lt (show (0:ℝ) < 1 by norm_num) ht)
  have he : (1 : ℝ)/q * (∏ p ∈ P.filter (fun p => ¬ p ∣ q), f p) =
      (∏ p ∈ P, f p) / ((q : ℝ) * ∏ p ∈ P.filter (fun p => p ∣ q), f p) := by
    rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∣ q) f]
    field_simp
  refine ⟨he, fun hs => ?_⟩
  have hh : P.filter (fun p => p ∣ q) = q.primeFactors := by
    ext p
    rw [Finset.mem_filter]
    exact ⟨fun h => Nat.mem_primeFactors.mpr ⟨hp p h.1,h.2,hq₀⟩,
      fun h => ⟨hs h,(Nat.mem_primeFactors.mp h).2.1⟩⟩
  have ht : (q.totient:ℝ) = (q:ℝ) * ∏ p ∈ q.primeFactors, f p := by
    have h := congrArg (fun a : ℚ => (a:ℝ)) (Nat.totient_eq_mul_prod_factors q)
    simpa [f, one_div] using h
  rw [hh,← ht] at he
  exact he
end MFour

namespace MFour

lemma box :
    (∀ (d : ℕ) (a b : Fin d → ℝ), 1 ≤ d → (∀ i, 0 < a i ∧ a i < b i) → (∑ i : Fin d, b i) < 1 →
      ∃ ηmax : ℝ, 0 < ηmax ∧ ∀ η : ℝ, 0 < η → η < ηmax →
        (∀ i, 0 < a i - η ∧ a i + η < b i - η) ∧ (∑ i : Fin d, (b i + η)) < 1) := by
  intro d a b hd hab hsum
  have hD : (0:ℝ) < d := by exact_mod_cast (show 0 < d from hd)
  let t (i : Fin d) := min (a i) ((b i - a i)/2)
  have pos (i : Fin d) : 0 < t i :=
    lt_min (hab i).1 (div_pos (sub_pos.mpr (hab i).2) (by norm_num))
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ t
    ⟨⟨0,hd⟩, Finset.mem_univ _⟩
  refine ⟨min (t i) ((1 - ∑ j : Fin d, b j) / d),
    lt_min (pos i) (div_pos (sub_pos.mpr hsum) hD), ?_⟩
  intro η _ hη
  obtain ⟨hu, hv⟩ := lt_min_iff.mp hη
  constructor
  · intro j
    obtain ⟨hj, hj'⟩ := lt_min_iff.mp (hu.trans_le (hi j (Finset.mem_univ j)))
    exact ⟨sub_pos.mpr hj, by linarith only [hj']⟩
  · have h := (lt_div_iff₀ hD).mp hv
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [h]

lemma small : (by
  classical
  exact
    (∀ (X n : ℕ) (a : ℝ), 2 ≤ X → 1 ≤ n → n ≤ X → 0 < a →
      ((n.primeFactors.filter (fun p => (X : ℝ) ^ a < (p : ℝ))).card : ℝ) < 1 / a ∧
      (n.primeFactors.filter (fun p => (X : ℝ) ^ a < (p : ℝ))).card ≤ Nat.floor (1 / a))) := by
  classical
  intro X n a hX hn hnX ha
  let F := n.primeFactors.filter (fun p : ℕ => (X : ℝ) ^ a < (p : ℝ))
  have hx : (1 : ℝ) < X := by exact_mod_cast (show 1 < X from hX)
  have h : (F.card : ℝ) < 1 / a := by
    by_cases hf : F.Nonempty
    · have hd : (∏ p ∈ F, p) ∣ n :=
        dvd_trans (Finset.prod_dvd_prod_of_subset F n.primeFactors (fun p => p) (Finset.filter_subset _ _)) n.prod_primeFactors_dvd
      have hv : (∏ p ∈ F, (p : ℝ)) ≤ X := by
        simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr ((Nat.le_of_dvd hn hd).trans hnX)
      have hp : (∏ _ ∈ F, (X:ℝ)^a) < ∏ p ∈ F, (p:ℝ) :=
        Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => by positivity)
          (fun p hp => (Finset.mem_filter.mp hp).2) hf
      rw [Finset.prod_const, ← Real.rpow_mul_natCast (by positivity)] at hp
      apply (lt_div_iff₀ ha).mpr
      rw [mul_comm]
      by_contra! hh
      have hb := Real.rpow_le_rpow_of_exponent_le hx.le hh
      rw [Real.rpow_one] at hb
      exact (hp.trans_le hv).not_ge hb
    · rw [Finset.not_nonempty_iff_eq_empty.mp hf, Finset.card_empty, Nat.cast_zero]
      exact one_div_pos.mpr ha
  suffices k : ((n.primeFactors.filter (fun p => (X:ℝ)^a < (p:ℝ))).card : ℝ) < 1/a from
    ⟨k, Nat.le_floor k.le⟩
  refine lt_of_le_of_lt ?_ h
  apply Nat.cast_le.mpr
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := fun p : ℕ => (p : ℝ)))
  intro z hz
  obtain ⟨hz,hbz⟩ := Finset.mem_filter.mp hz
  simp at hz
  obtain ⟨p,hp,rfl⟩ := hz
  exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr hp,hbz⟩,rfl⟩

end MFour

namespace MFour

lemma attenuate : (∀ (j : ℕ) (x L V c bad : ℝ), 0 < x → 0 < L → 0 < V → 0 < c →
      bad ≤ (x / L ^ j) * L ^ (-(45 : ℝ) / 100) / V →
      c * L ^ (-(24 : ℝ) / 100) ≤ V →
      bad ≤ (1 / c) * x * L ^ (-(j : ℝ) - (21 : ℝ) / 100)) := by
  intro j x L V c bad hx hL hV hc hbad hl
  refine hbad.trans ((div_le_div_of_nonneg_left (by positivity)
    (mul_pos hc (Real.rpow_pos_of_pos hL _)) hl).trans ?_)
  have e : -(j : ℝ) - 21 / 100 =
      (-(45 : ℝ) / 100 - -(24 : ℝ) / 100) - j := by ring
  rw [e, Real.rpow_sub hL, Real.rpow_sub hL, Real.rpow_natCast]
  exact le_of_eq (by field_simp)

end MFour

theorem Conjectures.Goldbach.RoughCrtDensityAndSimplexRectangleShrink : (by
  classical
  exact
    (∀ (P : Finset ℕ) (q : ℕ), (∀ p ∈ P, Nat.Prime p) → 1 ≤ q →
      ((1 : ℝ) / (q : ℝ)) * (∏ p ∈ P.filter (fun p => ¬ p ∣ q), (1 - (1 : ℝ) / (p : ℝ))) =
        (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))) /
          ((q : ℝ) * ∏ p ∈ P.filter (fun p => p ∣ q), (1 - (1 : ℝ) / (p : ℝ))) ∧
      (q.primeFactors ⊆ P →
        ((1 : ℝ) / (q : ℝ)) * (∏ p ∈ P.filter (fun p => ¬ p ∣ q), (1 - (1 : ℝ) / (p : ℝ))) =
          (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))) / (Nat.totient q : ℝ))) ∧
    (∀ (d : ℕ) (a b : Fin d → ℝ), 1 ≤ d → (∀ i, 0 < a i ∧ a i < b i) → (∑ i : Fin d, b i) < 1 →
      ∃ ηmax : ℝ, 0 < ηmax ∧ ∀ η : ℝ, 0 < η → η < ηmax →
        (∀ i, 0 < a i - η ∧ a i + η < b i - η) ∧ (∑ i : Fin d, (b i + η)) < 1) ∧
    (∀ (X n : ℕ) (a : ℝ), 2 ≤ X → 1 ≤ n → n ≤ X → 0 < a →
      ((n.primeFactors.filter (fun p => (X : ℝ) ^ a < (p : ℝ))).card : ℝ) < 1 / a ∧
      (n.primeFactors.filter (fun p => (X : ℝ) ^ a < (p : ℝ))).card ≤ Nat.floor (1 / a)) ∧
    (∀ (j : ℕ) (x L V c bad : ℝ), 0 < x → 0 < L → 0 < V → 0 < c →
      bad ≤ (x / L ^ j) * L ^ (-(45 : ℝ) / 100) / V →
      c * L ^ (-(24 : ℝ) / 100) ≤ V →
      bad ≤ (1 / c) * x * L ^ (-(j : ℝ) - (21 : ℝ) / 100))) := by
  exact ⟨MFour.crt, MFour.box, MFour.small, MFour.attenuate⟩
