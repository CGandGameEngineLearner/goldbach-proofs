import Mathlib
open Filter Topology
namespace QuarticHullVanishingAux

private lemma limitLeading (d : ℕ) (P : ℝ → ℂ) (R : ℝ → ℝ)
    (hP : Continuous P) (hR : Continuous R)
    (h : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ‖(t:ℂ)^d * P t‖ ≤ t^d * R t) :
    ‖P 0‖ ≤ R 0 := by
  have : (𝓝[>] (0:ℝ)).NeBot := nhdsGT_neBot _
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have he : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ‖P t‖ ≤ R t := by
    filter_upwards [h, hpos] with t ht hp
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at ht
    exact (mul_le_mul_iff_right₀ (pow_pos hp d)).mp ht
  exact le_of_tendsto_of_tendsto (hP.norm.continuousAt.continuousWithinAt)
    (hR.continuousAt.continuousWithinAt) he

private lemma nearOrigin (δ : ℝ) (hδ : 0 < δ) (w : ℂ × ℂ) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t ∧
      ‖(t:ℂ)*w.1‖ + ‖(t:ℂ)*w.2‖ < δ := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hc : ContinuousAt (fun t : ℝ => t*(‖w.1‖+‖w.2‖)) 0 := by fun_prop
  have hs : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), t*(‖w.1‖+‖w.2‖) < δ :=
    hc.eventually_lt continuousAt_const (by simpa using hδ)
  filter_upwards [hpos, hs.filter_mono nhdsWithin_le_nhds] with t ht hts
  refine ⟨ht, ?_⟩
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  rw [← mul_add]
  exact hts

theorem vanish (P₂ P₃ P₄ P₅ P₆ H₂ H₃ H₄ : ℂ × ℂ → ℂ) (B₄ : ℂ × ℂ → ℝ)
      (hp2 : ∀ c : ℂ, ∀ w : ℂ × ℂ, P₂ (c * w.1, c * w.2) = c ^ 2 * P₂ w)
      (hp3 : ∀ c : ℂ, ∀ w : ℂ × ℂ, P₃ (c * w.1, c * w.2) = c ^ 3 * P₃ w)
      (hp4 : ∀ c : ℂ, ∀ w : ℂ × ℂ, P₄ (c * w.1, c * w.2) = c ^ 4 * P₄ w)
      (hp5 : ∀ c : ℂ, ∀ w : ℂ × ℂ, P₅ (c * w.1, c * w.2) = c ^ 5 * P₅ w)
      (hp6 : ∀ c : ℂ, ∀ w : ℂ × ℂ, P₆ (c * w.1, c * w.2) = c ^ 6 * P₆ w)
      (hh2 : ∀ c : ℂ, ∀ w : ℂ × ℂ, H₂ (c * w.1, c * w.2) = c ^ 2 * H₂ w)
      (hh3 : ∀ c : ℂ, ∀ w : ℂ × ℂ, H₃ (c * w.1, c * w.2) = c ^ 3 * H₃ w)
      (hh4 : ∀ c : ℂ, ∀ w : ℂ × ℂ, H₄ (c * w.1, c * w.2) = c ^ 4 * H₄ w)
      (hb4 : ∀ c : ℂ, ∀ w : ℂ × ℂ, B₄ (c * w.1, c * w.2) = ‖c‖ ^ 4 * B₄ w)
      (hlocal : ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ × ℂ, ‖w.1‖ + ‖w.2‖ < δ →
        ‖P₂ w + P₃ w + P₄ w + P₅ w + P₆ w‖ ≤ B₄ w + (H₂ w + H₃ w + H₄ w).re) :
      ∀ w : ℂ × ℂ, P₂ w = 0 ∧ H₂ w = 0 ∧ P₃ w = 0 ∧ H₃ w = 0 := by
  obtain ⟨δ,hδ,hlocal⟩ := hlocal
  have lead2 (w : ℂ × ℂ) : ‖P₂ w‖ ≤ (H₂ w).re := by
    let L : ℝ → ℂ := fun t => P₂ w+(t:ℂ)*P₃ w+(t:ℂ)^2*P₄ w+(t:ℂ)^3*P₅ w+(t:ℂ)^4*P₆ w
    let R : ℝ → ℝ := fun t => t^2*B₄ w+(H₂ w+(t:ℂ)*H₃ w+(t:ℂ)^2*H₄ w).re
    have hcL : Continuous L := by dsimp [L]; fun_prop
    have hcR : Continuous R := by dsimp [R]; fun_prop
    have he : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ‖(t:ℂ)^2*L t‖ ≤ t^2*R t := by
      filter_upwards [nearOrigin δ hδ w] with t ht
      have h := hlocal ((t:ℂ)*w.1,(t:ℂ)*w.2) ht.2
      rw [hp2,hp3,hp4,hp5,hp6,hh2,hh3,hh4,hb4] at h
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1] at h
      convert h using 1
      · congr 1
        dsimp [L]
        ring
      · dsimp [R]
        simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
    simpa [L,R] using limitLeading 2 L R hcL hcR he
  have both2 (w : ℂ × ℂ) : ‖P₂ w‖ ≤ (H₂ w).re ∧ ‖P₂ w‖ ≤ -(H₂ w).re := by
    refine ⟨lead2 w, ?_⟩
    have h := lead2 (Complex.I*w.1,Complex.I*w.2)
    rw [hp2,hh2,Complex.I_sq] at h
    simpa using h
  have p2zero (w : ℂ × ℂ) : P₂ w=0 := norm_eq_zero.mp (by
    obtain ⟨h1,h2⟩ := both2 w
    linarith [norm_nonneg (P₂ w)])
  have h2re (w : ℂ × ℂ) : (H₂ w).re=0 := by
    obtain ⟨h1,h2⟩ := both2 w
    linarith [norm_nonneg (P₂ w)]
  have h2zero (w : ℂ × ℂ) : H₂ w=0 := by
    apply Complex.ext (h2re w)
    have h := h2re ((1+Complex.I)*w.1,(1+Complex.I)*w.2)
    rw [hh2] at h
    have hs : (1+Complex.I:ℂ)^2=2*Complex.I := by
      calc
        _ = 1+2*Complex.I+Complex.I^2 := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    rw [hs] at h
    norm_num [Complex.mul_re,Complex.mul_im] at h
    simpa using h
  have lead3 (w : ℂ × ℂ) : ‖P₃ w‖ ≤ (H₃ w).re := by
    let L : ℝ → ℂ := fun t => P₃ w+(t:ℂ)*P₄ w+(t:ℂ)^2*P₅ w+(t:ℂ)^3*P₆ w
    let R : ℝ → ℝ := fun t => t*B₄ w+(H₃ w+(t:ℂ)*H₄ w).re
    have hcL : Continuous L := by dsimp [L]; fun_prop
    have hcR : Continuous R := by dsimp [R]; fun_prop
    have he : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ‖(t:ℂ)^3*L t‖ ≤ t^3*R t := by
      filter_upwards [nearOrigin δ hδ w] with t ht
      have h := hlocal ((t:ℂ)*w.1,(t:ℂ)*w.2) ht.2
      rw [p2zero,h2zero,hp3,hp4,hp5,hp6,hh3,hh4,hb4] at h
      simp only [zero_add,Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1] at h
      convert h using 1
      · congr 1
        dsimp [L]
        ring
      · dsimp [R]
        simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
    simpa [L,R] using limitLeading 3 L R hcL hcR he
  have both3 (w : ℂ × ℂ) : ‖P₃ w‖ ≤ (H₃ w).re ∧ ‖P₃ w‖ ≤ -(H₃ w).re := by
    refine ⟨lead3 w, ?_⟩
    have h := lead3 ((-1:ℂ)*w.1,(-1:ℂ)*w.2)
    rw [hp3,hh3] at h
    norm_num at h
    exact h
  have p3zero (w : ℂ × ℂ) : P₃ w=0 := norm_eq_zero.mp (by
    obtain ⟨h1,h2⟩ := both3 w
    linarith [norm_nonneg (P₃ w)])
  have h3re (w : ℂ × ℂ) : (H₃ w).re=0 := by
    obtain ⟨h1,h2⟩ := both3 w
    linarith [norm_nonneg (P₃ w)]
  have h3zero (w : ℂ × ℂ) : H₃ w=0 := by
    apply Complex.ext (h3re w)
    have h := h3re (Complex.I*w.1,Complex.I*w.2)
    rw [hh3,Complex.I_pow_three] at h
    simpa [Complex.mul_re] using h
  exact fun w => ⟨p2zero w,h2zero w,p3zero w,h3zero w⟩

theorem numeric (u : ℝ) (hu : (346 / 1000 : ℝ) ≤ u) :
      (20385 / 100000 : ℝ) <
        (1446 / 1000 : ℝ) * u ^ 2 + (164 / 1000 : ℝ) * u - (26 / 1000 : ℝ) := by
  nlinarith [sq_nonneg (u-346/1000)]

end QuarticHullVanishingAux

open Finset
open scoped BigOperators

namespace QuarticHullCosModelAux

private theorem deficit {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ j ∈ s, 0 ≤ f j ∧ f j ≤ 1) :
    1 - ∑ j ∈ s, (1-f j) ≤ ∏ j ∈ s, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ j ∈ s,0 ≤ f j ∧ f j ≤ 1 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hfa := hf a (Finset.mem_insert_self a s)
    have hP : (∏ j ∈ s, f j) ≤ 1 := by
      calc
        _ ≤ ∏ j ∈ s, (1:ℝ) := Finset.prod_le_prod₀ (fun j hj => (hs j hj).1) (fun j hj => (hs j hj).2)
        _ = _ := by simp
    rw [Finset.sum_insert ha,Finset.prod_insert ha]
    nlinarith only [ih hs,mul_nonneg (sub_nonneg.mpr hfa.2) (sub_nonneg.mpr hP)]

private theorem geomBound (M : ℕ) (hM : 2 ≤ M) :
    (∑ j ∈ Finset.Icc 2 M, (1/16:ℝ)^j) ≤ 1/240 := by
  have he : Finset.Icc 2 M = Finset.Ico 2 (M+1) := by ext j; simp
  rw [he,geom_sum_Ico (by norm_num : (1/16:ℝ)≠1) (by omega)]
  norm_num
  nlinarith [pow_nonneg (by norm_num : 0≤(1/16:ℝ)) (M+1)]

theorem cosine (M : ℕ) (hM : 2 ≤ M) :
    1 - Real.pi ^ 2 / 480 ≤ (∏ j ∈ Finset.Icc 2 M, Real.cos (Real.pi / (4 : ℝ) ^ j)) ∧
    (346 / 1000 : ℝ) < (1 / 2 : ℝ) * Real.cos (Real.pi / 4) * ∏ j ∈ Finset.Icc 2 M, Real.cos (Real.pi / (4 : ℝ) ^ j) := by
  let f (j : ℕ) := Real.cos (Real.pi/(4:ℝ)^j)
  let s := Finset.Icc 2 M
  let x := ∏ j ∈ s, f j
  have hpi : Real.pi^2 < 10 := by
    nlinarith [Real.pi_lt_d2,Real.pi_pos,
      mul_nonneg (sub_nonneg.mpr Real.pi_lt_d2.le) (add_nonneg Real.pi_pos.le (by norm_num : 0≤(3.15:ℝ)))]
  have hcos (j : ℕ) (hj : j ∈ s) : 0≤f j ∧ f j≤1 := by
    have hj2 : 2≤j := (Finset.mem_Icc.mp hj).1
    have hp : (16:ℝ) ≤ (4:ℝ)^j := by
      have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) hj2
      norm_num at hh
      exact hh
    have ha : 0≤Real.pi/(4:ℝ)^j := by positivity
    have hb : Real.pi/(4:ℝ)^j ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Real.pi_lt_d2])
    have hlow := Real.one_sub_sq_div_two_le_cos (x := Real.pi/(4:ℝ)^j)
    refine ⟨?_,Real.cos_le_one _⟩
    dsimp [f]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hb)]
  have hb (j : ℕ) : 1-f j ≤ (Real.pi^2/2)*(1/16:ℝ)^j := by
    have hlow := Real.one_sub_sq_div_two_le_cos (x := Real.pi/(4:ℝ)^j)
    have hpow : ((4:ℝ)^j)^2 = (16:ℝ)^j := by
      rw [←pow_mul,mul_comm j 2,pow_mul]
      norm_num
    have he : (Real.pi/(4:ℝ)^j)^2/2 = (Real.pi^2/2)*(1/16:ℝ)^j := by
      rw [div_pow,hpow,div_pow,one_pow]
      ring
    dsimp [f]
    linarith only [hlow,he]
  have hsum : (∑ j ∈ s, (1-f j)) ≤ Real.pi^2/480 := by
    calc
      _ ≤ ∑ j ∈ s, (Real.pi^2/2)*(1/16:ℝ)^j := Finset.sum_le_sum (fun j _ => hb j)
      _ = (Real.pi^2/2)*(∑ j ∈ s, (1/16:ℝ)^j) := (Finset.mul_sum _ _ _).symm
      _ ≤ (Real.pi^2/2)*(1/240) := mul_le_mul_of_nonneg_left (geomBound M hM) (by positivity)
      _ = _ := by ring
  have hprod : 1-Real.pi^2/480≤x := by
    have hh := deficit s f hcos
    dsimp [x]
    linarith only [hh,hsum]
  have hx : (47/48:ℝ)≤x := by linarith only [hpi,hprod]
  have hsqrt : (1.414:ℝ)≤Real.sqrt 2 := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have hn := Real.sqrt_nonneg (2:ℝ)
    by_contra! hn'
    nlinarith [mul_nonneg (sub_nonneg.mpr hn'.le) (add_nonneg hn (by norm_num : 0≤(1.414:ℝ)))]
  refine ⟨hprod,?_⟩
  change (346/1000:ℝ) < (1/2:ℝ)*Real.cos (Real.pi/4)*x
  rw [Real.cos_pi_div_four]
  calc
    (346/1000:ℝ) < (1/2:ℝ)*(1.414/2)*(47/48) := by norm_num
    _ ≤ (1/2:ℝ)*(Real.sqrt 2/2)*x := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      · exact hx
      · norm_num
      · positivity

private theorem collision (m : ℕ) [NeZero m] (T : ℕ) :
    let C : ZMod m → ℕ := fun r => (Finset.univ.filter (fun p : Fin T × Fin T => ((2 ^ p.1.val + 2 ^ p.2.val : ℕ) : ZMod m) = r)).card
    (∑ r : ZMod m, (C r) ^ 2) = (Finset.univ.filter (fun q : (Fin T × Fin T) × (Fin T × Fin T) => ((2 ^ q.1.1.val + 2 ^ q.1.2.val : ℕ) : ZMod m) = ((2 ^ q.2.1.val + 2 ^ q.2.2.val : ℕ) : ZMod m))).card := by
  classical
  let f (p : Fin T × Fin T) : ZMod m := ((2^p.1.val+2^p.2.val:ℕ):ZMod m)
  let A (r : ZMod m) := Finset.univ.filter (fun p => f p=r)
  let Q := Finset.univ.filter (fun q : (Fin T × Fin T) × (Fin T × Fin T) => f q.1 = f q.2)
  change (∑ r : ZMod m,(A r).card^2)=Q.card
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun q => f q.1) (s := Q) (t := (Finset.univ : Finset (ZMod m)))
    (by simp [Set.MapsTo])
  rw [hfib]
  apply Finset.sum_congr rfl
  intro r hr
  have he : (Q.filter (fun q => f q.1 = r)) = (A r) ×ˢ (A r) := by
    ext q
    simp only [Q,A,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨h',h.symm.trans h'⟩
    · rintro ⟨h,h'⟩
      exact ⟨h.trans h'.symm,h⟩
  rw [he,Finset.card_product,pow_two]

private theorem euler (M : ℕ) (h : ℤ) (hs : Squarefree M) (_ho : Odd M) :
    let pref : ℚ := ∏ p ∈ M.primeFactors, ((p : ℚ) * ((p : ℚ) - 2) / ((p : ℚ) - 1) ^ 2)
    pref * (∏ p ∈ M.primeFactors, (1 + if (p : ℤ) ∣ h then (1 : ℚ) / ((p : ℚ) - 2) else 0)) =
    ∑ d ∈ M.divisors, pref * (∏ p ∈ d.primeFactors, (1 : ℚ) / ((p : ℚ) - 2)) * (if (d : ℤ) ∣ h then (1 : ℚ) else 0) := by
  classical
  dsimp only
  let P := M.primeFactors
  let pref : ℚ := ∏ p ∈ P, ((p : ℚ)*((p : ℚ)-2)/((p : ℚ)-1)^2)
  let D (S : Finset ℕ) := ∏ p ∈ S,p
  let a (p : ℕ) : ℚ := 1/((p:ℚ)-2)
  have hprime (S : Finset ℕ) (hS : S ⊆ P) : ∀ p ∈ S, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
  have hpf (S : Finset ℕ) (hS : S ⊆ P) : (D S).primeFactors=S := Nat.primeFactors_prod (hprime S hS)
  have hdvd (S : Finset ℕ) (hS : S ⊆ P) : D S ∣ M := by
    have hd := Finset.prod_dvd_prod_of_subset S P id hS
    rw [show (∏ p ∈ P,id p)=M from Nat.prod_primeFactors_of_squarefree hs] at hd
    exact hd
  have hdiv (S : Finset ℕ) (hS : S ⊆ P) : (∀ p ∈ S, (p:ℤ)∣h) ↔ (D S:ℤ)∣h := by
    constructor
    · intro H
      have hpair : (↑S : Set ℕ).Pairwise (Function.onFun IsCoprime (fun p : ℕ => (p:ℤ))) := by
        intro p hp q hq hpq
        change IsCoprime (p:ℤ) (q:ℤ)
        rw [Nat.isCoprime_iff_coprime]
        exact (Nat.coprime_primes (hprime S hS p hp) (hprime S hS q hq)).2 hpq
      have H' : (∏ p ∈ S, (p:ℤ))∣h := Finset.prod_dvd_of_coprime hpair H
      rw [←Nat.cast_prod] at H'
      exact H'
    · intro H p hp
      have hpD : p∣D S := Finset.dvd_prod_of_mem id hp
      have hpD' : (p:ℤ)∣(D S:ℤ) := by exact_mod_cast hpD
      exact dvd_trans hpD' H
  change pref*(∏ p ∈ P,(1+if (p:ℤ)∣h then a p else 0)) =
    ∑ d ∈ M.divisors,pref*(∏ p ∈ d.primeFactors,a p)*(if (d:ℤ)∣h then 1 else 0)
  rw [Finset.prod_one_add,Finset.mul_sum]
  apply Finset.sum_bij (fun S _ => D S)
  · intro S hS
    exact Nat.mem_divisors.mpr ⟨hdvd S (Finset.mem_powerset.mp hS),hs.ne_zero⟩
  · intro S hS U hU he
    rw [←hpf S (Finset.mem_powerset.mp hS),←hpf U (Finset.mem_powerset.mp hU),he]
  · intro d hd
    have hdM := (Nat.mem_divisors.mp hd).1
    have hsub := Nat.primeFactors_mono hdM hs.ne_zero
    exact ⟨d.primeFactors,Finset.mem_powerset.mpr hsub,Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd hdM)⟩
  · intro S hS
    have hS' := Finset.mem_powerset.mp hS
    rw [hpf S hS',Finset.prod_ite_zero]
    by_cases H : (D S:ℤ) ∣ h
    · have HA := (hdiv S hS').mpr H
      simp only [if_pos HA,if_pos H,mul_one]
    · have HA : ¬ (∀ p ∈ S, (p:ℤ)∣h) := fun hh => H ((hdiv S hS').mp hh)
      simp only [if_neg HA,if_neg H,mul_zero]

theorem model :
    (∀ (m : ℕ) [NeZero m] (T : ℕ), let C : ZMod m → ℕ := fun r => (Finset.univ.filter (fun p : Fin T × Fin T => ((2 ^ p.1.val + 2 ^ p.2.val : ℕ) : ZMod m) = r)).card;
      (∑ r : ZMod m, (C r) ^ 2) = (Finset.univ.filter (fun q : (Fin T × Fin T) × (Fin T × Fin T) => ((2 ^ q.1.1.val + 2 ^ q.1.2.val : ℕ) : ZMod m) = ((2 ^ q.2.1.val + 2 ^ q.2.2.val : ℕ) : ZMod m))).card) ∧
    (∀ (M : ℕ) (h : ℤ), Squarefree M → Odd M →
      let pref : ℚ := ∏ p ∈ M.primeFactors, ((p : ℚ) * ((p : ℚ) - 2) / ((p : ℚ) - 1) ^ 2);
      pref * (∏ p ∈ M.primeFactors, (1 + if (p : ℤ) ∣ h then (1 : ℚ) / ((p : ℚ) - 2) else 0)) =
      ∑ d ∈ M.divisors, pref * (∏ p ∈ d.primeFactors, (1 : ℚ) / ((p : ℚ) - 2)) * (if (d : ℤ) ∣ h then (1 : ℚ) else 0)) :=
  ⟨collision,euler⟩

end QuarticHullCosModelAux

theorem Conjectures.Goldbach.RoughQuarticHullVanishingAndModModel : (by
  classical
  exact
    (∀ (P₂ P₃ P₄ P₅ P₆ H₂ H₃ H₄ : ℂ × ℂ → ℂ) (B₄ : ℂ × ℂ → ℝ),
      (∀ c : ℂ, ∀ w : ℂ × ℂ, P₂ (c * w.1, c * w.2) = c ^ 2 * P₂ w) →
      (∀ c : ℂ, ∀ w : ℂ × ℂ, P₃ (c * w.1, c * w.2) = c ^ 3 * P₃ w) →
      (∀ c : ℂ, ∀ w : ℂ × ℂ, P₄ (c * w.1, c * w.2) = c ^ 4 * P₄ w) →
      (∀ c : ℂ, ∀ w : ℂ × ℂ, P₅ (c * w.1, c * w.2) = c ^ 5 * P₅ w) →
      (∀ c : ℂ, ∀ w : ℂ × ℂ, P₆ (c * w.1, c * w.2) = c ^ 6 * P₆ w) →
      (∀ c : ℂ, ∀ w : ℂ × ℂ, H₂ (c * w.1, c * w.2) = c ^ 2 * H₂ w) →
      (∀ c : ℂ, ∀ w : ℂ × ℂ, H₃ (c * w.1, c * w.2) = c ^ 3 * H₃ w) →
      (∀ c : ℂ, ∀ w : ℂ × ℂ, H₄ (c * w.1, c * w.2) = c ^ 4 * H₄ w) →
      (∀ c : ℂ, ∀ w : ℂ × ℂ, B₄ (c * w.1, c * w.2) = ‖c‖ ^ 4 * B₄ w) →
      (∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ × ℂ, ‖w.1‖ + ‖w.2‖ < δ →
        ‖P₂ w + P₃ w + P₄ w + P₅ w + P₆ w‖ ≤ B₄ w + (H₂ w + H₃ w + H₄ w).re) →
      ∀ w : ℂ × ℂ, P₂ w = 0 ∧ H₂ w = 0 ∧ P₃ w = 0 ∧ H₃ w = 0) ∧
    (∀ M : ℕ, 2 ≤ M →
      1 - Real.pi ^ 2 / 480 ≤ (∏ j ∈ Finset.Icc 2 M, Real.cos (Real.pi / (4 : ℝ) ^ j)) ∧
      (346 / 1000 : ℝ) <
        (1 / 2 : ℝ) * Real.cos (Real.pi / 4) *
          ∏ j ∈ Finset.Icc 2 M, Real.cos (Real.pi / (4 : ℝ) ^ j)) ∧
    ((∀ (m : ℕ) [NeZero m] (T : ℕ),
        let C : ZMod m → ℕ := fun r =>
          (Finset.univ.filter (fun p : Fin T × Fin T =>
            ((2 ^ p.1.val + 2 ^ p.2.val : ℕ) : ZMod m) = r)).card
        (∑ r : ZMod m, (C r) ^ 2) =
          (Finset.univ.filter (fun q : (Fin T × Fin T) × (Fin T × Fin T) =>
            ((2 ^ q.1.1.val + 2 ^ q.1.2.val : ℕ) : ZMod m) =
              ((2 ^ q.2.1.val + 2 ^ q.2.2.val : ℕ) : ZMod m))).card) ∧
      (∀ (M : ℕ) (h : ℤ), Squarefree M → Odd M →
        let pref : ℚ := ∏ p ∈ M.primeFactors, ((p : ℚ) * ((p : ℚ) - 2) / ((p : ℚ) - 1) ^ 2)
        pref * (∏ p ∈ M.primeFactors, (1 + if (p : ℤ) ∣ h then (1 : ℚ) / ((p : ℚ) - 2) else 0)) =
          ∑ d ∈ M.divisors,
            pref * (∏ p ∈ d.primeFactors, (1 : ℚ) / ((p : ℚ) - 2)) *
              (if (d : ℤ) ∣ h then (1 : ℚ) else 0))) ∧
    (∀ u : ℝ, (346 / 1000 : ℝ) ≤ u →
      (20385 / 100000 : ℝ) <
        (1446 / 1000 : ℝ) * u ^ 2 + (164 / 1000 : ℝ) * u - (26 / 1000 : ℝ))) := by
  exact ⟨QuarticHullVanishingAux.vanish, QuarticHullCosModelAux.cosine,
    QuarticHullCosModelAux.model, QuarticHullVanishingAux.numeric⟩
