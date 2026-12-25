import Mathlib

open Finset

theorem Conjectures.Goldbach.RoughPhaseSeparationOmissionAndTargetCount : (by
  classical
  exact
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (z1 z2 w1 w2 j1 l1 l2 : ZMod p),
      z1 * w2 - z2 * w1 = 1 → j1 ≠ 0 → (l1 ≠ 0 ∨ l2 ≠ 0) →
      ((Finset.univ : Finset (ZMod p)).filter
        (fun h => l1 * (j1 * w2 + h * z2) - l2 * (j1 * w1 + h * z1) = 0)).card ≤ 1) ∧
    (∀ (rStar target : ℝ) (pStar : ℕ) (S : Finset ℕ), 1 ≤ pStar →
      let circDist : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
      (∀ m1 ∈ S, ∀ m2 ∈ S, m1 ≠ m2 →
        32 / (pStar : ℝ) < circDist ((((m1 : ℤ) - (m2 : ℤ)) : ℝ) * rStar)) →
      (S.filter (fun m => circDist ((m : ℝ) * rStar - target) ≤ 16 / (pStar : ℝ))).card ≤ 1) ∧
    (∀ (K : ℕ) (U : Fin K → Finset ℕ) (o : Fin K → ℕ) (Z : ℕ),
      (∀ i, ∀ p ∈ U i, Nat.Prime p) →
      (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
      (∀ i, o i ∈ U i) →
      let P : Fin K → ℕ := fun i => ∏ p ∈ U i, p
      let Pfull : ℕ := ∏ i : Fin K, P i
      let D : ℕ := ∏ i : Fin K, (P i / o i)
      let M : ℕ := D * Z
      Nat.Coprime Z Pfull →
      Nat.gcd M Pfull = D ∧ M / Nat.gcd M Pfull = Z ∧ ∀ i : Fin K, P i / Nat.gcd D (P i) = o i) ∧
    (∀ (B shift : ℝ) (S : Finset ℤ), 0 ≤ B →
      (∀ h ∈ S, |(h : ℝ) + shift| ≤ B) →
      S.card ≤ Nat.floor (2 * B) + 1 ∧ (B = 16 → S.card ≤ 33))) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p _ z₁ z₂ w₁ w₂ j a b h hj hn
    rw [card_le_one]
    intro r hr s hs
    have er := (mem_filter.mp hr).2
    have es := (mem_filter.mp hs).2
    by_contra ne
    have hz : a*z₂-b*z₁ = 0 := by
      apply (mul_eq_zero.mp (show (r-s)*(a*z₂-b*z₁) = 0 by
        linear_combination er - es)).resolve_left
      exact sub_ne_zero.mpr ne
    have hw : a*w₂-b*w₁ = 0 :=
      (mul_eq_zero.mp (show j*(a*w₂-b*w₁) = 0 by linear_combination er-r*hz)).resolve_left hj
    rcases hn with u|u
    · apply u; linear_combination z₁*hw - w₁*hz - a*h
    · apply u; linear_combination z₂*hw - w₂*hz - b*h
  · intro r t p S _ d h
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨a,b⟩ := mem_filter.mp hi
    obtain ⟨c,e⟩ := mem_filter.mp hj
    simp at a c
    obtain ⟨u,a,rfl⟩ := a
    obtain ⟨v,c,rfl⟩ := c
    by_contra ne
    have z := h u a v c (fun he => ne (by rw [he]))
    unfold d at b e z
    rw [← abs_sub_round_eq_min] at b e z
    let x : ℝ := u*r-t
    let y : ℝ := v*r-t
    have zz := z.trans_le (round_le _ (round x - round y))
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
      show ((u:ℝ)-v)*r-((round x:ℝ)-round y) = (x-round x)-(y-round y) by unfold x y; ring] at zz
    have f := zz.trans_le (abs_sub _ _)
    change |x-round x| ≤ _ at b
    change |y-round y| ≤ _ at e
    exact f.not_ge ((add_le_add b e).trans_eq (by ring))
  · intro K U o Z pr dis mem P A D M cz
    let V (i) := (U i).erase (o i)
    let Q (i) := ∏ p ∈ V i, p
    have pos (i) : 0 < o i := (pr i _ (mem i)).pos
    have qp (i) : 0 < Q i := prod_pos fun p hp => (pr i p (mem_erase.mp hp).2).pos
    have pq (i) : P i = Q i * o i := (prod_erase_mul _ _ (mem i)).symm
    have po (i) : P i / o i = Q i := by rw [pq,Nat.mul_div_cancel _ (pos i)]
    have dq : D = ∏ i, Q i := by unfold D; simp_rw [po]
    have dq0 : 0 < D := by rw [dq]; exact prod_pos fun i _ => qp i
    have total : A = D * ∏ i, o i := by
      unfold A
      rw [dq,← prod_mul_distrib]
      exact prod_congr rfl fun i _ => pq i
    have cop : Z.Coprime (∏ i, o i) := cz.of_dvd_right ⟨D,by rw [total,mul_comm]⟩
    have top : M.gcd A = D := by unfold M; rw [total,Nat.gcd_mul_left,cop.gcd_eq_one,mul_one]
    refine ⟨top, by rw [top];exact Nat.mul_div_cancel_left _ dq0,?_⟩
    intro i
    let B := ∏ j ∈ univ.erase i, Q j
    have qi : D = Q i * B := by rw [dq]; exact (mul_prod_erase _ _ (mem_univ i)).symm
    have ci : Nat.Coprime B (o i) := by
      refine Nat.coprime_prod_left_iff.mpr fun j hj => Nat.coprime_prod_left_iff.mpr fun p hp => ?_
      have ht := (mem_erase.mp hp).2
      exact (Nat.coprime_primes (pr j p ht) (pr i _ (mem i))).mpr fun e =>
        disjoint_left.mp (dis j i (mem_erase.mp hj).1) ht (e.symm ▸ mem i)
    rw [qi,pq,Nat.gcd_mul_left,ci.gcd_eq_one,mul_one,Nat.mul_div_cancel_left _ (qp i)]
  · intro B t S hb h
    suffices s : S.card ≤ ⌊2*B⌋₊ + 1 from ⟨s,fun he => by subst B; norm_num at s; exact s⟩
    by_cases hs : S.Nonempty
    · let m := S.min' hs
      let n := S.max' hs
      have a : S ⊆ Icc m n := fun x hx => mem_Icc.mpr ⟨min'_le _ _ hx,le_max' _ _ hx⟩
      have t1 := (abs_le.mp (h m (min'_mem _ hs))).1
      have t2 := (abs_le.mp (h n (max'_mem _ hs))).2
      have nn : m ≤ n := min'_le _ _ (max'_mem _ hs)
      have v : (n-m).toNat ≤ ⌊2*B⌋₊ := Nat.le_floor (by
        rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr nn),Int.cast_sub]; linarith)
      have z := card_le_card a
      rw [Int.card_Icc] at z
      omega
    · simp [not_nonempty_iff_eq_empty.mp hs]
