import Conjectures.TriangleLogSaving.Gc06.Fair

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
namespace TileC
open GreenTao Finset Filter Real
open scoped Classical
noncomputable section

def Scores (l w N : ℕ) (a : Bool) (P Q T J : Finset ℤ) (s d x : ZMod N) : Prop :=
  loc l x (s-x) d ∧ (∀ i ∈ P, inP (dim l) w N (heads w a) (x+i*d)) ∧
  (∀ i ∈ Q, inP (dim l) w N (heads w (!a)) (s-x+i*d)) ∧
  (∀ j ∈ J, ¬ ((gtW w*(s-x+j*d).val + heads w (!a)).Prime ∧
      gtR (dim l) N < gtW w*(s-x+j*d).val + heads w (!a))) ∧
  ∀ i ∈ T, passP (gtW w) (cutY N) (heads w a) (x+i*d).val

private def BasicScore (l w N : ℕ) (a : Bool) (P Q J : Finset ℤ) (s d x : ZMod N) : Prop :=
  loc l x (s-x) d ∧ (∀ i ∈ P, inP (dim l) w N (heads w a) (x+i*d)) ∧
  (∀ i ∈ Q, inP (dim l) w N (heads w (!a)) (s-x+i*d)) ∧
  (∀ j ∈ J, ¬ ((gtW w*(s-x+j*d).val + heads w (!a)).Prime ∧
      gtR (dim l) N < gtW w*(s-x+j*d).val + heads w (!a)))

-- The prime evaluation and nonnegativity are from the community module
-- GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.SelbergWeights.
variable {N l w : ℕ}

private lemma prodPW (P : Finset ℤ) (k w b : ℕ) (x d : ZMod N) :
    (∏ i ∈ P, pw k w N b (x+i*d)) =
      if ∀ i ∈ P, inP k w N b (x+i*d) then selbergG (gtW w) (gtR k N)^P.card else 0 := by
  split
  · rename_i h
    rw [← prod_const]
    exact prod_congr rfl fun i hi => ite_eq_left (h i hi)
  · rename_i h
    push Not at h
    obtain ⟨i,hi,hh⟩ := h
    exact prod_eq_zero hi (ite_eq_right hh)

private lemma basicPoint (a : Bool) (P Q J : Finset ℤ) (hj' : Disjoint J Q)
    (s d x : ZMod N) (hg : 0 < selbergG (gtW w) (gtR (dim l) N)) :
    let G := selbergG (gtW w) (gtR (dim l) N)
    G * test l P Q (pw (dim l) w N (heads w a)) (pw (dim l) w N (heads w (!a))) x (s-x) d ≤
      (if BasicScore l w N a P Q J s d x then G * G^(P.card+Q.card) else 0) +
      ∑ j ∈ J, test l P (insert j Q) (gtNu (dim l) w N (heads w a))
          (gtNu (dim l) w N (heads w (!a))) x (s-x) d := by
  intro G
  have nn (j : ℤ) (_ : j ∈ J) : 0 ≤ test l P (insert j Q) (gtNu (dim l) w N (heads w a))
          (gtNu (dim l) w N (heads w (!a))) x (s-x) d := by
    unfold test gtNu
    split
    · exact mul_nonneg (prod_nonneg fun _ _ => selbergNu_nonneg _ _ _ _)
        (prod_nonneg fun _ _ => selbergNu_nonneg _ _ _ _)
    · exact le_rfl
  have hn := sum_nonneg nn
  have hn' : 0 ≤ (if BasicScore l w N a P Q J s d x then G * G^(P.card+Q.card) else 0) := by
    split
    · exact mul_nonneg hg.le (pow_nonneg hg.le _)
    · exact le_rfl
  rw [test, prodPW, prodPW]
  split
  · rename_i hloc
    split
    · rename_i hp
      split
      · rename_i hq
        by_cases h : BasicScore l w N a P Q J s d x
        · rw [ite_eq_left h, pow_add]
          exact le_add_of_nonneg_right hn
        rw [ite_eq_right h, zero_add]
        have bad := h
        simp only [BasicScore, hloc, true_and] at bad
        push Not at bad
        obtain ⟨j,hj,hp',hr⟩ := bad hp hq
        refine le_trans (le_of_eq ?_) (single_le_sum nn hj)
        have he (R : Finset ℤ) (b : ℕ) (y : ZMod N)
            (hh : ∀ i ∈ R, inP (dim l) w N b (y+i*d)) :
            (∏ i ∈ R, gtNu (dim l) w N b (y+i*d)) = G^R.card := by
          rw [← prod_const]
          exact prod_congr rfl fun i hi =>
            selbergNu_of_prime _ _ _ _ (hh i hi).2.2.1 (hh i hi).2.2.2
        have hjq := disjoint_left.mp hj' hj
        rw [test, ite_eq_left hloc, prod_insert hjq, he P _ _ hp, he Q _ _ hq,
          gtNu, selbergNu_of_prime _ _ _ _ hp' hr]
        unfold G
        ring
      · rw [mul_zero, mul_zero]; exact add_nonneg hn' hn
    · rw [zero_mul, mul_zero]; exact add_nonneg hn' hn
  · rw [mul_zero]; exact add_nonneg hn' hn


private lemma pointScore (a : Bool) (P Q T J : Finset ℤ) (hj' : Disjoint J Q)
    (s d x : ZMod N) (hg : 0 < selbergG (gtW w) (gtR (dim l) N)) :
    let G := selbergG (gtW w) (gtR (dim l) N)
    let H := selbergG (fogV (dim l) w N) (gtR (dim l) N)
    G * testX l P Q T (pw (dim l) w N (heads w a)) (pw (dim l) w N (heads w (!a)))
      (fog (dim l) w N (heads w a)) x (s-x) d ≤
      (if Scores l w N a P Q T J s d x then G * G^(P.card+Q.card) * H^T.card else 0) +
      ∑ j ∈ J, testX l P (insert j Q) T (gtNu (dim l) w N (heads w a))
          (gtNu (dim l) w N (heads w (!a))) (fog (dim l) w N (heads w a)) x (s-x) d := by
  intro G H
  let B := ∏ i ∈ T, fog (dim l) w N (heads w a) (x+i*d)
  have bnn : 0 ≤ B := by
    refine prod_nonneg fun i _ => ?_
    unfold fog
    split
    · exact selbergG_nonneg _ _
    · exact le_rfl
  have key (R : Finset ℤ) (f g : ZMod N → ℝ) :
      testX l P R T f g (fog (dim l) w N (heads w a)) x (s-x) d =
      test l P R f g x (s-x) d * B := by
    unfold testX test B
    split <;> ring
  simp only [key, ← sum_mul, ← mul_assoc]
  have hb := mul_le_mul_of_nonneg_right (basicPoint a P Q J hj' s d x hg) bnn
  rw [add_mul] at hb
  refine hb.trans (add_le_add_left (le_of_eq ?_) _)
  by_cases h : ∀ i ∈ T, passP (gtW w) (cutY N) (heads w a) (x+i*d).val
  · have hB : B = H^T.card := by
      rw [← prod_const]
      exact prod_congr rfl fun i hi => ite_eq_left (h i hi)
    have eq : Scores l w N a P Q T J s d x ↔ BasicScore l w N a P Q J s d x :=
      ⟨fun t => ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1⟩, fun t => ⟨t.1,t.2.1,t.2.2.1,t.2.2.2,h⟩⟩
    rw [hB, ite_mul, zero_mul, if_congr eq.symm rfl rfl]
  · have hB : B = 0 := by
      push Not at h
      obtain ⟨i,hi,hn⟩ := h
      exact prod_eq_zero hi (ite_eq_right hn)
    have hn : ¬ Scores l w N a P Q T J s d x := fun t => h t.2.2.2.2
    rw [hB, mul_zero, ite_eq_right hn]

theorem scores {l w N : ℕ} [NeZero N] {c : ℝ} {s d : ZMod N} (hc : 0 < c) (h : Fair l w N c s d)
    (hg : 0 < selbergG (gtW w) (gtR (dim l) N))
    (hr : 4*((window l).card:ℝ) ≤ c * selbergG (gtW w) (gtR (dim l) N))
    (a : Bool) (P Q T J : Finset ℤ) (hp : P ⊆ window l) (hq : Q ⊆ window l)
    (ht : T ⊆ window l) (hd : Disjoint P T)
    (hj : J ⊆ window l) (hj' : Disjoint J Q) :
    c/2*N ≤ ((univ.filter (Scores l w N a P Q T J s d)).card:ℝ) *
      selbergG (gtW w) (gtR (dim l) N)^(P.card+Q.card) *
      selbergG (fogV (dim l) w N) (gtR (dim l) N)^T.card := by
  have low := (h a P Q T hp hq ht hd).1
  have high : (∑ j ∈ J, massX l P (insert j Q) T (gtNu (dim l) w N (heads w a))
      (gtNu (dim l) w N (heads w (!a))) (fog (dim l) w N (heads w a)) s d) ≤ (window l).card*(2*(N:ℝ)) := by
    calc
      _ ≤ ∑ _j ∈ J, 2*(N:ℝ) := sum_le_sum fun j hmem =>
        (h a P (insert j Q) T hp (insert_subset (hj hmem) hq) ht hd).2
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hj) (by positivity)
  have hh := sum_le_sum (s := univ) (fun x _ => pointScore a P Q T J hj' s d x hg)
  rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, sum_comm] at hh
  unfold massX at low high
  apply le_of_mul_le_mul_left _ (mul_pos hc hg)
  rw [mul_assoc c (selbergG _ _), mul_assoc c (selbergG _ _)]
  apply mul_le_mul_of_nonneg_left _ hc.le
  linarith only [hh, high, mul_le_mul_of_nonneg_left low hg.le,
    mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) N)]

end
end TileC
