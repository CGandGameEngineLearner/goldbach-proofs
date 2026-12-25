import Mathlib

theorem Conjectures.Goldbach.RoughEvenPredDetBijectionAndGroupHarmonicTail : (by
  classical
  exact
    (∀ (eps : ℕ → ℝ) (DR w1 w2 : ℕ),
      (∀ a b, eps (a * b) = eps a * eps b) →
      (∀ n, 1 ≤ n → eps n = 1 ∨ eps n = -1) →
      1 ≤ DR → 1 ≤ w1 → 1 ≤ w2 →
      eps (DR * w1) * eps (DR * w2) = eps w1 * eps w2) ∧
    ((∀ m m2 n e h h2 k : ℤ, e ≠ 0 → n ≠ 0 →
      m * n = 2 * e * h + 1 → m2 * n = 2 * e * h2 + 1 → m2 - m = 2 * e * k →
      h2 - h = k * n ∧ m * h2 - m2 * h = k) ∧
      (∀ m m2 e h h2 k : ℤ, k ≠ 0 → m ≠ 0 → e ≠ 0 →
        m * h2 - m2 * h = k → m2 - m = 2 * e * k → m ∣ 2 * e * h + 1 →
        let n : ℤ := (2 * e * h + 1) / m
        m * n = 2 * e * h + 1 ∧ m2 * n = 2 * e * h2 + 1) ∧
      (∀ m m2 n e h h2 k N : ℤ, e ≠ 0 → n ≠ 0 →
        m * n = 2 * N - e * h → m2 * n = 2 * N - e * h2 → m2 - m = e * k →
        h - h2 = k * n ∧ m2 * h - m * h2 = 2 * N * k)) ∧
    (∀ (P : Finset ℕ) (q0 : ℝ),
      (∀ p ∈ P, Nat.Prime p) → 0 < q0 → q0 ≤ 1 →
      let V : ℝ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
      let Z : ℝ → ℝ := fun q => ∏ p ∈ P, (1 + q / ((p : ℝ) - 1))
      let H : ℝ := (Z q0 / V) * (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1 + q0))
      HasDerivAt Z (Z q0 * (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1 + q0))) q0 ∧
      (P.Nonempty → 1 ≤ Z q0 ∧ Z q0 ≤ H) ∧
      2 * (∑ p ∈ P, ∑ q ∈ P.filter (fun q => p < q), (1 : ℝ) / ((p : ℝ) * (q : ℝ))) =
        V ^ 2 - (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) ∧
      (2 ≤ P.card → 0 < V ^ 2 - (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2))) ∧
    ((∀ s t : ℕ, Even s → (1 - (-1 : ℤ) ^ t) / 2 ≠ 0 → Odd (s + t) ∧ Even (s + t + 1)) ∧
      (∀ (R : Finset ℕ) (W : ℕ → ℝ) (Y δ : ℝ),
        (∀ r ∈ R, 1 ≤ r) → (∀ r ∈ R, 0 ≤ W r) → 0 < Y → 0 < δ →
        (Finset.sum (R.filter (fun r : ℕ => Y < (r : ℝ))) (fun r : ℕ => W r / (r : ℝ))) ≤
          Y ^ (-δ) * (Finset.sum R (fun r : ℕ => W r * (r : ℝ) ^ (-1 + δ)))))) := by
  classical
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro eps D a b hm hS hD _ _
    rw [hm,hm]
    rcases hS _ hD with e|e <;> rw [e] <;> ring
  · intro m m' n e h h' k he _ f g z
    have eq : h' - h = k*n := by
      apply mul_left_cancel₀ (show 2*e≠0 by positivity)
      linear_combination f - g + n*z
    refine ⟨eq,?_⟩
    linear_combination m*eq - h*z + k*f
  · intro m m' e h h' k _ hm _ f g dvd n
    have em:m*n = 2*e*h+1:= Int.mul_ediv_cancel' dvd
    refine ⟨em,?_⟩
    apply mul_left_cancel₀ hm
    linear_combination m'*em - 2*e*f + g
  · intro m m' n e h h' k N he _ f g z
    have eq:h-h'=k*n:=by
      apply mul_left_cancel₀ he
      linear_combination f - g + n*z
    refine ⟨eq,?_⟩
    linear_combination m*eq + h*z + k*f
  · intro P x pr xpos x1 V Z H
    have gt (p:ℕ) (hp:p∈P): 1 < (p:ℝ) := by exact_mod_cast (pr p hp).one_lt
    have d (S:Finset ℕ) (sub:S⊆P): HasDerivAt (fun t:ℝ => ∏ p∈S, (1+t/((p:ℝ)-1)))
        ((∏ p∈S, (1+x/((p:ℝ)-1))) * ∑ p∈S, 1/((p:ℝ)-1+x)) x := by
      induction S using Finset.induction_on with
      | empty => simpa using (hasDerivAt_const x (1:ℝ))
      | @insert p S no ih =>
        have pos:=sub_pos.mpr (gt p (sub (Finset.mem_insert_self _ _)))
        have pos' := add_pos pos xpos
        have main:=ih (fun _ h=>sub (Finset.mem_insert_of_mem h))
        have left:=((hasDerivAt_id' x).div_const ((p:ℝ)-1)).const_add 1
        simp only [Finset.prod_insert no, Finset.sum_insert no]
        convert left.mul main using 1
        have ee:(1+x/((p:ℝ)-1)) * (1/((p:ℝ)-1+x))=1/((p:ℝ)-1) := by
          field_simp
        linear_combination (∏ j∈S, (1+x/((j:ℝ)-1))) * ee
    let W := fun i j:ℕ=> if i<j then (1:ℝ)/((i:ℝ)*j) else 0
    let U:=∑ i∈P,∑ j∈P,W i j
    have diag : V ^ 2 = U + U + ∑ i∈P,(1:ℝ)/(i:ℝ)^2 := by
      have rev : U=∑ i∈P,∑ j∈P,W j i := Finset.sum_comm
      unfold V
      rw [sq, Finset.sum_mul_sum,show U+U=U+(∑ i∈P,∑ j∈P,W j i) by rw [←rev]]
      unfold U
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have eq:(1:ℝ)/(i:ℝ)^2=∑ j∈P, if i=j then (1:ℝ)/(i:ℝ)^2 else 0 := by simp [hi]
      rw [eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with e|e|e
      · simp [W,e,e.ne,e.not_gt,mul_comm]
      · subst j; simp [W,sq]
      · simp [W,e,e.ne',e.not_gt,mul_comm]
    refine ⟨d P (Finset.Subset.refl _),?_,?_,?_⟩
    · intro ne
      have one:1≤Z x:=by
        unfold Z
        refine Finset.prod_induction _ (fun z:ℝ => 1 ≤ z) ?_ le_rfl ?_
        · intro i j h k
          exact one_le_mul_of_one_le_of_one_le h k
        intro i hi
        exact le_add_of_nonneg_right (div_nonneg xpos.le (sub_pos.mpr (gt i hi)).le)
      have vp:0<V:=Finset.sum_pos (fun i hi => one_div_pos.mpr (zero_lt_one.trans (gt i hi))) ne
      have vv:V≤∑p∈P,(1:ℝ)/((p:ℝ)-1+x):= by
        apply Finset.sum_le_sum
        intro i hi
        exact one_div_le_one_div_of_le (add_pos (sub_pos.mpr (gt i hi)) xpos) (by linarith)
      refine ⟨one,?_⟩
      calc
        Z x = Z x/V * V := (div_mul_cancel₀ _ vp.ne').symm
        _ ≤ H := mul_le_mul_of_nonneg_left vv (div_nonneg (zero_le_one.trans one) vp.le)
    · simp_rw [Finset.sum_filter]
      change 2*U=_
      linarith
    · intro h
      have pos (a b:ℕ) (ha:a∈P) (hb:b∈P) (e:a<b):0<U:=by
        have nn (i j:ℕ) : 0 ≤ W i j := by unfold W; split <;> positivity
        apply Finset.sum_pos' (fun i _=>Finset.sum_nonneg (fun j _=>nn i j))
        refine ⟨a,ha,Finset.sum_pos' (fun j _=>nn a j) ⟨b,hb,?_⟩⟩
        unfold W
        simp only [e, ite_true]
        exact one_div_pos.mpr (mul_pos (zero_lt_one.trans (gt a ha)) (zero_lt_one.trans (gt b hb)))
      obtain ⟨a,ha,b,hb,ne⟩:=Finset.one_lt_card.mp h
      have p:0<U:= (lt_or_gt_of_ne ne).elim (pos a b ha hb) (pos b a hb ha)
      linarith
  · intro s t es h
    have ot:Odd t:=Nat.not_even_iff_odd.mp fun et=>h (by rw [et.neg_one_pow];norm_num)
    exact ⟨es.add_odd ot,(es.add_odd ot).add_one⟩
  · intro R W Y δ lo pos hy hd
    rw [Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun r:ℕ => Y < (r:ℝ)) R) ?_)
    · apply Finset.sum_le_sum
      intro i hi
      obtain ⟨ri,g⟩:=Finset.mem_filter.mp hi
      have ip:=hy.trans g
      calc
        W i / (i:ℝ) = (i:ℝ)^(-δ)*(W i*(i:ℝ)^(-1+δ)) := by
          rw [mul_left_comm ((i:ℝ)^(-δ)), ←Real.rpow_add ip, show -δ+(-1+δ)=-1 by ring, Real.rpow_neg_one, div_eq_mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hy g.le (by linarith))
          (mul_nonneg (pos i ri) (Real.rpow_nonneg ip.le _))
    · intro i hi _
      have := pos i hi
      positivity
