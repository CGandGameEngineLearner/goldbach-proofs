import Mathlib

private lemma two_pow_mul_fact_le_two_mul_fact (n : ℕ) :
    2 ^ n * n.factorial ≤ (2 * n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (2 * (n + 1)).factorial = (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := by
      have heq : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [heq, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [h1, Nat.factorial_succ, pow_succ]
    have h2 : 2 * n + 2 ≤ (2 * n + 2) * (2 * n + 1) := Nat.le_mul_of_pos_right _ (by omega)
    calc 2 ^ n * 2 * ((n + 1) * n.factorial)
        = (2 * n + 2) * (2 ^ n * n.factorial) := by ring
      _ ≤ ((2 * n + 2) * (2 * n + 1)) * (2 * n).factorial := Nat.mul_le_mul h2 ih

private lemma exp_add_exp_neg_div_two_le_exp_half_sq (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  have hx : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  have hnx : HasSum (fun n : ℕ => (-x) ^ n / (n.factorial : ℝ)) (Real.exp (-x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (-x)
  have hsum : HasSum (fun n : ℕ => (x ^ n + (-x) ^ n) / (2 * (n.factorial : ℝ)))
      ((Real.exp x + Real.exp (-x)) / 2) := by
    have h := (hx.add hnx).div_const 2
    convert h using 1
    ext n
    ring
  have hsq : HasSum (fun n : ℕ => (x ^ 2 / 2) ^ n / (n.factorial : ℝ)) (Real.exp (x ^ 2 / 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (x ^ 2 / 2)
  have heven : HasSum (fun n : ℕ => x ^ (2 * n) / ((2 * n).factorial : ℝ))
      ((Real.exp x + Real.exp (-x)) / 2) := by
    have hzero : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ => 2 * k) →
        (x ^ n + (-x) ^ n) / (2 * (n.factorial : ℝ)) = 0 := by
      intro n hn
      have hodd : Odd n := by
        rcases Nat.even_or_odd n with ⟨k, hk⟩ | ho
        · exfalso; exact hn ⟨k, by dsimp only; omega⟩
        · exact ho
      rw [hodd.neg_pow]
      ring
    have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b hab => by
      dsimp only at hab; omega
    have hcomp : HasSum ((fun n : ℕ => (x ^ n + (-x) ^ n) / (2 * (n.factorial : ℝ))) ∘ fun k : ℕ => 2 * k)
        ((Real.exp x + Real.exp (-x)) / 2) := by
      exact (hinj.hasSum_iff hzero).mpr hsum
    convert hcomp using 1
    ext n
    dsimp only [Function.comp_apply]
    rw [Even.neg_pow ⟨n, by omega⟩]
    ring
  have hle_term : ∀ n : ℕ, x ^ (2 * n) / ((2 * n).factorial : ℝ) ≤
      (x ^ 2 / 2) ^ n / (n.factorial : ℝ) := by
    intro n
    have hfact : (2 : ℝ) ^ n * (n.factorial : ℝ) ≤ ((2 * n).factorial : ℝ) := by
      exact_mod_cast two_pow_mul_fact_le_two_mul_fact n
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ n * (n.factorial : ℝ) := by positivity
    have hnum : (0 : ℝ) ≤ x ^ (2 * n) := by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg x) n
    have heq : (x ^ 2 / 2) ^ n / (n.factorial : ℝ) =
        x ^ (2 * n) / ((2 : ℝ) ^ n * (n.factorial : ℝ)) := by
      rw [div_pow, div_div, ← pow_mul]
    rw [heq]
    exact div_le_div_of_nonneg_left hnum hpos1 hfact
  exact hasSum_le hle_term heven hsq

private noncomputable def cubeAvg {m : ℕ} (f : (Fin m → Bool) → ℝ) : ℝ :=
  (∑ ω : Fin m → Bool, f ω) / (2 : ℝ) ^ m

private lemma cubeAvg_const {m : ℕ} (c : ℝ) :
    cubeAvg (fun _ : Fin m → Bool => c) = c := by
  unfold cubeAvg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hp : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp

private lemma cubeAvg_nonneg {m : ℕ} {f : (Fin m → Bool) → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ cubeAvg f := by
  unfold cubeAvg
  exact div_nonneg (Finset.sum_nonneg fun ω _ => hf ω) (by positivity)

private lemma cubeAvg_mono {m : ℕ} {f g : (Fin m → Bool) → ℝ} (hfg : ∀ ω, f ω ≤ g ω) :
    cubeAvg f ≤ cubeAvg g := by
  unfold cubeAvg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => hfg ω) (by positivity)

private lemma cubeAvg_add {m : ℕ} (f g : (Fin m → Bool) → ℝ) :
    cubeAvg (fun ω => f ω + g ω) = cubeAvg f + cubeAvg g := by
  unfold cubeAvg
  rw [Finset.sum_add_distrib, add_div]

private lemma cubeAvg_sub {m : ℕ} (f g : (Fin m → Bool) → ℝ) :
    cubeAvg (fun ω => f ω - g ω) = cubeAvg f - cubeAvg g := by
  unfold cubeAvg
  rw [Finset.sum_sub_distrib, sub_div]

private lemma cubeAvg_const_mul {m : ℕ} (c : ℝ) (f : (Fin m → Bool) → ℝ) :
    cubeAvg (fun ω => c * f ω) = c * cubeAvg f := by
  unfold cubeAvg
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma cubeAvg_neg {m : ℕ} (f : (Fin m → Bool) → ℝ) :
    cubeAvg (fun ω => -f ω) = -cubeAvg f := by
  unfold cubeAvg
  rw [Finset.sum_neg_distrib, neg_div]

private lemma cubeAvg_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin m → Bool) → ℝ) :
    cubeAvg (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, cubeAvg (f i) := by
  unfold cubeAvg
  rw [Finset.sum_comm, Finset.sum_div]

private lemma cubeAvg_succ {m : ℕ} (f : (Fin (m + 1) → Bool) → ℝ) :
    cubeAvg f = cubeAvg (fun ω' => (f (Fin.cons true ω') + f (Fin.cons false ω')) / 2) := by
  unfold cubeAvg
  have heq : ∑ ω : Fin (m + 1) → Bool, f ω =
      ∑ p : Bool × (Fin m → Bool), f (Fin.cons p.1 p.2) := by
    exact (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)) f).symm
  rw [heq, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ← Finset.sum_add_distrib, ← Finset.sum_div]
  rw [pow_succ]
  ring

private lemma exists_of_cubeAvg_ind_lt_one {m : ℕ} (P : (Fin m → Bool) → Prop)
    [DecidablePred P]
    (h : cubeAvg (fun ω => if P ω then (1 : ℝ) else 0) < 1) :
    ∃ ω : Fin m → Bool, ¬ P ω := by
  by_contra hall
  push Not at hall
  have h1 : cubeAvg (fun ω => if P ω then (1 : ℝ) else 0) = 1 := by
    have : (fun ω => if P ω then (1 : ℝ) else 0) = fun _ => (1 : ℝ) := by
      ext ω; simp [hall ω]
    rw [this, cubeAvg_const]
  linarith

private lemma cubeAvg_ind_le_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    (P : (Fin m → Bool) → Prop) [DecidablePred P]
    (Q : ι → (Fin m → Bool) → Prop) [∀ i, DecidablePred (Q i)]
    (hcov : ∀ ω, P ω → ∃ i ∈ s, Q i ω) :
    cubeAvg (fun ω => if P ω then (1 : ℝ) else 0) ≤
      ∑ i ∈ s, cubeAvg (fun ω => if Q i ω then (1 : ℝ) else 0) := by
  rw [← cubeAvg_sum]
  refine cubeAvg_mono fun ω => ?_
  by_cases hP : P ω
  · simp only [hP, ↓reduceIte]
    rcases hcov ω hP with ⟨i, hi, hQ⟩
    calc (1 : ℝ) = if Q i ω then 1 else 0 := by simp [hQ]
      _ ≤ ∑ j ∈ s, if Q j ω then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun j => if Q j ω then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) hi
  · simp only [hP, ↓reduceIte]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num

private lemma cubeAvg_ind_agree {m : ℕ} (S : Finset (Fin m)) (v : Fin m → Bool) :
    cubeAvg (fun ω : Fin m → Bool => if ∀ i ∈ S, ω i = v i then (1 : ℝ) else 0) =
      ((2 : ℝ) ^ S.card)⁻¹ := by
  induction m with
  | zero =>
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    simp [cubeAvg_const]
  | succ m ih =>
    rw [cubeAvg_succ]
    let S' : Finset (Fin m) := Finset.univ.filter fun j : Fin m => j.succ ∈ S
    have hmem : ∀ j : Fin m, j ∈ S' ↔ j.succ ∈ S := by
      intro j; simp [S']
    by_cases h0 : (0 : Fin (m + 1)) ∈ S
    · have hcard : S.card = S'.card + 1 := by
        have hbij : (S.erase 0).card = S'.card := by
          refine Finset.card_bij (fun x hx => x.pred (by
            have := (Finset.mem_erase.mp hx).1; exact this)) ?_ ?_ ?_
          · intro x hx
            rw [hmem, Fin.succ_pred]
            exact (Finset.mem_erase.mp hx).2
          · intro x hx y hy hxy
            have h1 := congrArg Fin.succ hxy
            simpa [Fin.succ_pred] using h1
          · intro j hj
            refine ⟨j.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, (hmem j).mp hj⟩,
              Fin.pred_succ j⟩
        have := Finset.card_erase_add_one h0
        omega
      have heq : (fun ω' : Fin m → Bool =>
          ((if ∀ i ∈ S, (Fin.cons (α := fun _ => Bool) true ω') i = v i then (1 : ℝ) else 0) +
           (if ∀ i ∈ S, (Fin.cons (α := fun _ => Bool) false ω') i = v i then (1 : ℝ) else 0)) / 2) =
          fun ω' => (1 / 2 : ℝ) * (if ∀ j ∈ S', ω' j = v j.succ then (1 : ℝ) else 0) := by
        ext ω'
        cases hv0 : v 0 with
        | false =>
          have hT : ¬ ∀ i ∈ S, (Fin.cons (α := fun _ => Bool) true ω') i = v i := fun h => by
            have := h 0 h0; simp [hv0] at this
          have hF : (∀ i ∈ S, (Fin.cons (α := fun _ => Bool) false ω') i = v i) ↔ (∀ j ∈ S', ω' j = v j.succ) := by
            constructor
            · intro h j hj; simpa using h j.succ ((hmem j).mp hj)
            · intro h i hi
              refine Fin.cases ?_ ?_ i hi
              · intro _; simp [hv0]
              · intro j hj; simpa using h j ((hmem j).mpr hj)
          simp only [hT, hF, ↓reduceIte]
          split_ifs <;> ring
        | true =>
          have hF : ¬ ∀ i ∈ S, (Fin.cons (α := fun _ => Bool) false ω') i = v i := fun h => by
            have := h 0 h0; simp [hv0] at this
          have hT : (∀ i ∈ S, (Fin.cons (α := fun _ => Bool) true ω') i = v i) ↔ (∀ j ∈ S', ω' j = v j.succ) := by
            constructor
            · intro h j hj; simpa using h j.succ ((hmem j).mp hj)
            · intro h i hi
              refine Fin.cases ?_ ?_ i hi
              · intro _; simp [hv0]
              · intro j hj; simpa using h j ((hmem j).mpr hj)
          simp only [hF, hT, ↓reduceIte]
          split_ifs <;> ring
      rw [heq, cubeAvg_const_mul, ih S' (fun j => v j.succ), hcard, pow_succ]
      ring
    · have hcard : S.card = S'.card := by
        refine Finset.card_bij (fun x hx => x.pred (by
          intro h; apply h0; rw [← h]; exact hx)) ?_ ?_ ?_
        · intro x hx
          rw [hmem, Fin.succ_pred]
          exact hx
        · intro x hx y hy hxy
          have h1 := congrArg Fin.succ hxy
          simpa [Fin.succ_pred] using h1
        · intro j hj
          exact ⟨j.succ, (hmem j).mp hj, Fin.pred_succ j⟩
      have heq : (fun ω' : Fin m → Bool =>
          ((if ∀ i ∈ S, (Fin.cons (α := fun _ => Bool) true ω') i = v i then (1 : ℝ) else 0) +
           (if ∀ i ∈ S, (Fin.cons (α := fun _ => Bool) false ω') i = v i then (1 : ℝ) else 0)) / 2) =
          fun ω' => if ∀ j ∈ S', ω' j = v j.succ then (1 : ℝ) else 0 := by
        ext ω'
        have hT : (∀ i ∈ S, (Fin.cons (α := fun _ => Bool) true ω') i = v i) ↔ (∀ j ∈ S', ω' j = v j.succ) := by
          constructor
          · intro h j hj; simpa using h j.succ ((hmem j).mp hj)
          · intro h i hi
            refine Fin.cases ?_ ?_ i hi
            · intro h'; exact absurd h' h0
            · intro j hj; simpa using h j ((hmem j).mpr hj)
        have hF : (∀ i ∈ S, (Fin.cons (α := fun _ => Bool) false ω') i = v i) ↔ (∀ j ∈ S', ω' j = v j.succ) := by
          constructor
          · intro h j hj; simpa using h j.succ ((hmem j).mp hj)
          · intro h i hi
            refine Fin.cases ?_ ?_ i hi
            · intro h'; exact absurd h' h0
            · intro j hj; simpa using h j ((hmem j).mpr hj)
        simp only [hT, hF]
        split_ifs <;> ring
      rw [heq, ih S' (fun j => v j.succ), hcard]

private lemma cubeAvg_exp_le {m : ℕ} (f : (Fin m → Bool) → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hd : ∀ (ω : Fin m → Bool) (i : Fin m),
      |f (Function.update ω i true) - f (Function.update ω i false)| ≤ c)
    (t : ℝ) :
    cubeAvg (fun ω => Real.exp (t * (f ω - cubeAvg f))) ≤
      Real.exp ((m : ℝ) * c ^ 2 * t ^ 2 / 8) := by
  induction m with
  | zero =>
    have hconst : ∀ ω : Fin 0 → Bool, f ω = cubeAvg f := by
      intro ω
      have : f = fun _ => f ω := by
        ext ω'
        congr 1
        ext i
        exact i.elim0
      rw [this, cubeAvg_const]
    have h1 : (fun ω : Fin 0 → Bool => Real.exp (t * (f ω - cubeAvg f))) = fun _ => (1 : ℝ) := by
      ext ω; simp [hconst ω]
    rw [h1, cubeAvg_const]
    simp
  | succ m ih =>
    let fT : (Fin m → Bool) → ℝ := fun ω' => f (Fin.cons true ω')
    let fF : (Fin m → Bool) → ℝ := fun ω' => f (Fin.cons false ω')
    let g : (Fin m → Bool) → ℝ := fun ω' => (fT ω' + fF ω') / 2
    let μ : ℝ := cubeAvg f
    have hμ : μ = cubeAvg g := cubeAvg_succ f
    have hgd : ∀ (ω' : Fin m → Bool) (j : Fin m),
        |g (Function.update ω' j true) - g (Function.update ω' j false)| ≤ c := by
      intro ω' j
      have hupdT : ∀ b : Bool, (Fin.cons (α := fun _ => Bool) true (Function.update ω' j b)) =
          Function.update (Fin.cons (α := fun _ => Bool) true ω') j.succ b := by
        intro b; ext i; refine Fin.cases ?_ ?_ i
        · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
        · intro k; by_cases hk : k = j <;> simp [hk, Function.update]
      have hupdF : ∀ b : Bool, (Fin.cons (α := fun _ => Bool) false (Function.update ω' j b)) =
          Function.update (Fin.cons (α := fun _ => Bool) false ω') j.succ b := by
        intro b; ext i; refine Fin.cases ?_ ?_ i
        · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
        · intro k; by_cases hk : k = j <;> simp [hk, Function.update]
      have h1 : |fT (Function.update ω' j true) - fT (Function.update ω' j false)| ≤ c := by
        simpa [fT, hupdT] using hd (Fin.cons (α := fun _ => Bool) true ω') j.succ
      have h2 : |fF (Function.update ω' j true) - fF (Function.update ω' j false)| ≤ c := by
        simpa [fF, hupdF] using hd (Fin.cons (α := fun _ => Bool) false ω') j.succ
      have heq : g (Function.update ω' j true) - g (Function.update ω' j false) =
          ((fT (Function.update ω' j true) - fT (Function.update ω' j false)) +
           (fF (Function.update ω' j true) - fF (Function.update ω' j false))) / 2 := by
        simp [g]; ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have htri := abs_add_le
        (fT (Function.update ω' j true) - fT (Function.update ω' j false))
        (fF (Function.update ω' j true) - fF (Function.update ω' j false))
      linarith
    have hdiff : ∀ ω' : Fin m → Bool, |fT ω' - fF ω'| ≤ c := by
      intro ω'
      have hT : Function.update (Fin.cons (α := fun _ => Bool) true ω') 0 true =
          Fin.cons (α := fun _ => Bool) true ω' := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      have hF : Function.update (Fin.cons (α := fun _ => Bool) true ω') 0 false =
          Fin.cons (α := fun _ => Bool) false ω' := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      simpa [fT, fF, hT, hF] using hd (Fin.cons (α := fun _ => Bool) true ω') 0
    have hstep : cubeAvg (fun ω => Real.exp (t * (f ω - μ))) ≤
        Real.exp (c ^ 2 * t ^ 2 / 8) * cubeAvg (fun ω' => Real.exp (t * (g ω' - cubeAvg g))) := by
      rw [cubeAvg_succ, ← cubeAvg_const_mul]
      refine cubeAvg_mono fun ω' => ?_
      set d := (fT ω' - fF ω') / 2
      have hT : fT ω' - μ = (g ω' - cubeAvg g) + d := by rw [← hμ]; simp [g, d]; ring
      have hF : fF ω' - μ = (g ω' - cubeAvg g) - d := by rw [← hμ]; simp [g, d]; ring
      have hlhs : (Real.exp (t * (fT ω' - μ)) + Real.exp (t * (fF ω' - μ))) / 2 =
          ((Real.exp (t * d) + Real.exp (-(t * d))) / 2) * Real.exp (t * (g ω' - cubeAvg g)) := by
        rw [hT, hF]
        have he1 : t * (g ω' - cubeAvg g + d) = t * d + t * (g ω' - cubeAvg g) := by ring
        have he2 : t * (g ω' - cubeAvg g - d) = -(t * d) + t * (g ω' - cubeAvg g) := by ring
        rw [he1, he2, Real.exp_add, Real.exp_add]
        ring
      change (Real.exp (t * (fT ω' - μ)) + Real.exp (t * (fF ω' - μ))) / 2 ≤ _
      rw [hlhs]
      have hcosh := exp_add_exp_neg_div_two_le_exp_half_sq (t * d)
      have hdsq : (t * d) ^ 2 / 2 ≤ c ^ 2 * t ^ 2 / 8 := by
        have h1 : |d| ≤ c / 2 := by
          simp only [d, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [hdiff ω']
        have h2 : d ^ 2 ≤ (c / 2) ^ 2 := by
          rw [← sq_abs d]
          exact pow_le_pow_left₀ (abs_nonneg d) h1 2
        have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
        nlinarith [h2, ht2]
      have hbound : (Real.exp (t * d) + Real.exp (-(t * d))) / 2 ≤
          Real.exp (c ^ 2 * t ^ 2 / 8) :=
        hcosh.trans (Real.exp_le_exp.mpr hdsq)
      exact mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
    calc cubeAvg (fun ω => Real.exp (t * (f ω - cubeAvg f)))
        ≤ Real.exp (c ^ 2 * t ^ 2 / 8) * cubeAvg (fun ω' => Real.exp (t * (g ω' - cubeAvg g))) :=
          hstep
      _ ≤ Real.exp (c ^ 2 * t ^ 2 / 8) * Real.exp ((m : ℝ) * c ^ 2 * t ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left (ih g hgd) (Real.exp_pos _).le
      _ = Real.exp (((m + 1 : ℕ) : ℝ) * c ^ 2 * t ^ 2 / 8) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

private lemma cubeAvg_tail_upper_le {m : ℕ} (f : (Fin m → Bool) → ℝ) (c s : ℝ)
    (hm : 0 < m) (hc : 0 < c) (hs : 0 ≤ s)
    (hd : ∀ (ω : Fin m → Bool) (i : Fin m),
      |f (Function.update ω i true) - f (Function.update ω i false)| ≤ c) :
    cubeAvg (fun ω => if s < f ω - cubeAvg f then (1 : ℝ) else 0) ≤
      Real.exp (-2 * s ^ 2 / ((m : ℝ) * c ^ 2)) := by
  let t : ℝ := 4 * s / ((m : ℝ) * c ^ 2)
  have hmc : (0 : ℝ) < (m : ℝ) * c ^ 2 := by positivity
  have ht : 0 ≤ t := by positivity
  have hmarkov : cubeAvg (fun ω => if s < f ω - cubeAvg f then (1 : ℝ) else 0) ≤
      Real.exp (-t * s) * cubeAvg (fun ω => Real.exp (t * (f ω - cubeAvg f))) := by
    rw [← cubeAvg_const_mul]
    refine cubeAvg_mono fun ω => ?_
    by_cases hlt : s < f ω - cubeAvg f
    · simp only [hlt, ↓reduceIte]
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    · simp only [hlt, ↓reduceIte]
      positivity
  have hmgf := cubeAvg_exp_le f c hc.le hd t
  calc cubeAvg (fun ω => if s < f ω - cubeAvg f then (1 : ℝ) else 0)
      ≤ Real.exp (-t * s) * Real.exp ((m : ℝ) * c ^ 2 * t ^ 2 / 8) :=
        hmarkov.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
    _ = Real.exp (-2 * s ^ 2 / ((m : ℝ) * c ^ 2)) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [t]
        field_simp
        ring

private lemma cubeAvg_tail_abs_le {m : ℕ} (f : (Fin m → Bool) → ℝ) (c s : ℝ)
    (hm : 0 < m) (hc : 0 < c) (hs : 0 ≤ s)
    (hd : ∀ (ω : Fin m → Bool) (i : Fin m),
      |f (Function.update ω i true) - f (Function.update ω i false)| ≤ c) :
    cubeAvg (fun ω => if s < |f ω - cubeAvg f| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-2 * s ^ 2 / ((m : ℝ) * c ^ 2)) := by
  have hneg_hd : ∀ (ω : Fin m → Bool) (i : Fin m),
      |(-f (Function.update ω i true)) - (-f (Function.update ω i false))| ≤ c := by
    intro ω i
    have : (-f (Function.update ω i true)) - (-f (Function.update ω i false)) =
        -(f (Function.update ω i true) - f (Function.update ω i false)) := by ring
    rw [this, abs_neg]
    exact hd ω i
  have h1 := cubeAvg_tail_upper_le f c s hm hc hs hd
  have h2 := cubeAvg_tail_upper_le (fun ω => -f ω) c s hm hc hs hneg_hd
  have hsplit : cubeAvg (fun ω => if s < |f ω - cubeAvg f| then (1 : ℝ) else 0) ≤
      cubeAvg (fun ω => if s < f ω - cubeAvg f then (1 : ℝ) else 0) +
      cubeAvg (fun ω => if s < -f ω - cubeAvg (fun ω' => -f ω') then (1 : ℝ) else 0) := by
    rw [← cubeAvg_add]
    refine cubeAvg_mono fun ω => ?_
    rw [cubeAvg_neg]
    by_cases habs : s < |f ω - cubeAvg f|
    · simp only [habs, ↓reduceIte]
      rcases lt_abs.mp habs with hpos | hneg
      · simp only [hpos, ↓reduceIte]
        have hb : (0 : ℝ) ≤ if s < -f ω - -cubeAvg f then 1 else 0 := by split_ifs <;> norm_num
        linarith
      · have hneg' : s < -f ω - -cubeAvg f := by linarith
        simp only [hneg', ↓reduceIte]
        have ha : (0 : ℝ) ≤ if s < f ω - cubeAvg f then 1 else 0 := by split_ifs <;> norm_num
        linarith
    · simp only [habs, ↓reduceIte]
      have ha : (0 : ℝ) ≤ if s < f ω - cubeAvg f then 1 else 0 := by split_ifs <;> norm_num
      have hb : (0 : ℝ) ≤ if s < -f ω - -cubeAvg f then 1 else 0 := by split_ifs <;> norm_num
      linarith
  linarith

private lemma tail_bound_exp_le {p m : ℕ} (hp : p = 2 * m + 1) (hm : 0 < m)
    {c s : ℝ} (hc : 0 < c) :
    Real.exp (-2 * s ^ 2 / ((m : ℝ) * c ^ 2)) ≤
      Real.exp (-4 * s ^ 2 / ((p : ℝ) * c ^ 2)) := by
  refine Real.exp_le_exp.mpr ?_
  have hmp : (2 * (m : ℝ)) ≤ (p : ℝ) := by
    have : 2 * m ≤ p := by omega
    exact_mod_cast this
  have hpos1 : (0 : ℝ) < (m : ℝ) * c ^ 2 := by positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hpos2 : (0 : ℝ) < (p : ℝ) * c ^ 2 := by positivity
  rw [div_le_div_iff₀ hpos1 hpos2]
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hmul : 2 * s ^ 2 * c ^ 2 * (2 * (m : ℝ)) ≤ 2 * s ^ 2 * c ^ 2 * (p : ℝ) :=
    mul_le_mul_of_nonneg_left hmp (by positivity)
  linarith

private def pairRep (p : ℕ) (m : ℕ) (j : Fin m) : ZMod p := ((j.val + 1 : ℕ) : ZMod p)

private def pairIdx (p m : ℕ) (hp : p = 2 * m + 1) (hm : 0 < m) (x : ZMod p) : Fin m :=
  if h1 : 1 ≤ x.val ∧ x.val ≤ m then
    ⟨x.val - 1, by omega⟩
  else if h2 : m + 1 ≤ x.val ∧ x.val < p then
    ⟨p - x.val - 1, by omega⟩
  else
    ⟨0, hm⟩

private def pairSign (p m : ℕ) (x : ZMod p) : Bool := decide (x.val ≤ m)

private lemma zmod_val_neg_of_ne_zero {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    (-x).val = p - x.val := by
  haveI : NeZero x := ⟨hx⟩
  exact ZMod.val_neg_of_ne_zero x

private lemma zmod_val_pos_of_ne_zero {p : ℕ} [NeZero p] {x : ZMod p} (hx : x ≠ 0) :
    1 ≤ x.val ∧ x.val < p := by
  refine ⟨?_, ZMod.val_lt x⟩
  by_contra h
  have : x.val = 0 := by omega
  exact hx (ZMod.val_eq_zero x |>.mp this)

private lemma pairIdx_val_le {p m : ℕ} (hp : p = 2 * m + 1) (hm : 0 < m) {x : ZMod p}
    (h1 : 1 ≤ x.val) (h2 : x.val ≤ m) :
    (pairIdx p m hp hm x).val = x.val - 1 := by
  unfold pairIdx
  rw [dif_pos ⟨h1, h2⟩]

private lemma pairIdx_val_gt {p m : ℕ} (hp : p = 2 * m + 1) (hm : 0 < m) {x : ZMod p}
    (h1 : m + 1 ≤ x.val) (h2 : x.val < p) :
    (pairIdx p m hp hm x).val = p - x.val - 1 := by
  unfold pairIdx
  have hnot : ¬ (1 ≤ x.val ∧ x.val ≤ m) := by omega
  rw [dif_neg hnot, dif_pos ⟨h1, h2⟩]

private lemma pairIdx_neg {p m : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1) (hm : 0 < m)
    {x : ZMod p} (hx : x ≠ 0) :
    pairIdx p m hp hm (-x) = pairIdx p m hp hm x := by
  have ⟨hlo, hhi⟩ := zmod_val_pos_of_ne_zero hx
  have hnv : (-x).val = p - x.val := zmod_val_neg_of_ne_zero hx
  apply Fin.ext
  by_cases hle : x.val ≤ m
  · rw [pairIdx_val_le hp hm hlo hle, pairIdx_val_gt hp hm (by omega) (by omega)]
    omega
  · rw [pairIdx_val_gt hp hm (by omega) hhi, pairIdx_val_le hp hm (by omega) (by omega)]
    omega

private lemma pairSign_neg {p m : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1)
    {x : ZMod p} (hx : x ≠ 0) :
    pairSign p m (-x) = !pairSign p m x := by
  have ⟨hlo, hhi⟩ := zmod_val_pos_of_ne_zero hx
  have hnv : (-x).val = p - x.val := zmod_val_neg_of_ne_zero hx
  unfold pairSign
  by_cases hle : x.val ≤ m
  · have hgt : ¬ (-x).val ≤ m := by omega
    simp [hle, hgt]
  · have hle' : (-x).val ≤ m := by omega
    simp [hle, hle']

private lemma pairRep_ne_zero {p m : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1) (j : Fin m) :
    pairRep p m j ≠ 0 := by
  intro h
  have hval : (pairRep p m j).val = j.val + 1 := by
    unfold pairRep
    exact ZMod.val_natCast_of_lt (by omega)
  rw [h, ZMod.val_zero] at hval
  omega

private lemma pairIdx_pairRep {p m : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1) (hm : 0 < m) (j : Fin m) :
    pairIdx p m hp hm (pairRep p m j) = j := by
  have hval : (pairRep p m j).val = j.val + 1 := by
    unfold pairRep
    exact ZMod.val_natCast_of_lt (by omega)
  apply Fin.ext
  rw [pairIdx_val_le hp hm (by omega) (by omega)]
  omega

private lemma pairSign_pairRep {p m : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1) (j : Fin m) :
    pairSign p m (pairRep p m j) = true := by
  have hval : (pairRep p m j).val = j.val + 1 := by
    unfold pairRep
    exact ZMod.val_natCast_of_lt (by omega)
  unfold pairSign
  simp [show (pairRep p m j).val ≤ m by omega]

private lemma pairIdx_eq_iff {p m : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1) (hm : 0 < m)
    {x y : ZMod p} (hx : x ≠ 0) (hy : y ≠ 0) :
    pairIdx p m hp hm x = pairIdx p m hp hm y ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    have ⟨hxlo, hxhi⟩ := zmod_val_pos_of_ne_zero hx
    have ⟨hylo, hyhi⟩ := zmod_val_pos_of_ne_zero hy
    have hnv : (-y).val = p - y.val := zmod_val_neg_of_ne_zero hy
    by_cases hxl : x.val ≤ m <;> by_cases hyl : y.val ≤ m
    · left
      rw [pairIdx_val_le hp hm hxlo hxl, pairIdx_val_le hp hm hylo hyl] at hv
      exact ZMod.val_injective p (by omega)
    · right
      rw [pairIdx_val_le hp hm hxlo hxl, pairIdx_val_gt hp hm (by omega) hyhi] at hv
      exact ZMod.val_injective p (by omega)
    · right
      rw [pairIdx_val_gt hp hm (by omega) hxhi, pairIdx_val_le hp hm hylo hyl] at hv
      exact ZMod.val_injective p (by omega)
    · left
      rw [pairIdx_val_gt hp hm (by omega) hxhi, pairIdx_val_gt hp hm (by omega) hyhi] at hv
      exact ZMod.val_injective p (by omega)
  · intro h
    rcases h with rfl | rfl
    · rfl
    · exact pairIdx_neg hp hm hy

private lemma pairRep_or_neg {p m : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1) (hm : 0 < m)
    {x : ZMod p} (hx : x ≠ 0) :
    x = pairRep p m (pairIdx p m hp hm x) ∨ x = -pairRep p m (pairIdx p m hp hm x) := by
  have heq : pairIdx p m hp hm x = pairIdx p m hp hm (pairRep p m (pairIdx p m hp hm x)) :=
    (pairIdx_pairRep hp hm _).symm
  exact (pairIdx_eq_iff hp hm hx (pairRep_ne_zero hp _)).mp heq

private def chooseSet (p m : ℕ) [NeZero p] (hp : p = 2 * m + 1) (hm : 0 < m) (ω : Fin m → Bool) :
    Finset (ZMod p) := by
  classical
  exact Finset.univ.filter fun x : ZMod p =>
    x ≠ 0 ∧ ω (pairIdx p m hp hm x) = pairSign p m x

private lemma mem_chooseSet {p m : ℕ} [NeZero p] (hp : p = 2 * m + 1) (hm : 0 < m)
    (ω : Fin m → Bool) (x : ZMod p) :
    x ∈ chooseSet p m hp hm ω ↔ x ≠ 0 ∧ ω (pairIdx p m hp hm x) = pairSign p m x := by
  classical
  simp [chooseSet]

private lemma chooseSet_neg_not_mem {p m : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1) (hm : 0 < m)
    (ω : Fin m → Bool) {x : ZMod p} (hx : x ∈ chooseSet p m hp hm ω) :
    -x ∉ chooseSet p m hp hm ω := by
  rw [mem_chooseSet] at hx ⊢
  intro hnx
  have h1 := hx.2
  rw [pairIdx_neg hp hm hx.1, pairSign_neg hp hx.1] at hnx
  rw [h1] at hnx
  cases pairSign p m x <;> simp at hnx

private lemma chooseSet_mem_or_neg {p m : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1) (hm : 0 < m)
    (ω : Fin m → Bool) {x : ZMod p} (hx : x ≠ 0) :
    x ∈ chooseSet p m hp hm ω ∨ -x ∈ chooseSet p m hp hm ω := by
  have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
  rw [mem_chooseSet, mem_chooseSet, pairIdx_neg hp hm hx, pairSign_neg hp hx]
  cases ω (pairIdx p m hp hm x) <;> cases pairSign p m x <;> simp [hx, hnx]

private lemma sum_chooseSet {p m : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1) (hm : 0 < m)
    (ω : Fin m → Bool) {E : Type*} [AddCommMonoid E] (F : ZMod p → E) :
    ∑ x ∈ chooseSet p m hp hm ω, F x =
      ∑ j : Fin m, if ω j then F (pairRep p m j) else F (-pairRep p m j) := by
  classical
  let φ : Fin m → ZMod p := fun j => if ω j then pairRep p m j else -pairRep p m j
  refine (Finset.sum_bij (fun j _ => φ j) ?_ ?_ ?_ ?_).symm
  · intro j _
    rw [mem_chooseSet]
    dsimp only [φ]
    cases hω : ω j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨neg_ne_zero.mpr (pairRep_ne_zero hp j), ?_⟩
      rw [pairIdx_neg hp hm (pairRep_ne_zero hp j), pairIdx_pairRep hp hm j,
          pairSign_neg hp (pairRep_ne_zero hp j), pairSign_pairRep hp j, hω]
      rfl
    · simp only [↓reduceIte]
      refine ⟨pairRep_ne_zero hp j, ?_⟩
      rw [pairIdx_pairRep hp hm j, pairSign_pairRep hp j, hω]
  · intro j1 _ j2 _ h
    have hidx : pairIdx p m hp hm (φ j1) = pairIdx p m hp hm (φ j2) := congrArg _ h
    have hval : ∀ j : Fin m, pairIdx p m hp hm (φ j) = j := by
      intro j; dsimp only [φ]
      cases ω j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [pairIdx_neg hp hm (pairRep_ne_zero hp j), pairIdx_pairRep hp hm j]
      · simp only [↓reduceIte, pairIdx_pairRep hp hm j]
    rwa [hval j1, hval j2] at hidx
  · intro x hx
    rw [mem_chooseSet] at hx
    let j := pairIdx p m hp hm x
    refine ⟨j, Finset.mem_univ j, ?_⟩
    dsimp only [φ]
    rcases pairRep_or_neg hp hm hx.1 with hpos | hneg
    · have hs : pairSign p m x = true := by rw [hpos]; exact pairSign_pairRep hp j
      have hω : ω j = true := by rw [← hs]; exact hx.2
      rw [hω]
      exact hpos.symm
    · have hs : pairSign p m x = false := by
        rw [hneg, pairSign_neg hp (pairRep_ne_zero hp j), pairSign_pairRep hp j]; rfl
      have hω : ω j = false := by rw [← hs]; exact hx.2
      rw [hω]
      exact hneg.symm
  · intro j _
    dsimp only [φ]
    split_ifs <;> rfl

private lemma sum_zmod_ne_zero_eq_sum_pairs {p m : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1) (hm : 0 < m)
    {E : Type*} [AddCommMonoid E] (F : ZMod p → E) :
    ∑ x : ZMod p, (if x ≠ 0 then F x else 0) =
      ∑ j : Fin m, (F (pairRep p m j) + F (-pairRep p m j)) := by
  classical
  have h1 : ∑ j : Fin m, F (pairRep p m j) = ∑ x ∈ chooseSet p m hp hm (fun _ => true), F x := by
    simpa using (sum_chooseSet hp hm (fun _ => true) F).symm
  have h2 : ∑ j : Fin m, F (-pairRep p m j) = ∑ x ∈ chooseSet p m hp hm (fun _ => false), F x := by
    simpa using (sum_chooseSet hp hm (fun _ => false) F).symm
  rw [Finset.sum_add_distrib, h1, h2]
  have hdisj : Disjoint (chooseSet p m hp hm (fun _ => true))
      (chooseSet p m hp hm (fun _ => false)) := by
    rw [Finset.disjoint_left]
    intro x ht hf
    rw [mem_chooseSet] at ht hf
    have := ht.2
    rw [← hf.2] at this
    exact (by decide : true ≠ false) this
  rw [← Finset.sum_union hdisj]
  have hunion : chooseSet p m hp hm (fun _ => true) ∪ chooseSet p m hp hm (fun _ => false) =
      Finset.univ.filter (fun x : ZMod p => x ≠ 0) := by
    ext x
    simp only [Finset.mem_union, mem_chooseSet, Finset.mem_filter, Finset.mem_univ, true_and]
    cases pairSign p m x <;> simp
  rw [hunion, Finset.sum_filter]

private lemma stdAddChar_neg_val {p : ℕ} [NeZero p] (y : ZMod p) :
    (ZMod.stdAddChar (-y) : ℂ) = star (ZMod.stdAddChar y : ℂ) := by
  change (ZMod.stdAddChar (-y) : ℂ) = starRingEnd ℂ (ZMod.stdAddChar y : ℂ)
  have hadd : (ZMod.stdAddChar (-y) : ℂ) = (ZMod.stdAddChar y : ℂ)⁻¹ := by
    have hmul : (ZMod.stdAddChar (-y) : ℂ) * (ZMod.stdAddChar y : ℂ) = 1 := by
      rw [← AddChar.map_add_eq_mul]
      simp
    exact eq_inv_of_mul_eq_one_left hmul
  rw [hadd]
  have hnorm : ‖(ZMod.stdAddChar y : ℂ)‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]
  simp

private lemma norm_stdAddChar {p : ℕ} [NeZero p] (y : ZMod p) :
    ‖(ZMod.stdAddChar y : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

private lemma sum_stdAddChar_mul_eq_zero {p : ℕ} [Fact p.Prime] {r : ZMod p} (hr : r ≠ 0) :
    ∑ x : ZMod p, (ZMod.stdAddChar (r * x) : ℂ) = 0 :=
  AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hr)

private lemma fourier_re_eq {p m : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1) (hm : 0 < m)
    (ω : Fin m → Bool) {r : ZMod p} (hr : r ≠ 0) :
    (∑ x ∈ chooseSet p m hp hm ω, (ZMod.stdAddChar (r * x) : ℂ)).re = -(1 / 2 : ℝ) := by
  have hre : (∑ x ∈ chooseSet p m hp hm ω, (ZMod.stdAddChar (r * x) : ℂ)).re =
      ∑ j : Fin m, (ZMod.stdAddChar (r * pairRep p m j) : ℂ).re := by
    rw [sum_chooseSet hp hm ω, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases ω j
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_neg, stdAddChar_neg_val, Complex.star_def,
        Complex.conj_re]
    · simp
  rw [hre]
  have htot : ∑ x : ZMod p, (ZMod.stdAddChar (r * x) : ℂ).re = 0 := by
    have := congrArg Complex.re (sum_stdAddChar_mul_eq_zero hr)
    simpa [Complex.re_sum] using this
  have hpair := sum_zmod_ne_zero_eq_sum_pairs hp hm (fun x => (ZMod.stdAddChar (r * x) : ℂ).re)
  have hsplit : ∑ x : ZMod p, (ZMod.stdAddChar (r * x) : ℂ).re =
      1 + ∑ x : ZMod p, (if x ≠ 0 then (ZMod.stdAddChar (r * x) : ℂ).re else 0) := by
    have h0 : ∑ x : ZMod p, (ZMod.stdAddChar (r * x) : ℂ).re =
        (ZMod.stdAddChar (r * 0) : ℂ).re +
        ∑ x ∈ Finset.univ.erase (0 : ZMod p), (ZMod.stdAddChar (r * x) : ℂ).re :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)).symm
    rw [h0]
    have he1 : (ZMod.stdAddChar (r * 0) : ℂ).re = 1 := by simp
    have he2 : ∑ x ∈ Finset.univ.erase (0 : ZMod p), (ZMod.stdAddChar (r * x) : ℂ).re =
        ∑ x : ZMod p, (if x ≠ 0 then (ZMod.stdAddChar (r * x) : ℂ).re else 0) := by
      rw [← Finset.sum_filter]
      congr 1
      ext x
      simp
    rw [he1, he2]
  have hpair_eq : ∑ j : Fin m,
      ((ZMod.stdAddChar (r * pairRep p m j) : ℂ).re +
       (ZMod.stdAddChar (r * -pairRep p m j) : ℂ).re) =
      2 * ∑ j : Fin m, (ZMod.stdAddChar (r * pairRep p m j) : ℂ).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_neg, stdAddChar_neg_val, Complex.star_def, Complex.conj_re]
    ring
  linarith

private lemma fourier_tail_bound {p m : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1) (hm : 0 < m)
    {r : ZMod p} (hr : r ≠ 0) (hp3 : 3 ≤ p) :
    cubeAvg (fun ω : Fin m → Bool =>
      if 20 * Real.sqrt ((p : ℝ) * Real.log p) <
          ‖∑ x ∈ chooseSet p m hp hm ω, (ZMod.stdAddChar (r * x) : ℂ)‖
      then (1 : ℝ) else 0) ≤
      2 * Real.exp (-361 * Real.log p) := by
  let f : (Fin m → Bool) → ℝ := fun ω =>
    (∑ x ∈ chooseSet p m hp hm ω, (ZMod.stdAddChar (r * x) : ℂ)).im
  have hf_eq : ∀ ω, f ω = ∑ j : Fin m,
      if ω j then (ZMod.stdAddChar (r * pairRep p m j) : ℂ).im
      else -(ZMod.stdAddChar (r * pairRep p m j) : ℂ).im := by
    intro ω
    dsimp only [f]
    rw [sum_chooseSet hp hm ω, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases ω j
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_neg, stdAddChar_neg_val, Complex.star_def,
        Complex.conj_im]
    · simp
  have hmean : cubeAvg f = 0 := by
    have : f = fun ω => ∑ j : Fin m,
        (if ω j then (ZMod.stdAddChar (r * pairRep p m j) : ℂ).im
         else -(ZMod.stdAddChar (r * pairRep p m j) : ℂ).im) := funext hf_eq
    rw [this, cubeAvg_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    let g : (Fin m → Bool) → ℝ := fun ω =>
      if ω j then (ZMod.stdAddChar (r * pairRep p m j) : ℂ).im
      else -(ZMod.stdAddChar (r * pairRep p m j) : ℂ).im
    have hflip : cubeAvg g = cubeAvg (fun ω => -g ω) := by
      unfold cubeAvg
      congr 1
      let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
        { toFun := fun ω => Function.update ω j (!ω j)
          invFun := fun ω => Function.update ω j (!ω j)
          left_inv := fun ω => by
            ext i; by_cases hi : i = j <;> simp [hi, Function.update]
          right_inv := fun ω => by
            ext i; by_cases hi : i = j <;> simp [hi, Function.update] }
      refine (Equiv.sum_comp e g).symm.trans ?_
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp only [e, g]
      cases hω : ω j <;> simp [Function.update, hω]
    rw [cubeAvg_neg] at hflip
    linarith
  have hd : ∀ (ω : Fin m → Bool) (i : Fin m),
      |f (Function.update ω i true) - f (Function.update ω i false)| ≤ 2 := by
    intro ω i
    rw [hf_eq, hf_eq, ← Finset.sum_sub_distrib]
    have hsingle : ∑ j : Fin m,
        ((if Function.update ω i true j then (ZMod.stdAddChar (r * pairRep p m j) : ℂ).im
          else -(ZMod.stdAddChar (r * pairRep p m j) : ℂ).im) -
         (if Function.update ω i false j then (ZMod.stdAddChar (r * pairRep p m j) : ℂ).im
          else -(ZMod.stdAddChar (r * pairRep p m j) : ℂ).im)) =
        2 * (ZMod.stdAddChar (r * pairRep p m i) : ℂ).im := by
      rw [Finset.sum_eq_single i]
      · simp [Function.update]; ring
      · intro j _ hji
        simp [Function.update, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsingle, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have him : |(ZMod.stdAddChar (r * pairRep p m i) : ℂ).im| ≤ 1 := by
      calc |(ZMod.stdAddChar (r * pairRep p m i) : ℂ).im|
          ≤ ‖(ZMod.stdAddChar (r * pairRep p m i) : ℂ)‖ := Complex.abs_im_le_norm _
        _ = 1 := norm_stdAddChar _
    linarith
  have hlog : 1 ≤ Real.log p := by
    have he : Real.exp 1 ≤ (p : ℝ) := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    have := Real.log_le_log (Real.exp_pos 1) he
    simpa [Real.log_exp] using this
  have hsqrt : 1 ≤ Real.sqrt ((p : ℝ) * Real.log p) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by nlinarith [show (3 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp3])
  let s : ℝ := 19 * Real.sqrt ((p : ℝ) * Real.log p)
  have hmono : cubeAvg (fun ω =>
      if 20 * Real.sqrt ((p : ℝ) * Real.log p) <
          ‖∑ x ∈ chooseSet p m hp hm ω, (ZMod.stdAddChar (r * x) : ℂ)‖
      then (1 : ℝ) else 0) ≤
      cubeAvg (fun ω => if s < |f ω - cubeAvg f| then (1 : ℝ) else 0) := by
    refine cubeAvg_mono fun ω => ?_
    rw [hmean, sub_zero]
    by_cases hlt : 20 * Real.sqrt ((p : ℝ) * Real.log p) <
        ‖∑ x ∈ chooseSet p m hp hm ω, (ZMod.stdAddChar (r * x) : ℂ)‖
    · have hnorm_le : ‖∑ x ∈ chooseSet p m hp hm ω, (ZMod.stdAddChar (r * x) : ℂ)‖ ≤
          |(∑ x ∈ chooseSet p m hp hm ω, (ZMod.stdAddChar (r * x) : ℂ)).re| + |f ω| :=
        Complex.norm_le_abs_re_add_abs_im _
      rw [fourier_re_eq hp hm ω hr] at hnorm_le
      have habs : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [habs] at hnorm_le
      have hfim : s < |f ω| := by dsimp only [s]; linarith
      simp only [hfim, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [hlt, ↓reduceIte]
      split_ifs <;> norm_num
  have htail := cubeAvg_tail_abs_le f 2 s hm (by norm_num) (by positivity) hd
  have hexp := tail_bound_exp_le hp hm (c := 2) (s := s) (by norm_num)
  have hsimp : -4 * s ^ 2 / ((p : ℝ) * (2 : ℝ) ^ 2) = -361 * Real.log p := by
    dsimp only [s]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hnn : 0 ≤ (p : ℝ) * Real.log p := by positivity
    rw [mul_pow, Real.sq_sqrt hnn]
    field_simp
    ring
  rw [hsimp] at hexp
  linarith

private lemma affine_root_card_le_one {p : ℕ} [Fact p.Prime] {u v : ZMod p} (hu : u ≠ 0) :
    (Finset.univ.filter fun x : ZMod p => u * x = v).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  exact mul_left_cancel₀ hu (hx.trans hy.symm)

private lemma affine_bad_card_le {p k : ℕ} [Fact p.Prime]
    (a b : Fin k → ZMod p) (ha : ∀ i, a i ≠ 0)
    (hdist : ∀ i j, i ≠ j → (a i, b i) ≠ (a j, b j) ∧ (a i, b i) ≠ (-a j, -b j)) :
    (Finset.univ.filter fun x : ZMod p =>
      ¬ ((∀ i, a i * x + b i ≠ 0) ∧
         (∀ i j, i ≠ j → a i * x + b i ≠ a j * x + b j ∧
                          a i * x + b i ≠ -(a j * x + b j)))).card ≤ k ^ 2 := by
  classical
  let B0 : Fin k → Finset (ZMod p) := fun i =>
    Finset.univ.filter fun x : ZMod p => a i * x + b i = 0
  let B1 : Fin k → Fin k → Finset (ZMod p) := fun i j =>
    Finset.univ.filter fun x : ZMod p => a i * x + b i = a j * x + b j
  let B2 : Fin k → Fin k → Finset (ZMod p) := fun i j =>
    Finset.univ.filter fun x : ZMod p => a i * x + b i = -(a j * x + b j)
  let badPairs : Finset (Fin k × Fin k) := Finset.univ.filter fun q => q.1.val < q.2.val
  let U : Finset (ZMod p) :=
    (Finset.univ.biUnion B0) ∪
    (badPairs.biUnion fun q => B1 q.1 q.2 ∪ B2 q.1 q.2)
  have hsub : (Finset.univ.filter fun x : ZMod p =>
      ¬ ((∀ i, a i * x + b i ≠ 0) ∧
         (∀ i j, i ≠ j → a i * x + b i ≠ a j * x + b j ∧
                          a i * x + b i ≠ -(a j * x + b j)))) ⊆ U := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [U, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, badPairs,
      Finset.mem_filter, B0, B1, B2]
    push Not at hx
    by_cases h0 : ∀ i, a i * x + b i ≠ 0
    · right
      rcases hx h0 with ⟨i, j, hij, h⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · refine ⟨(i, j), hlt, ?_⟩
        by_cases heq : a i * x + b i = a j * x + b j
        · exact Or.inl heq
        · exact Or.inr (h heq)
      · refine ⟨(j, i), hgt, ?_⟩
        by_cases heq : a i * x + b i = a j * x + b j
        · exact Or.inl heq.symm
        · right
          have hneg := h heq
          linear_combination hneg
    · left
      push Not at h0
      exact h0
  have hB0 : ∀ i : Fin k, (B0 i).card ≤ 1 := by
    intro i
    have heq : B0 i = Finset.univ.filter fun x : ZMod p => a i * x = -b i := by
      ext x; simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro h <;> linear_combination h
    rw [heq]
    exact affine_root_card_le_one (ha i)
  have hB1 : ∀ q ∈ badPairs, (B1 q.1 q.2).card ≤ 1 := by
    intro q hq
    have hne : q.1 ≠ q.2 := Fin.ne_of_lt (Finset.mem_filter.mp hq).2
    by_cases hae : a q.1 = a q.2
    · have hbe : b q.1 ≠ b q.2 := fun hb => (hdist q.1 q.2 hne).1 (Prod.ext hae hb)
      have hemp : B1 q.1 q.2 = ∅ := by
        ext x; simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro h
        apply hbe
        rw [hae] at h
        linear_combination h
      simp [hemp]
    · have heq : B1 q.1 q.2 = Finset.univ.filter fun x : ZMod p => (a q.1 - a q.2) * x = b q.2 - b q.1 := by
        ext x; simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> intro h <;> linear_combination h
      rw [heq]
      exact affine_root_card_le_one (sub_ne_zero.mpr hae)
  have hB2 : ∀ q ∈ badPairs, (B2 q.1 q.2).card ≤ 1 := by
    intro q hq
    have hne : q.1 ≠ q.2 := Fin.ne_of_lt (Finset.mem_filter.mp hq).2
    by_cases hae : a q.1 = -a q.2
    · have hbe : b q.1 ≠ -b q.2 := fun hb => (hdist q.1 q.2 hne).2 (Prod.ext hae hb)
      have hemp : B2 q.1 q.2 = ∅ := by
        ext x; simp only [B2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro h
        apply hbe
        rw [hae] at h
        linear_combination h
      simp [hemp]
    · have heq : B2 q.1 q.2 = Finset.univ.filter fun x : ZMod p => (a q.1 + a q.2) * x = -(b q.1 + b q.2) := by
        ext x; simp only [B2, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> intro h <;> linear_combination h
      rw [heq]
      have hsum : a q.1 + a q.2 ≠ 0 := by
        intro h; apply hae; linear_combination h
      exact affine_root_card_le_one hsum
  have hbp : 2 * badPairs.card ≤ k * (k - 1) := by
    let revPairs : Finset (Fin k × Fin k) := Finset.univ.filter fun q => q.2.val < q.1.val
    have hdisj : Disjoint badPairs revPairs := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp h2).2
      omega
    have hcard_eq : badPairs.card = revPairs.card := by
      refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
      · intro q hq; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
      · intro q1 _ q2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq; exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩
    have hoff : badPairs ∪ revPairs ⊆ Finset.univ.offDiag := by
      intro q hq
      rw [Finset.mem_offDiag]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hq with h1 | h2
      · exact Fin.ne_of_lt (Finset.mem_filter.mp h1).2
      · exact (Fin.ne_of_lt (Finset.mem_filter.mp h2).2).symm
    have hle := Finset.card_le_card hoff
    rw [Finset.card_union_of_disjoint hdisj, ← hcard_eq, Finset.offDiag_card,
        Finset.card_univ, Fintype.card_fin] at hle
    have : k * k - k = k * (k - 1) := by
      cases k with
      | zero => simp
      | succ k =>
        have h1 : (k + 1) * (k + 1) = k * (k + 1) + (k + 1) := by ring
        rw [h1, Nat.add_sub_cancel, Nat.add_sub_cancel, mul_comm]
    omega
  calc (Finset.univ.filter _).card ≤ U.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.biUnion B0).card + (badPairs.biUnion fun q => B1 q.1 q.2 ∪ B2 q.1 q.2).card :=
        Finset.card_union_le _ _
    _ ≤ (∑ i : Fin k, (B0 i).card) + (∑ q ∈ badPairs, (B1 q.1 q.2 ∪ B2 q.1 q.2).card) := by
        have h1 : (Finset.univ.biUnion B0).card ≤ ∑ i : Fin k, (B0 i).card :=
          Finset.card_biUnion_le
        have h2 : (badPairs.biUnion fun q => B1 q.1 q.2 ∪ B2 q.1 q.2).card ≤
            ∑ q ∈ badPairs, (B1 q.1 q.2 ∪ B2 q.1 q.2).card :=
          Finset.card_biUnion_le
        omega
    _ ≤ (∑ _i : Fin k, 1) + (∑ _q ∈ badPairs, 2) := by
        have h1 : ∑ i : Fin k, (B0 i).card ≤ ∑ _i : Fin k, 1 :=
          Finset.sum_le_sum fun i _ => hB0 i
        have h2 : ∑ q ∈ badPairs, (B1 q.1 q.2 ∪ B2 q.1 q.2).card ≤ ∑ _q ∈ badPairs, 2 :=
          Finset.sum_le_sum fun q hq => by
            have hu := Finset.card_union_le (B1 q.1 q.2) (B2 q.1 q.2)
            have ha1 := hB1 q hq
            have ha2 := hB2 q hq
            omega
        omega
    _ = k + 2 * badPairs.card := by simp [mul_comm]
    _ ≤ k + k * (k - 1) := by omega
    _ ≤ k ^ 2 := by
        cases k with
        | zero => simp
        | succ k => simp; ring_nf; omega

private lemma affine_tail_bound {p m k : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1) (hm : 0 < m)
    (hp10 : 10 ≤ p) (hk : 1 ≤ k)
    (a b : Fin k → ZMod p) (ha : ∀ i, a i ≠ 0)
    (hdist : ∀ i j, i ≠ j → (a i, b i) ≠ (a j, b j) ∧ (a i, b i) ≠ (-a j, -b j))
    (u : Fin k → Bool) :
    cubeAvg (fun ω : Fin m → Bool =>
      if 40 * (k : ℝ) ^ 2 * Real.sqrt ((p : ℝ) * Real.log p) <
          |(((Finset.univ.filter fun x : ZMod p =>
            ∀ i, (a i * x + b i ∈ chooseSet p m hp hm ω ↔ u i = true)).card : ℝ) -
            (p : ℝ) / 2 ^ k)|
      then (1 : ℝ) else 0) ≤
      2 * Real.exp (-1521 * (k : ℝ) ^ 2 * Real.log p) := by
  classical
  let isGood : ZMod p → Prop := fun x =>
    (∀ i, a i * x + b i ≠ 0) ∧
    (∀ i j, i ≠ j → a i * x + b i ≠ a j * x + b j ∧ a i * x + b i ≠ -(a j * x + b j))
  let G : Finset (ZMod p) := Finset.univ.filter isGood
  let B : Finset (ZMod p) := Finset.univ.filter fun x => ¬ isGood x
  have hB_card : B.card ≤ k ^ 2 := affine_bad_card_le a b ha hdist
  have hGB : G.card + B.card = p := by
    have hdisj : Disjoint G B := by
      rw [Finset.disjoint_left]
      intro x hxG hxB
      exact (Finset.mem_filter.mp hxB).2 (Finset.mem_filter.mp hxG).2
    have hunion : G ∪ B = (Finset.univ : Finset (ZMod p)) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, G, B]
      exact em (isGood x)
    calc G.card + B.card = (G ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
      _ = (Finset.univ : Finset (ZMod p)).card := by rw [hunion]
      _ = p := by simp [ZMod.card]
  let hit : ZMod p → (Fin m → Bool) → Prop := fun x ω =>
    ∀ i, (a i * x + b i ∈ chooseSet p m hp hm ω ↔ u i = true)
  let N : (Fin m → Bool) → ℝ := fun ω =>
    ((Finset.univ.filter fun x : ZMod p => hit x ω).card : ℝ)
  let NG : (Fin m → Bool) → ℝ := fun ω =>
    ∑ x ∈ G, if hit x ω then (1 : ℝ) else 0
  have hN_NG : ∀ ω, |N ω - NG ω| ≤ (k : ℝ) ^ 2 := by
    intro ω
    have hNG_card : NG ω = ((G.filter (fun x => hit x ω)).card : ℝ) := by
      simp [NG]
    have hN_split : (Finset.univ.filter fun x : ZMod p => hit x ω).card =
        (G.filter (fun x => hit x ω)).card + (B.filter (fun x => hit x ω)).card := by
      have hdisj : Disjoint (G.filter (fun x => hit x ω)) (B.filter (fun x => hit x ω)) := by
        rw [Finset.disjoint_left]
        intro x hxG hxB
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hxB).1).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hxG).1).2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, G, B]
      by_cases hg : isGood x <;> simp [hg]
    rw [hNG_card]
    dsimp only [N]
    rw [hN_split, Nat.cast_add]
    have : ((G.filter (fun x => hit x ω)).card : ℝ) + ((B.filter (fun x => hit x ω)).card : ℝ) -
        ((G.filter (fun x => hit x ω)).card : ℝ) = ((B.filter (fun x => hit x ω)).card : ℝ) := by
      ring
    rw [this, abs_of_nonneg (Nat.cast_nonneg _)]
    have hle : (B.filter (fun x => hit x ω)).card ≤ k ^ 2 :=
      (Finset.card_filter_le B _).trans hB_card
    exact_mod_cast hle
  have hhit_mean : ∀ x ∈ G, cubeAvg (fun ω => if hit x ω then (1 : ℝ) else 0) = ((2 : ℝ) ^ k)⁻¹ := by
    intro x hx
    have hxg : isGood x := (Finset.mem_filter.mp hx).2
    let idx : Fin k → Fin m := fun i => pairIdx p m hp hm (a i * x + b i)
    have hinj : Function.Injective idx := by
      intro i j hij
      by_contra hne
      have hpair := (pairIdx_eq_iff hp hm (hxg.1 i) (hxg.1 j)).mp hij
      rcases hpair with h1 | h2
      · exact (hxg.2 i j hne).1 h1
      · exact (hxg.2 i j hne).2 h2
    let S : Finset (Fin m) := Finset.univ.image idx
    have hS_card : S.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let v : Fin m → Bool := fun j =>
      if h : ∃ i : Fin k, idx i = j then
        let i := h.choose
        if u i then pairSign p m (a i * x + b i) else !pairSign p m (a i * x + b i)
      else false
    have hiff : ∀ ω : Fin m → Bool, hit x ω ↔ ∀ j ∈ S, ω j = v j := by
      intro ω
      constructor
      · intro hh j hj
        rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
        have hex : ∃ i' : Fin k, idx i' = idx i := ⟨i, rfl⟩
        have hch : hex.choose = i := hinj hex.choose_spec
        have hv : v (idx i) =
            if u i then pairSign p m (a i * x + b i) else !pairSign p m (a i * x + b i) := by
          dsimp only [v]
          rw [dite_eq_left hex, hch]
        rw [hv]
        have hi := hh i
        rw [mem_chooseSet] at hi
        cases hu : u i <;> cases hs : pairSign p m (a i * x + b i) <;>
          cases hω : ω (idx i) <;> simp [idx, hu, hs, hω, hxg.1 i] at hi ⊢
      · intro ha' i
        have hi_mem : idx i ∈ S := Finset.mem_image_of_mem idx (Finset.mem_univ i)
        have hv_eq := ha' (idx i) hi_mem
        have hex : ∃ i' : Fin k, idx i' = idx i := ⟨i, rfl⟩
        have hch : hex.choose = i := hinj hex.choose_spec
        have hv : v (idx i) =
            if u i then pairSign p m (a i * x + b i) else !pairSign p m (a i * x + b i) := by
          dsimp only [v]
          rw [dite_eq_left hex, hch]
        rw [hv] at hv_eq
        rw [mem_chooseSet]
        cases hu : u i <;> cases hs : pairSign p m (a i * x + b i) <;>
          simp [idx, hu, hs, hxg.1 i, hv_eq]
    have hfun : (fun ω : Fin m → Bool => if hit x ω then (1 : ℝ) else 0) =
        fun ω => if ∀ j ∈ S, ω j = v j then (1 : ℝ) else 0 := by
      ext ω; simp [hiff ω]
    rw [hfun, cubeAvg_ind_agree S v, hS_card]
  have hNG_mean : cubeAvg NG = (G.card : ℝ) / 2 ^ k := by
    dsimp only [NG]
    rw [cubeAvg_sum]
    have : ∑ x ∈ G, cubeAvg (fun ω => if hit x ω then (1 : ℝ) else 0) =
        ∑ _x ∈ G, ((2 : ℝ) ^ k)⁻¹ := Finset.sum_congr rfl hhit_mean
    rw [this, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hmean_diff : |(G.card : ℝ) / 2 ^ k - (p : ℝ) / 2 ^ k| ≤ (k : ℝ) ^ 2 := by
    have heq : (G.card : ℝ) / 2 ^ k - (p : ℝ) / 2 ^ k = -((B.card : ℝ) / 2 ^ k) := by
      have hcast : (G.card : ℝ) + (B.card : ℝ) = (p : ℝ) := by exact_mod_cast hGB
      field_simp
      linarith
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
    have h1 : (B.card : ℝ) / 2 ^ k ≤ (B.card : ℝ) := by
      exact div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have h2 : (B.card : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hB_card
    linarith
  have hd : ∀ (ω : Fin m → Bool) (j : Fin m),
      |NG (Function.update ω j true) - NG (Function.update ω j false)| ≤ 2 * (k : ℝ) := by
    intro ω j
    let aff : Finset (ZMod p) := G.filter fun x => ∃ i : Fin k, pairIdx p m hp hm (a i * x + b i) = j
    have haff_card : aff.card ≤ 2 * k := by
      let S1 : Fin k → Finset (ZMod p) := fun i =>
        Finset.univ.filter fun x : ZMod p => a i * x = pairRep p m j - b i
      let S2 : Fin k → Finset (ZMod p) := fun i =>
        Finset.univ.filter fun x : ZMod p => a i * x = -pairRep p m j - b i
      have hsub : aff ⊆ Finset.univ.biUnion (fun i : Fin k => S1 i ∪ S2 i) := by
        intro x hx
        have ⟨hxG, i, hi⟩ := Finset.mem_filter.mp hx
        have hxg : isGood x := (Finset.mem_filter.mp hxG).2
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, S1, S2,
          Finset.mem_filter]
        refine ⟨i, ?_⟩
        rcases pairRep_or_neg hp hm (hxg.1 i) with hpos | hneg
        · left; rw [hi] at hpos; linear_combination hpos
        · right; rw [hi] at hneg; linear_combination hneg
      calc aff.card ≤ (Finset.univ.biUnion (fun i : Fin k => S1 i ∪ S2 i)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ i : Fin k, (S1 i ∪ S2 i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin k, 2 := Finset.sum_le_sum fun i _ => by
            have hu : (S1 i ∪ S2 i).card ≤ (S1 i).card + (S2 i).card := Finset.card_union_le _ _
            have h1 : (S1 i).card ≤ 1 := affine_root_card_le_one (ha i)
            have h2 : (S2 i).card ≤ 1 := affine_root_card_le_one (ha i)
            omega
        _ = 2 * k := by simp [mul_comm]
    dsimp only [NG]
    rw [← Finset.sum_sub_distrib]
    calc |∑ x ∈ G, ((if hit x (Function.update ω j true) then (1 : ℝ) else 0) -
                    (if hit x (Function.update ω j false) then (1 : ℝ) else 0))|
        ≤ ∑ x ∈ G, |(if hit x (Function.update ω j true) then (1 : ℝ) else 0) -
                    (if hit x (Function.update ω j false) then (1 : ℝ) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ G, if x ∈ aff then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun x hx => ?_
          by_cases hxaff : x ∈ aff
          · simp only [hxaff, ↓reduceIte]
            split_ifs <;> norm_num
          · simp only [hxaff, ↓reduceIte]
            have hsame : hit x (Function.update ω j true) ↔ hit x (Function.update ω j false) := by
              refine forall_congr' fun i => ?_
              have hne : pairIdx p m hp hm (a i * x + b i) ≠ j := by
                intro heq
                exact hxaff (Finset.mem_filter.mpr ⟨hx, i, heq⟩)
              simp only [mem_chooseSet, Function.update_of_ne hne]
            by_cases hh : hit x (Function.update ω j false)
            · have hh' := hsame.mpr hh; simp [hh, hh']
            · have hh' : ¬ hit x (Function.update ω j true) := fun h => hh (hsame.mp h)
              simp [hh, hh']
      _ = (aff.card : ℝ) := by
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          rfl
      _ ≤ 2 * (k : ℝ) := by exact_mod_cast haff_card
  have hlog : 1 ≤ Real.log p := by
    have he : Real.exp 1 ≤ (p : ℝ) := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
      linarith
    have := Real.log_le_log (Real.exp_pos 1) he
    simpa [Real.log_exp] using this
  have hsqrt : 2 ≤ Real.sqrt ((p : ℝ) * Real.log p) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_le_sqrt (by nlinarith [show (10 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp10])
  let s : ℝ := 39 * (k : ℝ) ^ 2 * Real.sqrt ((p : ℝ) * Real.log p)
  have hmono : cubeAvg (fun ω =>
      if 40 * (k : ℝ) ^ 2 * Real.sqrt ((p : ℝ) * Real.log p) < |N ω - (p : ℝ) / 2 ^ k|
      then (1 : ℝ) else 0) ≤
      cubeAvg (fun ω => if s < |NG ω - cubeAvg NG| then (1 : ℝ) else 0) := by
    refine cubeAvg_mono fun ω => ?_
    rw [hNG_mean]
    by_cases hlt : 40 * (k : ℝ) ^ 2 * Real.sqrt ((p : ℝ) * Real.log p) < |N ω - (p : ℝ) / 2 ^ k|
    · have htri : |N ω - (p : ℝ) / 2 ^ k| ≤
          |N ω - NG ω| + |NG ω - (G.card : ℝ) / 2 ^ k| + |(G.card : ℝ) / 2 ^ k - (p : ℝ) / 2 ^ k| := by
        have h1 := abs_add_le (N ω - NG ω) (NG ω - (p : ℝ) / 2 ^ k)
        have h2 := abs_add_le (NG ω - (G.card : ℝ) / 2 ^ k) ((G.card : ℝ) / 2 ^ k - (p : ℝ) / 2 ^ k)
        have he1 : N ω - NG ω + (NG ω - (p : ℝ) / 2 ^ k) = N ω - (p : ℝ) / 2 ^ k := by ring
        have he2 : NG ω - (G.card : ℝ) / 2 ^ k + ((G.card : ℝ) / 2 ^ k - (p : ℝ) / 2 ^ k) =
            NG ω - (p : ℝ) / 2 ^ k := by ring
        rw [he1] at h1; rw [he2] at h2
        linarith
      have hk2 : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
      have hs_lt : s < |NG ω - (G.card : ℝ) / 2 ^ k| := by
        dsimp only [s]
        nlinarith [hN_NG ω, hmean_diff, hsqrt, hk2]
      simp only [hs_lt, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [hlt, ↓reduceIte]
      split_ifs <;> norm_num
  have htail := cubeAvg_tail_abs_le NG (2 * (k : ℝ)) s hm (by positivity) (by positivity) hd
  have hexp := tail_bound_exp_le hp hm (c := 2 * (k : ℝ)) (s := s) (by positivity)
  have hsimp : -4 * s ^ 2 / ((p : ℝ) * (2 * (k : ℝ)) ^ 2) =
      -1521 * (k : ℝ) ^ 2 * Real.log p := by
    dsimp only [s]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hnn : 0 ≤ (p : ℝ) * Real.log p := by positivity
    rw [mul_pow, mul_pow, Real.sq_sqrt hnn]
    field_simp
    ring
  rw [hsimp] at hexp
  linarith

theorem Conjectures.Goldbach.SkewAffineShadow : (by
  classical
  exact ∀ᶠ p : ℕ in Filter.atTop, ∀ [hp : Fact p.Prime],
    ∃ A : Finset (ZMod p),
      (∀ x ∈ A, -x ∉ A) ∧
      (∀ x : ZMod p, x ≠ 0 → x ∈ A ∨ -x ∈ A) ∧
      (∀ r : ZMod p, r ≠ 0 → ‖∑ x ∈ A, (ZMod.stdAddChar (r*x) : ℂ)‖ ≤
        20 * Real.sqrt ((p:ℝ) * Real.log p)) ∧
      ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ Real.log p / 10 →
      ∀ a b : Fin k → ZMod p, (∀ i, a i ≠ 0) →
      (∀ i j, i ≠ j → (a i, b i) ≠ (a j, b j) ∧ (a i, b i) ≠ (-a j, -b j)) →
      ∀ u : Fin k → Bool,
      |(((Finset.univ.filter fun x : ZMod p => ∀ i, (a i*x+b i ∈ A ↔ u i = true)).card : ℝ) -
        (p:ℝ) / 2^k)| ≤ 40 * k^2 * Real.sqrt ((p:ℝ) * Real.log p)) := by
  classical
  refine Filter.eventually_atTop.mpr ⟨10, fun p hp10 hp => ?_⟩
  have hodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | ho
    · omega
    · exact ho
  let m : ℕ := (p - 1) / 2
  have hp_eq : p = 2 * m + 1 := by omega
  have hm_pos : 0 < m := by omega
  let badFour : (Fin m → Bool) → Prop := fun ω =>
    ∃ r : ZMod p, r ≠ 0 ∧
      20 * Real.sqrt ((p : ℝ) * Real.log p) <
        ‖∑ x ∈ chooseSet p m hp_eq hm_pos ω, (ZMod.stdAddChar (r * x) : ℂ)‖
  let badAff : (Fin m → Bool) → Prop := fun ω =>
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ Real.log p / 10 ∧
      ∃ a b : Fin k → ZMod p, (∀ i, a i ≠ 0) ∧
        (∀ i j, i ≠ j → (a i, b i) ≠ (a j, b j) ∧ (a i, b i) ≠ (-a j, -b j)) ∧
        ∃ u : Fin k → Bool,
          40 * (k : ℝ) ^ 2 * Real.sqrt ((p : ℝ) * Real.log p) <
            |(((Finset.univ.filter fun x : ZMod p =>
              ∀ i, (a i * x + b i ∈ chooseSet p m hp_eq hm_pos ω ↔ u i = true)).card : ℝ) -
              (p : ℝ) / 2 ^ k)|
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hfour_prob : cubeAvg (fun ω => if badFour ω then (1 : ℝ) else 0) ≤
      2 * (p : ℝ) * Real.exp (-361 * Real.log p) := by
    let R : Finset (ZMod p) := Finset.univ.filter (fun r : ZMod p => r ≠ 0)
    have hcov : cubeAvg (fun ω => if badFour ω then (1 : ℝ) else 0) ≤
        ∑ r ∈ R, cubeAvg (fun ω =>
          if 20 * Real.sqrt ((p : ℝ) * Real.log p) <
              ‖∑ x ∈ chooseSet p m hp_eq hm_pos ω, (ZMod.stdAddChar (r * x) : ℂ)‖
          then (1 : ℝ) else 0) :=
      cubeAvg_ind_le_sum R badFour _ fun ω ⟨r, hr, hlt⟩ =>
        ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, hlt⟩
    calc cubeAvg (fun ω => if badFour ω then (1 : ℝ) else 0)
        ≤ ∑ _r ∈ R, (2 * Real.exp (-361 * Real.log p)) :=
          hcov.trans (Finset.sum_le_sum fun r hr =>
            fourier_tail_bound hp_eq hm_pos (Finset.mem_filter.mp hr).2 (by omega))
      _ = (R.card : ℝ) * (2 * Real.exp (-361 * Real.log p)) := by
          simp [nsmul_eq_mul]
      _ ≤ (p : ℝ) * (2 * Real.exp (-361 * Real.log p)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : R.card ≤ p := by
            calc R.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = p := by simp [ZMod.card]
          exact_mod_cast this
      _ = 2 * (p : ℝ) * Real.exp (-361 * Real.log p) := by ring
  let Kset : Finset ℕ := Finset.Icc 1 (Nat.floor (Real.log p / 10))
  have haff_prob : cubeAvg (fun ω => if badAff ω then (1 : ℝ) else 0) ≤
      2 * (p : ℝ) * Real.exp (-1518 * Real.log p) := by
    let badAffK : ℕ → (Fin m → Bool) → Prop := fun k ω =>
      ∃ a b : Fin k → ZMod p, (∀ i, a i ≠ 0) ∧
        (∀ i j, i ≠ j → (a i, b i) ≠ (a j, b j) ∧ (a i, b i) ≠ (-a j, -b j)) ∧
        ∃ u : Fin k → Bool,
          40 * (k : ℝ) ^ 2 * Real.sqrt ((p : ℝ) * Real.log p) <
            |(((Finset.univ.filter fun x : ZMod p =>
              ∀ i, (a i * x + b i ∈ chooseSet p m hp_eq hm_pos ω ↔ u i = true)).card : ℝ) -
              (p : ℝ) / 2 ^ k)|
    have hcovK : cubeAvg (fun ω => if badAff ω then (1 : ℝ) else 0) ≤
        ∑ k ∈ Kset, cubeAvg (fun ω => if badAffK k ω then (1 : ℝ) else 0) :=
      cubeAvg_ind_le_sum Kset badAff badAffK fun ω ⟨k, hk1, hkle, rest⟩ =>
        ⟨k, Finset.mem_Icc.mpr ⟨hk1, Nat.le_floor hkle⟩, rest⟩
    have hK_bound : ∀ k ∈ Kset,
        cubeAvg (fun ω => if badAffK k ω then (1 : ℝ) else 0) ≤
          2 * Real.exp (-1518 * Real.log p) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      let T := (Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → Bool)
      let goodT : Finset T := Finset.univ.filter fun t =>
        (∀ i, t.1 i ≠ 0) ∧
        (∀ i j, i ≠ j → (t.1 i, t.2.1 i) ≠ (t.1 j, t.2.1 j) ∧ (t.1 i, t.2.1 i) ≠ (-t.1 j, -t.2.1 j))
      have hcovT : cubeAvg (fun ω => if badAffK k ω then (1 : ℝ) else 0) ≤
          ∑ t ∈ goodT, cubeAvg (fun ω =>
            if 40 * (k : ℝ) ^ 2 * Real.sqrt ((p : ℝ) * Real.log p) <
                |(((Finset.univ.filter fun x : ZMod p =>
                  ∀ i, (t.1 i * x + t.2.1 i ∈ chooseSet p m hp_eq hm_pos ω ↔ t.2.2 i = true)).card : ℝ) -
                  (p : ℝ) / 2 ^ k)|
            then (1 : ℝ) else 0) :=
        cubeAvg_ind_le_sum goodT (badAffK k) _ fun ω ⟨a, b, ha, hdist, u, hlt⟩ =>
          ⟨(a, b, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hdist⟩, hlt⟩
      have hT_card : (goodT.card : ℝ) ≤ Real.exp (3 * (k : ℝ) * Real.log p) := by
        have hnat : goodT.card ≤ p ^ (3 * k) := by
          calc goodT.card ≤ Fintype.card T := Finset.card_le_univ _
            _ = p ^ k * (p ^ k * 2 ^ k) := by
                simp [T, Fintype.card_prod, ZMod.card, Fintype.card_bool,
                  Fintype.card_fin]
            _ ≤ p ^ k * (p ^ k * p ^ k) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k))
            _ = p ^ (3 * k) := by rw [← pow_add, ← pow_add]; congr 1; omega
        calc (goodT.card : ℝ) ≤ ((p ^ (3 * k) : ℕ) : ℝ) := by exact_mod_cast hnat
          _ = (p : ℝ) ^ (3 * k) := by push_cast; rfl
          _ = Real.exp (3 * (k : ℝ) * Real.log p) := by
              rw [show (3 * (k : ℝ) * Real.log p) = ((3 * k : ℕ) : ℝ) * Real.log p by push_cast; ring]
              rw [Real.exp_nat_mul, Real.exp_log hp_pos]
      calc cubeAvg (fun ω => if badAffK k ω then (1 : ℝ) else 0)
          ≤ ∑ _t ∈ goodT, (2 * Real.exp (-1521 * (k : ℝ) ^ 2 * Real.log p)) :=
            hcovT.trans (Finset.sum_le_sum fun t ht =>
              affine_tail_bound hp_eq hm_pos hp10 hk1 t.1 t.2.1
                (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ht).2.2 t.2.2)
        _ = (goodT.card : ℝ) * (2 * Real.exp (-1521 * (k : ℝ) ^ 2 * Real.log p)) := by
            simp [nsmul_eq_mul]
        _ ≤ Real.exp (3 * (k : ℝ) * Real.log p) *
            (2 * Real.exp (-1521 * (k : ℝ) ^ 2 * Real.log p)) :=
            mul_le_mul_of_nonneg_right hT_card (by positivity)
        _ = 2 * Real.exp ((3 * (k : ℝ) - 1521 * (k : ℝ) ^ 2) * Real.log p) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ 2 * Real.exp (-1518 * Real.log p) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            have hcoef : 3 * (k : ℝ) - 1521 * (k : ℝ) ^ 2 ≤ -1518 := by nlinarith [hk1r]
            exact mul_le_mul_of_nonneg_right hcoef hlog_pos.le
    have hK_card : (Kset.card : ℝ) ≤ (p : ℝ) := by
      have hlog_le : Real.log p ≤ (p : ℝ) := by
        have := Real.log_le_sub_one_of_pos hp_pos
        linarith
      have hfl : (Nat.floor (Real.log p / 10) : ℝ) ≤ (p : ℝ) :=
        (Nat.floor_le (by positivity)).trans (by linarith)
      have hnat : Kset.card ≤ Nat.floor (Real.log p / 10) := by
        simp [Kset]
      exact (Nat.cast_le.mpr hnat).trans hfl
    calc cubeAvg (fun ω => if badAff ω then (1 : ℝ) else 0)
        ≤ ∑ _k ∈ Kset, (2 * Real.exp (-1518 * Real.log p)) :=
          hcovK.trans (Finset.sum_le_sum hK_bound)
      _ = (Kset.card : ℝ) * (2 * Real.exp (-1518 * Real.log p)) := by simp [nsmul_eq_mul]
      _ ≤ (p : ℝ) * (2 * Real.exp (-1518 * Real.log p)) :=
          mul_le_mul_of_nonneg_right hK_card (by positivity)
      _ = 2 * (p : ℝ) * Real.exp (-1518 * Real.log p) := by ring
  have hbad_lt : cubeAvg (fun ω => if badFour ω ∨ badAff ω then (1 : ℝ) else 0) < 1 := by
    have hunion : cubeAvg (fun ω => if badFour ω ∨ badAff ω then (1 : ℝ) else 0) ≤
        cubeAvg (fun ω => if badFour ω then (1 : ℝ) else 0) +
        cubeAvg (fun ω => if badAff ω then (1 : ℝ) else 0) := by
      rw [← cubeAvg_add]
      refine cubeAvg_mono fun ω => ?_
      by_cases h1 : badFour ω <;> by_cases h2 : badAff ω <;> simp [h1, h2] <;> norm_num
    have he1 : 2 * (p : ℝ) * Real.exp (-361 * Real.log p) ≤ 2 / (p : ℝ) := by
      have : Real.exp (-361 * Real.log p) ≤ Real.exp (-2 * Real.log p) :=
        Real.exp_le_exp.mpr (by nlinarith [hlog_pos])
      have h2 : Real.exp (-2 * Real.log p) = ((p : ℝ) ^ 2)⁻¹ := by
        rw [show (-2 * Real.log p) = -((2 : ℕ) * Real.log p) by push_cast; ring,
            Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp_pos]
      rw [h2] at this
      calc 2 * (p : ℝ) * Real.exp (-361 * Real.log p)
          ≤ 2 * (p : ℝ) * ((p : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 2 / (p : ℝ) := by field_simp
    have he2 : 2 * (p : ℝ) * Real.exp (-1518 * Real.log p) ≤ 2 / (p : ℝ) := by
      have : Real.exp (-1518 * Real.log p) ≤ Real.exp (-2 * Real.log p) :=
        Real.exp_le_exp.mpr (by nlinarith [hlog_pos])
      have h2 : Real.exp (-2 * Real.log p) = ((p : ℝ) ^ 2)⁻¹ := by
        rw [show (-2 * Real.log p) = -((2 : ℕ) * Real.log p) by push_cast; ring,
            Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp_pos]
      rw [h2] at this
      calc 2 * (p : ℝ) * Real.exp (-1518 * Real.log p)
          ≤ 2 * (p : ℝ) * ((p : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 2 / (p : ℝ) := by field_simp
    have h4 : 4 / (p : ℝ) < 1 := by
      rw [div_lt_one hp_pos]
      exact_mod_cast (by omega : 4 < p)
    have hsum2 : 2 / (p : ℝ) + 2 / (p : ℝ) = 4 / (p : ℝ) := by ring
    linarith
  rcases exists_of_cubeAvg_ind_lt_one (fun ω => badFour ω ∨ badAff ω) hbad_lt with ⟨ω, hgood⟩
  push Not at hgood
  refine ⟨chooseSet p m hp_eq hm_pos ω,
    fun x hx => chooseSet_neg_not_mem hp_eq hm_pos ω hx,
    fun x hx => chooseSet_mem_or_neg hp_eq hm_pos ω hx,
    ?_, ?_⟩
  · intro r hr
    by_contra hlt
    push Not at hlt
    exact hgood.1 ⟨r, hr, hlt⟩
  · intro k hk1 hkle a b ha hdist u
    by_contra hlt
    push Not at hlt
    exact hgood.2 ⟨k, hk1, hkle, a, b, ha, hdist, u, hlt⟩
