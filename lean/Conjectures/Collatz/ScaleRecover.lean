import Mathlib
import Conjectures.Collatz.ScaleEnvelope
import Conjectures.Collatz.ScaleProfile

open Real Filter Finset

open Real Filter Finset

namespace ScaleRecoverAux

private def run (T : ℕ → ℕ) (n x : ℕ) := Nat.rec (motive:=fun _ => ℕ) x (fun _ y => T y) n

private lemma add (T : ℕ → ℕ) (i j x : ℕ) :
    run T (i+j) x = run T j (run T i x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg T ih

private def periodic (T : ℕ → ℕ) (r x : ℕ) : Bool :=
  decide (0 < x ∧ 0 < ((Finset.Icc 1 r).filter (fun i => run T i x = x)).card)

private lemma periods {T : ℕ → ℕ} {r x : ℕ} : periodic T r x = true ↔
    0 < x ∧ ∃ i, 0 < i ∧ i ≤ r ∧ run T i x = x := by
  simp only [periodic,decide_eq_true_eq,card_pos,Finset.Nonempty,mem_filter,mem_Icc]
  simp only [and_assoc,Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero]

private def layer (T : ℕ → ℕ) (r y : ℕ) :=
  periodic T r (run T 2 y) && !(periodic T r (T y))

private lemma layer_mono {T : ℕ → ℕ} {r s y : ℕ} (h : r ≤ s)
    (inr : layer T r y = true) : layer T s y = true := by
  simp only [layer,Bool.and_eq_true,Bool.not_eq_true'] at inr ⊢
  obtain ⟨pos,a,pa,ar,per⟩ := periods.mp inr.1
  refine ⟨periods.mpr ⟨pos,a,pa,ar.trans h,per⟩, ?_⟩
  by_contra! back
  have back : periodic T s (T y) = true := by
    cases q : periodic T s (T y) with
    | true => rfl
    | false => exact False.elim (back q)
  obtain ⟨py,b,pb,_,ret⟩ := periods.mp back
  change run T a (run T 1 (T y)) = run T 1 (T y) at per
  have cyc : run T a (T y) = T y := by
    calc
      _ = run T (b+a) (T y) := by rw [add,ret]
      _ = run T (1+a+(b-1)) (T y) := by rw [show b+a=1+a+(b-1) by omega]
      _ = T y := by
        rw [add,add T 1 a,per,←add,show 1+(b-1)=b by omega,ret]
  have q : periodic T r (T y) = true := periods.mpr ⟨py,a,pa,ar,cyc⟩
  exact Bool.false_ne_true (inr.2.symm.trans q)

private def count (T : ℕ → ℕ) (n r : ℕ) :=
  ((Finset.Ico (2^n) (2^(n+1))).filter fun x => layer T r (run T n x) = true).card

private lemma count_mono {T : ℕ → ℕ} {n r s : ℕ} (h : r ≤ s) :
    count T n r ≤ count T n s := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx,a⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx,layer_mono h a⟩

lemma log_upper_bound (n d A : ℕ) (hd : 0 < d) (hdn : d ≤ 2 * n)
    (h : A * d ^ d ≤ (4 * n) ^ d) :
    Real.log (1 + (A : ℝ)) ≤ (d : ℝ) * Real.log (8 * (n : ℝ) / (d : ℝ)) := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hn0 : 0 < n := by
    have : 0 < 2 * n := lt_of_lt_of_le hd hdn
    omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  have hAR : ((A : ℕ) : ℝ) * (d : ℝ)^d ≤ (4 * (n : ℝ))^d := by
    have h2 : (((A * d^d : ℕ)) : ℝ) ≤ (((4*n)^d : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h2
    simpa [pow_succ, mul_comm, mul_assoc, mul_left_comm] using h2
  have hpowpos : (0:ℝ) < (d : ℝ)^d := pow_pos hdR d
  have hAle : ((A : ℕ) : ℝ) ≤ (4 * (n:ℝ) / (d:ℝ))^d := by
    rw [div_pow]
    exact (le_div_iff₀ hpowpos).mpr hAR
  have hu1 : (1:ℝ) ≤ 4 * (n:ℝ) / (d:ℝ) := by
    rw [le_div_iff₀ hdR]
    have hdnR : (d:ℝ) ≤ 2 * (n:ℝ) := by exact_mod_cast hdn
    linarith
  have hpow1 : (1:ℝ) ≤ (4 * (n:ℝ) / (d:ℝ))^d := one_le_pow₀ hu1
  have h2le : (2:ℝ) ≤ (2:ℝ)^d := by
    calc (2:ℝ) = 2^1 := by norm_num
      _ ≤ 2^d := by exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd
  have hbound : (1:ℝ) + (4 * (n:ℝ) / (d:ℝ))^d ≤ (2 * (4 * (n:ℝ) / (d:ℝ)))^d := by
    rw [mul_pow]
    have h1 : (1:ℝ) + (4 * (n:ℝ) / (d:ℝ))^d ≤ 2 * (4 * (n:ℝ) / (d:ℝ))^d := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2le (by positivity))
  have h1A : (1:ℝ) + (A : ℝ) ≤ (2 * (4 * (n:ℝ) / (d:ℝ)))^d := by
    have h0 : (1:ℝ) + (A:ℝ) ≤ 1 + (4 * (n:ℝ) / (d:ℝ))^d := by linarith
    exact h0.trans hbound
  have heq : (2 * (4 * (n:ℝ) / (d:ℝ))) = (8 * (n:ℝ) / (d:ℝ)) := by ring
  rw [heq] at h1A
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < 1 + (A : ℝ)) h1A
  rw [Real.log_pow] at hlog
  exact hlog

lemma log_lower_bound (n d A : ℕ) (hd : 0 < d) (h12 : 12 * d ≤ n)
    (h : n ^ d ≤ A * (4 * d) ^ d) :
    (d : ℝ) * (Real.log ((n:ℝ)/(d:ℝ)) - Real.log 4) ≤ Real.log (1 + (A:ℝ)) := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hn0 : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  have hAR : ((n:ℝ))^d ≤ ((A:ℕ):ℝ) * (4 * (d:ℝ))^d := by
    have h2 : (((n^d : ℕ)) : ℝ) ≤ (((A * (4*d)^d : ℕ)) : ℝ) := by exact_mod_cast h
    push_cast at h2
    simpa using h2
  have h4pos : (0:ℝ) < 4 * (d:ℝ) := by positivity
  have hpow4 : (0:ℝ) < (4 * (d:ℝ))^d := pow_pos h4pos d
  have hle : ((n:ℝ)/(4*(d:ℝ)))^d ≤ (A:ℝ) := by
    rw [div_pow]
    exact (div_le_iff₀ hpow4).mpr hAR
  have hbase : (0:ℝ) < (n:ℝ)/(4*(d:ℝ)) := by positivity
  have hlog := Real.log_le_log (pow_pos hbase d) hle
  rw [Real.log_pow] at hlog
  have hbase1 : (1:ℝ) ≤ (n:ℝ)/(4*(d:ℝ)) := by
    rw [le_div_iff₀ h4pos]
    have : (12:ℝ)*(d:ℝ) ≤ (n:ℝ) := by exact_mod_cast h12
    linarith
  have hA1 : (1:ℝ) ≤ (A:ℝ) := (one_le_pow₀ hbase1).trans hle
  have hlogA : Real.log (A:ℝ) ≤ Real.log (1 + (A:ℝ)) := by
    apply Real.log_le_log (by linarith)
    linarith
  have hsplit : Real.log ((n:ℝ)/(4*(d:ℝ))) = Real.log ((n:ℝ)/(d:ℝ)) - Real.log 4 := by
    have h1 : (n:ℝ)/(4*(d:ℝ)) = ((n:ℝ)/(d:ℝ))/4 := by
      field_simp
    rw [h1, Real.log_div (by positivity) (by norm_num)]
  rw [hsplit] at hlog
  linarith

lemma twofour_lower (j d B C : ℕ) (hd : 0 < d) (hd2 : d ≤ 2 * j)
    (h : (24*j)^d ≤ B * (4*d)^d) (hBC : B ≤ C) :
    (d : ℝ) * Real.log (6 * (j:ℝ) / (d:ℝ)) ≤ Real.log (1 + (C:ℝ)) := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hj0 : 0 < j := by omega
  have hjR : (0:ℝ) < j := by exact_mod_cast hj0
  have hBR : (24 * (j:ℝ))^d ≤ (B:ℝ) * (4*(d:ℝ))^d := by
    have h2 : (((24*j)^d : ℕ) : ℝ) ≤ ((B * (4*d)^d : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h2
    exact_mod_cast h2
  have h4pos : (0:ℝ) < 4 * (d:ℝ) := by positivity
  have hBbase : (0:ℝ) < (24*(j:ℝ))/(4*(d:ℝ)) := by positivity
  have hB : ((24*(j:ℝ))/(4*(d:ℝ)))^d ≤ (B:ℝ) := by
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos h4pos d)).mpr hBR
  have hBpos : (0:ℝ) < (B:ℝ) := lt_of_lt_of_le (pow_pos hBbase d) hB
  have hCge : (B:ℝ) ≤ (C:ℝ) := by exact_mod_cast hBC
  have hlog1 : ((d:ℝ)) * Real.log ((24*(j:ℝ))/(4*(d:ℝ))) ≤ Real.log (B:ℝ) := by
    have := Real.log_le_log (pow_pos hBbase d) hB
    rw [Real.log_pow] at this
    exact this
  have hlog2 : Real.log (B:ℝ) ≤ Real.log (1 + (C:ℝ)) := by
    apply Real.log_le_log hBpos
    have : (0:ℝ) ≤ (C:ℝ) := Nat.cast_nonneg C
    linarith
  have hsimp : (24 * (j:ℝ))/(4*(d:ℝ)) = 6 * (j:ℝ) / (d:ℝ) := by
    field_simp
    ring
  rw [hsimp] at hlog1
  linarith

end ScaleRecoverAux

theorem Conjectures.Collatz.ScaleRecover : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let A : ℕ → ℕ → ℕ := fun n r : ℕ => ((I n).filter (fun x => Y r (Tn n x) = true)).card; let Q : ℕ → ℝ := fun j => Real.log (1 + (A j j : ℝ)); let H : ℕ → ℕ := fun r => ((Finset.Icc 3 (6 ^ r)).filter (fun z => P r z = true)).sup (fun z => z); let h : ℕ → ℝ := fun j => Real.log (1 + (H j : ℝ)); (∀ b : ℝ, 0 < b → ∃ N : ℕ, ∀ j : ℕ, N ≤ j → b * Real.log (j : ℝ) ≤ Q j) → Filter.Tendsto (fun j : ℕ => Q j / (j : ℝ)) Filter.atTop (nhds 0) → Filter.Tendsto (fun j : ℕ => (h j * Real.log ((j : ℝ) / Q j)) / (Real.log 3 * Q j)) Filter.atTop (nhds 1))) := by
  classical
  intro T Tn P Y I A Q H h H1 H2
  let D : ℕ → ℕ := fun j => Nat.log 3 (4 * H j)
  have env : ∀ r, (∀ x : ℕ, 2 < x → P r x = true → x ≤ H r) ∧
      (0 < H r → 2 < H r ∧ P r (H r) = true) ∧ D r ≤ 2 * r :=
    fun r => Conjectures.Collatz.ScaleEnvelope r
  have hDle : ∀ j : ℕ, D j ≤ 2 * j := fun j => (env j).2.2
  have Qupper : ∀ j : ℕ, 0 < D j →
      Q j ≤ (D j : ℝ) * Real.log (8 * (j:ℝ) / (D j : ℝ)) := by
    intro j hd
    have hlog := ScaleRecoverAux.log_upper_bound j (D j) (A j j) hd (hDle j)
      ((Conjectures.Collatz.ScaleProfile j j).2.1 hd (hDle j))
    simpa [Q] using hlog
  have Qlower : ∀ j : ℕ, 0 < D j → 12 * D j ≤ j →
      (D j : ℝ) * (Real.log ((j:ℝ)/(D j:ℝ)) - Real.log 4) ≤ Q j := by
    intro j hd h12
    have hlog := ScaleRecoverAux.log_lower_bound j (D j) (A j j) hd h12
      ((Conjectures.Collatz.ScaleProfile j j).2.2 hd h12)
    simpa [Q] using hlog
  have Q_nonneg : ∀ j : ℕ, 0 ≤ Q j := by
    intro j
    rw [show Q j = Real.log (1 + (A j j : ℝ)) from rfl]
    apply Real.log_nonneg
    have : (0:ℝ) ≤ (A j j : ℝ) := Nat.cast_nonneg _
    linarith
  have hDpos : ∀ᶠ j : ℕ in atTop, 0 < D j := by
    obtain ⟨N1, hN1⟩ := H1 1 (by norm_num)
    rw [Filter.eventually_atTop]
    refine ⟨max N1 3, fun j hj => ?_⟩
    have hjN : N1 ≤ j := le_trans (le_max_left _ _) hj
    have hj3 : 3 ≤ j := le_trans (le_max_right _ _) hj
    have hlogpos : 0 < Real.log (j:ℝ) := by
      apply Real.log_pos
      exact_mod_cast (show 1 < j by omega)
    have hQge : (1:ℝ) * Real.log (j:ℝ) ≤ Q j := hN1 j hjN
    by_contra hnot
    have hd0 : D j = 0 := by omega
    have hA0 : A j j = 0 := (Conjectures.Collatz.ScaleProfile j j).1 hd0
    have hQ0 : Q j = 0 := by simp [Q, hA0]
    linarith
  have hDtop : Tendsto D atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro K
    obtain ⟨N1, hN1⟩ := H1 (2 * ((K:ℝ) + 1)) (by positivity)
    filter_upwards [hDpos, eventually_ge_atTop (max N1 8)] with j hdj hj
    have hjN : N1 ≤ j := le_trans (le_max_left _ _) hj
    have hj8 : 8 ≤ j := le_trans (le_max_right _ _) hj
    have hQge : (2 * ((K:ℝ) + 1)) * Real.log (j:ℝ) ≤ Q j := hN1 j hjN
    have hup := Qupper j hdj
    have hjR : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have hdjR : (0:ℝ) < (D j : ℝ) := by exact_mod_cast hdj
    have hlog1 : Real.log (8 * (j:ℝ) / (D j:ℝ)) ≤ Real.log (8 * (j:ℝ)) := by
      apply Real.log_le_log
      · positivity
      · rw [div_le_iff₀ hdjR]
        have hd1 : (1:ℝ) ≤ (D j : ℝ) := by exact_mod_cast hdj
        nlinarith
    have hlog2 : Real.log (8 * (j:ℝ)) ≤ 2 * Real.log (j:ℝ) := by
      have hlog8le : Real.log 8 ≤ Real.log (j:ℝ) := by
        apply Real.log_le_log (by norm_num)
        exact_mod_cast hj8
      rw [Real.log_mul (by norm_num) (by positivity)]
      linarith
    have hQle : Q j ≤ (D j : ℝ) * Real.log (8 * (j:ℝ)) := by
      calc Q j ≤ (D j : ℝ) * Real.log (8 * (j:ℝ) / (D j : ℝ)) := hup
        _ ≤ (D j : ℝ) * Real.log (8 * (j:ℝ)) := by
            apply mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg _)
    have hQle2 : Q j ≤ (D j : ℝ) * (2 * Real.log (j:ℝ)) := by
      have h2 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (D j) : (0:ℝ) ≤ (D j : ℝ))
      linarith
    have hlogjpos : 0 < Real.log (j:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < j by omega))
    have hreal : (K:ℝ) ≤ (D j : ℝ) := by nlinarith [hQge, hQle2, hlogjpos]
    exact_mod_cast hreal
  have hDdiv : Tendsto (fun j : ℕ => (D j : ℝ) / (j : ℝ)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hδpos : 0 < ε * Real.log 3 / 48 := by positivity
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp H2) (ε * Real.log 3 / 48) hδpos
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hDpos
    refine ⟨max (max N0 M) 8, fun j hj => ?_⟩
    have hjN0 : N0 ≤ j := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hj)
    have hjM : M ≤ j := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hj)
    have hj8 : 8 ≤ j := le_trans (le_max_right _ _) hj
    have hdj : 0 < D j := hN0 j hjN0
    have hj0 : 0 < j := by have := hDle j; omega
    have hjR : (0:ℝ) < (j:ℝ) := by exact_mod_cast hj0
    have hdjR : (0:ℝ) < (D j : ℝ) := by exact_mod_cast hdj
    have hdist := hM (24*j) (by omega)
    have hQlt : Q (24*j) < (ε * Real.log 3 / 48) * (24 * (j:ℝ)) := by
      have hm0 : 0 < 24 * j := by omega
      have hmpos : (0:ℝ) < ((24*j : ℕ) : ℝ) := by exact_mod_cast hm0
      have hlt : Q (24*j) / ((24*j:ℕ):ℝ) < ε * Real.log 3 / 48 := by
        rw [Real.dist_eq, sub_zero] at hdist
        have hnonneg : 0 ≤ Q (24*j) / ((24*j:ℕ):ℝ) :=
          div_nonneg (Q_nonneg _) (le_of_lt hmpos)
        rwa [abs_of_nonneg hnonneg] at hdist
      have := (div_lt_iff₀ hmpos).mp hlt
      push_cast at this
      convert this using 2
    rw [Real.dist_eq, sub_zero]
    have hqnonneg : 0 ≤ (D j : ℝ) / (j:ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hjR)
    rw [abs_of_nonneg hqnonneg]
    by_contra hx
    have hxle : ε ≤ (D j : ℝ) / (j:ℝ) := le_of_not_gt hx
    have hdj_ge : ε * (j:ℝ) ≤ (D j : ℝ) := (le_div_iff₀ hjR).mp hxle
    have hd2 : D j ≤ 2 * j := hDle j
    have h12 : 12 * D j ≤ 24 * j := by omega
    have hprof := (Conjectures.Collatz.ScaleProfile (24*j) j).2.2 hdj h12
    have hmono : A (24*j) j ≤ A (24*j) (24*j) :=
      ScaleRecoverAux.count_mono (T := T) (n := 24*j) (r := j) (s := 24*j) (by omega)
    have h24 := ScaleRecoverAux.twofour_lower j (D j) (A (24*j) j) (A (24*j) (24*j)) hdj hd2 hprof hmono
    have hlog3le : Real.log 3 ≤ Real.log (6 * (j:ℝ) / (D j : ℝ)) := by
      apply Real.log_le_log (by norm_num)
      rw [le_div_iff₀ hdjR]
      have hd2R : (D j:ℝ) ≤ 2 * (j:ℝ) := by exact_mod_cast hd2
      linarith
    have hstep : (D j : ℝ) * Real.log 3 ≤ (D j : ℝ) * Real.log (6 * (j:ℝ) / (D j:ℝ)) :=
      mul_le_mul_of_nonneg_left hlog3le (le_of_lt hdjR)
    have hQ24 : (D j : ℝ) * Real.log (6 * (j:ℝ) / (D j:ℝ)) ≤ Q (24*j) := by
      have hq : Q (24*j) = Real.log (1 + (A (24*j) (24*j) : ℕ)) := rfl
      rw [hq]
      exact h24
    have hlog3pos : (0:ℝ) < Real.log 3 := Real.log_pos (by norm_num)
    have hlow : ε * (j:ℝ) * Real.log 3 ≤ (D j : ℝ) * Real.log 3 := by
      have := mul_le_mul_of_nonneg_right hdj_ge (le_of_lt hlog3pos)
      linarith
    have hle := le_trans hlow (le_trans hstep hQ24)
    have hlt := lt_of_le_of_lt hle hQlt
    nlinarith [hjR, hε, hlog3pos]
  have h12ev : ∀ᶠ j : ℕ in atTop, 12 * D j ≤ j := by
    have hev : ∀ᶠ j : ℕ in atTop, (D j : ℝ) / (j:ℝ) < 1/12 := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hDdiv) (1/12) (by norm_num)
      rw [Filter.eventually_atTop]
      refine ⟨max N 1, fun j hj => ?_⟩
      have hjN : N ≤ j := le_trans (le_max_left _ _) hj
      have hj1 : 1 ≤ j := le_trans (le_max_right _ _) hj
      have hd := hN j hjN
      rw [Real.dist_eq, sub_zero] at hd
      have hnonneg : 0 ≤ (D j : ℝ) / (j:ℝ) := by positivity
      rwa [abs_of_nonneg hnonneg] at hd
    filter_upwards [hev, hDpos, eventually_ge_atTop (1:ℕ)] with j hlt hdj hj1
    have hjR : (0:ℝ) < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
    have := (div_lt_iff₀ hjR).mp hlt
    have h12 : 12 * (D j : ℝ) < (j:ℝ) := by linarith
    have hltnat : 12 * D j < j := by
      have : ((12 * D j : ℕ) : ℝ) < (j:ℝ) := by push_cast; exact h12
      exact_mod_cast this
    omega
  let v : ℕ → ℝ := fun j => Real.log ((j:ℝ)/(D j:ℝ))
  let w : ℕ → ℝ := fun j => Q j / (D j:ℝ)
  have hw_lower : ∀ᶠ j in atTop, v j - Real.log 4 ≤ w j := by
    filter_upwards [hDpos, h12ev] with j hdj h12
    have hdjR : (0:ℝ) < (D j:ℝ) := by exact_mod_cast hdj
    have hq := Qlower j hdj h12
    have hv : v j = Real.log ((j:ℝ)/(D j:ℝ)) := rfl
    have hw : w j = Q j / (D j:ℝ) := rfl
    rw [hw, le_div_iff₀ hdjR]
    linarith
  have hw_upper : ∀ᶠ j in atTop, w j ≤ v j + Real.log 8 := by
    filter_upwards [hDpos] with j hdj
    have hdjR : (0:ℝ) < (D j:ℝ) := by exact_mod_cast hdj
    have hj0 : 0 < j := by have := hDle j; omega
    have hjR : (0:ℝ) < (j:ℝ) := by exact_mod_cast hj0
    have hq := Qupper j hdj
    have hlogeq : Real.log (8 * (j:ℝ)/(D j:ℝ)) = v j + Real.log 8 := by
      have h1 : 8 * (j:ℝ)/(D j:ℝ) = ((j:ℝ)/(D j:ℝ)) * 8 := by field_simp
      rw [h1, Real.log_mul (by positivity) (by norm_num : (8:ℝ) ≠ 0)]
    rw [hlogeq] at hq
    have hw : w j = Q j / (D j:ℝ) := rfl
    rw [hw, div_le_iff₀ hdjR]
    linarith
  have hv_top : Tendsto v atTop atTop := by
    have hg : Tendsto (fun j : ℕ => (D j : ℝ)/(j:ℝ)) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact hDdiv
      · filter_upwards [hDpos, eventually_ge_atTop (1:ℕ)] with j hdj hj1
        have hjR : (0:ℝ) < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
        have hdR : (0:ℝ) < (D j:ℝ) := by exact_mod_cast hdj
        exact div_pos hdR hjR
    have hinv := hg.inv_tendsto_nhdsGT_zero
    have hr : Tendsto (fun j : ℕ => (j:ℝ)/(D j:ℝ)) atTop atTop := by
      refine hinv.congr' ?_
      filter_upwards [hDpos, eventually_ge_atTop (1:ℕ)] with j hdj hj1
      have hjR : (0:ℝ) < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
      have hdR : (0:ℝ) < (D j:ℝ) := by exact_mod_cast hdj
      change ((D j : ℝ)/(j:ℝ))⁻¹ = (j:ℝ)/(D j:ℝ)
      rw [inv_div]
    exact Real.tendsto_log_atTop.comp hr
  have hvbig : ∀ᶠ j in atTop, Real.log 4 + 1 ≤ v j := by
    rw [Filter.tendsto_atTop] at hv_top
    exact hv_top (Real.log 4 + 1)
  have hwpos_ev : ∀ᶠ j in atTop, 0 < w j := by
    filter_upwards [hw_lower, hvbig] with j hlo hhi
    linarith
  have hw_top : Tendsto w atTop atTop := by
    rw [Filter.tendsto_atTop] at hv_top ⊢
    intro B
    filter_upwards [hv_top (B + Real.log 4), hw_lower] with j hj hjw
    linarith
  have hw_inv : Tendsto (fun j : ℕ => (w j)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hw_top
  have hdiff : ∀ᶠ j in atTop, |v j - w j| ≤ Real.log 8 := by
    filter_upwards [hw_lower, hw_upper] with j hlo hhi
    have hlog48 : Real.log 4 ≤ Real.log 8 := by
      apply Real.log_le_log (by norm_num); norm_num
    rw [abs_le]
    constructor <;> linarith
  have hvdivw : Tendsto (fun j => v j / w j) atTop (nhds 1) := by
    have hzero : Tendsto (fun j => (v j - w j) / w j) atTop (nhds 0) := by
      have hbound : ∀ᶠ j in atTop,
          -(Real.log 8 * (w j)⁻¹) ≤ (v j - w j) / w j ∧
          (v j - w j) / w j ≤ Real.log 8 * (w j)⁻¹ := by
        filter_upwards [hdiff, hwpos_ev] with j hd hw
        have hwpos : 0 < w j := hw
        constructor
        · rw [le_div_iff₀ hwpos]
          have hd1 := (abs_le.mp hd).1
          have heq : -(Real.log 8 * (w j)⁻¹) * w j = -Real.log 8 := by
            field_simp
          rw [heq]
          linarith
        · rw [div_le_iff₀ hwpos]
          have hd2 := (abs_le.mp hd).2
          have heq : Real.log 8 * (w j)⁻¹ * w j = Real.log 8 := by
            field_simp
          rw [heq]
          linarith
      have hup : Tendsto (fun j : ℕ => Real.log 8 * (w j)⁻¹) atTop (nhds 0) := by
        have := hw_inv.const_mul (Real.log 8)
        simpa [mul_comm] using this
      have hlow : Tendsto (fun j : ℕ => -(Real.log 8 * (w j)⁻¹)) atTop (nhds 0) := hup.neg
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup
        (hbound.mono fun j h => h.1) (hbound.mono fun j h => h.2)
    have hone : (fun j => v j / w j) =ᶠ[atTop] (fun j => 1 + (v j - w j)/w j) := by
      filter_upwards [hwpos_ev] with j hw
      field_simp [hw.ne']
      ring
    have hsum : Tendsto (fun j : ℕ => 1 + (v j - w j)/w j) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hzero
    exact hsum.congr' hone.symm
  have hlogw_div : Tendsto (fun j : ℕ => Real.log (w j) / w j) atTop (nhds 0) := by
    have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    exact h.comp hw_top
  have hB : Tendsto (fun j : ℕ => (v j - Real.log (w j)) / w j) atTop (nhds 1) := by
    have hsub := hvdivw.sub hlogw_div
    have heq : (fun j : ℕ => v j / w j - Real.log (w j)/w j) =ᶠ[atTop]
        (fun j => (v j - Real.log (w j))/w j) := by
      filter_upwards [hwpos_ev] with j hw
      field_simp [hw.ne']
    have hsub' : Tendsto (fun j : ℕ => v j / w j - Real.log (w j)/w j) atTop (nhds 1) := by
      simpa using hsub
    exact hsub'.congr' heq
  have hh_lower : ∀ᶠ j in atTop, (D j : ℝ) * Real.log 3 - Real.log 4 ≤ h j := by
    filter_upwards [hDpos] with j hdj
    have hHpos : 0 < H j := by
      have h := (Nat.log_pos_iff.mp hdj)
      omega
    have hHposR : (0:ℝ) < (H j : ℝ) := by exact_mod_cast hHpos
    have hpow : 3 ^ D j ≤ 4 * H j := Nat.pow_log_le_self 3 (by omega : 4 * H j ≠ 0)
    have hpowR : (3:ℝ)^(D j) ≤ 4 * (H j:ℝ) := by
      have h2 : (((3 ^ D j : ℕ)) : ℝ) ≤ (((4 * H j : ℕ)) : ℝ) := by exact_mod_cast hpow
      push_cast at h2
      exact h2
    have hlogpow : (D j : ℝ) * Real.log 3 ≤ Real.log (4 * (H j:ℝ)) := by
      have := Real.log_le_log (by positivity : (0:ℝ) < (3:ℝ)^(D j)) hpowR
      rwa [Real.log_pow] at this
    have hlogH : Real.log (H j:ℝ) ≤ h j := by
      have hh : h j = Real.log (1 + (H j:ℝ)) := rfl
      rw [hh]
      apply Real.log_le_log hHposR
      linarith
    have hsplit : Real.log (4 * (H j:ℝ)) = Real.log 4 + Real.log (H j:ℝ) := by
      rw [Real.log_mul (by norm_num) hHposR.ne']
    linarith
  have hh_upper : ∀ᶠ j in atTop, h j ≤ (D j : ℝ) * Real.log 3 + Real.log 3 := by
    filter_upwards [hDpos] with j hdj
    have hHpos : 0 < H j := by
      have h := (Nat.log_pos_iff.mp hdj)
      omega
    have hHgt2 : 2 < H j := ((env j).2.1 hHpos).1
    have hHposR : (0:ℝ) < (H j : ℝ) := by exact_mod_cast hHpos
    have hH1 : (1:ℝ) ≤ (H j : ℝ) := by exact_mod_cast (show 1 ≤ H j by omega)
    have hlt : 4 * H j < 3 ^ (D j + 1) := by
      have := Nat.lt_pow_succ_log_self (b := 3) (by norm_num) (4 * H j)
      simpa [D] using this
    have hltR : 4 * (H j:ℝ) < (3:ℝ)^(D j + 1) := by
      have h2 : (((4 * H j : ℕ)) : ℝ) < (((3 ^ (D j + 1) : ℕ)) : ℝ) := by exact_mod_cast hlt
      push_cast at h2
      exact h2
    have hloglt : Real.log (4 * (H j:ℝ)) < ((D j : ℝ) + 1) * Real.log 3 := by
      have := Real.log_lt_log (by positivity : (0:ℝ) < 4 * (H j:ℝ)) hltR
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    have hle2 : h j ≤ Real.log (2 * (H j:ℝ)) := by
      have hh : h j = Real.log (1 + (H j:ℝ)) := rfl
      rw [hh]
      apply Real.log_le_log (by positivity)
      linarith
    have h2H : Real.log (2 * (H j:ℝ)) = Real.log (4 * (H j:ℝ)) - Real.log 2 := by
      have : 2 * (H j:ℝ) = (4 * (H j:ℝ)) / 2 := by field_simp; ring
      rw [this, Real.log_div (by positivity) (by norm_num)]
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hA : Tendsto (fun j : ℕ => h j / ((D j : ℝ) * Real.log 3)) atTop (nhds 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ᶠ j in atTop,
        ‖h j / ((D j : ℝ) * Real.log 3) - 1‖ ≤ (Real.log 4 / Real.log 3) * (D j : ℝ)⁻¹ := by
      filter_upwards [hDpos, hh_lower, hh_upper] with j hdj hlo hhi
      have hdjR : (0:ℝ) < (D j:ℝ) := by exact_mod_cast hdj
      have hlog3pos : (0:ℝ) < Real.log 3 := Real.log_pos (by norm_num)
      have hDL : (0:ℝ) < (D j:ℝ) * Real.log 3 := by positivity
      have hnormeq : ‖h j / ((D j : ℝ) * Real.log 3) - 1‖ =
          |h j - (D j : ℝ) * Real.log 3| / ((D j : ℝ) * Real.log 3) := by
        rw [Real.norm_eq_abs]
        have hne : ((D j : ℝ) * Real.log 3) ≠ 0 := hDL.ne'
        rw [show h j / ((D j : ℝ) * Real.log 3) - 1 =
            (h j - (D j : ℝ) * Real.log 3)/((D j : ℝ) * Real.log 3) by field_simp]
        rw [abs_div, abs_of_pos hDL]
      rw [hnormeq, div_le_iff₀ hDL]
      have hCval : (Real.log 4 / Real.log 3) * (D j : ℝ)⁻¹ * ((D j : ℝ) * Real.log 3) = Real.log 4 := by
        field_simp
      rw [hCval]
      have hlog3le4 : Real.log 3 ≤ Real.log 4 := by
        apply Real.log_le_log (by norm_num); norm_num
      rw [abs_le]
      constructor <;> linarith
    have hlim : Tendsto (fun j : ℕ => (Real.log 4 / Real.log 3) * (D j : ℝ)⁻¹) atTop (nhds 0) := by
      have h1 : Tendsto (fun j : ℕ => (D j : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hDtop)
      simpa using h1.const_mul (Real.log 4 / Real.log 3)
    exact squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) hbound hlim
  have heq : (fun j : ℕ => (h j * Real.log ((j:ℝ) / Q j)) / (Real.log 3 * Q j))
      =ᶠ[atTop] (fun j => (h j / ((D j : ℝ) * Real.log 3)) * ((v j - Real.log (w j))/w j)) := by
    filter_upwards [hDpos, hwpos_ev] with j hdj hw
    have hdR : (0:ℝ) < (D j : ℝ) := by exact_mod_cast hdj
    have hj0 : 0 < j := by have := hDle j; omega
    have hjR : (0:ℝ) < (j:ℝ) := by exact_mod_cast hj0
    have hwne : w j ≠ 0 := hw.ne'
    have hQeq : Q j = (D j:ℝ) * w j := by
      rw [show w j = Q j / (D j:ℝ) from rfl]
      field_simp
    have hQpos : 0 < Q j := by rw [hQeq]; positivity
    have hratio : (j:ℝ) / Q j = ((j:ℝ)/(D j:ℝ)) / w j := by
      rw [hQeq]
      field_simp
    rw [hratio, Real.log_div (ne_of_gt (by positivity : (0:ℝ) < (j:ℝ)/(D j:ℝ))) hwne]
    rw [show v j = Real.log ((j:ℝ)/(D j:ℝ)) from rfl]
    rw [hQeq]
    have hlog3ne : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
  have hfinal : Tendsto (fun j : ℕ =>
      (h j / ((D j : ℝ) * Real.log 3)) * ((v j - Real.log (w j))/w j)) atTop (nhds 1) := by
    have hmul := hA.mul hB
    simpa using hmul
  exact Filter.Tendsto.congr' heq.symm hfinal
