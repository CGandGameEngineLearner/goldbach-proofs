import Mathlib
open Finset
open scoped Classical
namespace DyComp

lemma one (S : Finset ℕ) (r : ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (h : (∑ e ∈ S, ArithmeticFunction.vonMangoldt e * (r e)^2) ≤
      B^2 / (1 + ∑ e ∈ S, ArithmeticFunction.vonMangoldt e)) :
    |∑ e ∈ S, ArithmeticFunction.vonMangoldt e * r e| ≤ B := by
  let m := ArithmeticFunction.vonMangoldt
  have hm (e : ℕ) : 0 ≤ m e := ArithmeticFunction.vonMangoldt_nonneg
  have hp : 0 ≤ ∑ e ∈ S, m e := sum_nonneg fun e _ => hm e
  have he : 0 ≤ ∑ e ∈ S, m e * (r e)^2 :=
    sum_nonneg fun e _ => mul_nonneg (hm e) (sq_nonneg _)
  have cs := sum_mul_sq_le_sq_mul_sq S (fun e => Real.sqrt (m e))
    (fun e => Real.sqrt (m e) * r e)
  simp only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hm _)] at cs
  have h' := (le_div_iff₀ (show 0 < 1 + ∑ e ∈ S, m e by linarith)).mp h
  change |∑ e ∈ S, m e * r e| ≤ B
  apply le_of_sq_le_sq _ hb
  rw [sq_abs]
  exact cs.trans (by rw [mul_comm]; exact (mul_le_mul_of_nonneg_left
    (show (∑ e ∈ S, m e) ≤ 1 + ∑ e ∈ S, m e by linarith) he).trans h')

lemma reassemble (n c : ℕ) (R : Finset ℕ) (hR : ∀ x ∈ R, x ≤ n)
    (a lam : ℕ → ℝ) (ha : ∀ d ≤ c, a d = 0) :
  let z (x : ℕ) := if x ∈ R then lam (n-x) else 0
  let D (h : ℕ) := (Finset.Ico h (2*h)).filter (c < ·)
  let E (h : ℕ) := Finset.Ioc c (n/h)
  let scales := (Finset.range (n+1)).filter fun h =>
    (∃ k ∈ Finset.range (n+1), h = 2^k) ∧ c < 2*h ∧ h*c ≤ n
  (∑ x ∈ R, ∑ e ∈ x.divisors.filter (c < ·),
    a (x/e) * ArithmeticFunction.vonMangoldt e * lam (n-x)) =
  ∑ h ∈ scales, ∑ e ∈ E h, ArithmeticFunction.vonMangoldt e * ∑ d ∈ D h, a d * z (d*e) := by
  intro z D E scales
  let m := ArithmeticFunction.vonMangoldt
  have band (d : ℕ) (hd : c < d) : 2 ^ Nat.log 2 d ≤ d ∧ d < 2 * 2 ^ Nat.log 2 d := by
    exact ⟨Nat.pow_log_le_self 2 (by omega),by
      simpa only [Nat.succ_eq_add_one,pow_succ,mul_comm] using
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) d⟩
  have proj (x e : ℕ) (hx : x ∈ R) (he : e ∈ x.divisors.filter (c < ·))
      (ne : a (x/e) * m e * lam (n-x) ≠ 0) :
      (⟨2^Nat.log 2 (x/e), e, x/e⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈
        scales.sigma (fun h => (E h).sigma fun _ => D h) := by
    obtain ⟨dvd,ce⟩ := mem_filter.mp he
    have hdx : x/e ≤ n := (Nat.div_le_self ..).trans (hR x hx)
    have dx : c < x/e := by
      by_contra! u
      exact ne (by rw [ha _ u,zero_mul,zero_mul])
    obtain ⟨lo,hi⟩ := band _ dx
    have eh : e * 2^Nat.log 2 (x/e) ≤ n := by
      apply (Nat.mul_le_mul_left e lo).trans
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp dvd).1]
      exact hR x hx
    simp only [mem_sigma,scales,mem_filter,mem_range,E,mem_Ioc,D,mem_Ico]
    refine ⟨⟨Nat.lt_succ_of_le (lo.trans hdx),⟨_,Nat.lt_succ_of_le
      ((Nat.log_le_self 2 _).trans hdx),rfl⟩,dx.trans hi,?_⟩,
      ⟨ce,(Nat.le_div_iff_mul_le (by positivity)).mpr eh⟩,⟨lo,hi⟩,dx⟩
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ ce.le).trans eh
  simp_rw [Finset.mul_sum, Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun s _ _ =>
    ⟨2^Nat.log 2 (s.1/s.2), s.2, s.1/s.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨x,e⟩ h ne
    exact proj x e (mem_sigma.mp h).1 (mem_sigma.mp h).2 ne
  · rintro ⟨x,e⟩ h _ ⟨y,f⟩ g _ eq
    have ux : e ∣ x := (Nat.mem_divisors.mp (mem_filter.mp (mem_sigma.mp h).2).1).1
    have uy : f ∣ y := (Nat.mem_divisors.mp (mem_filter.mp (mem_sigma.mp g).2).1).1
    have ee : e = f := congrArg (fun a => a.2.1) eq
    have dd : x/e = y/f := congrArg (fun a => a.2.2) eq
    subst f
    have xy : x = y := by rw [← Nat.div_mul_cancel ux, dd, Nat.div_mul_cancel uy]
    subst y
    rfl
  · rintro ⟨b,e,d⟩ hb gn
    simp only [mem_sigma,scales,mem_filter,mem_range,E,mem_Ioc,D,mem_Ico] at hb
    obtain ⟨⟨_,⟨k,_,rfl⟩,_,_⟩,⟨ce,_⟩,⟨lo,hi⟩,cd⟩ := hb
    have de : d * e ∈ R := by
      by_contra de
      apply gn
      simp [z,de]
    have ep : 0 < e := by omega
    have dp : 0 < d := by omega
    have eq : Nat.log 2 d = k := Nat.log_eq_of_pow_le_of_lt_pow lo
      (by rw [pow_succ,mul_comm]; exact hi)
    refine ⟨⟨d*e,e⟩,mem_sigma.mpr ⟨de,mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨dvd_mul_left _ _,by positivity⟩,ce⟩⟩,?_,?_⟩
    · change a (d*e/e) * m e * lam (n-d*e) ≠ 0
      rw [Nat.mul_div_cancel d ep]
      change m e * (a d * z (d*e)) ≠ 0 at gn
      rw [show z (d*e) = lam (n-d*e) by simp [z,de],← mul_assoc,mul_comm (m e)] at gn
      exact gn
    · change (⟨2 ^ Nat.log 2 (d*e/e),e,d*e/e⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) = _
      rw [Nat.mul_div_cancel d ep,eq]
  · rintro ⟨x,e⟩ h _
    obtain ⟨hx,he⟩ := mem_sigma.mp h
    have dv := (Nat.mem_divisors.mp (mem_filter.mp he).1).1
    change a (x/e) * m e * lam (n-x) = m e * (a (x/e) * z (x/e*e))
    rw [Nat.div_mul_cancel dv,show z x = lam (n-x) by simp [z,hx]]
    ring

end DyComp


theorem Conjectures.Goldbach.AtgBlockCompression : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let W (n : ℕ) := (Finset.range n).filter fun p => n < 3*p ∧ 3*p < 2*n
  let R (n : ℕ) := (W n).filter fun p => 1 < n-p ∧ n < (n-p).minFac^5
  let l (n : ℕ) := Real.log n
  let U (n : ℕ) := n / (3 * l n ^ 2) * ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/(p-2:ℝ)
  let om (m : ℕ) := m.primeFactorsList.length
  let lam (m : ℕ) := (-1:ℝ)^om m
  let cut (n : ℕ) := Nat.sqrt (Nat.sqrt n)
  let a (n d : ℕ) := ∑ k ∈ d.divisors.filter (cut n < ·), (ArithmeticFunction.moebius k : ℝ)
  let z (n x : ℕ) := if x ∈ R n then lam (n-x) else 0
  let I₂ (n : ℕ) := ∑ x ∈ R n, ∑ e ∈ x.divisors.filter (cut n < ·),
    a n (x/e) * ArithmeticFunction.vonMangoldt e * lam (n-x) / l n
  let D (n h : ℕ) := (Finset.Ico h (2*h)).filter (cut n < ·)
  let E (n h : ℕ) := Finset.Ioc (cut n) (n/h)
  let row (n h e : ℕ) := ∑ d ∈ D n h, a n d * z n (d*e)
  let energy (n h : ℕ) := ∑ e ∈ E n h, ArithmeticFunction.vonMangoldt e * (row n h e)^2
  let diag (n h : ℕ) := ∑ e ∈ E n h, ArithmeticFunction.vonMangoldt e *
    ∑ d ∈ D n h, (a n d * z n (d*e))^2
  let box (n h : ℕ) := ∑ e ∈ E n h, ArithmeticFunction.vonMangoldt e * row n h e
  let scales (n : ℕ) := (Finset.range (n+1)).filter fun h =>
    (∃ k ∈ Finset.range (n+1), h = 2^k) ∧ cut n < 2*h ∧ h*cut n ≤ n
  let slack (n h : ℕ) := ((U n * l n / (8 * (scales n).card))^2) / (1 + ∑ e ∈ E n h, ArithmeticFunction.vonMangoldt e)
  let Q17 : Prop := Ev fun n => ∀ h ∈ scales n, diag n h ≤ slack n h / 4
  let Q18 : Prop := Ev fun n => ∀ h ∈ scales n, energy n h - diag n h ≤ 3 * slack n h / 4
  exact Q17 → Q18 → Ev fun n => (∑ h ∈ scales n, |box n h|) ≤ U n * l n / 8 ∧ |I₂ n| ≤ U n / 8) := by
  classical
  intro Ev W R l U om lam cut a z I₂ D E row energy diag box scales slack Q17 Q18
  rintro ⟨i,hi,fi⟩ ⟨j,_,fj⟩
  refine ⟨max i j,hi.trans (le_max_left _ _),?_⟩
  intro n hn ev
  obtain ⟨ni,nj⟩ := max_le_iff.mp hn
  have ns : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hl : 0 < l n := Real.log_pos ns
  have hu : 0 ≤ U n := by
    unfold U
    refine mul_nonneg (by positivity) (Finset.prod_nonneg ?_)
    intro p hp
    have p2 : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)
  have bound : (∑ h ∈ scales n, |box n h|) ≤ U n * l n / 8 := by
    set b := U n * l n / (8 * (scales n).card)
    have hb : 0 ≤ b := by unfold b; positivity
    refine (sum_le_sum (g := fun _ => b) ?_).trans ?_
    · intro h hh
      apply DyComp.one (E n h) (row n h) b hb
      change energy n h ≤ slack n h
      linarith only [fi n ni ev h hh, fj n nj ev h hh]
    · rw [sum_const,nsmul_eq_mul]
      by_cases h : (scales n).card = 0
      · rw [h,Nat.cast_zero,zero_mul]
        positivity
      have h' : ((scales n).card:ℝ) ≠ 0 := by exact_mod_cast h
      unfold b
      exact le_of_eq (by field_simp)
  refine ⟨bound,?_⟩
  have hr (x : ℕ) (hx : x ∈ R n) : x ≤ n :=
    (mem_range.mp (mem_filter.mp (mem_filter.mp hx).1).1).le
  have ha (d : ℕ) (hd : d ≤ cut n) : a n d = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    obtain ⟨hkd,hk'⟩ := mem_filter.mp hk
    obtain ⟨dv,nd⟩ := Nat.mem_divisors.mp hkd
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero nd) dv
    omega
  have project : I₂ n = (∑ h ∈ scales n, box n h) / l n := by
    have eq := DyComp.reassemble n (cut n) (R n) hr (a n) lam ha
    change _ = ∑ h ∈ scales n, box n h at eq
    rw [← eq]
    simp only [I₂,Finset.sum_div]
  rw [project,abs_div,abs_of_pos hl,div_le_iff₀ hl]
  exact (abs_sum_le_sum_abs _ _).trans (bound.trans (le_of_eq (by ring)))

