import Mathlib
import Conjectures.Goldbach.SurplusAffineSieveMass
import Conjectures.Goldbach.SurplusAffineMarkedLog
import Conjectures.Goldbach.SurplusAffineMarks
import Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.OrderCore

private noncomputable def rpBox (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.Icc 1 ⌊(N:ℝ)^((1:ℝ)/2)⌋₊ ×ˢ
  (Finset.Icc 1 ⌊(N:ℝ)^((1:ℝ)/3)⌋₊ ×ˢ Finset.Icc 1 ⌊Real.log N/Real.log 2⌋₊)

private noncomputable def rpBad (N : ℕ) : Finset ℕ :=
  (rpBox N).image (fun t => t.1^t.2.2 * t.2.1) ∪
  (rpBox N).image (fun t => t.2.1^t.2.2 * t.1)

private lemma rpBad_card (N : ℕ) : ((rpBad N).card:ℝ) ≤
    2 * (N:ℝ)^((5:ℝ)/6) * (Real.log N/Real.log 2) := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hL := Real.log_natCast_nonneg N
  have hq : ((rpBox N).card:ℝ) ≤
      (N:ℝ)^((1:ℝ)/2) * ((N:ℝ)^((1:ℝ)/3) * (Real.log N/Real.log 2)) := by
    simp only [rpBox, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul]
    gcongr <;> exact Nat.floor_le (by positivity)
  have hcard : (rpBad N).card ≤ (rpBox N).card + (rpBox N).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have hcast : ((rpBad N).card:ℝ) ≤ ((rpBox N).card:ℝ) + (rpBox N).card := by exact_mod_cast hcard
  rw [← mul_assoc, ← Real.rpow_add_of_nonneg (Nat.cast_nonneg N) (by norm_num) (by norm_num),
      show (1:ℝ)/2+1/3=5/6 by norm_num] at hq
  linarith

private lemma rpExp {N k p : ℕ} (hp : 2 ≤ p) (hk : p ^ k ≤ N) :
    (k:ℝ) ≤ Real.log N / Real.log 2 := by
  have hpos := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h2 : (2:ℝ)^k ≤ N := by exact_mod_cast (Nat.pow_le_pow_left hp k).trans hk
  have hh := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at hh
  exact (le_div_iff₀ hpos).mpr hh

private lemma rpIn {a b k N : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (h1 : a^2 ≤ N) (h2 : b^3 ≤ N) (h3 : (k:ℝ) ≤ Real.log N / Real.log 2) :
    a^k * b ∈ rpBad N ∧ b^k * a ∈ rpBad N := by
  have root (d j : ℕ) (hj : 0 < j) (hd : d^j ≤ N) :
      (d:ℝ) ≤ (N:ℝ)^((1:ℝ)/j) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity), Real.rpow_natCast]
    exact_mod_cast hd
  have hm : (a,b,k) ∈ rpBox N := by
    simp only [rpBox, Finset.mem_product, Finset.mem_Icc]
    have ha' := root _ _ (by decide : 0 < 2) h1
    have hb' := root _ _ (by decide : 0 < 3) h2
    norm_num only [Nat.cast_ofNat] at ha' hb'
    exact ⟨⟨ha,Nat.le_floor ha'⟩,⟨hb,Nat.le_floor hb'⟩,hk,Nat.le_floor h3⟩
  exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a,b,k),hm,rfl⟩),
         Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a,b,k),hm,rfl⟩)⟩

private lemma rpPrime {N m : ℕ} (hm : m ≤ N) (hgood : m ∉ rpBad N)
    (hpow : IsPrimePow m) : m.Prime := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hpow
  by_cases h : k = 1
  · simpa [h] using hp
  have hsq := (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ k)).trans hm
  have hN : 1 ≤ N := le_trans (Nat.pow_pos hp.pos) hm
  have hmul := (rpIn hp.pos (by decide : 0 < 1) hk hsq (by simpa using hN) (rpExp hp.two_le hm)).1
  exact False.elim (hgood (by simpa using hmul))

private lemma rpSimple {N m r : ℕ} (h4 : 4 ≤ N) (hm : 0 < m) (hmN : m ≤ N)
    (hgood : m ∉ rpBad N) (hr : r.Prime) (hr3 : N < r^3) : ¬ r^2 ∣ m := by
  rintro ⟨b,rfl⟩
  have hb : 0 < b := Nat.pos_of_mul_pos_left hm
  have hbr : b < r := by
    by_contra! h
    exact (not_le_of_gt hr3) (calc
      r^3 = r^2*r := pow_succ _ _
      _ ≤ r^2*b := Nat.mul_le_mul_left _ h
      _ ≤ N := hmN)
  have hb3 : b^3 ≤ N := by
    rw [pow_succ]
    exact (Nat.mul_le_mul_right b (Nat.pow_le_pow_left hbr.le 2)).trans hmN
  have hr2 : r^2 ≤ N := (Nat.le_mul_of_pos_right _ hb).trans hmN
  have hk := rpExp (by decide : 2 ≤ 2) (show 2^2 ≤ N from h4)
  exact hgood (rpIn hr.pos hb (by decide : 0 < 2) hr2 hb3 hk).1

private lemma rpMarkedPrime {N m r : ℕ} (_hm : 0 < m) (hmN : m ≤ N) (hgood : m ∉ rpBad N)
    (hr : r.Prime) (hd : r ∣ m) (hr3 : N < r^3) (hr2 : r^2 ≤ N)
    (hq : IsPrimePow (m/r)) : (m/r).Prime := by
  obtain ⟨p,k,hp,hk,hpk⟩ := (isPrimePow_nat_iff _).mp hq
  by_cases h : k = 1
  · rwa [← hpk,h,pow_one]
  have hpN : p^k*r = m := by rw [hpk, Nat.div_mul_cancel hd]
  have hpr : p^2*r ≤ N := (Nat.mul_le_mul_right r
    (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ k))).trans (hpN.le.trans hmN)
  have hpl : p < r := by
    by_contra! hge
    exact (not_le_of_gt hr3) (by rw [pow_succ]; exact (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left hge 2)).trans hpr)
  have hp3 : p^3 ≤ N := by
    rw [pow_succ]
    exact (Nat.mul_le_mul_left _ hpl.le).trans hpr
  have hk' := rpExp hp.two_le (show p^k ≤ N by rw [hpk]; exact (Nat.div_le_self m r).trans hmN)
  exact False.elim (hgood (hpN ▸ (rpIn hr.pos hp.pos hk hr2 hp3 hk').2 : m ∈ rpBad N))

private lemma rpWeight {m : ℕ} (hm : 0 < m) (S : Finset ℕ) (h : ℕ → ℝ)
    (hS : S.card ≤ 2) (hpr : ∀ r ∈ S, r.Prime ∧ |h r| ≤ 2)
    (g : ℕ → ℝ) (hg : ∀ k, 1 ≤ k → k ≤ m → 0 ≤ ∑ d ∈ k.divisors, g d ∧
      (∑ d ∈ k.divisors, g d) ≤ 1) :
    |∑ d ∈ m.divisors, g d * (1 + ∑ r ∈ S.filter (fun r => r ∣ d), h r)| ≤ 5 := by
  classical
  have h0 := hg m hm le_rfl
  have h1 (r : ℕ) (hr : r ∈ S) : |∑ d ∈ m.divisors, if r ∣ d then g d * h r else 0| ≤ 2 := by
    obtain ⟨hprime,hrb⟩ := hpr r hr
    let k := m / r^m.factorization r
    have hkm : k ∣ m := Nat.ordCompl_dvd _ _
    have hk := hg k (Nat.pos_of_dvd_of_pos hkm hm) (Nat.le_of_dvd hm hkm)
    have hf : m.divisors.filter (fun d => ¬r ∣ d) = k.divisors := by
      ext d
      rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd,_⟩,hrd⟩
        have hcop := (hprime.coprime_iff_not_dvd.mpr hrd).symm.pow_right (m.factorization r)
        exact ⟨hcop.dvd_of_dvd_mul_left (by rwa [show r^m.factorization r * k = m from
          Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)]), (Nat.pos_of_dvd_of_pos hkm hm).ne'⟩
      · rintro ⟨hd,_⟩
        exact ⟨⟨dvd_trans hd hkm,hm.ne'⟩,fun hrd => Nat.not_dvd_ordCompl hprime hm.ne' (dvd_trans hrd hd)⟩
    have hsum := Finset.sum_filter_add_sum_filter_not m.divisors (fun d => r ∣ d) g
    rw [hf] at hsum
    have hle : |∑ d ∈ m.divisors.filter (fun d => r ∣ d), g d| ≤ 1 :=
      abs_le.mpr ⟨by linarith,by linarith⟩
    rw [← Finset.sum_filter, ← Finset.sum_mul, abs_mul]
    exact (mul_le_mul hle hrb (abs_nonneg _) zero_le_one).trans (by norm_num)
  have heq :
      (∑ d ∈ m.divisors, g d * (1 + ∑ r ∈ S.filter (fun r => r ∣ d), h r)) =
      (∑ d ∈ m.divisors, g d) + ∑ r ∈ S, ∑ d ∈ m.divisors, if r ∣ d then g d * h r else 0 := by
    rw [Finset.sum_comm (s:=S), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_filter, ← Finset.mul_sum, mul_add, mul_one]
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg h0.1]
  have h2 := (Finset.abs_sum_le_sum_abs _ S).trans (Finset.sum_le_card_nsmul _ _ _ h1)
  rw [nsmul_eq_mul] at h2
  have hh : (S.card:ℝ) ≤ 2 := by exact_mod_cast hS
  linarith only [h2,hh,h0.2]

private lemma rpOmega (m : ℕ) :
    (∑ r ∈ m.primeFactors, m.factorization r) = ArithmeticFunction.cardFactors m := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

private lemma rpPair {m N : ℕ} {S : Finset ℕ}
    (hs : ∀ d ∈ S, d.Prime ∧ d ∣ m ∧ N < d^3 ∧ d^2 < m)
    {r : ℕ} (hr : r ∈ S) :
    ((m/r).Prime ↔ (∑ d ∈ m.primeFactors, m.factorization d) = 2) ∧
    ((m/r).Prime → S = {r} ∧ ∀ p ∈ m.primeFactors, N < p^3) := by
  obtain ⟨hp,hdiv,h3,hr2⟩ := hs r hr
  have hprod := Nat.mul_div_cancel' hdiv
  have hlt : r < m/r := by
    by_contra! h
    have hle := Nat.mul_le_mul_left r h
    rw [hprod,← sq] at hle
    exact hr2.not_ge hle
  have hq : 0 < m/r := hp.pos.trans hlt
  constructor
  · rw [rpOmega, ← ArithmeticFunction.cardFactors_eq_one_iff_prime]
    have hmul := ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne'
    rw [hprod, ArithmeticFunction.cardFactors_apply_prime hp] at hmul
    omega
  · intro hprime
    have hpq {p : ℕ} (hpp : p.Prime) (hpd : p ∣ m) : p = r ∨ p = m/r := by
      rw [← hprod, hpp.dvd_mul, Nat.prime_dvd_prime_iff_eq hpp hp, Nat.prime_dvd_prime_iff_eq hpp hprime] at hpd
      exact hpd
    constructor
    · ext d
      rw [Finset.mem_singleton]
      constructor
      · intro hd
        obtain ⟨hdp,hdd,_,hd2⟩ := hs d hd
        rcases hpq hdp hdd with h|h
        · exact h
        · have hle := Nat.mul_le_mul_right (m/r) hlt.le
          rw [hprod, ← sq, ← h] at hle
          exact False.elim (hd2.not_ge hle)
      · rintro rfl
        exact hr
    · intro d hd
      obtain ⟨hdp,hdd,_⟩ := Nat.mem_primeFactors.mp hd
      rcases hpq hdp hdd with h|h
      · rwa [h]
      · rw [h]
        exact h3.trans_le (Nat.pow_le_pow_left hlt.le _)

private lemma rpLog {s b : ℝ} (hs : 0 < s) (hb : 0 < b) (k : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (Real.log N)^k ≤ b*(N:ℝ)^s := by
  obtain ⟨x₀,hx₀⟩ := Filter.eventually_atTop.mp ((isLittleO_log_rpow_rpow_atTop (k:ℝ) hs).def hb)
  obtain ⟨n,hn⟩ := exists_nat_gt x₀
  refine ⟨n,fun N hN => ?_⟩
  have ht := hx₀ (N:ℝ) (hn.le.trans (by exact_mod_cast hN))
  have hp := Real.rpow_nonneg (Nat.cast_nonneg N) s
  simp only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg hp,
    abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg N) k)] at ht
  exact ht

private lemma rpSmall {N : ℕ} {η σ : ℝ} (hN : 1 < (N:ℝ)) (hη : 0 < η) (hσ : 1 ≤ σ)
    (hlog : (Real.log N)^3 ≤ (η*Real.log 2/56) * (N:ℝ)^((1:ℝ)/6)) :
    14 * ((rpBad N).card:ℝ) ≤ η/2 * (σ * N / Real.log N ^ 2) := by
  have hp : 0 < (N:ℝ) := by linarith
  have hL := Real.log_pos hN
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hpow : (N:ℝ)^((5:ℝ)/6) * (N:ℝ)^((1:ℝ)/6) = N := by
    rw [← Real.rpow_add hp,show (5:ℝ)/6+1/6=1 by norm_num,Real.rpow_one]
  refine (mul_le_mul_of_nonneg_left (rpBad_card N) (by norm_num : (0:ℝ) ≤ 14)).trans ?_
  rw [← mul_div_assoc (η/2),le_div_iff₀ (by positivity : (0:ℝ) < Real.log N ^ 2)]
  calc
    _ = (28*(N:ℝ)^((5:ℝ)/6)/Real.log 2)*Real.log N^3 := by ring
    _ ≤ (28*(N:ℝ)^((5:ℝ)/6)/Real.log 2)*((η*Real.log 2/56) * (N:ℝ)^((1:ℝ)/6)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = η/2 * ((N:ℝ)^((5:ℝ)/6) * (N:ℝ)^((1:ℝ)/6)) := by field_simp; ring
    _ ≤ _ := by rw [hpow]; gcongr; exact le_mul_of_one_le_left hp.le hσ

private lemma rpRoot {x c a l : ℝ} (h1 : 1 < x) (hc : c+c < 1-a) (hl : x^(1-a) ≤ l) :
    (x^c)^2 < l := by
  rw [sq, ← Real.rpow_add (by linarith : 0 < x)]
  exact (Real.rpow_lt_rpow_of_exponent_lt h1 hc).trans_le hl

private lemma rpBig {x a b : ℝ} (h1 : 1 < x) (ha : 1 < (1-a)*3) (hl : x^(1-a) ≤ b) :
    x < b^3 := by
  have hp := zero_lt_one.trans h1
  calc
    _ = x^((1:ℝ)) := (Real.rpow_one _).symm
    _ < x^((1-a)*3) := Real.rpow_lt_rpow_of_exponent_lt h1 ha
    _ = (x^(1-a))^3 := by rw [Real.rpow_mul hp.le]; norm_cast
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hl _

private lemma rpCore
    (hml : (by
  classical
  exact
    ∀ (n : ℕ) (V : ℝ) (s : Finset ℕ) (h : ℕ → ℝ), 1 < n → 0 < V →
      (∀ r ∈ s, r.Prime ∧ r ∣ n ∧ r < n ∧ ¬ r^2 ∣ n) →
      (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        (1 + ∑ r ∈ s.filter (fun r => r ∣ d), h r) * Real.log (V/(d:ℝ))) =
      ArithmeticFunction.vonMangoldt n - ∑ r ∈ s, h r * ArithmeticFunction.vonMangoldt (n/r)))
    (hmk : (by
  classical
  exact
    ∀ N n : ℕ, 1 ≤ n → n ≤ N →
      (n.primeFactors.filter fun r => N < r^3).card ≤ 2))
    (N : ℕ) (δ ε a η K lo M : ℝ)
    (hn : 4 ≤ N) (hd : 0 < δ) (hd' : δ < 1/20) (he : 0 < ε) (he' : ε < 1/1000)
    (ha : 0 < a) (had : a ≤ δ) (haK : 10*a*K ≤ η/2) (hM : 0 < M)
    (hBad : 14*((rpBad N).card:ℝ) ≤ η/2*M) (hlo : (N:ℝ)^(1-a) ≤ lo) :
    (by
    classical
    exact
      let L := Real.log (N : ℝ)
      let c : ℝ := 1/2 - δ
      let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
      let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
      let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
      let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
      let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
      let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
      let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
      let U : ℕ → ℝ := fun _ => 1
      let P : ℕ → ℝ := fun n => if n.Prime then 1 else 0
      let Ω : ℕ → ℕ := fun n => ∑ r ∈ n.primeFactors, n.factorization r
      let B : ℕ → ℝ := fun n => if Ω n = 2 ∧ (∀ r ∈ n.primeFactors, N < r^3) ∧ (A n).Nonempty then 1 else 0
      let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
      let T : (ℕ → ℝ) → ℕ → ℝ := fun f n => ∑ d ∈ n.divisors, μ d * f d * t Z d
      let R := fun m : ℕ => if ∀ r ∈ m.primeFactors, N < r^3 then (1:ℝ) else 0
      (∑ x ∈ X, P x * R (N-x)) / M ≤ K → |br (T U) (T C) - br P (P-B)| ≤ η) := by
  classical
  intro L c Z X br μ A h C U P Ω B t T R hMass
  have h1 : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hp : 0 < (N:ℝ) := by linarith only [h1]
  have hL : 0 < L := Real.log_pos h1
  have hZ : 0 < Z := Real.rpow_pos_of_pos hp _
  have hcc : c+c < 1-a := by change (1/2-δ)+(1/2-δ)<1-a; linarith only [hd,had]
  have hlow := @rpRoot (N:ℝ) c a lo h1 hcc hlo
  have center (m : ℕ) (hm : m ≤ N) (hlo' : lo ≤ (m:ℝ)) :
      1 < m ∧ (1-a)*L ≤ Real.log m ∧ Real.log m ≤ L := by
    have h : 1 < (m:ℝ) := (Real.one_lt_rpow h1 (show 0 < 1-a by linarith only [had,hd'])).trans_le (hlo.trans hlo')
    refine ⟨by exact_mod_cast h, ?_, Real.log_le_log (by linarith only [h]) (by exact_mod_cast hm)⟩
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hp _) (hlo.trans hlo')
    rwa [Real.log_rpow hp] at hh
  have spec {m r : ℕ} (hm : lo ≤ (m:ℝ)) (hr : r ∈ A m) :
      r.Prime ∧ r ∣ m ∧ N < r^3 ∧ r^2 < m := by
    obtain ⟨hpr,h3,hc⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrp,hrd,_⟩ := Nat.mem_primeFactors.mp hpr
    have hs := (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2).trans_lt (hlow.trans_le hm)
    exact ⟨hrp,hrd,h3,by exact_mod_cast hs⟩
  have hmkh {m r : ℕ} (hr : r ∈ A m) :
      r.Prime ∧ |h r| ≤ 2 := by
    obtain ⟨hpr,_,hc⟩ := Finset.mem_filter.mp hr
    have hrp := (Nat.mem_primeFactors.mp hpr).1
    have hr0 : 0 < (r:ℝ) := by exact_mod_cast hrp.pos
    have hlog := Real.log_le_log hr0 hc
    rw [Real.log_rpow hp] at hlog
    have hl : Real.log r / L ≤ 1/2 :=
      (div_le_iff₀ hL).mpr (hlog.trans (mul_le_mul_of_nonneg_right (show c ≤ 1/2 from sub_le_self _ hd.le) hL.le))
    refine ⟨hrp,?_⟩
    unfold h
    rw [abs_of_pos (one_div_pos.mpr (by linarith only [hl]))]
    exact (div_le_iff₀ (by linarith only [hl] : 0 < 1 - Real.log r/L)).mpr (by linarith only [hl])
  let V := ArithmeticFunction.vonMangoldt
  have hTU {m : ℕ} (hm : 1 < m) : T U m = V m/L := by
    have h0 := hml m Z ∅ h hm hZ (by simp)
    simp only [Finset.filter_empty, Finset.sum_empty, add_zero, sub_zero, mul_one] at h0
    unfold T U μ t V
    simp only [mul_one, ← mul_div_assoc, ← Finset.sum_div, h0]
  have hTUb {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) : 0 ≤ T U m ∧ T U m ≤ 1 := by
    rcases eq_or_lt_of_le hm with h|h
    · rw [← h]
      have hZL : Real.log Z = (1/2+ε)*L := Real.log_rpow hp _
      have hTU1 : T U 1 = 1/2+ε := by
        simp [T, U, μ, t, hZL, hL.ne']
      rw [hTU1]
      constructor <;> linarith only [he,he']
    · rw [hTU h]
      have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
      refine ⟨div_nonneg ArithmeticFunction.vonMangoldt_nonneg hL.le,(div_le_iff₀ hL).mpr ?_⟩
      rw [one_mul]
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hm0 (by exact_mod_cast hmN))
  have hTCb {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) : |T C m| ≤ 5 := by
    have hc : (A m).card ≤ 2 :=
      (Finset.card_le_card (show A m ⊆ m.primeFactors.filter (fun r => N < r^3) from by
        intro r hr
        obtain ⟨hr1,hr2,_⟩ := Finset.mem_filter.mp hr
        exact Finset.mem_filter.mpr ⟨hr1,hr2⟩)).trans (hmk N m hm hmN)
    let g : ℕ → ℝ := fun d => μ d * t Z d
    have hg : ∀ k : ℕ, 1 ≤ k → k ≤ m → 0 ≤ ∑ d ∈ k.divisors, g d ∧
        (∑ d ∈ k.divisors, g d) ≤ 1 := by
      intro k hk hkm
      simpa only [T,U,mul_one,g] using hTUb hk (hkm.trans hmN)
    have rwC (d : ℕ) (hd : d ∈ m.divisors) : A d = (A m).filter (fun r => r ∣ d) := by
      have hdv := (Nat.mem_divisors.mp hd).1
      have hd0 := (Nat.pos_of_dvd_of_pos hdv (show 0 < m from hm)).ne'
      ext r
      simp only [A, Finset.mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hpr,hrd,_⟩,hh⟩
        exact ⟨⟨⟨hpr,dvd_trans hrd hdv,(show 0 < m from hm).ne'⟩,hh⟩,hrd⟩
      · rintro ⟨⟨⟨hpr,_,_⟩,hh⟩,hrd⟩
        exact ⟨⟨hpr,hrd,hd0⟩,hh⟩
    refine le_trans (le_of_eq (congrArg abs ?_)) (rpWeight hm (A m) h hc (fun _ hr => hmkh hr) g hg)
    refine Finset.sum_congr rfl fun d hd => ?_
    dsimp only [C,g]
    rw [rwC d hd]
    ring
  have hform {m : ℕ} (hm : m ≤ N) (hm0 : lo ≤ (m:ℝ)) (hgood : m ∉ rpBad N) :
      T C m = (V m - ∑ r ∈ A m, h r * V (m/r))/L := by
    have hm1 := (center m hm hm0).1
    have hmpos : 0 < m := by omega
    have hmark := hml m Z (A m) h hm1 hZ
      (by
        intro r hr
        obtain ⟨hrp,hrd,h3,h2⟩ := spec hm0 hr
        exact ⟨hrp,hrd,lt_of_le_of_lt (Nat.le_self_pow (by decide : 2 ≠ 0) r) h2,
          rpSimple hn hmpos hm hgood hrp h3⟩)
    unfold V
    rw [← hmark, Finset.sum_div]
    refine Finset.sum_congr rfl fun d hd => ?_
    have heq : A d = (A m).filter (fun r => r ∣ d) := by
      have hdv := (Nat.mem_divisors.mp hd).1
      have hd0 := (Nat.pos_of_dvd_of_pos hdv hmpos).ne'
      ext r
      simp only [A, Finset.mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hpr,hrd,_⟩,hh⟩
        exact ⟨⟨⟨hpr,dvd_trans hrd hdv,hmpos.ne'⟩,hh⟩,hrd⟩
      · rintro ⟨⟨⟨hpr,_,_⟩,hh⟩,hrd⟩
        exact ⟨⟨hpr,hrd,hd0⟩,hh⟩
    dsimp only [C,t,μ]
    rw [heq,mul_div_assoc]
  have hz {m : ℕ} (hm : m ≤ N) (hg : m ∉ rpBad N) (hnp : ¬m.Prime) : V m = 0 :=
    ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr fun hh => hnp (rpPrime hm hg hh)
  have hTUgood {m : ℕ} (hm : m ≤ N) (hm0 : lo ≤ (m:ℝ)) (hg : m ∉ rpBad N) :
      |T U m - P m| ≤ a ∧ (¬m.Prime → T U m = 0) := by
    obtain ⟨hm1,hlo',hhi⟩ := center m hm hm0
    rw [hTU hm1]
    by_cases hmp : m.Prime
    · have hv : V m = Real.log m := ArithmeticFunction.vonMangoldt_apply_prime hmp
      rw [hv, show P m = 1 by simp [P,hmp]]
      refine ⟨abs_le.mpr ⟨?_,?_⟩,fun hh => False.elim (hh hmp)⟩
      · rw [le_sub_iff_add_le,le_div_iff₀ hL]
        linarith only [hlo']
      · rw [sub_le_iff_le_add,div_le_iff₀ hL]
        linarith only [hhi,mul_pos ha hL]
    · rw [hz hm hg hmp,zero_div,show P m = 0 by simp [P,hmp],sub_zero,abs_zero]
      exact ⟨ha.le,fun _ => rfl⟩
  have hTCgood {m : ℕ} (hm : m ≤ N) (hm0 : lo ≤ (m:ℝ)) (hg : m ∉ rpBad N) :
      |T C m - (P-B) m| ≤ 2*a * R m := by
    obtain ⟨hm1,hmin,hmax⟩ := center m hm hm0
    have hmpos : 0 < m := by omega
    have hsp : ∀ d ∈ A m, d.Prime ∧ d ∣ m ∧ N < d^3 ∧ d^2 < m := fun _ hr => spec hm0 hr
    have hR0 : 0 ≤ R m := by unfold R; split <;> norm_num
    have hnn : 0 ≤ 2*a*R m := mul_nonneg (by positivity) hR0
    rw [Pi.sub_apply]
    by_cases hmp : m.Prime
    · have hempty : A m = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro r hr
        obtain ⟨hrp,hrd,_,hr2⟩ := hsp r hr
        have heq := (Nat.prime_dvd_prime_iff_eq hrp hmp).mp hrd
        rw [heq] at hr2
        exact hr2.not_ge (Nat.le_self_pow (by decide : 2 ≠ 0) m)
      have hB : B m = 0 := by simp [B,hempty]
      have hR : R m = 1 := by
        unfold R
        apply ite_eq_left
        intro r hr
        rw [hmp.primeFactors,Finset.mem_singleton] at hr
        rw [hr]
        have hlt := rpBig h1 (show 1 < (1-a)*3 by linarith only [had,hd']) (hlo.trans hm0)
        exact_mod_cast hlt
      rw [hB,sub_zero,hR,mul_one,hform hm hm0 hg,hempty,Finset.sum_empty,sub_zero,← hTU hm1]
      exact (hTUgood hm hm0 hg).1.trans (by linarith only [ha])
    rw [show P m = 0 by simp [P,hmp],hform hm hm0 hg,hz hm hg hmp]
    by_cases h2 : Ω m = 2
    · by_cases hs : (A m).Nonempty
      · obtain ⟨r,hr⟩ := hs
        obtain ⟨hrp,hrd,_,_⟩ := hsp r hr
        obtain ⟨heq,heq'⟩ := rpPair hsp hr
        have hq := heq.mpr h2
        obtain ⟨hsing,hrough⟩ := heq' hq
        have hB : B m = 1 := ite_eq_left ⟨h2,hrough,⟨r,hr⟩⟩
        have hR : R m = 1 := ite_eq_left hrough
        have hV : V (m/r) = Real.log ((m/r:ℕ):ℝ) := ArithmeticFunction.vonMangoldt_apply_prime hq
        rw [hB,hR,mul_one,hsing,Finset.sum_singleton,hV]
        have hv : Real.log (m:ℝ) = Real.log r + Real.log ((m/r:ℕ):ℝ) := by
          rw [← Real.log_mul (by exact_mod_cast hrp.ne_zero : (r:ℝ) ≠ 0)
            (by exact_mod_cast hq.ne_zero : ((m/r:ℕ):ℝ) ≠ 0), ← Nat.cast_mul,Nat.mul_div_cancel' hrd]
        have hrL : Real.log r ≤ (1/2)*L := by
          have hr0 : 0 < (r:ℝ) := by exact_mod_cast hrp.pos
          have ht := Real.log_le_log hr0 (Finset.mem_filter.mp hr).2.2
          rw [Real.log_rpow hp] at ht
          exact ht.trans (mul_le_mul_of_nonneg_right (show c ≤ 1/2 from sub_le_self _ hd.le) hL.le)
        have hlr : 0 < L - Real.log r := by linarith only [hrL,hL]
        have hh : h r = L/(L-Real.log r) := by
          unfold h
          rw [show 1-Real.log r/L = (L-Real.log r)/L from by field_simp,one_div,inv_div]
        rw [hh, show (0 - L/(L-Real.log r) * Real.log ((m/r:ℕ):ℝ))/L - (0-1) =
          (L-Real.log m)/(L-Real.log r) from by rw [hv]; field_simp; ring]
        rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hmax) hlr.le),div_le_iff₀ hlr]
        linarith only [hmin,mul_le_mul_of_nonneg_left hrL ha.le]
      · have hB : B m = 0 := ite_eq_right fun hh => hs hh.2.2
        rw [hB,Finset.not_nonempty_iff_eq_empty.mp hs,Finset.sum_empty,sub_zero,zero_div,sub_zero,abs_zero]
        exact hnn
    · have hB : B m = 0 := ite_eq_right fun hh => h2 hh.1
      have hzero : ∑ r ∈ A m, h r * V (m/r) = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        obtain ⟨hrp,hrd,hr3,hr2⟩ := hsp r hr
        have hv : V (m/r) = 0 :=
          ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr fun hpow =>
            h2 ((rpPair hsp hr).1.mp (rpMarkedPrime hmpos hm hg hrp hrd hr3 (hr2.le.trans hm) hpow))
        exact mul_eq_zero_of_right _ hv
      rw [hB,hzero,sub_zero,zero_div,sub_zero,abs_zero]
      exact hnn
  let E := fun x => T U x * T C (N-x) - P x * (P-B) (N-x)
  let D := rpBad N ∪ (rpBad N).image (fun m => N-m)
  have hD : D.card ≤ (rpBad N).card + (rpBad N).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add le_rfl Finset.card_image_le)
  have hR (m : ℕ) : 0 ≤ R m := by unfold R; split <;> norm_num
  have hP (m : ℕ) : 0 ≤ P m ∧ P m ≤ 1 := by unfold P; split <;> norm_num
  have hPB (m : ℕ) : |(P-B) m| ≤ 2 := by
    rw [Pi.sub_apply]
    have hb : 0 ≤ B m ∧ B m ≤ 1 := by unfold B; split <;> norm_num
    exact abs_le.mpr ⟨by linarith only [hb,hP m],by linarith only [hb,hP m]⟩
  have hpoint (x : ℕ) (hx : x ∈ X) :
      |E x| ≤ 10*a * (P x * R (N-x)) + if x ∈ D then 7 else 0 := by
    obtain ⟨hx',_,hlo1,hlo2⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx0,hx1⟩ := Finset.mem_Icc.mp hx'
    have hxn : x ≤ N := by omega
    have hn2 := Nat.sub_le N x
    have hu := hTUb (show 1 ≤ x by omega) hxn
    have hu' : |T U x| ≤ 1 := by rw [abs_of_nonneg hu.1]; exact hu.2
    have hv := hTCb (show 1 ≤ N-x by omega) hn2
    by_cases hbad : x ∈ D
    · rw [ite_eq_left hbad]
      have hn0 : 0 ≤ 10*a * (P x * R (N-x)) :=
        mul_nonneg (by positivity) (mul_nonneg (hP x).1 (hR _))
      refine le_trans ?_ (le_add_of_nonneg_left hn0)
      unfold E
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (hP x).1]
      calc
        _ ≤ 1 * 5 + 1 * (2:ℝ) := add_le_add
          (mul_le_mul hu' hv (abs_nonneg _) zero_le_one)
          (mul_le_mul (hP x).2 (hPB _) (abs_nonneg _) zero_le_one)
        _ = _ := by norm_num
    rw [ite_eq_right hbad,add_zero]
    have hxg : x ∉ rpBad N := fun hh => hbad (Finset.mem_union_left _ hh)
    have hyg : N-x ∉ rpBad N := fun hh => hbad (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨N-x,hh,Nat.sub_sub_self hxn⟩))
    obtain ⟨hup,huz⟩ := hTUgood hxn hlo1 hxg
    have hvc := hTCgood hn2 hlo2 hyg
    by_cases hxp : x.Prime
    · have hpx : P x = 1 := ite_eq_left hxp
      rw [hpx,one_mul]
      by_cases hry : ∀ r ∈ (N-x).primeFactors, N < r^3
      · have hry' : R (N-x) = 1 := ite_eq_left hry
        rw [hry',mul_one] at hvc ⊢
        have eq : E x = T U x * (T C (N-x) - (P-B) (N-x)) + (T U x - P x) * (P-B) (N-x) := by
          unfold E
          ring
        rw [eq]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_mul]
        refine (add_le_add (mul_le_mul hu' hvc (abs_nonneg _) zero_le_one)
          (mul_le_mul hup (hPB _) (abs_nonneg _) ha.le)).trans ?_
        linarith only [ha]
      · have hry' : R (N-x) = 0 := ite_eq_right hry
        rw [hry',mul_zero] at hvc ⊢
        have hB : B (N-x) = 0 := ite_eq_right fun hh => hry hh.2.1
        have hpy : P (N-x) = 0 := by
          apply ite_eq_right
          intro hprim
          apply hry
          intro r hr
          rw [hprim.primeFactors, Finset.mem_singleton] at hr
          rw [hr]
          obtain ⟨_,hh,_⟩ := center (N-x) hn2 hlo2
          have hy0 : 0 < ((N-x:ℕ):ℝ) := by exact_mod_cast hprim.pos
          have hh' : (N:ℝ) < ((N-x:ℕ):ℝ)^3 := by
            apply (Real.log_lt_log_iff hp (by positivity)).mp
            rw [Real.log_pow]
            norm_num only [Nat.cast_ofNat]
            change L < _
            nlinarith only [hh,hL,mul_le_mul_of_nonneg_right had hL.le,
              mul_lt_mul_of_pos_right hd' hL]
          exact_mod_cast hh'
        have hv0 := sub_eq_zero.mp (abs_nonpos_iff.mp hvc)
        unfold E
        rw [hv0,Pi.sub_apply,hpy,hB,sub_zero,mul_zero,mul_zero,sub_zero,abs_zero]
    · unfold E
      rw [huz hxp,show P x = 0 by simp [P,hxp],zero_mul,zero_mul,zero_mul,mul_zero,sub_zero,abs_zero]
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul] at hsum
  have hsub : (X.filter (fun x => x ∈ D)).card ≤ (rpBad N).card + (rpBad N).card :=
    (Finset.card_le_card (show X.filter (fun x => x ∈ D) ⊆ D from
      fun _ hh => (Finset.mem_filter.mp hh).2)).trans hD
  have hcnt : ((X.filter (fun x => x ∈ D)).card:ℝ) ≤ ((rpBad N).card:ℝ) + (rpBad N).card := by
    exact_mod_cast hsub
  have hmain := mul_le_mul_of_nonneg_left ((div_le_iff₀ hM).mp hMass) (show 0 ≤ 10*a by positivity)
  have herr : 14 * ((rpBad N).card:ℝ) ≤ η/2 * M := hBad
  unfold br
  rw [← sub_div,abs_div,abs_of_pos hM,div_le_iff₀ hM,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs E X).trans (hsum.trans ?_)
  linarith only [hmain,herr,hcnt,mul_le_mul_of_nonneg_right haK hM.le]



theorem Conjectures.Goldbach.SurplusAffineRealPair : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ ε : ℝ, 0 < ε → ε < 1/1000 →
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let U : ℕ → ℝ := fun _ => 1
    let P : ℕ → ℝ := fun n => if n.Prime then 1 else 0
    let Ω : ℕ → ℕ := fun n => ∑ r ∈ n.primeFactors, n.factorization r
    let B : ℕ → ℝ := fun n => if Ω n = 2 ∧ (∀ r ∈ n.primeFactors, N < r^3) ∧ (A n).Nonempty then 1 else 0
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let T : (ℕ → ℝ) → ℕ → ℝ := fun f n => ∑ d ∈ n.divisors, μ d * f d * t Z d
    |br (T U) (T C) - br P (P-B)| ≤ η) := by
  classical
  intro δ hd hd' ε he he' η hη
  obtain ⟨K,hK,n₀,hSieve⟩ := Conjectures.Goldbach.SurplusAffineSieveMass
  let a := min δ (η/(20*K))
  have ha : 0 < a := lt_min hd (by positivity)
  have had : a ≤ δ := min_le_left _ _
  have haK : 10*a*K ≤ η/2 := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 20*K)).mp
      (show a ≤ η/(20*K) from min_le_right _ _)
    linarith only [h]
  have hl2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨n₁,h₁⟩ := rpLog ha (show (0:ℝ) < 1 by norm_num) 300
  obtain ⟨n₂,h₂⟩ := rpLog (show (0:ℝ) < 1/6 by norm_num) (show 0 < η*Real.log 2/56 by positivity) 3
  refine ⟨max (max n₀ n₁) (max n₂ 4), ?_⟩
  intro N hN hEven L c Z σ M lo X br μ A h C U P Ω B t T
  have hn : 4 ≤ N := by omega
  have h1 : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hp : 0 < (N:ℝ) := by linarith only [h1]
  have hL : 0 < L := Real.log_pos h1
  have hZ : 0 < Z := Real.rpow_pos_of_pos hp _
  have htwin : (6601:ℝ)/10000 < (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) := Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy.K3OS.Goldbach.Linnik.twin_bounds.2.1
  have hσ : 1 ≤ σ := by
    unfold σ
    apply one_le_mul_of_one_le_of_one_le
    · linarith only [htwin]
    · apply Finset.one_le_prod₀
      intro p hh
      have h2 : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hh).2
      exact (one_le_div (by linarith only [h2] : 0 < (p:ℝ)-2)).mpr (by linarith only)
  have hs0 : 0 < σ := lt_of_lt_of_le zero_lt_one hσ
  have hM : 0 < M := div_pos (mul_pos hs0 hp) (pow_pos hL 2)
  have hBad := rpSmall h1 hη hσ (h₂ N (by omega))
  let R := fun m : ℕ => if ∀ r ∈ m.primeFactors, N < r^3 then (1:ℝ) else 0
  have hMass : (∑ x ∈ X, P x * R (N-x)) / M ≤ K := hSieve N (by omega) hEven
  have hlo : (N:ℝ)^(1-a) ≤ lo := by
    have hs : L^300 ≤ (N:ℝ)^a := by simpa only [one_mul] using h₁ N (by omega)
    unfold lo
    rw [Real.rpow_sub hp, Real.rpow_one]
    exact div_le_div_of_nonneg_left hp.le (by positivity) hs
  exact rpCore Conjectures.Goldbach.SurplusAffineMarkedLog Conjectures.Goldbach.SurplusAffineMarks
    N δ ε a η K lo M hn hd hd' he he' ha had haK hM hBad hlo hMass
