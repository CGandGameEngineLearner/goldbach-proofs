import Mathlib

set_option maxHeartbeats 3500000 in
theorem Conjectures.Goldbach.SurplusAffineThinRows : (by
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
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let w : ℕ → ℝ := fun d => max (-t Z d) 0
    let H : (ℕ → ℝ) → ℕ → ℝ := fun f n => ∑ d ∈ n.divisors, μ d * f d * w d
    let R := br (H U) (H C)
    let Q := (Finset.Icc 1 N).filter fun (a : ℕ) => a.Coprime N ∧ (a:ℝ) < N/Z
    let row := fun (a b₀ : ℕ) => X.filter (fun x => a ∣ x ∧ b₀ ∣ (N-x) ∧ Z < ((x/a:ℕ):ℝ) ∧ Z < (((N-x)/b₀:ℕ):ℝ))
    |R - (∑ a ∈ Q, ∑ b₀ ∈ Q.filter (fun b₀ => a.Coprime b₀ ∧ (N:ℝ)^ε ≤ ((row a b₀).card:ℝ)),
      ∑ x ∈ row a b₀, μ (x/a) * μ ((N-x)/b₀) * C ((N-x)/b₀) * w (x/a) * w ((N-x)/b₀)) / M| ≤ η) := by
  classical
  intro δ hδ hδ' ε hε hε' η hη
  let B : ℝ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1)
  by_cases hb : B = 0
  · refine ⟨4, ?_⟩
    intro N hN _ L c Z σ M lo X br μ A h C U t w H R Q row
    have hσ : σ = 0 := mul_eq_zero_of_left hb _
    simp [R, br, M, hσ, hη.le]
  have bpos := abs_pos.mpr hb
  have hev := ((isLittleO_log_rpow_rpow_atTop 2 hε).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (show 0 < η * |B| / 5 by positivity)
  obtain ⟨N₀,h₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max 4 N₀, ?_⟩
  intro N hmax _ L c Z σ M lo X br μ A h C U t w H R Q row
  obtain ⟨hN, hNN⟩ := max_le_iff.mp hmax
  have hNr : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNp : (0:ℝ) < N := by linarith
  have hL : 0 < L := Real.log_pos hNr
  have hZ : 0 < Z := Real.rpow_pos_of_pos hNp _
  let E : ℝ := (N:ℝ)^ε
  have hE : 0 < E := Real.rpow_pos_of_pos hNp _
  have hscale : L^2 ≤ η * |B| / 5 * E := by
    have ht := h₀ N hNN
    change ‖(Real.log (N:ℝ))^(2:ℝ)‖ ≤ η * |B| / 5 * ‖(N:ℝ)^ε‖ at ht
    rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hE.le] at ht
    exact ht
  have hsigma : |B| ≤ |σ| := by
    let F : ℝ := ∏ p ∈ N.primeFactors.filter (2 < ·), ((p:ℝ)-1)/((p:ℝ)-2)
    have hf : 1 ≤ F := by
      refine Finset.one_le_prod₀ fun p hp => ?_
      have hh : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact (one_le_div (by linarith : (0:ℝ) < p-2)).mpr (by linarith)
    change |B| ≤ |B * F|
    rw [abs_mul B F, abs_of_pos (by linarith : 0 < F)]
    exact le_mul_of_one_le_right bpos.le hf
  have habsM : |M| = |σ| * N / L^2 := by
    simp only [M, abs_div, abs_mul, abs_of_pos hNp, abs_of_nonneg (sq_nonneg L)]
  have hM : 0 < |M| := by
    rw [habsM]
    exact div_pos (mul_pos (bpos.trans_le hsigma) hNp) (pow_pos hL 2)
  have hq : (Q.card:ℝ) ≤ (N:ℝ)/Z := by
    have hs : Q ⊆ Finset.Icc 1 ⌊(N:ℝ)/Z⌋₊ := by
      intro a ha
      obtain ⟨hi,_,h⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, Nat.le_floor h.le⟩
    have hq' := Finset.card_le_card hs
    rw [Nat.card_Icc] at hq'
    have hq'' : Q.card ≤ ⌊(N:ℝ)/Z⌋₊ := by omega
    exact le_trans (by exact_mod_cast hq'') (Nat.floor_le (by positivity))
  have cap (n : ℕ) (hn : n ≤ N) : (A n).card ≤ 2 := by
    by_contra! hc
    have hne : (A n).Nonempty := Finset.card_pos.mp (by omega)
    let m := (A n).min' hne
    have hm : m ∈ A n := (A n).min'_mem hne
    obtain ⟨hmp, hml, _⟩ := Finset.mem_filter.mp hm
    obtain ⟨hpr,_,hnz⟩ := Nat.mem_primeFactors.mp hmp
    have he : (∏ p ∈ A n, p) ∣ n :=
      (Finset.prod_dvd_prod_of_subset (A n) n.primeFactors (fun p => p)
        (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
    apply hml.not_ge
    calc
      m^3 ≤ m^(A n).card := Nat.pow_le_pow_right hpr.pos hc
      _ = ∏ _p ∈ A n, m := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ A n, p := Finset.prod_le_prod fun p hp => (A n).min'_le p hp
      _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) he
      _ ≤ N := hn
  have hcBound (n : ℕ) (hn : n ≤ N) : |C n| ≤ 5 := by
    have hh (r : ℕ) (hr : r ∈ A n) : |h r| ≤ 2 := by
      obtain ⟨hp,_,hu⟩ := Finset.mem_filter.mp hr
      have hp' : (0:ℝ) < r := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      have ht : Real.log r / L ≤ c := by
        rw [div_le_iff₀ hL]
        have hlog := Real.log_le_log hp' hu
        rw [Real.log_rpow hNp] at hlog
        exact hlog
      have hd : 1/2 ≤ 1 - Real.log r/L := by unfold c at ht; linarith
      have hpos : 0 < 1-Real.log r/L := by linarith
      unfold h
      rw [abs_of_pos (one_div_pos.mpr hpos)]
      exact (div_le_iff₀ hpos).mpr (by linarith)
    have hcard : ((A n).card : ℝ) ≤ 2 := by exact_mod_cast cap n hn
    calc
      _ ≤ |(1:ℝ)| + |∑ r ∈ A n, h r| := abs_add_le .. 
      _ ≤ |(1:ℝ)| + ∑ r ∈ A n, |h r| := by gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ |(1:ℝ)| + ∑ _r ∈ A n, (2:ℝ) :=
        by exact add_le_add_right (Finset.sum_le_sum hh) _
      _ ≤ 5 := by rw [abs_one, Finset.sum_const, nsmul_eq_mul]; linarith
  have hw (d : ℕ) (hd : d ≤ N) : |w d| ≤ 1 := by
    unfold w
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ zero_le_one
    by_cases hd0 : d = 0
    · simp [t,hd0]
    have hd' : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
    have hlog : Real.log d ≤ L := Real.log_le_log hd' (by exact_mod_cast hd)
    have hz1 : 1 ≤ Z := Real.one_le_rpow hNr.le (by positivity)
    unfold t
    rw [Real.log_div hZ.ne' hd'.ne', ← neg_div, div_le_iff₀ hL]
    linarith [Real.log_nonneg hz1]
  have hmu (d : ℕ) : |μ d| ≤ 1 := by
    unfold μ
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  let F (a b x : ℕ) : ℝ :=
    μ (x/a) * μ ((N-x)/b) * C ((N-x)/b) * w (x/a) * w ((N-x)/b)
  let G (a b : ℕ) := ∑ x ∈ row a b, F a b x
  have hG (a b : ℕ) : |G a b| ≤ ((row a b).card:ℝ) * 5 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => ?_
    have hix := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    have hxa := (Nat.div_le_self x a).trans (show x ≤ N by omega)
    have hxb := (Nat.div_le_self (N-x) b).trans (Nat.sub_le _ _)
    unfold F
    simp only [abs_mul]
    calc
      _ ≤ 1*1*5*1*(1:ℝ) := by
        gcongr
        · exact hmu _
        · exact hmu _
        · exact hcBound _ hxb
        · exact hw _ hxa
        · exact hw _ hxb
      _ = 5 := by norm_num
  have reindex : R = (∑ a ∈ Q, ∑ b ∈ Q.filter (fun b => a.Coprime b), G a b) / M := by
    unfold G row F
    let T (f : ℕ → ℝ) (n a : ℕ) : ℝ :=
      if a ∣ n ∧ Z < ((n/a : ℕ) : ℝ) then μ (n/a) * f (n/a) * w (n/a) else 0
    have expandH (f : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (hnN : n ≤ N) (hc : n.Coprime N) :
        H f n = ∑ a ∈ Q, T f n a := by
      let S := n.divisors.filter (fun a => Z < ((n/a : ℕ) : ℝ))
      have hsub : S ⊆ Q := by
        intro a ha
        obtain ⟨had, hz⟩ := Finset.mem_filter.mp ha
        have hdiv := Nat.dvd_of_mem_divisors had
        have hap := Nat.pos_of_mem_divisors had
        have hap' : (0:ℝ) < a := by exact_mod_cast hap
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hap, (Nat.le_of_dvd hn hdiv).trans hnN⟩,
          hc.of_dvd_left hdiv, (lt_div_iff₀ hZ).mpr ?_⟩
        calc
          (a:ℝ) * Z < (a:ℝ) * ((n/a:ℕ):ℝ) := mul_lt_mul_of_pos_left hz hap'
          _ = n := by exact_mod_cast Nat.mul_div_cancel' hdiv
          _ ≤ (N:ℝ) := by exact_mod_cast hnN
      calc
        H f n = ∑ a ∈ n.divisors, μ (n/a) * f (n/a) * w (n/a) :=
          (Nat.sum_div_divisors n (fun d => μ d * f d * w d)).symm
        _ = ∑ a ∈ S, μ (n/a) * f (n/a) * w (n/a) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro a ha hna
          have hd := Nat.dvd_of_mem_divisors ha
          have hlt : ((n/a:ℕ):ℝ) ≤ Z :=
            le_of_not_gt (fun hh => hna (Finset.mem_filter.mpr ⟨ha, hh⟩))
          have hpos : (0:ℝ) < ((n/a:ℕ):ℝ) := by
            exact_mod_cast Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_mem_divisors ha)
          have ht : 0 ≤ t Z (n/a) :=
            div_nonneg (Real.log_nonneg ((one_le_div hpos).mpr hlt)) hL.le
          rw [show w (n/a) = 0 by exact max_eq_right (neg_nonpos.mpr ht), mul_zero]
        _ = ∑ a ∈ S, T f n a := by
          refine Finset.sum_congr rfl fun a ha => ?_
          obtain ⟨had, hz⟩ := Finset.mem_filter.mp ha
          exact (ite_eq_left ⟨Nat.dvd_of_mem_divisors had, hz⟩).symm
        _ = _ := by
          refine Finset.sum_subset hsub ?_
          intro a ha hnS
          exact ite_eq_right fun hh => hnS (Finset.mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨hh.1, hn.ne'⟩, hh.2⟩)
    have hx' (x : ℕ) (hx : x ∈ X) : 0 < x ∧ x < N ∧ x.Coprime N := by
      obtain ⟨hi, hc, _⟩ := Finset.mem_filter.mp hx
      have hb := Finset.mem_Icc.mp hi
      exact ⟨by omega, by omega, hc⟩
    unfold R br
    congr 1
    calc
      _ = ∑ x ∈ X, ∑ a ∈ Q, ∑ b ∈ Q, T U x a * T C (N-x) b := by
        refine Finset.sum_congr rfl fun x hx => ?_
        obtain ⟨hxp,hxl,hxc⟩ := hx' x hx
        rw [expandH U x hxp hxl.le hxc,
          expandH C (N-x) (by omega) (Nat.sub_le _ _) ((Nat.coprime_self_sub_left hxl.le).mpr hxc),
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun a ha => Finset.mul_sum ..
      _ = ∑ a ∈ Q, ∑ b ∈ Q, ∑ x ∈ X, T U x a * T C (N-x) b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a ha => Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun a ha => ?_
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b hb => ?_
        conv_rhs => rw [Finset.sum_filter, Finset.ite_sum_zero]
        refine Finset.sum_congr rfl fun x hx => ?_
        obtain ⟨_,hxl,hxc⟩ := hx' x hx
        by_cases hl : a ∣ x ∧ Z < ((x/a:ℕ):ℝ)
        · by_cases hr : b ∣ (N-x) ∧ Z < (((N-x)/b:ℕ):ℝ)
          · have hab : a.Coprime b :=
              ((Nat.coprime_sub_self_right hxl.le).mpr hxc).of_dvd hl.1 hr.1
            simp only [T, U, ite_eq_left hl, ite_eq_left hr, ite_eq_left hab,
              ite_eq_left (show a ∣ x ∧ b ∣ N-x ∧ Z < ((x/a:ℕ):ℝ) ∧ Z < (((N-x)/b:ℕ):ℝ) from
                ⟨hl.1,hr.1,hl.2,hr.2⟩)]
            ring
          · simp only [T, ite_eq_right hr, mul_zero, ite_eq_right (show ¬(a ∣ x ∧ b ∣ N-x ∧ Z < ((x/a:ℕ):ℝ) ∧ Z < (((N-x)/b:ℕ):ℝ))
              from fun h => hr ⟨h.2.1,h.2.2.2⟩), ite_self]
        · simp only [T, ite_eq_right hl, zero_mul, ite_eq_right (show ¬(a ∣ x ∧ b ∣ N-x ∧ Z < ((x/a:ℕ):ℝ) ∧ Z < (((N-x)/b:ℕ):ℝ))
            from fun h => hl ⟨h.1,h.2.2.1⟩), ite_self]
  rw [reindex, ← sub_div, abs_div, div_le_iff₀ hM]
  change |(∑ a ∈ Q, ∑ b ∈ Q.filter (fun b => a.Coprime b), G a b) -
    (∑ a ∈ Q, ∑ b ∈ Q.filter (fun b => a.Coprime b ∧ E ≤ ((row a b).card:ℝ)), G a b)| ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _a ∈ Q, ∑ _b ∈ Q, E * 5 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
      conv_lhs =>
        arg 1
        lhs
        rw [Finset.sum_filter]
      conv_lhs =>
        arg 1
        rhs
        rw [Finset.sum_filter]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb' => ?_)
      split_ifs with ha' hmajor hcontra
      · simp [hE.le]
      · rw [sub_zero]
        have hlt : ((row a b).card:ℝ) ≤ E := le_of_not_ge fun he => hmajor ⟨ha',he⟩
        exact (hG a b).trans (mul_le_mul_of_nonneg_right hlt (by norm_num))
      · exact (ha' hcontra.1).elim
      · simp [hE.le]
    _ = (Q.card:ℝ)^2 * (E*5) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ((N:ℝ)/Z)^2 * (E*5) := by gcongr
    _ = 5 * (N:ℝ) / E := by
      have eqZ : Z^2 = (N:ℝ)*E^2 := by
        unfold Z E
        rw [← Real.rpow_mul_natCast hNp.le, ← Real.rpow_mul_natCast hNp.le,
          show ((1:ℝ)/2+ε) * (↑(2:ℕ):ℝ) = 1+ε*(↑(2:ℕ):ℝ) by push_cast; ring,
          Real.rpow_add hNp, Real.rpow_one]
      rw [div_pow, eqZ]
      field_simp
    _ ≤ η * |M| := by
      rw [habsM, ← mul_div_assoc, div_le_div_iff₀ hE (pow_pos hL 2)]
      have hc : 5 * L^2 ≤ η * |σ| * E := by
        have he : η * |B| * E ≤ η * |σ| * E := by gcongr
        linarith
      nlinarith only [mul_le_mul_of_nonneg_right hc hNp.le]
