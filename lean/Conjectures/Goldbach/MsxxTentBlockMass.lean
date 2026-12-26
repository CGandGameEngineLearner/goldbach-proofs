import Mathlib



theorem tentTheta : ∃ X : ℕ, ∀ x ≥ X, (19:ℝ)/100 * x ≤
    ∑ p ∈ (Finset.Icc (65*x/100+1) (85*x/100)).filter Nat.Prime, Real.log p := by
  have ht : Filter.Tendsto (fun m : ℕ => Chebyshev.theta m / (m:ℝ))
      Filter.atTop (nhds 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp
    ((ht.eventually_const_lt (show (999:ℝ)/1000 < 1 by norm_num)).and
      (ht.eventually_lt_const (show (1:ℝ) < 1001/1000 by norm_num)))
  refine ⟨1000+2*K,?_⟩
  intro x hx
  let a := 65*x/100
  let b := 85*x/100
  have hab : a ≤ b := by unfold a b; omega
  have haK : K ≤ a := by unfold a; omega
  have hap : (0:ℝ) < a := by exact_mod_cast (show 0 < a by unfold a; omega)
  have hbp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by unfold b; omega)
  have ha := (div_lt_iff₀ hap).mp (hK a haK).2
  have hb := (lt_div_iff₀ hbp).mp (hK b (haK.trans hab)).1
  change Chebyshev.theta a < (1001:ℝ)/1000 * a at ha
  change (999:ℝ)/1000 * b < Chebyshev.theta b at hb
  have hu : 100*(a:ℝ) ≤ 65*x := by
    exact_mod_cast (show 100*a ≤ 65*x by unfold a; omega)
  have hl : 85*(x:ℝ) ≤ 100*b+100 := by
    exact_mod_cast (show 85*x ≤ 100*b+100 by unfold b; omega)
  have hx' : (1000:ℝ) ≤ x := by exact_mod_cast (show 1000 ≤ x by omega)
  have hsum := Finset.sum_union (f := fun p : ℕ => if p.Prime then Real.log (p:ℝ) else 0)
    (Finset.Ioc_disjoint_Ioc_of_le (a := 0) (b := a) (c := a) (d := b) le_rfl)
  rw [Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hab] at hsum
  have eh : Finset.Icc (a+1) b = Finset.Ioc a b := by
    ext p
    simp only [Finset.mem_Icc,Finset.mem_Ioc]
    omega
  rw [eh, Finset.sum_filter]
  simp only [Chebyshev.theta,Nat.floor_natCast,Finset.sum_filter] at ha hb
  linarith only [ha,hb,hu,hl,hx',hsum]




theorem tentDiag (ht : ∃ X : ℕ, ∀ x ≥ X, (19:ℝ)/100 * x ≤
    ∑ p ∈ (Finset.Icc (65*x/100+1) (85*x/100)).filter Nat.Prime, Real.log p) :
    ∃ X : ℕ, ∀ x ≥ X, let S := (Finset.Icc (65*x/100+1) (85*x/100)).filter Nat.Prime
      ; (x:ℝ)^2/32 ≤ ∑ p ∈ S, ∑ q ∈ S.erase p, Real.log p * Real.log q := by
  obtain ⟨N,hN⟩ := ht
  have hv := (isLittleO_log_rpow_rpow_atTop (1:ℝ) (show (0:ℝ)<1 by norm_num)).bound
    (show 0 < (1:ℝ)/100 by norm_num)
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hv)
  refine ⟨max N M,?_⟩
  intro x hx S
  have hl := hM x (by omega)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.rpow_one,Real.rpow_one,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) x)] at hl
  have hh : (19:ℝ)/100*x ≤ ∑ p ∈ S, Real.log p := hN x (by omega)
  have he : (x:ℝ)^2/32 ≤ (∑ p ∈ S, Real.log p) * (18/100*x) := by
    nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (18:ℝ)/100*x by positivity)]
  apply he.trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg _)
  have hu : Real.log p ≤ 1/100*(x:ℝ) := by
    have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    have hpx : p ≤ x := by omega
    have hpp : 0 < p := by omega
    exact (Real.log_le_log (by exact_mod_cast hpp) (by exact_mod_cast hpx)).trans
      ((le_abs_self _).trans hl)
  linarith only [hh,hu, Finset.add_sum_erase S (fun p : ℕ => Real.log p) hp]



private theorem tentRatio (x p q : ℕ) (hx : 10 ≤ x)
    (hp : p ∈ Finset.Icc (65*x/100+1) (85*x/100))
    (hq : q ∈ Finset.Icc (65*x/100+1) (85*x/100)) :
    4 / (25 * (x:ℝ)) ≤
      (max (0:ℝ) (1 - 6 * |(p:ℝ)/(↑(p+q:ℕ):ℝ) - 1/2|))^2 / (↑(p+q:ℕ):ℝ) := by
  rw [Finset.mem_Icc] at hp hq
  have h1 : (13:ℝ)*(p+q:ℕ) ≤ 30*(p:ℝ) := by
    exact_mod_cast (show 13*(p+q) ≤ 30*p by omega)
  have h2 : 30*(p:ℝ) ≤ (17:ℝ)*(p+q:ℕ) := by
    exact_mod_cast (show 30*p ≤ 17*(p+q) by omega)
  have ht : (↑(p+q:ℕ):ℝ) ≤ 2*x := by exact_mod_cast (show p+q ≤ 2*x by omega)
  have ht0 : 0 < (↑(p+q:ℕ):ℝ) := by exact_mod_cast (show 0 < p+q by omega)
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have lo : (13:ℝ)/30 ≤ (p:ℝ)/(↑(p+q:ℕ):ℝ) := (le_div_iff₀ ht0).2 (by linarith)
  have hi : (p:ℝ)/(↑(p+q:ℕ):ℝ) ≤ 17/30 := (div_le_iff₀ ht0).2 (by linarith)
  have hab : |(p:ℝ)/(↑(p+q:ℕ):ℝ) - 1/2| ≤ 1/15 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hw : (3:ℝ)/5 ≤ max (0:ℝ) (1 - 6 * |(p:ℝ)/(↑(p+q:ℕ):ℝ) - 1/2|) :=
    le_max_of_le_right (by linarith)
  exact (le_trans (show 4/(25*(x:ℝ)) ≤ ((3:ℝ)/5)^2/(↑(p+q:ℕ):ℝ) from
    (div_le_div_iff₀ (by positivity) ht0).2 (by linarith))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hw 2) ht0.le))

theorem tentNum (hm : ∃ X : ℕ, ∀ x ≥ X,
    let S := (Finset.Icc (65*x/100+1) (85*x/100)).filter Nat.Prime
    (x:ℝ)^2/32 ≤ ∑ p ∈ S, ∑ q ∈ S.erase p, Real.log p * Real.log q) :
    ∃ X : ℕ, ∀ x ≥ X, (x:ℝ)/200 ≤ ∑ n ∈ (Finset.Ico x (2*x)).filter Even,
      (∑ j ∈ (Finset.Ico 1 n).filter (fun j => Nat.Coprime j n),
        ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n-j) *
        (max (0:ℝ) (1 - 6 * |(j:ℝ)/n - 1/2|)) ^ 2) / (n:ℝ) := by
  classical
  obtain ⟨X,hX⟩ := hm
  refine ⟨max X 10, ?_⟩
  intro x hx
  have hx10 : 10 ≤ x := by omega
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  let S := (Finset.Icc (65*x/100+1) (85*x/100)).filter Nat.Prime
  let E := (Finset.Ico x (2*x)).filter Even
  let B := fun n : ℕ => (Finset.Ico 1 n).filter (fun j => Nat.Coprime j n)
  let D : Finset (Sigma (fun _ : ℕ => ℕ)) := S.sigma fun p => S.erase p
  let V : Finset (Sigma (fun _ : ℕ => ℕ)) := E.sigma B
  let f : Sigma (fun _ : ℕ => ℕ) → Sigma (fun _ : ℕ => ℕ) := fun z => ⟨z.1+z.2,z.1⟩
  let w (n j : ℕ) := ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n-j) *
    (max (0:ℝ) (1 - 6 * |(j:ℝ)/n - 1/2|)) ^ 2 / (n:ℝ)
  let g : Sigma (fun _ : ℕ => ℕ) → ℝ := fun z => w z.1 z.2
  have hsub : D.image f ⊆ V := by
    intro y hy
    obtain ⟨⟨p,q⟩,hd,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hp,hq⟩ := Finset.mem_sigma.mp hd
    obtain ⟨hneq,hq⟩ := Finset.mem_erase.mp hq
    obtain ⟨hpi,hpp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqi,hqp⟩ := Finset.mem_filter.mp hq
    change p ∈ Finset.Icc _ _ at hpi
    change q ∈ Finset.Icc _ _ at hqi
    rw [Finset.mem_Icc] at hpi hqi
    change p.Prime at hpp
    change q.Prime at hqp
    change q ≠ p at hneq
    refine Finset.mem_sigma.mpr ⟨?_,?_⟩
    · change p+q ∈ E
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),
        (hpp.odd_of_ne_two (by omega)).add_odd (hqp.odd_of_ne_two (by omega))⟩
    · change p ∈ B (p+q)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),
        Nat.coprime_self_add_right.mpr ((Nat.coprime_primes hpp hqp).mpr hneq.symm)⟩
  have hinj : Function.Injective f := by
    rintro ⟨p,q⟩ ⟨a,b⟩ h
    have h1 : p+q = a+b := congrArg Sigma.fst h
    have h2 : p = a := congrArg (fun z : Sigma (fun _ : ℕ => ℕ) => z.2) h
    have h3 : q = b := by omega
    subst a b
    rfl
  let r := 4 / (25 * (x:ℝ))
  have hle : (x:ℝ)^2 / 32 ≤ ∑ z ∈ D, Real.log z.1 * Real.log z.2 := by
    rw [show D = S.sigma (fun p => S.erase p) from rfl, Finset.sum_sigma]
    exact hX x (by omega)
  calc
    (x:ℝ)/200 = ((x:ℝ)^2/32)*r := by unfold r; field_simp; ring
    _ ≤ (∑ z ∈ D, Real.log z.1 * Real.log z.2) * r :=
      mul_le_mul_of_nonneg_right hle (by unfold r; positivity)
    _ ≤ ∑ z ∈ D.image f, g z := by
      rw [Finset.sum_image hinj.injOn, Finset.sum_mul]
      refine Finset.sum_le_sum ?_
      rintro ⟨p,q⟩ hd
      obtain ⟨hp,hq⟩ := Finset.mem_sigma.mp hd
      obtain ⟨hpi,hpp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqi,hqp⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)
      change Real.log p * Real.log q * r ≤ w (p+q) p
      unfold w
      rw [Nat.add_sub_cancel_left,ArithmeticFunction.vonMangoldt_apply_prime hpp,
        ArithmeticFunction.vonMangoldt_apply_prime hqp, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (tentRatio x p q hx10 hpi hqi)
        (mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
    _ ≤ ∑ z ∈ V, g z := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro z _ _
      exact div_nonneg (mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        ArithmeticFunction.vonMangoldt_nonneg) (sq_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by
      unfold V
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl ?_
      intro n hn
      rw [Finset.sum_div]



open Finset in
private theorem tentDenProd (m : ℕ) (hm : 3 ≤ m) :
    (∏ q ∈ Ico 3 m, (1 + 1 / ((q:ℝ)-2) / (q:ℝ))) =
      2 * ((m:ℝ)-2) / ((m:ℝ)-1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [prod_Ico_succ_top hm, ih]
    have h3 : (3:ℝ) ≤ m := by exact_mod_cast hm
    have h0 : (0:ℝ) < m := by linarith
    have h1 : 0 < (m:ℝ)-1 := by linarith
    have h2 : 0 < (m:ℝ)-2 := by linarith
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring

open Finset in
private theorem tentDenCount (x d : ℕ) (hx : 2 ≤ x) (hd : 0 < d) :
    ((((Ico x (2*x)).filter Even).filter (fun n => d ∣ n)).card:ℝ) ≤
      2 * (x:ℝ) / (d:ℝ) := by
  have hcard : (((Ico x (2*x)).filter Even).filter (fun n => d ∣ n)).card ≤
      (Icc 1 (2*x/d)).card := by
    apply card_le_card_of_injOn (fun n => n/d)
    · intro n hn
      obtain ⟨h,hdn⟩ := mem_filter.mp hn
      have h' := mem_Ico.mp (mem_filter.mp h).1
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (lt_of_lt_of_le (by decide : 0 < 2) (hx.trans h'.1)) hdn) hd,
        Nat.div_le_div_right h'.2.le⟩
    · intro m hm n hn he
      have h := congrArg (fun t : ℕ => t*d) he
      exact (Nat.div_mul_cancel (mem_filter.mp hm).2).symm.trans
        (h.trans (Nat.div_mul_cancel (mem_filter.mp hn).2))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  apply (le_div_iff₀ (by positivity : (0:ℝ) < d)).mpr
  exact_mod_cast (Nat.mul_le_mul_right d hcard).trans (Nat.div_mul_le_self _ _)

open Finset in
theorem tentDen : ∃ X : ℕ, ∀ x ≥ X, (∑ n ∈ (Finset.Ico x (2*x)).filter Even,
    ∏ q ∈ n.primeFactors.filter (fun q => 2 < q), ((q:ℝ)-1) / ((q:ℝ)-2)) ≤
    5 * (x:ℝ) := by
  classical
  refine ⟨2, ?_⟩
  intro x hx
  let D := (Ico x (2*x)).filter Even
  let U := Ico 3 (2*x)
  let w (q : ℕ) := 1 / ((q:ℝ)-2)
  let d (s : Finset ℕ) := ∏ q ∈ s, q
  let v (s : Finset ℕ) := ∏ q ∈ s, w q
  have vpos (s : Finset ℕ) (hs : s ∈ U.powerset) : 0 < v s := by
    apply prod_pos
    intro q hq
    have hq' : 3 ≤ q := (mem_Ico.mp (mem_powerset.mp hs hq)).1
    have hp : (2:ℝ) < q := by exact_mod_cast (show 2 < q by omega)
    exact one_div_pos.mpr (sub_pos.mpr hp)
  have point (n : ℕ) (hn : n ∈ D) :
      (∏ q ∈ n.primeFactors.filter (fun q => 2 < q), ((q:ℝ)-1) / ((q:ℝ)-2)) ≤
        ∑ s ∈ U.powerset, if d s ∣ n then v s else 0 := by
    let T := n.primeFactors.filter (fun q => 2 < q)
    have hT : T ⊆ U := by
      intro q hq
      obtain ⟨hq,hlt⟩ := mem_filter.mp hq
      exact mem_Ico.mpr ⟨hlt, (Nat.le_of_mem_primeFactors hq).trans_lt
        (mem_Ico.mp (mem_filter.mp hn).1).2⟩
    have hs : T.powerset ⊆ U.powerset.filter (fun s => d s ∣ n) := by
      intro s hs
      have hst := mem_powerset.mp hs
      have hsub : s ⊆ n.primeFactors := hst.trans (filter_subset _ _)
      exact mem_filter.mpr ⟨mem_powerset.mpr (hst.trans hT),
        (prod_dvd_prod_of_subset _ _ (fun q => q) hsub).trans (Nat.prod_primeFactors_dvd n)⟩
    calc
      _ = ∏ q ∈ T, (1 + w q) := by
        apply prod_congr rfl
        intro q hq
        have hq' : (2:ℝ) < q := by
          exact_mod_cast (show 2 < q from (mem_filter.mp hq).2)
        have h2 : 0 < (q:ℝ)-2 := sub_pos.mpr hq'
        dsimp [w]
        field_simp
        ring
      _ = ∑ s ∈ T.powerset, v s := prod_one_add T
      _ ≤ ∑ s ∈ U.powerset.filter (fun s => d s ∣ n), v s :=
        sum_le_sum_of_subset_of_nonneg hs (fun s hs _ => (vpos s (mem_filter.mp hs).1).le)
      _ = _ := sum_filter _ _
  have upper (s : Finset ℕ) (hs : s ∈ U.powerset) :
      (∑ n ∈ D, if d s ∣ n then v s else 0) ≤
        2 * (x:ℝ) * ∏ q ∈ s, w q / (q:ℝ) := by
    have hd : 0 < d s := by
      apply prod_pos
      intro q hq
      have hq' : 3 ≤ q := (mem_Ico.mp (mem_powerset.mp hs hq)).1
      omega
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    calc
      _ ≤ 2 * (x:ℝ) / (d s:ℝ) * v s :=
        mul_le_mul_of_nonneg_right (tentDenCount x (d s) hx hd) (vpos s hs).le
      _ = _ := by
        rw [prod_div_distrib]
        dsimp [v, d]
        rw [Nat.cast_prod]
        ring
  have hp : (∏ q ∈ U, (1 + w q / (q:ℝ))) ≤ 2 := by
    have h3 : 3 ≤ 2*x := by omega
    have hr : (3:ℝ) ≤ ((2*x:ℕ):ℝ) := by exact_mod_cast h3
    rw [show (∏ q ∈ U, (1 + w q / (q:ℝ))) = _ from tentDenProd (2*x) h3]
    apply (div_le_iff₀ (by linarith : 0 < ((2*x:ℕ):ℝ)-1)).mpr
    linarith
  calc
    _ ≤ ∑ n ∈ D, ∑ s ∈ U.powerset, if d s ∣ n then v s else 0 := sum_le_sum point
    _ = ∑ s ∈ U.powerset, ∑ n ∈ D, if d s ∣ n then v s else 0 := sum_comm
    _ ≤ ∑ s ∈ U.powerset, 2 * (x:ℝ) * ∏ q ∈ s, w q / (q:ℝ) := sum_le_sum upper
    _ = 2 * (x:ℝ) * ∏ q ∈ U, (1 + w q / (q:ℝ)) := by
      rw [← mul_sum, prod_one_add]
    _ ≤ 2 * (x:ℝ) * 2 := by gcongr
    _ ≤ 5 * (x:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) x]


theorem Conjectures.Goldbach.MsxxTentBlockMass : (by
  classical
  let W (u : ℝ) := max 0 (1 - 6 * |u - 1/2|)
  let L : ℕ → ℝ := ArithmeticFunction.vonMangoldt
  let A (n : ℕ) := (∑ j ∈ (Finset.Ico 1 n).filter (fun j => Nat.Coprime j n),
    L j * L (n-j) * W ((j:ℝ) / n) ^ 2) / (n:ℝ)
  let P (n : ℕ) := ∏ q ∈ n.primeFactors.filter (fun q => 2 < q), ((q:ℝ)-1) / ((q:ℝ)-2)
  let D (x : ℕ) := (Finset.Ico x (2*x)).filter Even
  let c (x : ℕ) := (∑ n ∈ D x, A n) / (∑ n ∈ D x, P n)
  exact ∃ x₀ : ℕ, ∀ x ≥ x₀, 1/1000 ≤ c x) := by
  classical
  intro W L A P D c
  obtain ⟨N,hN⟩ := tentNum (tentDiag tentTheta)
  obtain ⟨M,hM⟩ := tentDen
  refine ⟨N+M+2, ?_⟩
  intro x hx
  have ha : (x:ℝ)/200 ≤ ∑ n ∈ D x, A n := hN x (by omega)
  have hp : (∑ n ∈ D x, P n) ≤ 5 * (x:ℝ) := hM x (by omega)
  have hpos : 0 < ∑ n ∈ D x, P n := by
    apply Finset.sum_pos
    · intro n _
      apply Finset.prod_pos
      intro q hq
      have ht : (2:ℝ) < q := by exact_mod_cast (Finset.mem_filter.mp hq).2
      exact div_pos (by linarith) (by linarith)
    · by_contra he
      rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at ha
      linarith [show (2:ℝ) ≤ x by exact_mod_cast (show 2 ≤ x by omega)]
  exact (le_div_iff₀ hpos).mpr (by linarith only [ha,hp])
