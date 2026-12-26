import Conjectures.Collatz.CensusSparseCutoff

private noncomputable def low135 (t : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ b : ℕ, SparseProof.VV t b ∧ SparseProof.RR t b = n}

private noncomputable def m135 (t : ℕ) : ℝ :=
  Real.log (1 + (low135 t : ℝ)) / ((t:ℝ)^2 * Real.log 3)

private theorem pos135 (t : ℕ) : 0 ≤ m135 t :=
  div_nonneg (Real.log_nonneg (by simp)) (by positivity)

private theorem bounded135 (c : ℝ) (hc : 0 < c)
    (hbound : ∃ B : ℕ, ∀ x p : ℕ, 1 ≤ x → 0 < p → Esythium.ScaleProfilePrimitives.U p x = x → x ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      (∑ t ∈ Finset.Icc 2 X, m135 t) ≤ (c + ε) * (X : ℝ) := by
  obtain ⟨B,hB⟩ := hbound
  let K := 4 * B + 2
  have hzero (t : ℕ) (ht : K ≤ t) : m135 t = 0 := by
    have ht' : 2 ≤ t := by unfold K at ht; omega
    obtain ⟨b,hb⟩ := SparseProof.exists_VV t ht'
    have high : 4 * B < 3^t :=
      lt_of_lt_of_le (by unfold K at ht; omega : 4 * B < t) (SparseProof.le_three_pow t)
    have zero : low135 t = 0 := Nat.eq_zero_of_le_zero
      (Nat.sInf_le (show 0 ∈ {n : ℕ | ∃ b, SparseProof.VV t b ∧ SparseProof.RR t b = n} from
        ⟨b,hb,SparseProof.RR_zero_of_bound B t b hB ht' hb high⟩))
    simp [m135,zero]
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_ge ((∑ t ∈ Finset.Icc 2 K, m135 t)/(c+ε))
  refine ⟨max K N,fun X hx => ?_⟩
  have hsub : Finset.Icc 2 K ⊆ Finset.Icc 2 X := Finset.Icc_subset_Icc_right (by omega)
  have heq := Finset.sum_subset hsub (f := m135) (by
    intro t ht ht'
    rw [Finset.mem_Icc] at ht ht'
    exact hzero t (by omega))
  rw [← heq,mul_comm,← div_le_iff₀ (by positivity : 0 < c + ε)]
  exact hN.trans (by exact_mod_cast (by omega : N ≤ X))

private theorem pick135 (t : ℕ) (ht : 2 ≤ t) :
    ∃ b, SparseProof.VV t b ∧ Real.log (SparseProof.FF t b : ℝ) ≤
      ((1 + m135 t) * (t:ℝ) + 2) * (t:ℝ) * Real.log 3 := by
  have ne : {n : ℕ | ∃ b : ℕ, SparseProof.VV t b ∧ SparseProof.RR t b = n}.Nonempty := by
    obtain ⟨b,hb⟩ := SparseProof.exists_VV t ht
    exact ⟨_,b,hb,rfl⟩
  obtain ⟨b,hb,eq⟩ : ∃ b, SparseProof.VV t b ∧ SparseProof.RR t b = low135 t := Nat.sInf_mem ne
  refine ⟨b,hb,?_⟩
  have ht' : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have e : Real.log (1 + (SparseProof.RR t b : ℝ)) = m135 t * (t:ℝ)^2 * Real.log 3 := by
    rw [eq,mul_assoc]
    exact (div_mul_cancel₀ _ (by positivity : (t:ℝ)^2 * Real.log 3 ≠ 0)).symm
  have h := SparseProof.log_FF_le t b (m135 t - 1/19) ht (by rw [e]; exact le_of_eq (by ring))
  exact h.trans_eq (by ring)

private theorem rows135
    (havg : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ u : ℕ, N ≤ u →
      ∃ t : ℕ, u ≤ t ∧ t ≤ 2*u ∧ (1 + m135 t) * t ≤ ((40:ℝ)/19 + η) * u)
    (η : ℝ) (hp : 0 < η) (hh : η ≤ 1/2) :
    ∃ N : ℕ, ∀ u : ℕ, N ≤ u → ∃ t b : ℕ, u ≤ t ∧ t ≤ 2*u ∧ SparseProof.VV t b ∧
      Real.log (SparseProof.FF t b : ℝ) ≤ 4 * (t:ℝ)^2 * Real.log 3 ∧
      Real.log (SparseProof.FF t b : ℝ) ≤ (((40:ℝ)/19 + η) * u + 2) * t * Real.log 3 := by
  obtain ⟨N,hn⟩ := havg η hp
  refine ⟨max N 2, fun u hu => ?_⟩
  obtain ⟨t,hu',ht,hm⟩ := hn u (by omega)
  obtain ⟨b,hb,hb'⟩ := pick135 t (by omega)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have ht0 : (2 : ℝ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
  have hb2 := hb'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add_left hm 2) (Nat.cast_nonneg t)) h3.le)
  refine ⟨t,b,hu',ht,hb,?_,hb2⟩
  have hlt : ((40:ℝ)/19 + η) * u + 2 ≤ 4 * (t:ℝ) := by
    have e : (u:ℝ) ≤ t := by exact_mod_cast hu'
    nlinarith only [e,ht0,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg u)]
  exact hb2.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlt
    (Nat.cast_nonneg t)) h3.le).trans_eq (by ring))

private theorem harmonic135 (m : ℕ → ℝ) (hn : ∀ t, 0 ≤ m t) :
    let a : ℝ := 40 / 19
    let c : ℝ := a / Real.exp (1 - 1 / a) - 1
    0 < c ∧ ((∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      (∑ t ∈ Finset.Icc 2 X, m t) ≤ (c + ε) * (X : ℝ)) →
      ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ u : ℕ, N ≤ u →
        ∃ t : ℕ, u ≤ t ∧ t ≤ 2*u ∧ (1 + m t) * t ≤ (a + η) * u) := by
  intro a c
  let E := Real.exp (1 - 1/a)
  have ha : a = 40/19 := rfl
  have hL : 1 - 1/a = 21/40 := by rw [ha];norm_num
  have he : 1 < E := Real.one_lt_exp_iff.mpr (by rw [hL];norm_num)
  have he' : E < 2 := by
    calc
      E < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr (by linarith only [hL,Real.log_two_gt_d9])
      _ = 2 := Real.exp_log (by norm_num)
  have he0 : 0 < E := zero_lt_one.trans he
  have hc : 0 < c := sub_pos.mpr ((one_lt_div he0).mpr (he'.trans (by rw [ha];norm_num)))
  refine ⟨hc,?_⟩
  intro avg η hη
  obtain ⟨N,hN⟩ := avg (η/8) (by positivity)
  obtain ⟨n,hlarge⟩ := exists_nat_gt (4/η)
  refine ⟨max (max N n) 2,?_⟩
  intro u hu
  have hu2 : 2 ≤ u := by omega
  have hu0 : (0:ℝ) < u := Nat.cast_pos.mpr (by omega)
  have huη : 4 < (u:ℝ) * η :=
    (div_lt_iff₀ hη).mp (hlarge.trans_le (Nat.cast_le.mpr (show n ≤ u by omega)))
  let X := ⌊E * (u:ℝ)⌋₊
  have hx : u ≤ X := Nat.le_floor (le_mul_of_one_le_left hu0.le he.le)
  have hx' : (X:ℝ) ≤ E * u := Nat.floor_le (by positivity)
  have hx2 : X ≤ 2*u := by
    have y := hx'.trans (mul_le_mul_of_nonneg_right he'.le hu0.le)
    exact_mod_cast y
  have hx3 : E * u < (X:ℝ)+1 := Nat.lt_floor_add_one _
  have hlog : 21/40 < Real.log ((X:ℝ)+1) - Real.log (u:ℝ) := by
    rw [← Real.log_div (by positivity) hu0.ne',← hL,← Real.log_exp (1-1/a)]
    exact Real.log_lt_log he0 ((lt_div_iff₀ hu0).mpr hx3)
  have ha0 : 0 < a := by rw [ha];norm_num
  let B := (a+η) * u
  have hb : 0 < B := by unfold B;positivity
  by_contra! bad
  have step (t : ℕ) (ht : t ∈ Finset.Icc u X) :
      B * (Real.log ((t+1:ℕ):ℝ) - Real.log (t:ℝ)) ≤ 1 + m t := by
    obtain ⟨ht0,ht1⟩ := Finset.mem_Icc.mp ht
    have ht' : (0:ℝ) < t := Nat.cast_pos.mpr (by omega)
    have hbad : B < (1 + m t) * t := bad t ht0 (ht1.trans hx2)
    have harg : 0 < ((t:ℝ)+1)/t := by positivity
    rw [Nat.cast_add,Nat.cast_one,← Real.log_div (by positivity) ht'.ne']
    calc
      _ ≤ B * (((t:ℝ)+1)/t-1) := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos harg) hb.le
      _ = B/t := by field_simp;ring
      _ ≤ _ := (div_le_iff₀ ht').mpr hbad.le
  have agg := Finset.sum_le_sum step
  rw [← Finset.mul_sum,Finset.sum_Icc_sub hx (fun t => Real.log (t:ℝ)),
      Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,
      Nat.cast_sub (by omega : u ≤ X+1),Nat.cast_add,Nat.cast_one] at agg
  have hm : ∑ t ∈ Finset.Icc u X, m t ≤ (c+η/8)*X := by
    refine le_trans ?_ (hN X (by omega))
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun t ht => Finset.mem_Icc.mpr ⟨hu2.trans (Finset.mem_Icc.mp ht).1,
        (Finset.mem_Icc.mp ht).2⟩) (fun t _ _ => hn t)
  have hsum := (mul_lt_mul_of_pos_left hlog hb).trans_le agg
  have hcomp : (1+c)*(X:ℝ) ≤ a*u := by
    calc
      _ ≤ (1+c)*(E*u) := mul_le_mul_of_nonneg_left hx' (by positivity)
      _ = a*u := by
        change (1+(a/E-1))*(E*u) = a*u
        rw [add_sub_cancel, ← mul_assoc,div_mul_cancel₀ _ he0.ne']
  have hsmall := mul_le_mul_of_nonneg_left
    (hx'.trans (mul_le_mul_of_nonneg_right he'.le hu0.le)) hη.le
  dsimp only [B] at hsum
  rw [ha] at hsum hcomp
  linarith only [hsum,hm,hcomp,hsmall,huη]

/-
The use of a later row to control the profile follows SparseProof.reverse_direction in
Conjectures.Collatz.CensusSparseCutoff, by william-mmst, Apache-2.0,
commit ca36c526a995c280fb00860222c59a29be90d28c.
Modified here to bound the profile directly by a quadratic and absorb the logarithmic
loss using Real.isLittleO_log_id_atTop.
-/
open SparseProof Esythium.ScaleProfileResearch Esythium.ScaleProfilePrimitives Filter in
private theorem row135
    (hlater : ∃ N : ℕ, ∀ u : ℕ, N ≤ u →
      ∃ s b : ℕ, u ≤ s ∧ s ≤ 2*u ∧ SparseProof.VV s b ∧
        Real.log (SparseProof.FF s b : ℝ) ≤ 4 * (s:ℝ)^2 * Real.log 3)
    (η : ℝ) (he : 0 < η) :
    ∃ N : ℕ, ∀ t b : ℕ, N ≤ t → SparseProof.VV t b →
      Real.log (SparseProof.FF t b : ℝ) ≤ 4 * (t:ℝ)^2 * Real.log 3 →
      ((Esythium.ScaleProfileResearch.D (SparseProof.JJ t) : ℝ) * t * Real.log 3) ≤
        Real.log (SparseProof.FF t b : ℝ) + η * (t:ℝ)^2 * Real.log 3 := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have hδ : 0 < η * Real.log 3 / (3 * (4 + η)) := by positivity
  have hsmall := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.isLittleO_log_id_atTop.def hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  obtain ⟨M, hM⟩ := hlater
  refine ⟨max 1200 (max M N), ?_⟩
  intro t b ht hv hupper
  have ht₀ : 1200 ≤ t := by omega
  have hd : D (JJ t) ≤ 2 * JJ t := (Conjectures.Collatz.ScaleEnvelope (JJ t)).2.2
  by_cases hz : D (JJ t) = 0
  · have hF : 0 < FF t b := by unfold FF; positivity
    have hQ : 0 ≤ Real.log (FF t b : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ FF t b by omega))
    rw [hz, Nat.cast_zero, zero_mul, zero_mul]
    exact add_nonneg hQ (by positivity)
  have hdpos := Nat.pos_of_ne_zero hz
  have hrow (s y : ℕ) (hs : t ≤ s) (hy : VV s y) (hsize : 12 * D (JJ t) ≤ 3^s) :
      (3^s)^D (JJ t) ≤ FF s y * (4 * D (JJ t))^D (JJ t) := by
    have hm : A (3^s) (JJ t) ≤ A (3^s) (JJ s) :=
      CensusTwoRowsProof.A_mono (Nat.pow_le_pow_right (by decide : 0 < 9) hs)
    have hA : A (3^s) (JJ s) ≤ FF s y :=
      CensusTwoRowsProof.A_le_F s y (by omega) hy
    exact le_trans (CensusTwoRowsProof.lower_profile (3^s) (JJ t) hdpos hsize)
      (Nat.mul_le_mul_right _ (hm.trans hA))
  obtain ⟨s, y, hs, hs', hy, hQ⟩ := hM (2*t+3) (by omega)
  have hsize : 12 * D (JJ t) ≤ 3^s := by
    have h27 : 27 * JJ t = 3 ^ (2*t+3) := by
      rw [pow_add, pow_mul]
      unfold JJ
      norm_num
      ring
    have := Nat.pow_le_pow_right (by decide : 0 < 3) hs
    omega
  have hpow : 3 ^ D (JJ t) ≤ FF s y := by
    have hp : 0 < (4 * D (JJ t)) ^ D (JJ t) := by positivity
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [← mul_pow, show 3 * (4 * D (JJ t)) = 12 * D (JJ t) by ring]
    exact (Nat.pow_le_pow_left hsize _).trans (hrow s y (by omega) hy hsize)
  have hquad : D (JJ t) ≤ 4 * s^2 := by
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (3 : ℝ)^D (JJ t))
      (by exact_mod_cast hpow : (3 : ℝ)^D (JJ t) ≤ (FF s y : ℝ))
    rw [Real.log_pow] at hlog
    have := le_of_mul_le_mul_right (hlog.trans hQ) h3
    exact_mod_cast this
  have hcap : 12 * D (JJ t) ≤ t^3 := by
    have hs5 : s^2 ≤ (5*t)^2 := Nat.pow_le_pow_left (by omega) _
    calc
      12 * D (JJ t) ≤ 12 * (4 * (5*t)^2) := Nat.mul_le_mul_left _ (hquad.trans (Nat.mul_le_mul_left _ hs5))
      _ = 1200 * t^2 := by ring
      _ ≤ t * t^2 := Nat.mul_le_mul_right _ ht₀
      _ = t^3 := by ring
  have hlow := log_lower_of_rows t b (D (JJ t))
    (hrow t b le_rfl hv (hcap.trans (cube_le_three_pow t (by omega))))
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hlow
  have hlt : Real.log (4 * (D (JJ t) : ℝ)) ≤ 3 * Real.log (t : ℝ) := by
    have h4 : 4 * D (JJ t) ≤ t^3 := by omega
    have hL := Real.log_le_log (by positivity : (0 : ℝ) < 4 * (D (JJ t) : ℝ))
      (by exact_mod_cast h4 : 4 * (D (JJ t) : ℝ) ≤ (t : ℝ)^3)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hL
  have hε : (4 + η) * Real.log (4 * (D (JJ t) : ℝ)) ≤ η * (t : ℝ) * Real.log 3 := by
    have hsm := hN t (by omega)
    simp only [Real.norm_eq_abs, id_eq, Nat.abs_cast] at hsm
    have hsm' := (le_abs_self _).trans hsm
    rw [div_mul_eq_mul_div] at hsm'
    have hsm'' := (le_div_iff₀ (by positivity : (0:ℝ) < 3 * (4 + η))).mp hsm'
    linarith only [hsm'', mul_le_mul_of_nonneg_left hlt (by positivity : (0 : ℝ) ≤ 4 + η)]
  linarith only [mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 4 + η),
    mul_le_mul_of_nonneg_left hupper he.le, mul_le_mul_of_nonneg_left hε
      (by positivity : 0 ≤ (D (JJ t) : ℝ))]

-- Based on the scale cutoff argument in Conjectures.Collatz.CensusSparseCutoff
-- by william-mmst, ca36c526a995c280fb00860222c59a29be90d28c (Apache-2.0).
-- Here the bound on D is supplied directly at the next power of 9.
open Esythium.ScaleProfilePrimitives Esythium.ScaleProfileResearch SparseProof in
private theorem profile135 (j : ℕ) (hj : 0 < j) :
    QQ j ≤ Real.log 2 + (D j : ℝ) * (Real.log 4 + Real.log j) := by
  have ha : A j j ≤ (4*j)^(D j) := by
    have hp := Conjectures.Collatz.ScaleProfile j j
    by_cases h : D j = 0
    · rw [show A j j = 0 from hp.1 h]
      exact Nat.zero_le _
    have hd := Nat.pos_of_ne_zero h
    exact (Nat.le_mul_of_pos_right _ (pow_pos hd (D j))).trans
      (hp.2.1 hd (env j).2.2)
  have ho : 1 ≤ (4*j)^(D j) := Nat.one_le_of_lt (by positivity)
  have h : (1:ℝ) + A j j ≤ 2 * (4 * (j:ℝ))^(D j) := by
    exact_mod_cast (show 1 + A j j ≤ 2 * (4*j)^(D j) by omega)
  unfold QQ
  apply (Real.log_le_log (by positivity) h).trans_eq
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) (by positivity)]

private theorem absorb135 (r a b c e x : ℝ) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 < e) (hx : 1 ≤ x)
    (hk : (r + c * (a + b + a*b)) / e ≤ x) :
    r + c * (x+a) * (b+x) ≤ (c+e)*x^2 := by
  have h0 : 0 ≤ x := le_trans zero_le_one hx
  have h1 : r + c * (a*b) ≤ (r + c * (a*b)) * x :=
    le_mul_of_one_le_right (by positivity) hx
  have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hk) h0
  linarith only [h1, h2]

open Esythium.ScaleProfileResearch SparseProof in
private theorem cutoff135
    (hD : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ u : ℕ, N ≤ u →
      (Esythium.ScaleProfileResearch.D (SparseProof.JJ u) : ℝ) ≤ ((40:ℝ)/19 + ε) * u) :
    ∃ B : ℕ, ∀ x p : ℕ, 1 ≤ x → 0 < p → Esythium.ScaleProfilePrimitives.U p x = x → x ≤ B := by
  apply Conjectures.Collatz.ScaleCutoff.mpr
  intro ε hε
  obtain ⟨N, hn⟩ := hD ε hε
  let c : ℝ := 20/19 + ε/2
  let a := 2 * Real.log 3
  let b := Real.log 4
  let r := Real.log 3 * Real.log 2
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have ht : Filter.Tendsto (fun j : ℕ => Real.log (j : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hm⟩ := Filter.eventually_atTop.mp (ht.eventually
    (Filter.eventually_ge_atTop (max 1 ((r + c*(a+b+a*b))/(ε/2)))))
  refine ⟨max M (9^N), ?_⟩
  intro j hj
  change Real.log 3 * QQ j ≤ (20/19+ε) * (Real.log j)^2
  obtain ⟨hjM,hjN⟩ := max_le_iff.mp hj
  obtain ⟨hx,hk⟩ := max_le_iff.mp (hm j hjM)
  have hjp : 0 < j := lt_of_lt_of_le (by positivity) hjN
  let u := Nat.log 9 j + 1
  have hNu : N ≤ u := (Nat.le_log_of_pow_le (by decide : 1 < 9) hjN).trans
    (Nat.le_succ _)
  have hjU : j ≤ JJ u := (Nat.lt_pow_succ_log_self (by decide : 1 < 9) j).le
  have hDj : (D j : ℝ) ≤ (40/19+ε) * u :=
    (Nat.cast_le.mpr (D_mono hjU)).trans (hn u hNu)
  have hu : 2 * Real.log 3 * u ≤ Real.log j + a := by
    have hp : (9:ℝ)^(Nat.log 9 j) ≤ j := by
      exact_mod_cast Nat.pow_log_le_self 9 hjp.ne'
    have hlog := Real.log_le_log (by positivity) hp
    rw [Real.log_pow, show (9:ℝ) = 3^2 by norm_num, Real.log_pow] at hlog
    norm_num at hlog
    dsimp [a, u]
    push_cast
    linarith only [hlog]
  have hD' : Real.log 3 * D j ≤ c * (Real.log j + a) := by
    refine (mul_le_mul_of_nonneg_left hDj h3.le).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hu hc)
    unfold c
    ring
  have hm' := mul_le_mul_of_nonneg_right hD' (add_nonneg hb (zero_le_one.trans hx))
  calc
    _ ≤ r + c * (Real.log j+a) * (b+Real.log j) := by
      have hq := mul_le_mul_of_nonneg_left (profile135 j hjp) h3.le
      unfold b r at *
      linarith only [hm', hq]
    _ ≤ _ := by
      rw [show (20:ℝ)/19+ε = c + ε/2 by unfold c; ring]
      exact absorb135 _ _ _ _ _ _ hr ha hb hc (by positivity) hx hk

theorem Conjectures.Collatz.CensusMeanCutoff : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let C : ℕ → ℕ → ℕ → ℕ → ℕ := fun n h b r => ((I n).filter (fun x => x % (2 ^ h) = b ∧ Y r (Tn n x) = true)).card; let J : ℕ → ℕ := fun t => 9 ^ t; let h : ℕ → ℕ := fun t => J t - 3 ^ (t + 1); let V : ℕ → ℕ → Prop := fun t b => b < 2 ^ (h t) ∧ b % 2 = 1 ∧ K (h t) b = t; let R : ℕ → ℕ → ℕ := fun t b => C (J t) (h t) b (J t); let m : ℕ → ℝ := fun t => Real.log (1 + ((sInf {n : ℕ | ∃ b : ℕ, V t b ∧ R t b = n} : ℕ) : ℝ)) / ((t : ℝ) ^ 2 * Real.log 3); let a : ℝ := 40 / 19; let c : ℝ := a / Real.exp (1 - 1 / a) - 1; ((∃ B : ℕ, ∀ x p : ℕ, 1 ≤ x → 0 < p → Tn p x = x → x ≤ B) ↔ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X → (∑ t ∈ Finset.Icc 2 X, m t) ≤ (c + ε) * (X : ℝ))))) := by
  classical
  intro T Tn I W K P Y C J h V R m a c
  obtain ⟨hc,havg⟩ := harmonic135 m135 pos135
  constructor
  · exact bounded135 c hc
  intro hmean
  have hsel := havg hmean
  obtain ⟨M,hM⟩ := rows135 hsel (1/2) (by norm_num) le_rfl
  have hlater : ∃ N : ℕ, ∀ u : ℕ, N ≤ u → ∃ s b : ℕ, u ≤ s ∧ s ≤ 2*u ∧
      SparseProof.VV s b ∧ Real.log (SparseProof.FF s b : ℝ) ≤ 4 * (s:ℝ)^2 * Real.log 3 := by
    refine ⟨M,fun u hu => ?_⟩
    obtain ⟨s,b,h1,h2,h3,h4,_⟩ := hM u hu
    exact ⟨s,b,h1,h2,h3,h4⟩
  apply cutoff135
  intro ε he
  let η := min (1/2 : ℝ) (ε/8)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨N,hN⟩ := rows135 hsel η hη (min_le_left _ _)
  obtain ⟨B,hB⟩ := row135 hlater η hη
  obtain ⟨Z,hZ⟩ := exists_nat_ge (4 / ε)
  refine ⟨max (max N B) (max Z 2),fun u hu => ?_⟩
  obtain ⟨t,b,ht,ht',hv,hF,hF'⟩ := hN u (by omega)
  have hr := hB t b (by omega) hv hF
  have hmono : (Esythium.ScaleProfileResearch.D (SparseProof.JJ u) : ℝ) ≤
      (Esythium.ScaleProfileResearch.D (SparseProof.JJ t) : ℝ) := by
    exact_mod_cast SparseProof.D_mono (Nat.pow_le_pow_right (by decide : 0 < 9) ht)
  have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have he1 : 4 ≤ (u:ℝ) * ε :=
    (div_le_iff₀ he).mp (hZ.trans (by exact_mod_cast (by omega : Z ≤ u)))
  have ht2 : (t:ℝ) ≤ 2 * (u:ℝ) := by exact_mod_cast ht'
  have hη2 : η ≤ ε / 8 := min_le_right _ _
  have hbudget : ((40:ℝ)/19 + η) * u + 2 + η * t ≤ ((40:ℝ)/19 + ε) * u := by
    linarith only [he1,mul_le_mul_of_nonneg_left ht2 hη.le,
      mul_le_mul_of_nonneg_right hη2 (Nat.cast_nonneg u)]
  apply hmono.trans
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < t * Real.log 3)
  have hb := mul_le_mul_of_nonneg_right hbudget (by positivity : (0:ℝ) ≤ t * Real.log 3)
  linarith only [hr,hF',hb]
