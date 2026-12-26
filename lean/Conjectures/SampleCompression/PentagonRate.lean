import Mathlib
import Conjectures.SampleCompression.PentagonRate.Cert

namespace PentagonRateProof

open Filter Topology

private noncomputable def qR (k : Fin 6) (t : Fin 243) (h : Fin 32) : ℝ :=
  (qInt k t h : ℝ) / 100000000

private noncomputable def qMix (lam : Fin 6 → ℝ) (t : Fin 243) (h : Fin 32) : ℝ :=
  ∑ k : Fin 6, lam k * qR k t h

private def Delta6 : Set (Fin 6 → ℝ) :=
  {lam | (∀ k, 0 ≤ lam k) ∧ (∑ k : Fin 6, lam k) = 1}

private noncomputable def pCov (lam : Fin 6 → ℝ) (t s : Fin 243) : ℝ :=
  ∑ h : Fin 32, if sCompat s h then qMix lam t h else 0

private noncomputable def freezeVal {α : Sort*} (x : α) : α :=
  Classical.choose (⟨x, rfl⟩ : ∃ y : α, y = x)

private lemma freezeVal_eq {α : Sort*} (x : α) : freezeVal x = x :=
  Classical.choose_spec (⟨x, rfl⟩ : ∃ y : α, y = x)

private noncomputable def freezeVal3 {α β γ δ : Sort*} (f : α → β → γ → δ) : α → β → γ → δ :=
  Classical.choose (⟨f, rfl⟩ : ∃ g, g = f)

private lemma freezeVal3_eq {α β γ δ : Sort*} (f : α → β → γ → δ) (a : α) (b : β) (c : γ) :
    freezeVal3 f a b c = f a b c :=
  congrFun (congrFun (congrFun (Classical.choose_spec (⟨f, rfl⟩ : ∃ g, g = f)) a) b) c

private noncomputable def QvalRaw (lam : Fin 6 → ℝ) (s : Fin 243) (y : ℝ) : ℝ :=
  ∑ t : Fin 243, if sSub t s then pCov lam t s * y ^ (sSz t) else 0

private noncomputable def Qval : (Fin 6 → ℝ) → Fin 243 → ℝ → ℝ :=
  freezeVal3 QvalRaw

private lemma Qval_def (lam : Fin 6 → ℝ) (s : Fin 243) (y : ℝ) :
    Qval lam s y = ∑ t : Fin 243, if sSub t s then pCov lam t s * y ^ (sSz t) else 0 :=
  freezeVal3_eq QvalRaw lam s y

private noncomputable def QcoeffRaw (lam : Fin 6 → ℝ) (s : Fin 243) (j : Fin 6) : ℝ :=
  ∑ k : Fin 6, lam k * ((qCoeffInt k s j : ℝ) / 100000000)

private noncomputable def Qcoeff : (Fin 6 → ℝ) → Fin 243 → Fin 6 → ℝ :=
  freezeVal3 QcoeffRaw

private lemma Qcoeff_def (lam : Fin 6 → ℝ) (s : Fin 243) (j : Fin 6) :
    Qcoeff lam s j = ∑ k : Fin 6, lam k * ((qCoeffInt k s j : ℝ) / 100000000) :=
  freezeVal3_eq QcoeffRaw lam s j

private lemma qR_nonneg (k : Fin 6) (t : Fin 243) (h : Fin 32) : 0 ≤ qR k t h := by
  dsimp [qR]; positivity

private lemma qMix_nonneg {lam : Fin 6 → ℝ} (hlam : lam ∈ Delta6) (t : Fin 243) (h : Fin 32) :
    0 ≤ qMix lam t h :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hlam.1 k) (qR_nonneg k t h)

private lemma qR_sum_one (k : Fin 6) (t : Fin 243) (ht : sReal t = true) :
    (∑ h : Fin 32, qR k t h) = 1 := by
  dsimp [qR]
  rw [← Finset.sum_div, ← Nat.cast_sum, qInt_sum_eq k t ht]
  norm_num

private lemma qMix_sum_one {lam : Fin 6 → ℝ} (hlam : lam ∈ Delta6) (t : Fin 243)
    (ht : sReal t = true) : (∑ h : Fin 32, qMix lam t h) = 1 := by
  dsimp [qMix]
  rw [Finset.sum_comm]
  have h1 : ∀ k : Fin 6, (∑ h : Fin 32, lam k * qR k t h) = lam k := fun k => by
    rw [← Finset.mul_sum, qR_sum_one k t ht, mul_one]
  simp_rw [h1]
  exact hlam.2

private lemma qR_sum_le_one (k : Fin 6) (t : Fin 243) : (∑ h : Fin 32, qR k t h) ≤ 1 := by
  by_cases ht : sReal t = true
  · exact (qR_sum_one k t ht).le
  · have h0 : ∀ h : Fin 32, qR k t h = 0 := fun h => by
      dsimp [qR, qInt]; simp [ht]
    simp [h0]

private lemma pCov_nonneg {lam : Fin 6 → ℝ} (hlam : lam ∈ Delta6) (t s : Fin 243) :
    0 ≤ pCov lam t s :=
  Finset.sum_nonneg fun h _ => by split_ifs; exact qMix_nonneg hlam t h; exact le_rfl

private lemma pCov_le_one {lam : Fin 6 → ℝ} (hlam : lam ∈ Delta6) (t s : Fin 243) :
    pCov lam t s ≤ 1 := by
  calc pCov lam t s ≤ ∑ h : Fin 32, qMix lam t h :=
        Finset.sum_le_sum fun h _ => by split_ifs; exact le_rfl; exact qMix_nonneg hlam t h
    _ = ∑ k : Fin 6, lam k * ∑ h : Fin 32, qR k t h := by
        dsimp [qMix]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
    _ ≤ ∑ k : Fin 6, lam k * 1 :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (qR_sum_le_one k t) (hlam.1 k)
    _ = 1 := by simpa using hlam.2

private lemma pCov_self_eq_one {lam : Fin 6 → ℝ} (hlam : lam ∈ Delta6) (s : Fin 243)
    (hs : sReal s = true) : pCov lam s s = 1 := by
  have heq : pCov lam s s = ∑ h : Fin 32, qMix lam s h := by
    refine Finset.sum_congr rfl fun h _ => ?_
    split_ifs with hc
    · rfl
    · symm
      refine Finset.sum_eq_zero fun k _ => ?_
      dsimp [qR, qInt]
      have hcf : sCompat s h = false := Bool.eq_false_iff.mpr hc
      simp [hcf]
  rw [heq, qMix_sum_one hlam s hs]

private lemma pCov_zero_zero {lam : Fin 6 → ℝ} (hlam : lam ∈ Delta6) : pCov lam 0 0 = 1 :=
  pCov_self_eq_one hlam 0 (by decide)

private lemma sum_pCov_eq_Qcoeff (lam : Fin 6 → ℝ) (s : Fin 243) (j : Fin 6) :
    (∑ t : Fin 243, if sSub t s && (sSz t == j.val) then pCov lam t s else 0) =
      Qcoeff lam s j := by
  rw [Qcoeff_def]
  dsimp [pCov, qMix, qR, qCoeffInt]
  have hswap : ∀ t : Fin 243,
      (if sSub t s && (sSz t == j.val) then
        ∑ h : Fin 32, if sCompat s h then ∑ k : Fin 6, lam k * ((qInt k t h : ℝ) / 100000000) else 0
      else 0) =
      ∑ k : Fin 6, lam k * (if sSub t s && (sSz t == j.val) then
        ∑ h : Fin 32, if sCompat s h then (qInt k t h : ℝ) / 100000000 else 0
      else 0) := by
    intro t
    cases (sSub t s && (sSz t == j.val))
    · simp
    · simp only [↓reduceIte]
      have h2 : ∀ h : Fin 32,
          (if sCompat s h then ∑ k : Fin 6, lam k * ((qInt k t h : ℝ) / 100000000) else 0) =
          ∑ k : Fin 6, lam k * (if sCompat s h then (qInt k t h : ℝ) / 100000000 else 0) := by
        intro h; cases sCompat s h <;> simp
      simp_rw [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  apply congrArg (lam k * ·)
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  cases (sSub t s && (sSz t == j.val))
  · simp
  · simp only [↓reduceIte, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun h _ => by cases sCompat s h <;> simp

private lemma Qval_eq_sum_Qcoeff (lam : Fin 6 → ℝ) (s : Fin 243) (y : ℝ) :
    Qval lam s y = ∑ j : Fin 6, Qcoeff lam s j * y ^ j.val := by
  have hpart : Qval lam s y =
      ∑ j : Fin 6, (∑ t : Fin 243, if sSub t s && (sSz t == j.val) then pCov lam t s else 0) * y ^ j.val := by
    rw [Qval_def]
    have h1 : ∀ t : Fin 243, (if sSub t s then pCov lam t s * y ^ (sSz t) else 0) =
        ∑ j : Fin 6, (if sSub t s && (sSz t == j.val) then pCov lam t s else 0) * y ^ j.val := by
      intro t
      have hlt : sSz t < 6 := Nat.lt_succ_of_le (sSz_le_five t)
      rw [Finset.sum_eq_single ⟨sSz t, hlt⟩]
      · cases sSub t s <;> simp
      · intro j _ hj
        have hne : (sSz t == j.val) = false := by
          simp only [beq_eq_false_iff_ne]
          intro heq; exact hj (Fin.ext heq.symm)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [h1, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hpart]
  refine Finset.sum_congr rfl fun j _ => by rw [sum_pCov_eq_Qcoeff]

private lemma Qcoeff_nonneg {lam : Fin 6 → ℝ} (hlam : lam ∈ Delta6) (s : Fin 243) (j : Fin 6) :
    0 ≤ Qcoeff lam s j := by
  rw [Qcoeff_def]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hlam.1 k) (by positivity)

private lemma Qcoeff_act (lam : Fin 6 → ℝ) (g : Fin 10) (s : Fin 243) (j : Fin 6) :
    Qcoeff lam (actS g s) j = Qcoeff lam s j := by
  rw [Qcoeff_def, Qcoeff_def]
  refine Finset.sum_congr rfl fun k _ => by rw [qCoeffInt_act]

private lemma Qval_act (lam : Fin 6 → ℝ) (g : Fin 10) (s : Fin 243) (y : ℝ) :
    Qval lam (actS g s) y = Qval lam s y := by
  rw [Qval_eq_sum_Qcoeff, Qval_eq_sum_Qcoeff]
  refine Finset.sum_congr rfl fun j _ => by rw [Qcoeff_act]

private lemma Qcoeff_zero_ge {lam : Fin 6 → ℝ} (hlam : lam ∈ Delta6) (s : Fin 243)
    (hs : sReal s = true) (hne : s ≠ 0) : (1 : ℝ) / 20 ≤ Qcoeff lam s 0 := by
  rcases exists_sym_orbRep s hs with ⟨g, hg⟩
  have hoidx : orbIdx s ≠ 0 := fun h0 => hne ((orbIdx_zero_iff s hs).mp h0)
  let oi : Fin 25 := ⟨(orbIdx s).val - 1, by have := (orbIdx s).isLt; omega⟩
  have hoi_succ : oi.succ = orbIdx s := by
    ext; dsimp [oi, Fin.succ]; have := Fin.val_ne_of_ne hoidx; omega
  rw [← Qcoeff_act lam g s 0, hg, ← hoi_succ, Qcoeff_def]
  calc (1 : ℝ) / 20 = ∑ k : Fin 6, lam k * ((1 : ℝ) / 20) := by rw [← Finset.sum_mul, hlam.2, one_mul]
    _ ≤ ∑ k : Fin 6, lam k * ((qCoeffInt k (orbReps oi.succ) 0 : ℝ) / 100000000) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hlam.1 k)
        rw [qCoeffInt_eq_tab k oi 0]
        have hge : (5000000 : ℝ) ≤ (qPolyTab k oi 0 : ℝ) := by exact_mod_cast qPolyTab_zero_ge k oi
        linarith

private lemma Qval_ge_inv20 {lam : Fin 6 → ℝ} (hlam : lam ∈ Delta6) (s : Fin 243)
    (hs : sReal s = true) (hne : s ≠ 0) {y : ℝ} (hy : 0 ≤ y) : (1 : ℝ) / 20 ≤ Qval lam s y := by
  rw [Qval_eq_sum_Qcoeff]
  calc (1 : ℝ) / 20 ≤ Qcoeff lam s 0 * y ^ (0 : Fin 6).val := by
        simpa using Qcoeff_zero_ge hlam s hs hne
    _ ≤ ∑ j : Fin 6, Qcoeff lam s j * y ^ j.val :=
        Finset.single_le_sum (fun j _ => mul_nonneg (Qcoeff_nonneg hlam s j) (pow_nonneg hy _))
          (Finset.mem_univ (0 : Fin 6))

private lemma Qval_pos {lam : Fin 6 → ℝ} (hlam : lam ∈ Delta6) (s : Fin 243)
    (hs : sReal s = true) (hne : s ≠ 0) {y : ℝ} (hy : 0 ≤ y) : 0 < Qval lam s y := by
  have h1 : (0 : ℝ) < (1 : ℝ) / 20 := by norm_num
  have h2 : (1 : ℝ) / 20 ≤ Qval lam s y := Qval_ge_inv20 hlam s hs hne hy
  linarith

private lemma Qval_le_243 {lam : Fin 6 → ℝ} (hlam : lam ∈ Delta6) (s : Fin 243)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : Qval lam s y ≤ 243 := by
  rw [Qval_def]
  calc (∑ t : Fin 243, if sSub t s then pCov lam t s * y ^ sSz t else 0)
      ≤ ∑ _t : Fin 243, (1 : ℝ) := by
        refine Finset.sum_le_sum fun t _ => ?_
        split_ifs
        · calc pCov lam t s * y ^ sSz t ≤ 1 * 1 :=
              mul_le_mul (pCov_le_one hlam t s) (pow_le_one₀ hy0 hy1) (pow_nonneg hy0 _) zero_le_one
            _ = 1 := one_mul 1
        · exact zero_le_one
    _ = 243 := by simp

private noncomputable def rUB : ℝ := 6674899 / 10000000
private noncomputable def alphaUB : ℝ := 24697 / 10000000
private noncomputable def uStar : ℝ := 510135 / 1000000
private noncomputable def cStar : ℝ := 99833908 / 100000000
private noncomputable def cMargin : ℝ := 1000001 / 1000000
private noncomputable def deltaUB : ℝ := Real.log cMargin

private lemma deltaUB_pos : 0 < deltaUB :=
  Real.log_pos (by dsimp [cMargin]; norm_num)

private lemma uStar_rpow_alpha_le : uStar ^ alphaUB ≤ cStar := by
  have hu_pos : 0 < uStar := by dsimp [uStar]; norm_num
  have hLu : Real.log uStar < -6730798 / 10000000 := by
    rw [Real.log_lt_iff_lt_exp hu_pos]
    have h1 : (958805071 / 1000000000 : ℝ) ^ 16 ≤ Real.exp (-6730798 / 10000000) := by
      apply exp_lower_of_pow16
      · norm_num
      · norm_num
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
        norm_num
    have h2 : uStar < (958805071 / 1000000000 : ℝ) ^ 16 := by dsimp [uStar]; norm_num
    linarith
  have ha_pos : 0 < alphaUB := by dsimp [alphaUB]; norm_num
  have hmul : Real.log uStar * alphaUB ≤ (-6730798 / 10000000) * alphaUB :=
    mul_le_mul_of_nonneg_right hLu.le ha_pos.le
  rw [Real.rpow_def_of_pos hu_pos]
  calc Real.exp (Real.log uStar * alphaUB)
      ≤ Real.exp ((-6730798 / 10000000) * alphaUB) := Real.exp_le_exp.mpr hmul
    _ ≤ cStar := by
        have harg : |(-6730798 / 10000000 : ℝ) * alphaUB| ≤ 1 := by dsimp [alphaUB]; norm_num
        have hb := Real.exp_bound harg (n := 8) (by norm_num)
        have hhi := (abs_le.mp hb).2
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hhi
        dsimp [alphaUB, cStar] at hhi ⊢
        norm_num at hhi ⊢
        linarith

private lemma rpow_three_rUB_le {u : ℝ} (hu : 0 < u) :
    u ^ (3 * rUB) ≤ u ^ 2 * cStar * (1 - alphaUB + alphaUB * (u / uStar)) := by
  have h3 : (3 * rUB : ℝ) = (2 : ℝ) + alphaUB := by dsimp [rUB, alphaUB]; norm_num
  have huS : 0 < uStar := by dsimp [uStar]; norm_num
  have h1 : (u / uStar) ^ alphaUB ≤ 1 - alphaUB + alphaUB * (u / uStar) := by
    have ham := Real.geom_mean_le_arith_mean2_weighted (w₁ := alphaUB) (w₂ := 1 - alphaUB)
      (p₁ := u / uStar) (p₂ := 1)
      (by dsimp [alphaUB]; norm_num) (by dsimp [alphaUB]; norm_num)
      (div_nonneg hu.le huS.le) zero_le_one (by ring)
    rw [Real.one_rpow, mul_one, mul_one] at ham
    linarith
  have h2 : u ^ alphaUB = uStar ^ alphaUB * (u / uStar) ^ alphaUB := by
    rw [← Real.mul_rpow huS.le (div_nonneg hu.le huS.le), mul_div_cancel₀ _ huS.ne']
  have h3' : u ^ alphaUB ≤ cStar * (1 - alphaUB + alphaUB * (u / uStar)) := by
    rw [h2]
    exact mul_le_mul uStar_rpow_alpha_le h1 (Real.rpow_nonneg (div_nonneg hu.le huS.le) _)
      (by dsimp [cStar]; norm_num)
  rw [h3, Real.rpow_add hu, Real.rpow_two]
  calc u ^ 2 * u ^ alphaUB ≤ u ^ 2 * (cStar * (1 - alphaUB + alphaUB * (u / uStar))) :=
        mul_le_mul_of_nonneg_left h3' (sq_nonneg u)
    _ = u ^ 2 * cStar * (1 - alphaUB + alphaUB * (u / uStar)) := by ring

private lemma segTerm_length (kL kR : Fin 6) (ua ub : ℤ) (oi : Fin 25) (j : Fin 6) :
    (segTerm kL kR ua ub oi j).length = 17 := by
  dsimp [segTerm]
  have hlen : (bernElev (bernPow [ua, ub] (3 * j.val)) (15 - 3 * j.val)).length = 16 := by
    rw [bernElev_length (bernPow_ne_nil (List.cons_ne_nil _ _) _),
      bernPow_length (List.cons_ne_nil _ _) _]
    have := j.isLt
    simp; omega
  rw [bernAdd_length, List.length_append, bernScale_length, List.length_singleton,
    List.length_cons, bernScale_length, hlen]
  rfl

private lemma segLHS_length (seg : Fin 6) (oi : Fin 25) : (segLHS seg oi).length = 17 := by
  dsimp [segLHS]
  rcases segData seg with ⟨kL, kR, ua, ub⟩
  have hgen : ∀ (l : List (Fin 6)) (acc : List ℤ), acc.length = 17 →
      (l.foldl (fun a j => bernAdd a (segTerm kL kR ua ub oi j)) acc).length = 17 := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons x xs ih =>
      intro acc h
      exact ih _ (by rw [bernAdd_length, h, segTerm_length]; rfl)
  exact hgen _ _ (by simp)

private lemma segRHS_length (seg : Fin 6) : (segRHS seg).length = 17 := by
  dsimp [segRHS]
  rcases segData seg with ⟨_, _, ua, ub⟩
  rw [bernScale_length, bernElev_length (bernMul_ne_nil (bernPow_ne_nil (List.cons_ne_nil _ _) 2)
    (List.cons_ne_nil _ _)), bernMul_length _ _ (bernPow_ne_nil (List.cons_ne_nil _ _) 2)
    (List.cons_ne_nil _ _), bernPow_length (List.cons_ne_nil _ _) 2]
  simp

private noncomputable def segScale : ℝ := freezeVal (510135 * (10 : ℝ) ^ 98)

private lemma segScale_eq : segScale = 510135 * (10 : ℝ) ^ 98 := freezeVal_eq _

private lemma segScale_pos : 0 < segScale := by
  rw [segScale_eq]; positivity

private lemma segLHS_eval (seg : Fin 6) (oi : Fin 25) (t : ℝ) :
    let (kL, kR, ua, ub) := segData seg
    let u : ℝ := ((1 - t) * (ua : ℝ) + t * (ub : ℝ)) / 1000000
    let lam : Fin 6 → ℝ := fun k => (if k = kL then 1 - t else 0) + (if k = kR then t else 0)
    bernEval t (segLHS seg oi) =
      segScale * Qval lam (orbReps oi.succ) (u ^ 3) := by
  dsimp only [segLHS]
  rcases hsd : segData seg with ⟨kL, kR, ua, ub⟩
  dsimp only
  rw [segScale_eq]
  set u : ℝ := ((1 - t) * (ua : ℝ) + t * (ub : ℝ)) / 1000000
  set lam : Fin 6 → ℝ := fun k => (if k = kL then 1 - t else 0) + (if k = kR then t else 0)
  have hfold : ∀ (l : List (Fin 6)) (acc : List ℤ), acc.length = 17 →
      bernEval t (l.foldl (fun a j => bernAdd a (segTerm kL kR ua ub oi j)) acc) =
      bernEval t acc + (l.map fun j => bernEval t (segTerm kL kR ua ub oi j)).sum := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons x xs ih =>
      intro acc hlen
      have hlen' : (bernAdd acc (segTerm kL kR ua ub oi x)).length = 17 := by
        rw [bernAdd_length, hlen, segTerm_length]; rfl
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih _ hlen', bernEval_add t acc _ (by rw [hlen, segTerm_length])]
      ring
  have hzero : bernEval t (List.replicate 17 (0 : ℤ)) = 0 := by
    have hz : ∀ k : ℕ, bernEval t (List.replicate k (0 : ℤ)) = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        cases k with
        | zero => simp [bernEval]
        | succ k' =>
          rw [List.replicate_succ, List.replicate_succ]
          dsimp [bernEval]
          rw [← List.replicate_succ, ih]
          ring
    exact hz 17
  rw [hfold _ _ (by simp), hzero, zero_add, ← Fin.sum_univ_def,
    Qval_eq_sum_Qcoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [segTerm]
  have hu3ne : bernElev (bernPow [ua, ub] (3 * j.val)) (15 - 3 * j.val) ≠ [] := by
    rw [← List.length_pos_iff, bernElev_length (bernPow_ne_nil (List.cons_ne_nil _ _) _),
      bernPow_length (List.cons_ne_nil _ _) _]
    simp
  have hlen1 : (bernScale ((qPolyTab kL oi j : ℤ) * (510135 * (10 : ℤ) ^ (90 - 18 * j.val)))
      (bernElev (bernPow [ua, ub] (3 * j.val)) (15 - 3 * j.val)) ++ [0]).length =
      (0 :: bernScale ((qPolyTab kR oi j : ℤ) * (510135 * (10 : ℤ) ^ (90 - 18 * j.val)))
      (bernElev (bernPow [ua, ub] (3 * j.val)) (15 - 3 * j.val))).length := by
    rw [List.length_append, bernScale_length, List.length_singleton, List.length_cons,
      bernScale_length]
  rw [bernEval_add t _ _ hlen1,
    bernEval_append_zero t _ (by simp [bernScale, hu3ne]),
    bernEval_cons_zero t _ (by simp [bernScale, hu3ne]),
    bernEval_scale, bernEval_scale,
    bernEval_elev t _ (bernPow_ne_nil (List.cons_ne_nil _ _) _),
    bernEval_pow t _ (List.cons_ne_nil _ _)]
  have hu_eq : bernEval t [ua, ub] = 1000000 * u := by
    dsimp [bernEval, u]; ring
  rw [hu_eq]
  have hQ : Qcoeff lam (orbReps oi.succ) j =
      (1 - t) * ((qPolyTab kL oi j : ℝ) / 100000000) +
      t * ((qPolyTab kR oi j : ℝ) / 100000000) := by
    rw [Qcoeff_def]
    dsimp [lam]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, qCoeffInt_eq_tab]
  rw [hQ]
  have hpow10 : (10 : ℝ) ^ (90 - 18 * j.val) * (1000000 : ℝ) ^ (3 * j.val) = (10 : ℝ) ^ 90 := by
    have h6 : (1000000 : ℝ) ^ (3 * j.val) = (10 : ℝ) ^ (18 * j.val) := by
      have : (1000000 : ℝ) = (10 : ℝ) ^ 6 := by norm_num
      rw [this, ← pow_mul]; congr 1; omega
    rw [h6, ← pow_add]
    congr 1; have := j.isLt; omega
  push_cast
  have h3j : (1000000 * u) ^ (3 * j.val) = (1000000 : ℝ) ^ (3 * j.val) * (u ^ 3) ^ j.val := by
    rw [mul_pow, pow_mul u 3 j.val]
  rw [h3j]
  have h98 : (10 : ℝ) ^ 98 = (10 : ℝ) ^ 90 * 100000000 := by norm_num
  rw [h98, ← hpow10]
  ring

private lemma segRHS_eval (seg : Fin 6) (t : ℝ) :
    let (_, _, ua, ub) := segData seg
    let u : ℝ := ((1 - t) * (ua : ℝ) + t * (ub : ℝ)) / 1000000
    bernEval t (segRHS seg) =
      segScale * (cMargin * u ^ 2 * cStar * (1 - alphaUB + alphaUB * (u / uStar))) := by
  dsimp only [segRHS]
  rcases segData seg with ⟨_, _, ua, ub⟩
  dsimp only
  rw [segScale_eq]
  set u : ℝ := ((1 - t) * (ua : ℝ) + t * (ub : ℝ)) / 1000000
  rw [bernEval_scale,
    bernEval_elev t _ (bernMul_ne_nil (bernPow_ne_nil (List.cons_ne_nil _ _) 2) (List.cons_ne_nil _ _)),
    bernEval_mul t _ _ (bernPow_ne_nil (List.cons_ne_nil _ _) 2) (List.cons_ne_nil _ _),
    bernEval_pow t _ (List.cons_ne_nil _ _)]
  have hu_eq : bernEval t [ua, ub] = 1000000 * u := by
    dsimp [bernEval, u]; ring
  have hlin : bernEval t [9975303 * 510135 + 24697 * ua, 9975303 * 510135 + 24697 * ub] =
      510135 * (10 : ℝ) ^ 7 * (1 - alphaUB + alphaUB * (u / uStar)) := by
    dsimp [bernEval, u, alphaUB, uStar]
    push_cast; ring
  rw [hu_eq, hlin]
  dsimp [cMargin, cStar]
  push_cast; ring

private lemma exists_seg {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∃ seg : Fin 6,
      ((segData seg).2.2.1 : ℝ) / 1000000 ≤ u ∧ u ≤ ((segData seg).2.2.2 : ℝ) / 1000000 ∧
      (segData seg).2.2.1 < (segData seg).2.2.2 := by
  by_cases h1 : u ≤ 480000 / 1000000
  · refine ⟨0, ?_, ?_, by decide⟩
    · show ((0 : ℤ) : ℝ) / 1000000 ≤ u; norm_num; linarith only [hu0]
    · show u ≤ ((480000 : ℤ) : ℝ) / 1000000; norm_num; linarith only [h1]
  · by_cases h2 : u ≤ 503000 / 1000000
    · refine ⟨1, ?_, ?_, by decide⟩
      · show ((480000 : ℤ) : ℝ) / 1000000 ≤ u; norm_num; linarith only [h1]
      · show u ≤ ((503000 : ℤ) : ℝ) / 1000000; norm_num; linarith only [h2]
    · by_cases h3 : u ≤ 510135 / 1000000
      · refine ⟨2, ?_, ?_, by decide⟩
        · show ((503000 : ℤ) : ℝ) / 1000000 ≤ u; norm_num; linarith only [h2]
        · show u ≤ ((510135 : ℤ) : ℝ) / 1000000; norm_num; linarith only [h3]
      · by_cases h4 : u ≤ 518000 / 1000000
        · refine ⟨3, ?_, ?_, by decide⟩
          · show ((510135 : ℤ) : ℝ) / 1000000 ≤ u; norm_num; linarith only [h3]
          · show u ≤ ((518000 : ℤ) : ℝ) / 1000000; norm_num; linarith only [h4]
        · by_cases h5 : u ≤ 580000 / 1000000
          · refine ⟨4, ?_, ?_, by decide⟩
            · show ((518000 : ℤ) : ℝ) / 1000000 ≤ u; norm_num; linarith only [h4]
            · show u ≤ ((580000 : ℤ) : ℝ) / 1000000; norm_num; linarith only [h5]
          · refine ⟨5, ?_, ?_, by decide⟩
            · show ((580000 : ℤ) : ℝ) / 1000000 ≤ u; norm_num; linarith only [h5]
            · show u ≤ ((1000000 : ℤ) : ℝ) / 1000000; norm_num; linarith only [hu1]

private lemma claim1_exists_lam {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    ∃ lam ∈ Delta6, ∀ s : Fin 243, sReal s = true → s ≠ 0 →
      cMargin * y ^ rUB ≤ Qval lam s y := by
  set u : ℝ := y ^ ((1 : ℝ) / 3)
  have hu0 : 0 < u := Real.rpow_pos_of_pos hy0 _
  have hu1 : u ≤ 1 := Real.rpow_le_one hy0.le hy1 (by norm_num)
  have hu3 : u ^ 3 = y := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hy0.le]
    norm_num
  rcases exists_seg hu0 hu1 with ⟨seg, hua, hub, hlt⟩
  rcases hsd : segData seg with ⟨kL, kR, ua, ub⟩
  rw [hsd] at hua hub hlt
  dsimp only at hua hub hlt
  have hdiff_pos : (0 : ℝ) < ((ub : ℝ) - (ua : ℝ)) / 1000000 := by
    have : (ua : ℝ) < (ub : ℝ) := Int.cast_lt.mpr hlt
    linarith
  let t : ℝ := (u - (ua : ℝ) / 1000000) / (((ub : ℝ) - (ua : ℝ)) / 1000000)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hdiff_pos.le
  have ht1 : t ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
  have hu_t : ((1 - t) * (ua : ℝ) + t * (ub : ℝ)) / 1000000 = u := by
    dsimp [t]
    have hne : ((ub : ℝ) - (ua : ℝ)) ≠ 0 := sub_ne_zero.mpr (Int.cast_lt.mpr hlt).ne'
    field_simp [hne]; ring
  let lam : Fin 6 → ℝ := fun k => (if k = kL then 1 - t else 0) + (if k = kR then t else 0)
  have hlam : lam ∈ Delta6 := by
    refine ⟨fun k => add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith), ?_⟩
    dsimp [lam]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  refine ⟨lam, hlam, ?_⟩
  intro s hs hne
  rcases exists_sym_orbRep s hs with ⟨g, hg⟩
  have hoidx : orbIdx s ≠ 0 := fun h0 => hne ((orbIdx_zero_iff s hs).mp h0)
  let oi : Fin 25 := ⟨(orbIdx s).val - 1, by have := (orbIdx s).isLt; omega⟩
  have hoi_succ : oi.succ = orbIdx s := by ext; dsimp [oi, Fin.succ]; have := Fin.val_ne_of_ne hoidx; omega
  rw [← Qval_act lam g s y, hg, ← hoi_succ, ← hu3]
  have hdiff_nn : 0 ≤ bernEval t (segDiff seg oi) := by
    apply bernEval_nonneg t ht0 ht1
    intro z hz
    have hall := List.all_eq_true.mp (segDiff_nonneg seg oi) z hz
    exact of_decide_eq_true hall
  rw [segDiff, bernEval_sub t _ _ (by rw [segLHS_length, segRHS_length])] at hdiff_nn
  have hL := segLHS_eval seg oi t
  have hR := segRHS_eval seg t
  rw [hsd] at hL hR
  dsimp only at hL hR
  rw [hu_t] at hL hR
  rw [hL, hR] at hdiff_nn
  have hpoly : cMargin * u ^ 2 * cStar * (1 - alphaUB + alphaUB * (u / uStar)) ≤
      Qval lam (orbReps oi.succ) (u ^ 3) :=
    (mul_le_mul_iff_of_pos_left segScale_pos).mp (sub_nonneg.mp hdiff_nn)
  have hyr : (u ^ 3) ^ rUB = u ^ (3 * rUB) := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hu0.le]; norm_num
  rw [hyr]
  calc cMargin * u ^ (3 * rUB)
      ≤ cMargin * (u ^ 2 * cStar * (1 - alphaUB + alphaUB * (u / uStar))) :=
        mul_le_mul_of_nonneg_left (rpow_three_rUB_le hu0) (by dsimp [cMargin]; norm_num)
    _ = cMargin * u ^ 2 * cStar * (1 - alphaUB + alphaUB * (u / uStar)) := by ring
    _ ≤ Qval lam (orbReps oi.succ) (u ^ 3) := hpoly

private lemma isCompact_Delta6 : IsCompact Delta6 := by
  have hsub : Delta6 ⊆ Set.pi Set.univ (fun _ : Fin 6 => Set.Icc (0 : ℝ) 1) := by
    intro lam hlam k _
    refine ⟨hlam.1 k, ?_⟩
    calc lam k ≤ ∑ j : Fin 6, lam j :=
          Finset.single_le_sum (fun j _ => hlam.1 j) (Finset.mem_univ k)
      _ = 1 := hlam.2
  have hcl1 : IsClosed {lam : Fin 6 → ℝ | ∀ k : Fin 6, 0 ≤ lam k} := by
    have : {lam : Fin 6 → ℝ | ∀ k : Fin 6, 0 ≤ lam k} =
        ⋂ k : Fin 6, {lam : Fin 6 → ℝ | 0 ≤ lam k} := by ext; simp
    rw [this]
    exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)
  have hcl2 : IsClosed {lam : Fin 6 → ℝ | (∑ k : Fin 6, lam k) = 1} :=
    isClosed_eq (cont_finset_sum _ _ fun k _ => continuous_apply k) continuous_const
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (hcl1.inter hcl2) hsub

private lemma log_concave_two {θ a b : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    θ * Real.log a + (1 - θ) * Real.log b ≤ Real.log (θ * a + (1 - θ) * b) := by
  have hpos : 0 < θ * a + (1 - θ) * b := by
    rcases eq_or_lt_of_le hθ0 with rfl | hgt
    · linarith
    · nlinarith
  rw [Real.le_log_iff_exp_le hpos, Real.exp_add]
  have h1 : Real.exp (θ * Real.log a) = a ^ θ := by rw [mul_comm, Real.rpow_def_of_pos ha]
  have h2 : Real.exp ((1 - θ) * Real.log b) = b ^ (1 - θ) := by
    rw [mul_comm, Real.rpow_def_of_pos hb]
  rw [h1, h2]
  exact Real.geom_mean_le_arith_mean2_weighted hθ0 (by linarith) ha.le hb.le (by ring)

private lemma tangent_le_of_monotone_deriv {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hmono : Monotone f') (a b : ℝ) :
    f a + f' a * (b - a) ≤ f b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hcont : ContinuousOn f (Set.Icc a b) := fun x _ => (hf x).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x := fun x _ => hf x
    rcases exists_hasDerivAt_eq_slope f f' hab hcont hdiff with ⟨c, ⟨hac, _⟩, hslope⟩
    have hle : f' a ≤ f' c := hmono hac.le
    rw [hslope, le_div_iff₀ (sub_pos.mpr hab)] at hle
    linarith
  · simp
  · have hcont : ContinuousOn f (Set.Icc b a) := fun x _ => (hf x).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo b a, HasDerivAt f (f' x) x := fun x _ => hf x
    rcases exists_hasDerivAt_eq_slope f f' hba hcont hdiff with ⟨c, ⟨_, hca⟩, hslope⟩
    have hle : f' c ≤ f' a := hmono hca.le
    rw [hslope, div_le_iff₀ (sub_pos.mpr hba)] at hle
    linarith

private noncomputable def Qderiv (lam : Fin 6 → ℝ) (s : Fin 243) (y : ℝ) : ℝ :=
  ∑ j : Fin 6, (j.val : ℝ) * Qcoeff lam s j * y ^ j.val

private noncomputable def Qderiv2 (lam : Fin 6 → ℝ) (s : Fin 243) (y : ℝ) : ℝ :=
  ∑ j : Fin 6, (j.val : ℝ) ^ 2 * Qcoeff lam s j * y ^ j.val

private lemma hasDerivAt_Qval_exp (lam : Fin 6 → ℝ) (s : Fin 243) (u : ℝ) :
    HasDerivAt (fun x => Qval lam s (Real.exp x)) (Qderiv lam s (Real.exp u)) u := by
  have heq : (fun x => Qval lam s (Real.exp x)) =
      fun x => ∑ j : Fin 6, Qcoeff lam s j * Real.exp ((j.val : ℝ) * x) := by
    funext x
    rw [Qval_eq_sum_Qcoeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.exp_nat_mul]
  rw [heq]
  have hd : HasDerivAt (fun x => ∑ j : Fin 6, Qcoeff lam s j * Real.exp ((j.val : ℝ) * x))
      (∑ j : Fin 6, Qcoeff lam s j * (Real.exp ((j.val : ℝ) * u) * (j.val : ℝ))) u := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h1 : HasDerivAt (fun x : ℝ => (j.val : ℝ) * x) (j.val : ℝ) u := by
      simpa using (hasDerivAt_id u).const_mul (j.val : ℝ)
    exact (h1.exp).const_mul (Qcoeff lam s j)
  convert hd using 1
  dsimp [Qderiv]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Real.exp_nat_mul]; ring

private lemma hasDerivAt_Qderiv_exp (lam : Fin 6 → ℝ) (s : Fin 243) (u : ℝ) :
    HasDerivAt (fun x => Qderiv lam s (Real.exp x)) (Qderiv2 lam s (Real.exp u)) u := by
  have heq : (fun x => Qderiv lam s (Real.exp x)) =
      fun x => ∑ j : Fin 6, ((j.val : ℝ) * Qcoeff lam s j) * Real.exp ((j.val : ℝ) * x) := by
    funext x; dsimp [Qderiv]
    refine Finset.sum_congr rfl fun j _ => by rw [← Real.exp_nat_mul]
  rw [heq]
  have hd : HasDerivAt
      (fun x => ∑ j : Fin 6, ((j.val : ℝ) * Qcoeff lam s j) * Real.exp ((j.val : ℝ) * x))
      (∑ j : Fin 6, ((j.val : ℝ) * Qcoeff lam s j) * (Real.exp ((j.val : ℝ) * u) * (j.val : ℝ))) u := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h1 : HasDerivAt (fun x : ℝ => (j.val : ℝ) * x) (j.val : ℝ) u := by
      simpa using (hasDerivAt_id u).const_mul (j.val : ℝ)
    exact (h1.exp).const_mul _
  convert hd using 1
  dsimp [Qderiv2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Real.exp_nat_mul]; ring

private lemma monotone_Qratio {lam : Fin 6 → ℝ} (hlam : lam ∈ Delta6) (s : Fin 243)
    (hs : sReal s = true) (hne : s ≠ 0) :
    Monotone (fun u => Qderiv lam s (Real.exp u) / Qval lam s (Real.exp u)) := by
  have hd : ∀ u : ℝ, HasDerivAt
      (fun x => Qderiv lam s (Real.exp x) / Qval lam s (Real.exp x))
      ((Qderiv2 lam s (Real.exp u) * Qval lam s (Real.exp u) -
        Qderiv lam s (Real.exp u) ^ 2) / Qval lam s (Real.exp u) ^ 2) u := by
    intro u
    have hpos : 0 < Qval lam s (Real.exp u) :=
      Qval_pos hlam s hs hne (Real.exp_pos u).le
    convert (hasDerivAt_Qderiv_exp lam s u).div (hasDerivAt_Qval_exp lam s u) hpos.ne' using 1
    ring
  refine monotone_of_deriv_nonneg (fun u => (hd u).differentiableAt) fun u => ?_
  rw [(hd u).deriv]
  refine div_nonneg ?_ (sq_nonneg _)
  let w (j : Fin 6) : ℝ := Qcoeff lam s j * (Real.exp u) ^ j.val
  have hw : ∀ j, 0 ≤ w j := fun j => mul_nonneg (Qcoeff_nonneg hlam s j) (pow_nonneg (Real.exp_pos u).le _)
  have hcs : 2 * (Qderiv2 lam s (Real.exp u) * Qval lam s (Real.exp u) -
      Qderiv lam s (Real.exp u) ^ 2) =
      ∑ i : Fin 6, ∑ j : Fin 6, w i * w j * ((i.val : ℝ) - (j.val : ℝ)) ^ 2 := by
    have hQ : Qval lam s (Real.exp u) = ∑ j : Fin 6, w j := Qval_eq_sum_Qcoeff lam s (Real.exp u)
    have hD1 : Qderiv lam s (Real.exp u) = ∑ j : Fin 6, (j.val : ℝ) * w j := by
      dsimp [Qderiv, w]; refine Finset.sum_congr rfl fun j _ => by ring
    have hD2 : Qderiv2 lam s (Real.exp u) = ∑ j : Fin 6, (j.val : ℝ) ^ 2 * w j := by
      dsimp [Qderiv2, w]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hQ, hD1, hD2, sq]
    have hsub : ∀ i j : Fin 6, w i * w j * ((i.val : ℝ) - (j.val : ℝ)) ^ 2 =
        (i.val : ℝ) ^ 2 * w i * w j + (j.val : ℝ) ^ 2 * w j * w i -
        2 * ((i.val : ℝ) * w i * ((j.val : ℝ) * w j)) := fun i j => by ring
    simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA : (∑ i : Fin 6, ∑ j : Fin 6, (i.val : ℝ) ^ 2 * w i * w j) =
        (∑ i : Fin 6, (i.val : ℝ) ^ 2 * w i) * ∑ j : Fin 6, w j := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
    have hB : (∑ i : Fin 6, ∑ j : Fin 6, (j.val : ℝ) ^ 2 * w j * w i) =
        (∑ j : Fin 6, (j.val : ℝ) ^ 2 * w j) * ∑ i : Fin 6, w i := by
      rw [Finset.sum_comm]; exact hA
    have hC : (∑ i : Fin 6, ∑ j : Fin 6, 2 * ((i.val : ℝ) * w i * ((j.val : ℝ) * w j))) =
        2 * ((∑ i : Fin 6, (i.val : ℝ) * w i) * ∑ j : Fin 6, (j.val : ℝ) * w j) := by
      simp_rw [← Finset.mul_sum]
      apply congrArg (2 * ·)
      rw [Finset.sum_mul]
    rw [hA, hB, hC]; ring
  have hnn : 0 ≤ ∑ i : Fin 6, ∑ j : Fin 6, w i * w j * ((i.val : ℝ) - (j.val : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)
  linarith

private lemma Qratio_bounds {lam : Fin 6 → ℝ} (hlam : lam ∈ Delta6) (s : Fin 243)
    (hs : sReal s = true) (hne : s ≠ 0) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ Qderiv lam s y / Qval lam s y ∧ Qderiv lam s y / Qval lam s y ≤ 5 := by
  have hpos : 0 < Qval lam s y :=
    Qval_pos hlam s hs hne hy
  refine ⟨div_nonneg (Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Qcoeff_nonneg hlam s j)) (pow_nonneg hy _)) hpos.le,
    (div_le_iff₀ hpos).mpr ?_⟩
  rw [Qval_eq_sum_Qcoeff, Finset.mul_sum]
  dsimp [Qderiv]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : (j.val : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hnn : 0 ≤ Qcoeff lam s j * y ^ j.val :=
    mul_nonneg (Qcoeff_nonneg hlam s j) (pow_nonneg hy _)
  nlinarith

private lemma Qratio_le_mul_y {lam : Fin 6 → ℝ} (hlam : lam ∈ Delta6) (s : Fin 243)
    (hs : sReal s = true) (hne : s ≠ 0) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Qderiv lam s y / Qval lam s y ≤ 24300 * y := by
  have hpos : (1 : ℝ) / 20 ≤ Qval lam s y := Qval_ge_inv20 hlam s hs hne hy0
  have hDle : Qderiv lam s y ≤ 5 * 243 * y := by
    dsimp [Qderiv]
    have h1 : ∀ j : Fin 6, (j.val : ℝ) * Qcoeff lam s j * y ^ j.val ≤ 5 * y * Qcoeff lam s j := by
      intro j
      rcases j with ⟨_ | j', hj'⟩
      · simp only [Nat.cast_zero, zero_mul, pow_zero]
        exact mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) hy0) (Qcoeff_nonneg hlam s ⟨0, hj'⟩)
      · have hpow : y ^ (j' + 1) ≤ y := by
          rw [pow_succ']
          calc y * y ^ j' ≤ y * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hy0 hy1) hy0
            _ = y := mul_one y
        have hj5 : ((j' + 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ hj'
        have hc := Qcoeff_nonneg hlam s ⟨j' + 1, hj'⟩
        have hstep : ((j' + 1 : ℕ) : ℝ) * Qcoeff lam s ⟨j' + 1, hj'⟩ * y ^ (j' + 1) ≤
            5 * Qcoeff lam s ⟨j' + 1, hj'⟩ * y := by
          calc _ ≤ 5 * Qcoeff lam s ⟨j' + 1, hj'⟩ * y ^ (j' + 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj5 hc) (pow_nonneg hy0 _)
            _ ≤ 5 * Qcoeff lam s ⟨j' + 1, hj'⟩ * y :=
                mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) hc)
        linarith
    calc (∑ j : Fin 6, (j.val : ℝ) * Qcoeff lam s j * y ^ j.val)
        ≤ ∑ j : Fin 6, 5 * y * Qcoeff lam s j := Finset.sum_le_sum fun j _ => h1 j
      _ = 5 * y * ∑ j : Fin 6, Qcoeff lam s j := (Finset.mul_sum ..).symm
      _ = 5 * y * Qval lam s 1 := by rw [Qval_eq_sum_Qcoeff]; simp
      _ ≤ 5 * y * 243 := mul_le_mul_of_nonneg_left (Qval_le_243 hlam s zero_le_one le_rfl) (by linarith)
      _ = 5 * 243 * y := by ring
  rw [div_le_iff₀ (Qval_pos hlam s hs hne hy0)]
  nlinarith

private def IsDistNE (ρ : Fin 243 → ℝ) : Prop :=
  (∀ s, 0 ≤ ρ s) ∧ (∀ s, ρ s ≠ 0 → sReal s = true ∧ s ≠ 0) ∧ (∑ s : Fin 243, ρ s) = 1

private noncomputable def gValRaw (ρ : Fin 243 → ℝ) (lam : Fin 6 → ℝ) (u : ℝ) : ℝ :=
  (∑ s : Fin 243, ρ s * Real.log (Qval lam s (Real.exp u))) - rUB * u

private noncomputable def gVal : (Fin 243 → ℝ) → (Fin 6 → ℝ) → ℝ → ℝ :=
  freezeVal3 gValRaw

private lemma gVal_def (ρ : Fin 243 → ℝ) (lam : Fin 6 → ℝ) (u : ℝ) :
    gVal ρ lam u = (∑ s : Fin 243, ρ s * Real.log (Qval lam s (Real.exp u))) - rUB * u :=
  freezeVal3_eq gValRaw ρ lam u

private noncomputable def gDerivRaw (ρ : Fin 243 → ℝ) (lam : Fin 6 → ℝ) (u : ℝ) : ℝ :=
  (∑ s : Fin 243, ρ s * (Qderiv lam s (Real.exp u) / Qval lam s (Real.exp u))) - rUB

private noncomputable def gDeriv : (Fin 243 → ℝ) → (Fin 6 → ℝ) → ℝ → ℝ :=
  freezeVal3 gDerivRaw

private lemma gDeriv_def (ρ : Fin 243 → ℝ) (lam : Fin 6 → ℝ) (u : ℝ) :
    gDeriv ρ lam u = (∑ s : Fin 243, ρ s * (Qderiv lam s (Real.exp u) / Qval lam s (Real.exp u))) - rUB :=
  freezeVal3_eq gDerivRaw ρ lam u

private lemma hasDerivAt_gVal {ρ : Fin 243 → ℝ} (hρ : IsDistNE ρ)
    {lam : Fin 6 → ℝ} (hlam : lam ∈ Delta6) (u : ℝ) :
    HasDerivAt (gVal ρ lam) (gDeriv ρ lam u) u := by
  have hg : gVal ρ lam = fun x => (∑ s : Fin 243, ρ s * Real.log (Qval lam s (Real.exp x))) - rUB * x :=
    funext fun x => gVal_def ρ lam x
  rw [hg, gDeriv_def]
  have hlin : HasDerivAt (fun x : ℝ => rUB * x) rUB u := by
    have h1 := (hasDerivAt_id u).const_mul rUB
    rw [mul_one] at h1
    exact h1
  have hsum : HasDerivAt (fun x => ∑ s : Fin 243, ρ s * Real.log (Qval lam s (Real.exp x)))
      (∑ s : Fin 243, ρ s * (Qderiv lam s (Real.exp u) / Qval lam s (Real.exp u))) u := by
    refine HasDerivAt.fun_sum fun s _ => ?_
    by_cases h0 : ρ s = 0
    · simp only [h0, zero_mul]; exact hasDerivAt_const u 0
    · rcases hρ.2.1 s h0 with ⟨hs, hne⟩
      have hpos : 0 < Qval lam s (Real.exp u) :=
        Qval_pos hlam s hs hne (Real.exp_pos u).le
      exact ((hasDerivAt_Qval_exp lam s u).log hpos.ne').const_mul (ρ s)
  exact hsum.sub hlin

private lemma monotone_gDeriv {ρ : Fin 243 → ℝ} (hρ : IsDistNE ρ)
    {lam : Fin 6 → ℝ} (hlam : lam ∈ Delta6) : Monotone (gDeriv ρ lam) := by
  intro a b hab
  rw [gDeriv_def, gDeriv_def]
  refine sub_le_sub_right (Finset.sum_le_sum fun s _ => ?_) rUB
  by_cases h0 : ρ s = 0
  · simp [h0]
  · rcases hρ.2.1 s h0 with ⟨hs, hne⟩
    exact mul_le_mul_of_nonneg_left (monotone_Qratio hlam s hs hne hab) (hρ.1 s)

private lemma abs_gDeriv_le {ρ : Fin 243 → ℝ} (hρ : IsDistNE ρ)
    {lam : Fin 6 → ℝ} (hlam : lam ∈ Delta6) (u : ℝ) : |gDeriv ρ lam u| ≤ 6 := by
  have h1 : 0 ≤ ∑ s : Fin 243, ρ s * (Qderiv lam s (Real.exp u) / Qval lam s (Real.exp u)) := by
    refine Finset.sum_nonneg fun s _ => ?_
    by_cases h0 : ρ s = 0
    · simp [h0]
    · rcases hρ.2.1 s h0 with ⟨hs, hne⟩
      exact mul_nonneg (hρ.1 s) (Qratio_bounds hlam s hs hne (Real.exp_pos u).le).1
  have h2 : ∑ s : Fin 243, ρ s * (Qderiv lam s (Real.exp u) / Qval lam s (Real.exp u)) ≤ 5 := by
    calc _ ≤ ∑ s : Fin 243, ρ s * 5 := by
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases h0 : ρ s = 0
          · simp [h0]
          · rcases hρ.2.1 s h0 with ⟨hs, hne⟩
            exact mul_le_mul_of_nonneg_left (Qratio_bounds hlam s hs hne (Real.exp_pos u).le).2 (hρ.1 s)
      _ = 5 := by rw [← Finset.sum_mul, hρ.2.2, one_mul]
  rw [gDeriv_def]
  dsimp [rUB]
  rw [abs_le]
  constructor <;> linarith

private lemma continuous_Qval_joint (s : Fin 243) :
    Continuous (fun p : (Fin 6 → ℝ) × ℝ => Qval p.1 s (Real.exp p.2)) := by
  have heq : (fun p : (Fin 6 → ℝ) × ℝ => Qval p.1 s (Real.exp p.2)) =
      fun p => ∑ j : Fin 6, (∑ k : Fin 6, p.1 k * ((qCoeffInt k s j : ℝ) / 100000000)) *
        (Real.exp p.2) ^ j.val := by
    funext p
    rw [Qval_eq_sum_Qcoeff]
    refine Finset.sum_congr rfl fun j _ => by rw [Qcoeff_def]
  rw [heq]
  exact cont_finset_sum _ _ fun j _ =>
    (cont_finset_sum _ _ fun k _ =>
      ((continuous_apply k).comp continuous_fst).mul continuous_const).mul
      ((Real.continuous_exp.comp continuous_snd).pow j.val)

private lemma continuous_Qderiv_joint (s : Fin 243) :
    Continuous (fun p : (Fin 6 → ℝ) × ℝ => Qderiv p.1 s (Real.exp p.2)) := by
  have heq : (fun p : (Fin 6 → ℝ) × ℝ => Qderiv p.1 s (Real.exp p.2)) =
      fun p => ∑ j : Fin 6, (j.val : ℝ) * (∑ k : Fin 6, p.1 k * ((qCoeffInt k s j : ℝ) / 100000000)) *
        (Real.exp p.2) ^ j.val := by
    funext p
    dsimp [Qderiv]
    refine Finset.sum_congr rfl fun j _ => by rw [Qcoeff_def]
  rw [heq]
  exact cont_finset_sum _ _ fun j _ =>
    (continuous_const.mul (cont_finset_sum _ _ fun k _ =>
      ((continuous_apply k).comp continuous_fst).mul continuous_const)).mul
      ((Real.continuous_exp.comp continuous_snd).pow j.val)

private lemma continuousOn_gVal_joint {ρ : Fin 243 → ℝ} (hρ : IsDistNE ρ) :
    ContinuousOn (fun p : (Fin 6 → ℝ) × ℝ => gVal ρ p.1 p.2) (Delta6 ×ˢ Set.univ) := by
  have heq : (fun p : (Fin 6 → ℝ) × ℝ => gVal ρ p.1 p.2) =
      fun p => (∑ s : Fin 243, ρ s * Real.log (Qval p.1 s (Real.exp p.2))) - rUB * p.2 :=
    funext fun p => gVal_def ρ p.1 p.2
  rw [heq]
  refine (contOn_finset_sum _ _ fun s _ => ?_).sub (continuousOn_const.mul continuous_snd.continuousOn)
  by_cases h0 : ρ s = 0
  · simp only [h0, zero_mul]; exact continuousOn_const
  · rcases hρ.2.1 s h0 with ⟨hs, hne⟩
    refine continuousOn_const.mul ((continuous_Qval_joint s).continuousOn.log fun p hp => ?_)
    exact (Qval_pos hp.1 s hs hne (Real.exp_pos p.2).le).ne'

private lemma continuousOn_gDeriv_joint {ρ : Fin 243 → ℝ} (hρ : IsDistNE ρ) :
    ContinuousOn (fun p : (Fin 6 → ℝ) × ℝ => gDeriv ρ p.1 p.2) (Delta6 ×ˢ Set.univ) := by
  have heq : (fun p : (Fin 6 → ℝ) × ℝ => gDeriv ρ p.1 p.2) =
      fun p => (∑ s : Fin 243, ρ s * (Qderiv p.1 s (Real.exp p.2) / Qval p.1 s (Real.exp p.2))) - rUB :=
    funext fun p => gDeriv_def ρ p.1 p.2
  rw [heq]
  refine (contOn_finset_sum _ _ fun s _ => ?_).sub continuousOn_const
  by_cases h0 : ρ s = 0
  · simp only [h0, zero_mul]; exact continuousOn_const
  · rcases hρ.2.1 s h0 with ⟨hs, hne⟩
    refine continuousOn_const.mul ((continuous_Qderiv_joint s).continuousOn.div
      (continuous_Qval_joint s).continuousOn fun p hp => ?_)
    exact (Qval_pos hp.1 s hs hne (Real.exp_pos p.2).le).ne'

private lemma convex_minimax_left {ρ : Fin 243 → ℝ} (hρ : IsDistNE ρ)
    {lamMax : ℝ → Fin 6 → ℝ} (hlamMax_mem : ∀ u, lamMax u ∈ Delta6)
    (hlamMax_ge : ∀ u, ∀ lam' ∈ Delta6, gVal ρ lam' u ≤ gVal ρ (lamMax u) u)
    (hPsi_cont : Continuous fun u => gVal ρ (lamMax u) u)
    {u0 : ℝ} (hu0_hi : u0 ≤ 0)
    (hglobal_min : ∀ u ≤ 0, gVal ρ (lamMax u0) u0 ≤ gVal ρ (lamMax u) u) :
    ∃ lamL ∈ Delta6, gVal ρ lamL u0 = gVal ρ (lamMax u0) u0 ∧ gDeriv ρ lamL u0 ≤ 0 := by
  let seqU (n : ℕ) : ℝ := u0 - 1 / ((n : ℝ) + 1)
  have hderiv_le : ∀ n, gDeriv ρ (lamMax (seqU n)) (seqU n) ≤ 0 := by
    intro n
    have hle0 : seqU n ≤ 0 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith only [hu0_hi, this]
    have hmin := hglobal_min (seqU n) hle0
    have hle_u0 := hlamMax_ge u0 (lamMax (seqU n)) (hlamMax_mem (seqU n))
    have htan := tangent_le_of_monotone_deriv (hasDerivAt_gVal hρ (hlamMax_mem (seqU n)))
      (monotone_gDeriv hρ (hlamMax_mem (seqU n))) (seqU n) u0
    have hdiff_pos : 0 < u0 - seqU n := by
      dsimp [seqU]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith only [this]
    have hprod : gDeriv ρ (lamMax (seqU n)) (seqU n) * (u0 - seqU n) ≤ 0 := by
      linarith only [hmin, hle_u0, htan]
    exact nonpos_of_mul_nonpos_left hprod hdiff_pos
  rcases isCompact_Delta6.tendsto_subseq (fun n => hlamMax_mem (seqU n)) with
    ⟨lamL, hlamL, φ, hφ_mono, hφ_lim⟩
  have hU_lim : Tendsto (fun n => seqU (φ n)) atTop (nhds u0) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
    have h1 : Tendsto (fun n : ℕ => u0 - (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (nhds (u0 - 0)) :=
      tendsto_const_nhds.sub h0
    simpa only [sub_zero] using h1
  have hpair_lim : Tendsto (fun n => (lamMax (seqU (φ n)), seqU (φ n))) atTop (nhds (lamL, u0)) :=
    hφ_lim.prodMk_nhds hU_lim
  have hpair_w : Tendsto (fun n => (lamMax (seqU (φ n)), seqU (φ n))) atTop
      (nhdsWithin (lamL, u0) (Delta6 ×ˢ Set.univ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair_lim
      (Eventually.of_forall fun n => ⟨hlamMax_mem (seqU (φ n)), trivial⟩)
  have hg_lim : Tendsto (fun n => gVal ρ (lamMax (seqU (φ n))) (seqU (φ n))) atTop (nhds (gVal ρ lamL u0)) :=
    (continuousOn_gVal_joint hρ (lamL, u0) ⟨hlamL, trivial⟩).tendsto.comp hpair_w
  have hPsi_lim : Tendsto (fun n => gVal ρ (lamMax (seqU (φ n))) (seqU (φ n))) atTop
      (nhds (gVal ρ (lamMax u0) u0)) :=
    (hPsi_cont.tendsto u0).comp hU_lim
  have heq_val : gVal ρ lamL u0 = gVal ρ (lamMax u0) u0 := tendsto_nhds_unique hg_lim hPsi_lim
  have hd_lim : Tendsto (fun n => gDeriv ρ (lamMax (seqU (φ n))) (seqU (φ n))) atTop
      (nhds (gDeriv ρ lamL u0)) :=
    (continuousOn_gDeriv_joint hρ (lamL, u0) ⟨hlamL, trivial⟩).tendsto.comp hpair_w
  have hd_le : gDeriv ρ lamL u0 ≤ 0 := le_of_tendsto hd_lim (Eventually.of_forall fun n => hderiv_le (φ n))
  exact ⟨lamL, hlamL, heq_val, hd_le⟩

private lemma convex_minimax_right {ρ : Fin 243 → ℝ} (hρ : IsDistNE ρ)
    {lamMax : ℝ → Fin 6 → ℝ} (hlamMax_mem : ∀ u, lamMax u ∈ Delta6)
    (hlamMax_ge : ∀ u, ∀ lam' ∈ Delta6, gVal ρ lam' u ≤ gVal ρ (lamMax u) u)
    (hPsi_cont : Continuous fun u => gVal ρ (lamMax u) u)
    {u0 : ℝ} (hu0_neg : u0 < 0)
    (hglobal_min : ∀ u ≤ 0, gVal ρ (lamMax u0) u0 ≤ gVal ρ (lamMax u) u) :
    ∃ lamR ∈ Delta6, gVal ρ lamR u0 = gVal ρ (lamMax u0) u0 ∧ 0 ≤ gDeriv ρ lamR u0 := by
  let seqU (n : ℕ) : ℝ := u0 + (-u0) / ((n : ℝ) + 2)
  have hderiv_ge : ∀ n, 0 ≤ gDeriv ρ (lamMax (seqU n)) (seqU n) := by
    intro n
    have hpos_step : 0 < (-u0) / ((n : ℝ) + 2) := div_pos (by linarith only [hu0_neg]) (by positivity)
    have hle0 : seqU n ≤ 0 := by
      dsimp [seqU]
      have h1 : (-u0) / ((n : ℝ) + 2) ≤ -u0 :=
        div_le_self (by linarith only [hu0_neg]) (by linarith only [Nat.cast_nonneg (α := ℝ) n])
      linarith only [h1]
    have hmin := hglobal_min (seqU n) hle0
    have hle_u0 := hlamMax_ge u0 (lamMax (seqU n)) (hlamMax_mem (seqU n))
    have htan := tangent_le_of_monotone_deriv (hasDerivAt_gVal hρ (hlamMax_mem (seqU n)))
      (monotone_gDeriv hρ (hlamMax_mem (seqU n))) (seqU n) u0
    have hdiff_neg : u0 - seqU n < 0 := by dsimp [seqU]; linarith only [hpos_step]
    have hprod : gDeriv ρ (lamMax (seqU n)) (seqU n) * (u0 - seqU n) ≤ 0 := by
      linarith only [hmin, hle_u0, htan]
    exact nonneg_of_mul_nonpos_left hprod hdiff_neg
  rcases isCompact_Delta6.tendsto_subseq (fun n => hlamMax_mem (seqU n)) with
    ⟨lamR, hlamR, φ, hφ_mono, hφ_lim⟩
  have hU_lim : Tendsto (fun n => seqU (φ n)) atTop (nhds u0) := by
    have h0 : Tendsto (fun n : ℕ => (-u0) / ((φ n : ℝ) + 2)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat).comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 2)) atTop (nhds 0) := by
        have hcomp := h1.comp hφ_mono.tendsto_atTop
        have heq : (fun n : ℕ => (1 : ℝ) / (((φ n + 1 : ℕ) : ℝ) + 1)) =
            (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 2)) := by
          funext n; push_cast; ring
        rwa [← heq]
      have h3 : Tendsto (fun n : ℕ => (-u0) * ((1 : ℝ) / ((φ n : ℝ) + 2))) atTop (nhds ((-u0) * 0)) :=
        tendsto_const_nhds.mul h2
      have heq3 : (fun n : ℕ => (-u0) * ((1 : ℝ) / ((φ n : ℝ) + 2))) =
          (fun n : ℕ => (-u0) / ((φ n : ℝ) + 2)) := by funext n; ring
      rw [heq3, mul_zero] at h3
      exact h3
    have h4 : Tendsto (fun n : ℕ => u0 + (-u0) / ((φ n : ℝ) + 2)) atTop (nhds (u0 + 0)) :=
      tendsto_const_nhds.add h0
    simpa only [add_zero] using h4
  have hpair_lim : Tendsto (fun n => (lamMax (seqU (φ n)), seqU (φ n))) atTop (nhds (lamR, u0)) :=
    hφ_lim.prodMk_nhds hU_lim
  have hpair_w : Tendsto (fun n => (lamMax (seqU (φ n)), seqU (φ n))) atTop
      (nhdsWithin (lamR, u0) (Delta6 ×ˢ Set.univ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair_lim
      (Eventually.of_forall fun n => ⟨hlamMax_mem (seqU (φ n)), trivial⟩)
  have hg_lim : Tendsto (fun n => gVal ρ (lamMax (seqU (φ n))) (seqU (φ n))) atTop (nhds (gVal ρ lamR u0)) :=
    (continuousOn_gVal_joint hρ (lamR, u0) ⟨hlamR, trivial⟩).tendsto.comp hpair_w
  have hPsi_lim : Tendsto (fun n => gVal ρ (lamMax (seqU (φ n))) (seqU (φ n))) atTop
      (nhds (gVal ρ (lamMax u0) u0)) :=
    (hPsi_cont.tendsto u0).comp hU_lim
  have heq_val : gVal ρ lamR u0 = gVal ρ (lamMax u0) u0 := tendsto_nhds_unique hg_lim hPsi_lim
  have hd_lim : Tendsto (fun n => gDeriv ρ (lamMax (seqU (φ n))) (seqU (φ n))) atTop
      (nhds (gDeriv ρ lamR u0)) :=
    (continuousOn_gDeriv_joint hρ (lamR, u0) ⟨hlamR, trivial⟩).tendsto.comp hpair_w
  have hd_ge : 0 ≤ gDeriv ρ lamR u0 := ge_of_tendsto hd_lim (Eventually.of_forall fun n => hderiv_ge (φ n))
  exact ⟨lamR, hlamR, heq_val, hd_ge⟩

private lemma convex_minimax_single {ρ : Fin 243 → ℝ} (hρ : IsDistNE ρ) :
    ∃ lam ∈ Delta6, ∀ u ≤ 0, deltaUB ≤ gVal ρ lam u := by
  have hDne : Delta6.Nonempty :=
    ⟨fun k => if k = 0 then 1 else 0, fun k => by dsimp; split_ifs <;> norm_num, by simp⟩
  have hmax : ∀ u : ℝ, ∃ lam ∈ Delta6, ∀ lam' ∈ Delta6, gVal ρ lam' u ≤ gVal ρ lam u := by
    intro u
    have hcont : ContinuousOn (fun lam => gVal ρ lam u) Delta6 := by
      have heq : (fun lam : Fin 6 → ℝ => gVal ρ lam u) =
          fun lam => (∑ s : Fin 243, ρ s * Real.log (Qval lam s (Real.exp u))) - rUB * u :=
        funext fun lam => gVal_def ρ lam u
      rw [heq]
      refine (contOn_finset_sum _ _ fun s _ => ?_).sub continuousOn_const
      by_cases h0 : ρ s = 0
      · simp only [h0, zero_mul]; exact continuousOn_const
      · rcases hρ.2.1 s h0 with ⟨hs, hne⟩
        have hQ : Continuous (fun lam : Fin 6 → ℝ => Qval lam s (Real.exp u)) := by
          have heq' : (fun lam : Fin 6 → ℝ => Qval lam s (Real.exp u)) =
              fun lam => ∑ j : Fin 6, (∑ k : Fin 6, lam k * ((qCoeffInt k s j : ℝ) / 100000000)) *
                (Real.exp u) ^ j.val := by
            funext lam
            rw [Qval_eq_sum_Qcoeff]
            refine Finset.sum_congr rfl fun j _ => by rw [Qcoeff_def]
          rw [heq']
          exact cont_finset_sum _ _ fun j _ =>
            (cont_finset_sum _ _ fun k _ => (continuous_apply k).mul continuous_const).mul continuous_const
        exact continuousOn_const.mul (hQ.continuousOn.log fun lam hlam =>
          (Qval_pos hlam s hs hne (Real.exp_pos u).le).ne')
    rcases isCompact_Delta6.exists_isMaxOn hDne hcont with ⟨lam, hlam, hmx⟩
    exact ⟨lam, hlam, fun lam' hlam' => hmx hlam'⟩
  choose lamMax hlamMax_mem hlamMax_ge using hmax
  let Psi (u : ℝ) : ℝ := gVal ρ (lamMax u) u
  have hPsi_ge : ∀ u ≤ 0, deltaUB ≤ Psi u := by
    intro u hu
    have hy0 : 0 < Real.exp u := Real.exp_pos u
    have hy1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu
    rcases claim1_exists_lam hy0 hy1 with ⟨lam, hlam, hQ⟩
    have h1 : deltaUB ≤ gVal ρ lam u := by
      rw [gVal_def]
      have hterm : ∀ s : Fin 243, ρ s * (deltaUB + rUB * u) ≤ ρ s * Real.log (Qval lam s (Real.exp u)) := by
        intro s
        by_cases h0 : ρ s = 0
        · simp [h0]
        · rcases hρ.2.1 s h0 with ⟨hs, hne⟩
          refine mul_le_mul_of_nonneg_left ?_ (hρ.1 s)
          have hle := hQ s hs hne
          have hlog := Real.log_le_log (mul_pos (by dsimp [cMargin]; norm_num) (Real.rpow_pos_of_pos hy0 _)) hle
          rw [Real.log_mul (by dsimp [cMargin]; norm_num) (Real.rpow_pos_of_pos hy0 _).ne',
            Real.log_rpow hy0, Real.log_exp] at hlog
          dsimp [deltaUB]; linarith only [hlog]
      calc deltaUB = (∑ s : Fin 243, ρ s * (deltaUB + rUB * u)) - rUB * u := by
            rw [← Finset.sum_mul, hρ.2.2, one_mul]; ring
        _ ≤ (∑ s : Fin 243, ρ s * Real.log (Qval lam s (Real.exp u))) - rUB * u :=
            sub_le_sub_right (Finset.sum_le_sum fun s _ => hterm s) _
    exact h1.trans (hlamMax_ge u lam hlam)
  have hlip : ∀ u v : ℝ, |Psi u - Psi v| ≤ 6 * |u - v| := by
    have hglip : ∀ lam ∈ Delta6, ∀ u v : ℝ, |gVal ρ lam u - gVal ρ lam v| ≤ 6 * |u - v| := by
      intro lam hlam u v
      rcases eq_or_ne u v with rfl | hne
      · simp
      · have hpair : ∀ a b : ℝ, a < b → |gVal ρ lam b - gVal ρ lam a| ≤ 6 * (b - a) := by
          intro a b hab
          have hcont : ContinuousOn (gVal ρ lam) (Set.Icc a b) :=
            fun x _ => (hasDerivAt_gVal hρ hlam x).continuousAt.continuousWithinAt
          rcases exists_hasDerivAt_eq_slope (gVal ρ lam) (gDeriv ρ lam) hab hcont
            (fun x _ => hasDerivAt_gVal hρ hlam x) with ⟨c, _, hslope⟩
          have habs := abs_gDeriv_le hρ hlam c
          rw [hslope, abs_div, abs_of_pos (sub_pos.mpr hab), div_le_iff₀ (sub_pos.mpr hab)] at habs
          exact habs
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [abs_sub_comm (gVal ρ lam u), abs_sub_comm u v, abs_of_pos (sub_pos.mpr hlt)]
          exact hpair u v hlt
        · rw [abs_of_pos (sub_pos.mpr hgt)]
          exact hpair v u hgt
    intro u v
    rw [abs_le]
    constructor
    · have h1 : Psi v - Psi u ≤ gVal ρ (lamMax v) v - gVal ρ (lamMax v) u :=
        sub_le_sub_left (hlamMax_ge u (lamMax v) (hlamMax_mem v)) _
      have h2 := (abs_le.mp (hglip (lamMax v) (hlamMax_mem v) v u)).2
      rw [abs_sub_comm] at h2
      linarith only [h1, h2]
    · have h1 : Psi u - Psi v ≤ gVal ρ (lamMax u) u - gVal ρ (lamMax u) v :=
        sub_le_sub_left (hlamMax_ge v (lamMax u) (hlamMax_mem u)) _
      have h2 := (abs_le.mp (hglip (lamMax u) (hlamMax_mem u) u v)).2
      linarith only [h1, h2]
  have hPsi_cont : Continuous Psi :=
    (LipschitzWith.of_dist_le_mul (K := 6) fun u v => by simpa [Real.dist_eq] using hlip u v).continuous
  let uMin : ℝ := min (-1) ((Real.log (1 / 20) - Psi 0 - 1) / rUB)
  have huMin_le : uMin ≤ 0 := (min_le_left _ _).trans (by norm_num)
  rcases isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr huMin_le) hPsi_cont.continuousOn with
    ⟨u0, ⟨_, hu0_hi⟩, hu0_min⟩
  have hglobal_min : ∀ u ≤ 0, Psi u0 ≤ Psi u := by
    intro u hu
    by_cases hge : uMin ≤ u
    · exact hu0_min ⟨hge, hu⟩
    · push Not at hge
      have h1 : Psi u0 ≤ Psi 0 := hu0_min ⟨huMin_le, le_rfl⟩
      have h2 : Psi 0 + 1 ≤ Psi u := by
        have hlam0 := hlamMax_mem u
        have hgl : Real.log (1 / 20) - rUB * u ≤ gVal ρ (lamMax u) u := by
          rw [gVal_def]
          refine sub_le_sub_right ?_ _
          calc Real.log (1 / 20) = ∑ s : Fin 243, ρ s * Real.log (1 / 20) := by
                rw [← Finset.sum_mul, hρ.2.2, one_mul]
            _ ≤ ∑ s : Fin 243, ρ s * Real.log (Qval (lamMax u) s (Real.exp u)) := by
                refine Finset.sum_le_sum fun s _ => ?_
                by_cases h0 : ρ s = 0
                · simp [h0]
                · rcases hρ.2.1 s h0 with ⟨hs, hne⟩
                  exact mul_le_mul_of_nonneg_left
                    (Real.log_le_log (by norm_num) (Qval_ge_inv20 hlam0 s hs hne (Real.exp_pos u).le))
                    (hρ.1 s)
        have hlt_r : u < (Real.log (1 / 20) - Psi 0 - 1) / rUB := lt_of_lt_of_le hge (min_le_right _ _)
        have hr_pos : 0 < rUB := by dsimp [rUB]; norm_num
        rw [lt_div_iff₀ hr_pos] at hlt_r
        linarith only [hgl, hlt_r]
      linarith only [h1, h2]
  rcases convex_minimax_left hρ hlamMax_mem hlamMax_ge hPsi_cont hu0_hi hglobal_min with
    ⟨lamL, hlamL, hvalL, hderL⟩
  by_cases hu0_zero : u0 = 0
  · refine ⟨lamL, hlamL, fun u hu => ?_⟩
    have htan := tangent_le_of_monotone_deriv (hasDerivAt_gVal hρ hlamL) (monotone_gDeriv hρ hlamL) u0 u
    have hge := hPsi_ge u0 hu0_hi
    rw [hu0_zero] at htan hvalL hderL hge
    nlinarith only [htan, hvalL, hderL, hge, hu]
  · have hu0_neg : u0 < 0 := lt_of_le_of_ne hu0_hi hu0_zero
    rcases convex_minimax_right hρ hlamMax_mem hlamMax_ge hPsi_cont hu0_neg hglobal_min with
      ⟨lamR, hlamR, hvalR, hderR⟩
    by_cases hEq0 : gDeriv ρ lamR u0 - gDeriv ρ lamL u0 = 0
    · have h0 : gDeriv ρ lamL u0 = 0 := by linarith
      refine ⟨lamL, hlamL, fun u _ => ?_⟩
      have htan := tangent_le_of_monotone_deriv (hasDerivAt_gVal hρ hlamL) (monotone_gDeriv hρ hlamL) u0 u
      have hge := hPsi_ge u0 hu0_hi
      rw [hvalL, h0, zero_mul, add_zero] at htan
      linarith
    · have hden_pos : 0 < gDeriv ρ lamR u0 - gDeriv ρ lamL u0 :=
        lt_of_le_of_ne (by linarith) (Ne.symm hEq0)
      let θ : ℝ := gDeriv ρ lamR u0 / (gDeriv ρ lamR u0 - gDeriv ρ lamL u0)
      have hθ0 : 0 ≤ θ := div_nonneg hderR hden_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
      have hmix_der : θ * gDeriv ρ lamL u0 + (1 - θ) * gDeriv ρ lamR u0 = 0 := by
        dsimp [θ]; field_simp [hden_pos.ne']; ring
      let lamS : Fin 6 → ℝ := fun k => θ * lamL k + (1 - θ) * lamR k
      have hlamS : lamS ∈ Delta6 := by
        refine ⟨fun k => add_nonneg (mul_nonneg hθ0 (hlamL.1 k)) (mul_nonneg (by linarith) (hlamR.1 k)), ?_⟩
        dsimp [lamS]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlamL.2, hlamR.2]
        ring
      refine ⟨lamS, hlamS, fun u _ => ?_⟩
      have hconc : θ * gVal ρ lamL u + (1 - θ) * gVal ρ lamR u ≤ gVal ρ lamS u := by
        rw [gVal_def, gVal_def, gVal_def]
        have hsum : θ * (∑ s : Fin 243, ρ s * Real.log (Qval lamL s (Real.exp u))) +
            (1 - θ) * (∑ s : Fin 243, ρ s * Real.log (Qval lamR s (Real.exp u))) ≤
            ∑ s : Fin 243, ρ s * Real.log (Qval lamS s (Real.exp u)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases h0 : ρ s = 0
          · simp [h0]
          · rcases hρ.2.1 s h0 with ⟨hs, hne⟩
            have hQlin : Qval lamS s (Real.exp u) =
                θ * Qval lamL s (Real.exp u) + (1 - θ) * Qval lamR s (Real.exp u) := by
              rw [Qval_eq_sum_Qcoeff, Qval_eq_sum_Qcoeff, Qval_eq_sum_Qcoeff]
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Qcoeff_def, Qcoeff_def, Qcoeff_def]
              dsimp [lamS]
              simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
              ring
            rw [hQlin]
            have hposL : 0 < Qval lamL s (Real.exp u) :=
              Qval_pos hlamL s hs hne (Real.exp_pos u).le
            have hposR : 0 < Qval lamR s (Real.exp u) :=
              Qval_pos hlamR s hs hne (Real.exp_pos u).le
            have hlc := log_concave_two hθ0 hθ1 hposL hposR
            have hmul := mul_le_mul_of_nonneg_left hlc (hρ.1 s)
            linarith
        linarith
      have htanL := tangent_le_of_monotone_deriv (hasDerivAt_gVal hρ hlamL) (monotone_gDeriv hρ hlamL) u0 u
      have htanR := tangent_le_of_monotone_deriv (hasDerivAt_gVal hρ hlamR) (monotone_gDeriv hρ hlamR) u0 u
      have hge := hPsi_ge u0 hu0_hi
      have hcomb : Psi u0 ≤ θ * gVal ρ lamL u + (1 - θ) * gVal ρ lamR u := by
        have h1 := mul_le_mul_of_nonneg_left htanL hθ0
        have h2 := mul_le_mul_of_nonneg_left htanR (by linarith : 0 ≤ 1 - θ)
        rw [hvalL] at h1; rw [hvalR] at h2
        calc Psi u0 = θ * Psi u0 + (1 - θ) * Psi u0 +
              (θ * gDeriv ρ lamL u0 + (1 - θ) * gDeriv ρ lamR u0) * (u - u0) := by
              rw [hmix_der]; ring
          _ = θ * (Psi u0 + gDeriv ρ lamL u0 * (u - u0)) +
              (1 - θ) * (Psi u0 + gDeriv ρ lamR u0 * (u - u0)) := by ring
          _ ≤ θ * gVal ρ lamL u + (1 - θ) * gVal ρ lamR u := by linarith
      linarith

private lemma abs_log_sub_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / c := by
  have ha0 : 0 < a := lt_of_lt_of_le hc ha
  have hb0 : 0 < b := lt_of_lt_of_le hc hb
  rw [abs_le]
  constructor
  · have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [Real.log_div hb0.ne' ha0.ne'] at h1
    have h2 : (b - a) / a ≤ |a - b| / c := by
      have hba : b - a ≤ |a - b| := by rw [abs_sub_comm]; exact le_abs_self _
      calc (b - a) / a ≤ |a - b| / a := div_le_div_of_nonneg_right hba ha0.le
        _ ≤ |a - b| / c := div_le_div_of_nonneg_left (abs_nonneg _) hc ha
    have h3 : b / a - 1 = (b - a) / a := by field_simp [ha0.ne']
    linarith
  · have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    rw [Real.log_div ha0.ne' hb0.ne'] at h1
    have h2 : (a - b) / b ≤ |a - b| / c := by
      calc (a - b) / b ≤ |a - b| / b := div_le_div_of_nonneg_right (le_abs_self _) hb0.le
        _ ≤ |a - b| / c := div_le_div_of_nonneg_left (abs_nonneg _) hc hb
    have h3 : a / b - 1 = (a - b) / b := by field_simp [hb0.ne']
    linarith

private lemma exists_finite_decoders :
    ∃ G : Finset (Fin 6 → ℝ), G.Nonempty ∧ (∀ lam ∈ G, lam ∈ Delta6) ∧
      ∀ ρ : Fin 243 → ℝ, IsDistNE ρ → ∃ lam ∈ G, ∀ u ≤ 0, deltaUB / 2 ≤ gVal ρ lam u := by
  let ε : ℝ := deltaUB / 60000
  have hε : 0 < ε := div_pos deltaUB_pos (by norm_num)
  have hcov : Delta6 ⊆ ⋃ lam ∈ Delta6, Metric.ball lam ε := fun lam hlam =>
    Set.mem_biUnion hlam (Metric.mem_ball_self hε)
  rcases isCompact_Delta6.elim_finite_subcover_image (fun _ _ => Metric.isOpen_ball) hcov with
    ⟨G, hGsub, hGfin, hGcov⟩
  have hDne : Delta6.Nonempty :=
    ⟨fun k => if k = 0 then 1 else 0, fun k => by dsimp; split_ifs <;> norm_num, by simp⟩
  let Gf : Finset (Fin 6 → ℝ) := hGfin.toFinset
  have hGf_ne : Gf.Nonempty := by
    rcases hDne with ⟨x, hx⟩
    rcases Set.mem_iUnion₂.mp (hGcov hx) with ⟨lam, hlam, _⟩
    exact ⟨lam, hGfin.mem_toFinset.mpr hlam⟩
  refine ⟨Gf, hGf_ne, fun lam hlam => hGsub (hGfin.mem_toFinset.mp hlam), ?_⟩
  intro ρ hρ
  rcases convex_minimax_single hρ with ⟨lam0, hlam0, hg0⟩
  rcases Set.mem_iUnion₂.mp (hGcov hlam0) with ⟨lam, hlamG, hdist⟩
  have hlam : lam ∈ Delta6 := hGsub hlamG
  refine ⟨lam, hGfin.mem_toFinset.mpr hlamG, fun u hu => ?_⟩
  have hy0 : 0 < Real.exp u := Real.exp_pos u
  have hy1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu
  have hdiff : |gVal ρ lam0 u - gVal ρ lam u| ≤ deltaUB / 2 := by
    have h1 : gVal ρ lam0 u - gVal ρ lam u =
        ∑ s : Fin 243, ρ s * (Real.log (Qval lam0 s (Real.exp u)) - Real.log (Qval lam s (Real.exp u))) := by
      rw [gVal_def, gVal_def]
      rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [h1]
    calc |∑ s : Fin 243, ρ s * (Real.log (Qval lam0 s (Real.exp u)) - Real.log (Qval lam s (Real.exp u)))|
        ≤ ∑ s : Fin 243, |ρ s * (Real.log (Qval lam0 s (Real.exp u)) - Real.log (Qval lam s (Real.exp u)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : Fin 243, ρ s * (deltaUB / 2) := by
          refine Finset.sum_le_sum fun s _ => ?_
          by_cases h0 : ρ s = 0
          · simp [h0]
          · rcases hρ.2.1 s h0 with ⟨hs, hne⟩
            rw [abs_mul, abs_of_nonneg (hρ.1 s)]
            refine mul_le_mul_of_nonneg_left ?_ (hρ.1 s)
            have hQ0 := Qval_ge_inv20 hlam0 s hs hne hy0.le
            have hQ1 := Qval_ge_inv20 hlam s hs hne hy0.le
            have hlog := abs_log_sub_le (c := 1 / 20) (by norm_num) hQ0 hQ1
            have hQd : |Qval lam0 s (Real.exp u) - Qval lam s (Real.exp u)| ≤ 6 * 243 * ε := by
              have hlin : Qval lam0 s (Real.exp u) - Qval lam s (Real.exp u) =
                  ∑ k : Fin 6, (lam0 k - lam k) * Qval (fun j => if j = k then 1 else 0) s (Real.exp u) := by
                rw [Qval_eq_sum_Qcoeff, Qval_eq_sum_Qcoeff, ← Finset.sum_sub_distrib]
                have h2 : ∀ j : Fin 6, Qcoeff lam0 s j * (Real.exp u) ^ j.val - Qcoeff lam s j * (Real.exp u) ^ j.val =
                    ∑ k : Fin 6, (lam0 k - lam k) * (((qCoeffInt k s j : ℝ) / 100000000) * (Real.exp u) ^ j.val) := by
                  intro j; rw [Qcoeff_def, Qcoeff_def]
                  rw [← sub_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun k _ => by ring
                simp_rw [h2]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [← Finset.mul_sum, Qval_eq_sum_Qcoeff]
                apply congrArg ((lam0 k - lam k) * ·)
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Qcoeff_def]
                simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              rw [hlin]
              calc |∑ k : Fin 6, (lam0 k - lam k) * Qval (fun j => if j = k then 1 else 0) s (Real.exp u)|
                  ≤ ∑ k : Fin 6, |(lam0 k - lam k) * Qval (fun j => if j = k then 1 else 0) s (Real.exp u)| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _k : Fin 6, ε * 243 := by
                    refine Finset.sum_le_sum fun k _ => ?_
                    rw [abs_mul]
                    have hdk : |lam0 k - lam k| ≤ ε := by
                      have hlt := (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hdist) k
                      rw [Real.dist_eq] at hlt; exact hlt.le
                    have hek : (fun j : Fin 6 => if j = k then (1 : ℝ) else 0) ∈ Delta6 :=
                      ⟨fun j => by dsimp; split_ifs <;> norm_num, by simp⟩
                    have hQpos : 0 ≤ Qval (fun j => if j = k then 1 else 0) s (Real.exp u) :=
                      (by norm_num : (0 : ℝ) ≤ 1 / 20).trans (Qval_ge_inv20 hek s hs hne hy0.le)
                    rw [abs_of_nonneg hQpos]
                    exact mul_le_mul hdk (Qval_le_243 hek s hy0.le hy1) hQpos hε.le
                _ = 6 * 243 * ε := by simp; ring
            calc |Real.log (Qval lam0 s (Real.exp u)) - Real.log (Qval lam s (Real.exp u))|
                ≤ (6 * 243 * ε) / (1 / 20) := hlog.trans (div_le_div_of_nonneg_right hQd (by norm_num))
              _ ≤ deltaUB / 2 := by dsimp [ε]; linarith [deltaUB_pos]
      _ = deltaUB / 2 := by rw [← Finset.sum_mul, hρ.2.2, one_mul]
  have h0 := hg0 u hu
  have h1 := (abs_le.mp hdiff).2
  linarith

private lemma chebyshev_product_band {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : ι → Fin 243 → ℝ) (hnn : ∀ i t, 0 ≤ ν i t) (hsum : ∀ i, ∑ t : Fin 243, ν i t = 1)
    (Δ : ℝ) (hΔ : 0 < Δ) :
    1 - 25 * (Fintype.card ι : ℝ) / Δ ^ 2 ≤
      ∑ T : ι → Fin 243,
        if |((∑ i : ι, sSz (T i) : ℕ) : ℝ) - ∑ i : ι, ∑ t : Fin 243, ν i t * (sSz t : ℝ)| ≤ Δ
        then ∏ i : ι, ν i (T i) else 0 := by
  let μ (i : ι) : ℝ := ∑ t : Fin 243, ν i t * (sSz t : ℝ)
  let Z (i : ι) (t : Fin 243) : ℝ := (sSz t : ℝ) - μ i
  have hμ0 : ∀ i, 0 ≤ μ i := fun i =>
    Finset.sum_nonneg fun t _ => mul_nonneg (hnn i t) (Nat.cast_nonneg _)
  have hμ5 : ∀ i, μ i ≤ 5 := fun i => by
    calc μ i ≤ ∑ t : Fin 243, ν i t * 5 :=
          Finset.sum_le_sum fun t _ =>
            mul_le_mul_of_nonneg_left (by exact_mod_cast sSz_le_five t) (hnn i t)
      _ = 5 := by rw [← Finset.sum_mul, hsum i, one_mul]
  have hEZ : ∀ i, (∑ t : Fin 243, ν i t * Z i t) = 0 := fun i => by
    dsimp [Z, μ]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum i, one_mul]
    ring
  have hEZ2 : ∀ i, (∑ t : Fin 243, ν i t * (Z i t) ^ 2) ≤ 25 := fun i => by
    calc (∑ t : Fin 243, ν i t * (Z i t) ^ 2)
        ≤ ∑ t : Fin 243, ν i t * 25 := by
          refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hnn i t)
          have h1 : (0 : ℝ) ≤ (sSz t : ℝ) := Nat.cast_nonneg _
          have h2 : (sSz t : ℝ) ≤ 5 := by exact_mod_cast sSz_le_five t
          have h3 := hμ0 i; have h4 := hμ5 i
          dsimp [Z]; nlinarith
      _ = 25 := by rw [← Finset.sum_mul, hsum i, one_mul]
  have htot : (∑ T : ι → Fin 243, ∏ i : ι, ν i (T i)) = 1 := by
    rw [← Fintype.prod_sum]; simp [hsum]
  have hvar : (∑ T : ι → Fin 243, (∏ i : ι, ν i (T i)) * (∑ i : ι, Z i (T i)) ^ 2) ≤
      25 * (Fintype.card ι : ℝ) := by
    have hexp : ∀ T : ι → Fin 243,
        (∏ i : ι, ν i (T i)) * (∑ i : ι, Z i (T i)) ^ 2 =
        ∑ i : ι, ∑ j : ι, (∏ l : ι, ν l (T l)) * (Z i (T i) * Z j (T j)) := by
      intro T
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ i : ι,
        (∑ T : ι → Fin 243, ∑ j : ι, (∏ l : ι, ν l (T l)) * (Z i (T i) * Z j (T j))) =
        ∑ t : Fin 243, ν i t * (Z i t) ^ 2 := by
      intro i
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · have hprod : (∑ T : ι → Fin 243, (∏ l : ι, ν l (T l)) * (Z i (T i) * Z i (T i))) =
            ∏ l : ι, ∑ t : Fin 243, if l = i then ν l t * (Z l t) ^ 2 else ν l t := by
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte]
          have hrest : (∏ l ∈ Finset.univ.erase i, if l = i then ν l (T l) * Z l (T l) ^ 2 else ν l (T l)) =
              ∏ l ∈ Finset.univ.erase i, ν l (T l) :=
            Finset.prod_congr rfl fun l hl => ite_eq_right_iff.mpr fun h => ((Finset.mem_erase.mp hl).1 h).elim
          rw [hrest]; ring
        rw [hprod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have hrest : (∏ l ∈ Finset.univ.erase i, ∑ t : Fin 243,
            if l = i then ν l t * Z l t ^ 2 else ν l t) = 1 :=
          Finset.prod_eq_one fun l hl => by
            have hne := (Finset.mem_erase.mp hl).1
            simp only [hne, ↓reduceIte, hsum l]
        rw [hrest, mul_one]
        simp only [↓reduceIte]
      · intro j _ hji
        have hprod : (∑ T : ι → Fin 243, (∏ l : ι, ν l (T l)) * (Z i (T i) * Z j (T j))) =
            ∏ l : ι, ∑ t : Fin 243,
              if l = i then ν l t * Z l t else if l = j then ν l t * Z l t else ν l t := by
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun T _ => ?_
          have hji' : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ _ hji',
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ _ hji']
          simp only [↓reduceIte, hji]
          have hrest : (∏ l ∈ (Finset.univ.erase i).erase j,
              if l = i then ν l (T l) * Z l (T l) else if l = j then ν l (T l) * Z l (T l) else ν l (T l)) =
              ∏ l ∈ (Finset.univ.erase i).erase j, ν l (T l) :=
            Finset.prod_congr rfl fun l hl => by
              have h1 := Finset.mem_erase.mp hl
              have h2 := Finset.mem_erase.mp h1.2
              simp [h1.1, h2.1]
          rw [hrest]; ring
        rw [hprod]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [hEZ i]
      · intro h; exact (h (Finset.mem_univ i)).elim
    simp_rw [hinner]
    calc (∑ i : ι, ∑ t : Fin 243, ν i t * (Z i t) ^ 2) ≤ ∑ _i : ι, (25 : ℝ) :=
          Finset.sum_le_sum fun i _ => hEZ2 i
      _ = 25 * (Fintype.card ι : ℝ) := by simp [mul_comm]
  have hZeq : ∀ T : ι → Fin 243,
      ((∑ i : ι, sSz (T i) : ℕ) : ℝ) - ∑ i : ι, μ i = ∑ i : ι, Z i (T i) := fun T => by
    dsimp [Z]; rw [Finset.sum_sub_distrib, Nat.cast_sum]
  have htail : Δ ^ 2 * (∑ T : ι → Fin 243,
      if Δ < |((∑ i : ι, sSz (T i) : ℕ) : ℝ) - ∑ i : ι, μ i| then ∏ i : ι, ν i (T i) else 0) ≤
      25 * (Fintype.card ι : ℝ) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ T : ι → Fin 243, (∏ i : ι, ν i (T i)) * (∑ i : ι, Z i (T i)) ^ 2 := by
          refine Finset.sum_le_sum fun T _ => ?_
          have hPnn : 0 ≤ ∏ i : ι, ν i (T i) := Finset.prod_nonneg fun i _ => hnn i (T i)
          split_ifs with hgt
          · rw [hZeq T] at hgt
            have hsq : Δ ^ 2 ≤ (∑ i : ι, Z i (T i)) ^ 2 := by
              rw [← sq_abs (∑ i : ι, Z i (T i))]
              exact pow_le_pow_left₀ hΔ.le hgt.le 2
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsq hPnn
          · rw [mul_zero]; exact mul_nonneg hPnn (sq_nonneg _)
      _ ≤ 25 * (Fintype.card ι : ℝ) := hvar
  have hsplit : (∑ T : ι → Fin 243,
        if |((∑ i : ι, sSz (T i) : ℕ) : ℝ) - ∑ i : ι, μ i| ≤ Δ then ∏ i : ι, ν i (T i) else 0) +
      (∑ T : ι → Fin 243,
        if Δ < |((∑ i : ι, sSz (T i) : ℕ) : ℝ) - ∑ i : ι, μ i| then ∏ i : ι, ν i (T i) else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← htot]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hle : |((∑ i : ι, sSz (T i) : ℕ) : ℝ) - ∑ i : ι, μ i| ≤ Δ
    · rw [ite_eq_left_iff.mpr fun h => (h hle).elim,
        ite_eq_right_iff.mpr fun h => (not_lt_of_ge hle h).elim, add_zero]
    · have hgt : Δ < |((∑ i : ι, sSz (T i) : ℕ) : ℝ) - ∑ i : ι, μ i| := lt_of_not_ge hle
      rw [ite_eq_right_iff.mpr fun h => (hle h).elim,
        ite_eq_left_iff.mpr fun h => (h hgt).elim, zero_add]
  have hdiv : (∑ T : ι → Fin 243,
      if Δ < |((∑ i : ι, sSz (T i) : ℕ) : ℝ) - ∑ i : ι, μ i| then ∏ i : ι, ν i (T i) else 0) ≤
      25 * (Fintype.card ι : ℝ) / Δ ^ 2 := (le_div_iff₀ (sq_pos_of_pos hΔ)).mpr (by linarith)
  linarith

private noncomputable def rFinal : ℝ := 66748995 / 100000000

private lemma exp_twelve_gt : (50000 : ℝ) ≤ Real.exp 12 := by
  have h1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
    norm_num at hs ⊢; linarith
  calc (50000 : ℝ) ≤ (8 / 3 : ℝ) ^ 12 := by norm_num
    _ ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by norm_num) h1 12
    _ = Real.exp ((12 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 12).symm
    _ = Real.exp 12 := by norm_num

private lemma exists_large_pCov_sum
    {n k : ℕ} {G : Finset (Fin 6 → ℝ)} (hGmem : ∀ lam ∈ G, lam ∈ Delta6)
    (hGcov : ∀ ρ : Fin 243 → ℝ, IsDistNE ρ → ∃ lam ∈ G, ∀ u ≤ 0, deltaUB / 2 ≤ gVal ρ lam u)
    {eps eta : ℝ} (heps : 0 < eps) (heta : 0 < eta)
    (heta_le1 : eta ≤ eps / 2) (heta_le2 : eta ≤ deltaUB / 48)
    (hn_pos : 0 < n) (hn2 : 300 / (eta ^ 2 * rUB) < (n : ℝ)) (hn4 : 20 / rUB + 1 < (n : ℝ))
    (hrn_ge : rUB * (n : ℝ) + (eps / 2) * (n : ℝ) ≤ (k : ℝ))
    (S : Fin n → Fin 243) (hSr : ∀ i, sReal (S i) = true) (hsmall : k < ∑ i : Fin n, sSz (S i)) :
    ∃ lam ∈ G, (1 / 2) * Real.exp ((deltaUB / 4 * (rUB / 6)) * (n : ℝ)) ≤
      ∑ T : {T : Fin n → Fin 243 // ∑ i, sSz (T i) ≤ k},
        if (∀ i, sSub (T.val i) (S i) = true) then ∏ i : Fin n, pCov lam (T.val i) (S i) else 0 := by
  classical
  have hrUB_pos : 0 < rUB := by dsimp [rUB]; norm_num
  let I : Finset (Fin n) := Finset.univ.filter fun i => S i ≠ 0
  let m : ℕ := I.card
  have h5m : k < 5 * m := by
    have hsum_I : ∑ i : Fin n, sSz (S i) ≤ 5 * m := by
      calc ∑ i : Fin n, sSz (S i)
          = ∑ i ∈ I, sSz (S i) := by
            symm; refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi => ?_
            have : S i = 0 := by simpa [I] using hi
            rw [this, sSz_zero]
        _ ≤ ∑ _i ∈ I, 5 := Finset.sum_le_sum fun i _ => sSz_le_five (S i)
        _ = 5 * m := by simp [m, mul_comm]
    omega
  have hm_pos : 0 < m := by omega
  have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by
    have : I.card ≤ Fintype.card (Fin n) := Finset.card_le_univ I
    simpa [m] using (Nat.cast_le (α := ℝ)).mpr this
  have hm_ge : (rUB / 6) * (n : ℝ) ≤ (m : ℝ) := by
    have hk1 : (k : ℝ) < 5 * (m : ℝ) := by exact_mod_cast h5m
    have h2 : 1 < (rUB / 6) * (n : ℝ) := by
      have : 20 < (n : ℝ) * rUB := (div_lt_iff₀ hrUB_pos).mp (by linarith : 20 / rUB < (n : ℝ))
      linarith
    have h3 : 0 < eps / 2 * (n : ℝ) := mul_pos (half_pos heps) (Nat.cast_pos.mpr hn_pos)
    linarith
  let ρ (s : Fin 243) : ℝ := ((I.filter fun i => S i = s).card : ℝ) / (m : ℝ)
  have hρ : IsDistNE ρ := by
    refine ⟨fun s => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_, ?_⟩
    · intro s hne
      have hcard : 0 < (I.filter fun i => S i = s).card := by
        by_contra hc; push Not at hc
        have h0 : (I.filter fun i => S i = s).card = 0 := Nat.eq_zero_of_le_zero hc
        exact hne (by simp [ρ, h0])
      rcases Finset.card_pos.mp hcard with ⟨i, hi⟩
      rcases Finset.mem_filter.mp hi with ⟨hiI, rfl⟩
      exact ⟨hSr i, (Finset.mem_filter.mp hiI).2⟩
    · dsimp [ρ]
      rw [← Finset.sum_div, ← Nat.cast_sum]
      have hpart : (∑ s : Fin 243, (I.filter fun i => S i = s).card) = I.card := by
        rw [← Finset.card_biUnion]
        · apply congrArg Finset.card
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          exact ⟨fun ⟨_, hi, _⟩ => hi, fun hi => ⟨S i, hi, rfl⟩⟩
        · intro a _ b _ hab
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro i ha hb
          exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
      rw [hpart]
      exact div_self (Nat.cast_ne_zero.mpr hm_pos.ne')
  rcases hGcov ρ hρ with ⟨lam, hlamG, hglam⟩
  have hlam : lam ∈ Delta6 := hGmem lam hlamG
  let μTot (y : ℝ) : ℝ := ∑ i ∈ I, Qderiv lam (S i) y / Qval lam (S i) y
  have hex_y : ∃ y : ℝ, 0 < y ∧ y ≤ 1 ∧
      ((y = 1 ∧ μTot 1 ≤ rUB * (m : ℝ)) ∨ (y < 1 ∧ μTot y = rUB * (m : ℝ))) := by
    by_cases h1 : μTot 1 ≤ rUB * (m : ℝ)
    · exact ⟨1, zero_lt_one, le_rfl, Or.inl ⟨rfl, h1⟩⟩
    · push Not at h1
      have h0 : μTot 0 = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hD0 : Qderiv lam (S i) 0 = 0 := by
          dsimp [Qderiv]
          refine Finset.sum_eq_zero fun j _ => ?_
          rcases j with ⟨_ | j', _⟩ <;> simp
        simp [hD0]
      have hcont : ContinuousOn μTot (Set.Icc (0 : ℝ) 1) := by
        refine contOn_finset_sum _ _ fun i hi => ?_
        have hne : S i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hQc : ContinuousOn (Qval lam (S i)) (Set.Icc 0 1) := by
          have : Qval lam (S i) = fun y => ∑ j : Fin 6, Qcoeff lam (S i) j * y ^ j.val :=
            funext (Qval_eq_sum_Qcoeff lam (S i))
          rw [this]; exact (cont_finset_sum _ _ fun j _ => continuous_const.mul (continuous_pow _)).continuousOn
        have hDc : ContinuousOn (Qderiv lam (S i)) (Set.Icc 0 1) :=
          (cont_finset_sum _ _ fun j _ => continuous_const.mul (continuous_pow _)).continuousOn
        exact hDc.div hQc fun y hy =>
          (Qval_pos hlam (S i) (hSr i) hne hy.1).ne'
      have hmem : rUB * (m : ℝ) ∈ Set.Icc (μTot 0) (μTot 1) := by
        rw [h0]; exact ⟨mul_nonneg hrUB_pos.le (Nat.cast_nonneg _), h1.le⟩
      rcases intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont hmem with ⟨y, ⟨hy0, hy1⟩, hy_eq⟩
      have hy_pos : 0 < y := by
        rcases lt_or_eq_of_le hy0 with hlt | rfl
        · exact hlt
        · exfalso; rw [h0] at hy_eq
          have : 0 < rUB * (m : ℝ) := mul_pos hrUB_pos (Nat.cast_pos.mpr hm_pos)
          linarith
      have hy_lt : y < 1 := by
        rcases lt_or_eq_of_le hy1 with hlt | rfl
        · exact hlt
        · exfalso; linarith
      exact ⟨y, hy_pos, hy1, Or.inr ⟨hy_lt, hy_eq⟩⟩
  rcases hex_y with ⟨y, hy0, hy1, hy_case⟩
  let ν (i : I) (t : Fin 243) : ℝ :=
    (if sSub t (S i.val) then pCov lam t (S i.val) * y ^ (sSz t) else 0) / Qval lam (S i.val) y
  have hQpos_I : ∀ i : I, 0 < Qval lam (S i.val) y := fun i =>
    Qval_pos hlam (S i.val) (hSr i.val) (Finset.mem_filter.mp i.property).2 hy0.le
  have hν_nn : ∀ i t, 0 ≤ ν i t := fun i t =>
    div_nonneg (by split_ifs; exact mul_nonneg (pCov_nonneg hlam _ _) (pow_nonneg hy0.le _); exact le_rfl)
      (hQpos_I i).le
  have hν_sum : ∀ i : I, (∑ t : Fin 243, ν i t) = 1 := fun i => by
    dsimp [ν]; rw [← Finset.sum_div, ← Qval_def]; exact div_self (hQpos_I i).ne'
  have hν_mean : (∑ i : I, ∑ t : Fin 243, ν i t * (sSz t : ℝ)) = μTot y := by
    dsimp [μTot]
    rw [← Finset.sum_coe_sort I]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [ν]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    apply congrArg (· / Qval lam (S i.val) y)
    have hpart : (∑ t : Fin 243, (if sSub t (S i.val) then pCov lam t (S i.val) * y ^ sSz t else 0) * (sSz t : ℝ)) =
        ∑ j : Fin 6, (j.val : ℝ) * (∑ t : Fin 243, if sSub t (S i.val) && (sSz t == j.val) then pCov lam t (S i.val) else 0) * y ^ j.val := by
      have h1 : ∀ t : Fin 243,
          (if sSub t (S i.val) then pCov lam t (S i.val) * y ^ sSz t else 0) * (sSz t : ℝ) =
          ∑ j : Fin 6, (j.val : ℝ) * (if sSub t (S i.val) && (sSz t == j.val) then pCov lam t (S i.val) else 0) * y ^ j.val := by
        intro t
        have hlt : sSz t < 6 := Nat.lt_succ_of_le (sSz_le_five t)
        rw [Finset.sum_eq_single ⟨sSz t, hlt⟩]
        · cases sSub t (S i.val) <;> simp [mul_comm, mul_left_comm]
        · intro j _ hj
          have hne : (sSz t == j.val) = false := by
            simp only [beq_eq_false_iff_ne]; intro heq; exact hj (Fin.ext heq.symm)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [h1, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hpart]
    dsimp [Qderiv]
    refine Finset.sum_congr rfl fun j _ => by rw [sum_pCov_eq_Qcoeff]
  let Δ : ℝ := eta * (m : ℝ)
  have hΔ : 0 < Δ := mul_pos heta (Nat.cast_pos.mpr hm_pos)
  have hcheb := chebyshev_product_band ν hν_nn hν_sum Δ hΔ
  have hhalf : (1 : ℝ) / 2 ≤ 1 - 25 * (Fintype.card I : ℝ) / Δ ^ 2 := by
    have hcardI : (Fintype.card I : ℝ) = (m : ℝ) := by simp [m]
    rw [hcardI]
    have hdiv : 25 * (m : ℝ) / Δ ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hΔ)]
      have h1 : 300 < (n : ℝ) * (eta ^ 2 * rUB) :=
        (div_lt_iff₀ (mul_pos (sq_pos_of_pos heta) hrUB_pos)).mp hn2
      have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      have h2 : 50 < eta ^ 2 * (m : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hm_ge (sq_nonneg eta)
        linarith only [h1, hmul]
      dsimp [Δ]; nlinarith only [h2, hm0]
    linarith only [hdiv]
  have hband : (1 : ℝ) / 2 ≤
      ∑ T : I → Fin 243,
        if |((∑ i : I, sSz (T i) : ℕ) : ℝ) - μTot y| ≤ Δ then ∏ i : I, ν i (T i) else 0 := by
    rw [← hν_mean]; exact hhalf.trans hcheb
  have hQprod_ge : Real.exp ((m : ℝ) * (deltaUB / 2)) ≤
      (∏ i : I, Qval lam (S i.val) y) / y ^ (rUB * (m : ℝ)) := by
    have hgu := hglam (Real.log y) (Real.log_nonpos hy0.le hy1)
    have hsum_log : (∑ i : I, Real.log (Qval lam (S i.val) y)) - rUB * (m : ℝ) * Real.log y =
        (m : ℝ) * gVal ρ lam (Real.log y) := by
      rw [gVal_def]
      dsimp [ρ]
      rw [Real.exp_log hy0, mul_sub]
      apply congrArg₂ Sub.sub
      · rw [Finset.mul_sum]
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        have hgrp : (∑ s : Fin 243, (m : ℝ) * ((((I.filter fun i => S i = s).card : ℝ) / (m : ℝ)) *
            Real.log (Qval lam s y))) =
            ∑ s : Fin 243, ∑ i ∈ I.filter (fun i => S i = s), Real.log (Qval lam (S i) y) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← mul_assoc, mul_div_cancel₀ _ hm0]
          have hcongr : ∑ i ∈ I.filter (fun i => S i = s), Real.log (Qval lam (S i) y) =
              ∑ _i ∈ I.filter (fun i => S i = s), Real.log (Qval lam s y) :=
            Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        rw [hgrp, ← Finset.sum_biUnion, Finset.sum_attach I (fun i => Real.log (Qval lam (S i) y))]
        · apply Finset.sum_congr _ (fun _ _ => rfl)
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          exact ⟨fun hi => ⟨S i, hi, rfl⟩, fun ⟨_, hi, _⟩ => hi⟩
        · intro a _ b _ hab
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro i ha hb
          exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
      · ring
    have hge_log : (m : ℝ) * (deltaUB / 2) ≤ (∑ i : I, Real.log (Qval lam (S i.val) y)) - rUB * (m : ℝ) * Real.log y := by
      rw [hsum_log]
      exact mul_le_mul_of_nonneg_left hgu (Nat.cast_nonneg _)
    calc Real.exp ((m : ℝ) * (deltaUB / 2))
        ≤ Real.exp ((∑ i : I, Real.log (Qval lam (S i.val) y)) - rUB * (m : ℝ) * Real.log y) :=
          Real.exp_le_exp.mpr hge_log
      _ = (∏ i : I, Qval lam (S i.val) y) / y ^ (rUB * (m : ℝ)) := by
          rw [Real.exp_sub, Real.exp_sum, Real.rpow_def_of_pos hy0, mul_comm (Real.log y)]
          congr 1
          exact Finset.prod_congr rfl fun i _ => Real.exp_log (hQpos_I i)
  have hband_size : ∀ T : I → Fin 243,
      |((∑ i : I, sSz (T i) : ℕ) : ℝ) - μTot y| ≤ Δ →
      (∑ i : I, sSz (T i) ≤ k) ∧
      y ^ (∑ i : I, sSz (T i)) ≤ y ^ (rUB * (m : ℝ)) * Real.exp ((m : ℝ) * (deltaUB / 4)) := by
    intro T hTband
    have hmu_le : μTot y ≤ rUB * (m : ℝ) := by
      rcases hy_case with ⟨rfl, hle⟩ | ⟨_, heq⟩
      · exact hle
      · exact heq.le
    have hupper : ∑ i : I, sSz (T i) ≤ k := by
      have h1 : ((∑ i : I, sSz (T i) : ℕ) : ℝ) ≤ μTot y + Δ := by
        linarith only [(abs_le.mp hTband).2]
      have h2 : Δ ≤ (eps / 2) * (n : ℝ) := by
        dsimp [Δ]
        calc eta * (m : ℝ) ≤ (eps / 2) * (m : ℝ) :=
              mul_le_mul_of_nonneg_right (heta_le1) (Nat.cast_nonneg _)
          _ ≤ (eps / 2) * (n : ℝ) := mul_le_mul_of_nonneg_left hm_le_n (half_pos heps).le
      have h3 : rUB * (m : ℝ) ≤ rUB * (n : ℝ) := mul_le_mul_of_nonneg_left hm_le_n hrUB_pos.le
      exact_mod_cast (show ((∑ i : I, sSz (T i) : ℕ) : ℝ) ≤ (k : ℝ) by
        linarith only [h1, h2, h3, hmu_le, hrn_ge])
    refine ⟨hupper, ?_⟩
    rcases hy_case with ⟨rfl, _⟩ | ⟨hy_lt, hmu_eq⟩
    · simp [Real.one_rpow]
      exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg deltaUB_pos.le (by norm_num : (0 : ℝ) ≤ 4))
    · have hy_low : (1 : ℝ) / 50000 ≤ y := by
        have hle2 : μTot y ≤ 24300 * (m : ℝ) * y := by
          dsimp [μTot]
          calc (∑ i ∈ I, Qderiv lam (S i) y / Qval lam (S i) y)
              ≤ ∑ _i ∈ I, 24300 * y :=
                Finset.sum_le_sum fun i hi =>
                  Qratio_le_mul_y hlam (S i) (hSr i) (Finset.mem_filter.mp hi).2 hy0.le hy1
            _ = 24300 * (m : ℝ) * y := by simp [m]; ring
        rw [hmu_eq] at hle2
        have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
        have hle3 : rUB * (m : ℝ) ≤ (24300 * y) * (m : ℝ) := by
          calc rUB * (m : ℝ) ≤ 24300 * (m : ℝ) * y := hle2
            _ = (24300 * y) * (m : ℝ) := by ring
        have h3 : rUB ≤ 24300 * y := le_of_mul_le_mul_right hle3 hm0
        dsimp [rUB] at h3
        linarith only [h3]
      have hlo : rUB * (m : ℝ) - (deltaUB / 48) * (m : ℝ) ≤ ((∑ i : I, sSz (T i) : ℕ) : ℝ) := by
        have h1 : μTot y - Δ ≤ ((∑ i : I, sSz (T i) : ℕ) : ℝ) := by
          linarith only [(abs_le.mp hTband).1]
        have h2 : Δ ≤ (deltaUB / 48) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right (heta_le2) (Nat.cast_nonneg _)
        linarith only [h1, h2, hmu_eq]
      have hy_pow : y ^ (∑ i : I, sSz (T i)) = y ^ ((∑ i : I, sSz (T i) : ℕ) : ℝ) :=
        (Real.rpow_natCast y _).symm
      rw [hy_pow]
      calc y ^ ((∑ i : I, sSz (T i) : ℕ) : ℝ)
          ≤ y ^ (rUB * (m : ℝ) - (deltaUB / 48) * (m : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge hy0 hy1 hlo
        _ = y ^ (rUB * (m : ℝ)) * y ^ (-((deltaUB / 48) * (m : ℝ))) := by
            rw [sub_eq_add_neg, Real.rpow_add hy0]
        _ = y ^ (rUB * (m : ℝ)) * (1 / y) ^ ((deltaUB / 48) * (m : ℝ)) := by
            congr 1; rw [Real.rpow_neg hy0.le, one_div, Real.inv_rpow hy0.le]
        _ ≤ y ^ (rUB * (m : ℝ)) * (Real.exp 12) ^ ((deltaUB / 48) * (m : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hy0.le _)
            have hinv : 1 / y ≤ Real.exp 12 := by
              have : 1 / y ≤ 50000 := (div_le_iff₀ hy0).mpr (by linarith only [hy_low])
              exact this.trans exp_twelve_gt
            exact Real.rpow_le_rpow (by positivity) hinv
              (mul_nonneg (div_nonneg deltaUB_pos.le (by norm_num)) (Nat.cast_nonneg _))
        _ = y ^ (rUB * (m : ℝ)) * Real.exp ((m : ℝ) * (deltaUB / 4)) := by
            congr 1; rw [← Real.exp_mul]; congr 1; ring
  have hP_sum_ge : (1 / 2) * Real.exp ((m : ℝ) * (deltaUB / 4)) ≤
      ∑ T : {T : Fin n → Fin 243 // ∑ i, sSz (T i) ≤ k}, if (∀ i, sSub (T.val i) (S i) = true) then
        ∏ i : Fin n, pCov lam (T.val i) (S i)
      else 0 := by
    let bandSet : Finset (I → Fin 243) :=
      Finset.univ.filter fun T => |((∑ i : I, sSz (T i) : ℕ) : ℝ) - μTot y| ≤ Δ
    let extT (T : I → Fin 243) : Fin n → Fin 243 := fun i => if h : i ∈ I then T ⟨i, h⟩ else 0
    have hext_sz : ∀ T : I → Fin 243, ∑ i : Fin n, sSz (extT T i) = ∑ i : I, sSz (T i) := by
      intro T
      have h1 : ∑ i : Fin n, sSz (extT T i) = ∑ i ∈ I, sSz (extT T i) := by
        symm; refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi => ?_
        simp [extT, hi, sSz_zero]
      rw [h1, ← Finset.sum_coe_sort I]
      refine Finset.sum_congr rfl fun i _ => by simp [extT, i.property]
    have hstepA : (1 / 2) * (∏ i : I, Qval lam (S i.val) y) ≤
        ∑ T ∈ bandSet, if (∀ i : I, sSub (T i) (S i.val) = true) then
          (∏ i : I, pCov lam (T i) (S i.val)) * y ^ (∑ i : I, sSz (T i))
        else 0 := by
      have hQpos_prod : 0 < ∏ i : I, Qval lam (S i.val) y := Finset.prod_pos fun i _ => hQpos_I i
      calc (1 / 2) * (∏ i : I, Qval lam (S i.val) y)
          ≤ (∑ T ∈ bandSet, ∏ i : I, ν i (T i)) * (∏ i : I, Qval lam (S i.val) y) := by
            refine mul_le_mul_of_nonneg_right ?_ hQpos_prod.le
            simpa [bandSet, Finset.sum_filter] using hband
        _ = ∑ T ∈ bandSet, (∏ i : I, ν i (T i)) * (∏ i : I, Qval lam (S i.val) y) := Finset.sum_mul ..
        _ = ∑ T ∈ bandSet, if (∀ i : I, sSub (T i) (S i.val) = true) then
              (∏ i : I, pCov lam (T i) (S i.val)) * y ^ (∑ i : I, sSz (T i))
            else 0 := by
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [← Finset.prod_mul_distrib]
            have hfac : ∀ i : I, ν i (T i) * Qval lam (S i.val) y =
                if sSub (T i) (S i.val) then pCov lam (T i) (S i.val) * y ^ sSz (T i) else 0 := fun i =>
              div_mul_cancel₀ _ (hQpos_I i).ne'
            simp_rw [hfac]
            by_cases hsub : ∀ i : I, sSub (T i) (S i.val) = true
            · rw [ite_eq_left_iff.mpr fun hn => (hn hsub).elim]
              have : ∀ i : I, (if sSub (T i) (S i.val) then pCov lam (T i) (S i.val) * y ^ sSz (T i) else 0) =
                  pCov lam (T i) (S i.val) * y ^ sSz (T i) := fun i => by simp [hsub i]
              simp_rw [this, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
            · rw [ite_eq_right_iff.mpr fun hn => (hsub hn).elim]
              push Not at hsub; rcases hsub with ⟨i0, hi0⟩
              exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])
    have hstepB : (1 / 2) * Real.exp ((m : ℝ) * (deltaUB / 4)) ≤
        ∑ T ∈ bandSet, if (∀ i : I, sSub (T i) (S i.val) = true) then
          ∏ i : I, pCov lam (T i) (S i.val)
        else 0 := by
      let B : ℝ := y ^ (rUB * (m : ℝ)) * Real.exp ((m : ℝ) * (deltaUB / 4))
      have hBpos : 0 < B := mul_pos (Real.rpow_pos_of_pos hy0 _) (Real.exp_pos _)
      have h1 : (1 / 2) * (∏ i : I, Qval lam (S i.val) y) ≤
          B * ∑ T ∈ bandSet, if (∀ i : I, sSub (T i) (S i.val) = true) then
            ∏ i : I, pCov lam (T i) (S i.val)
          else 0 := by
        rw [Finset.mul_sum]
        refine hstepA.trans (Finset.sum_le_sum fun T hTm => ?_)
        have hTband := (Finset.mem_filter.mp hTm).2
        have hy_ub := (hband_size T hTband).2
        split_ifs
        · rw [mul_comm B]
          exact mul_le_mul_of_nonneg_left hy_ub (Finset.prod_nonneg fun i _ => pCov_nonneg hlam _ _)
        · rw [mul_zero]
      have h2 : (1 / 2) * ((∏ i : I, Qval lam (S i.val) y) / B) ≤
          ∑ T ∈ bandSet, if (∀ i : I, sSub (T i) (S i.val) = true) then
            ∏ i : I, pCov lam (T i) (S i.val)
          else 0 := by
        rw [mul_div_assoc', div_le_iff₀ hBpos]
        linarith only [h1]
      have h3 : Real.exp ((m : ℝ) * (deltaUB / 4)) ≤ (∏ i : I, Qval lam (S i.val) y) / B := by
        dsimp [B]
        rw [← div_div]
        have h4 : Real.exp ((m : ℝ) * (deltaUB / 4)) =
            Real.exp ((m : ℝ) * (deltaUB / 2)) / Real.exp ((m : ℝ) * (deltaUB / 4)) := by
          rw [← Real.exp_sub]; congr 1; ring
        nth_rw 1 [h4]
        exact div_le_div_of_nonneg_right hQprod_ge (Real.exp_pos _).le
      linarith only [h2, h3]
    refine hstepB.trans ?_
    let injFn (T : {T : I → Fin 243 // T ∈ bandSet}) : {T : Fin n → Fin 243 // ∑ i, sSz (T i) ≤ k} :=
      ⟨extT T.val, by rw [hext_sz]; exact (hband_size T.val (Finset.mem_filter.mp T.property).2).1⟩
    have hinj : Function.Injective injFn := by
      intro T1 T2 heq
      apply Subtype.ext; funext i
      have h1 := congrFun (congrArg Subtype.val heq) i.val
      simpa [injFn, extT, i.property] using h1
    have hsum_eq : (∑ T ∈ bandSet, if (∀ i : I, sSub (T i) (S i.val) = true) then
          ∏ i : I, pCov lam (T i) (S i.val) else 0) =
        ∑ T : {T : I → Fin 243 // T ∈ bandSet},
          if (∀ i, sSub ((injFn T).val i) (S i) = true) then
            ∏ i : Fin n, pCov lam ((injFn T).val i) (S i) else 0 := by
      rw [← Finset.sum_coe_sort bandSet]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hsub_iff : (∀ i : I, sSub (T.val i) (S i.val) = true) ↔
          (∀ i : Fin n, sSub (extT T.val i) (S i) = true) := by
        constructor
        · intro h i
          by_cases hi : i ∈ I
          · simp [extT, hi, h ⟨i, hi⟩]
          · have hS0 : S i = 0 := by simpa [I] using hi
            simp [extT, hi, hS0, sSub_refl]
        · intro h i
          have := h i.val
          simpa [extT, i.property] using this
      dsimp only [injFn]
      by_cases hs : ∀ i : I, sSub (T.val i) (S i.val) = true
      · rw [ite_eq_left_iff.mpr fun hn => (hn hs).elim,
            ite_eq_left_iff.mpr fun hn => (hn (hsub_iff.mp hs)).elim]
        have hprod_I : (∏ i : Fin n, pCov lam (extT T.val i) (S i)) =
            ∏ i ∈ I, pCov lam (extT T.val i) (S i) := by
          symm; refine Finset.prod_subset (Finset.subset_univ I) fun i _ hi => ?_
          have hS0 : S i = 0 := by simpa [I] using hi
          simp [extT, hi, hS0, pCov_zero_zero hlam]
        have hcoe : (∏ i : I, pCov lam (extT T.val i.val) (S i.val)) =
            ∏ i ∈ I, pCov lam (extT T.val i) (S i) :=
          Finset.prod_coe_sort I (fun i => pCov lam (extT T.val i) (S i))
        rw [hprod_I, ← hcoe]
        exact Finset.prod_congr rfl fun i _ => by simp [extT, i.property]
      · have hns : ¬ ∀ i : Fin n, sSub (extT T.val i) (S i) = true := fun h => hs (hsub_iff.mpr h)
        rw [ite_eq_right_iff.mpr fun hn => (hs hn).elim,
            ite_eq_right_iff.mpr fun hn => (hns hn).elim]
    rw [hsum_eq]
    have hmap : (∑ T : {T : I → Fin 243 // T ∈ bandSet},
          if (∀ i, sSub ((injFn T).val i) (S i) = true) then
            ∏ i : Fin n, pCov lam ((injFn T).val i) (S i) else 0) =
        ∑ U ∈ Finset.univ.image injFn,
          if (∀ i, sSub (U.val i) (S i) = true) then
            ∏ i : Fin n, pCov lam (U.val i) (S i) else 0 := by
      rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    rw [hmap]
    exact Finset.sum_le_univ_sum_of_nonneg fun U => by
      split_ifs
      · exact Finset.prod_nonneg fun i _ => pCov_nonneg hlam _ _
      · exact le_rfl
  have hexp_ge : Real.exp ((deltaUB / 4 * (rUB / 6)) * (n : ℝ)) ≤ Real.exp ((m : ℝ) * (deltaUB / 4)) := by
    refine Real.exp_le_exp.mpr ?_
    have h3 := mul_le_mul_of_nonneg_left hm_ge (div_pos deltaUB_pos (by norm_num : (0 : ℝ) < 4)).le
    linarith only [h3]
  exact ⟨lam, hlamG, (mul_le_mul_of_nonneg_left hexp_ge (by norm_num)).trans hP_sum_ge⟩

private lemma exists_upper_budget : ∃ n : ℕ, 0 < n ∧ Budget n (Nat.floor (rFinal * n)) := by
  classical
  rcases exists_finite_decoders with ⟨G, hGne, hGmem, hGcov⟩
  let M : ℝ := (G.card : ℝ)
  have hMpos : 0 < M := Nat.cast_pos.mpr (Finset.card_pos.mpr hGne)
  let eps : ℝ := rFinal - rUB
  have heps : 0 < eps := by dsimp [eps, rFinal, rUB]; norm_num
  let eta : ℝ := min (eps / 2) (deltaUB / 48)
  have heta : 0 < eta := lt_min (half_pos heps) (div_pos deltaUB_pos (by norm_num))
  let c0 : ℝ := 1 / (2 * M)
  have hc0 : 0 < c0 := div_pos zero_lt_one (by linarith)
  let c1 : ℝ := (deltaUB / 4) * (rUB / 6)
  have hc1 : 0 < c1 := mul_pos (div_pos deltaUB_pos (by norm_num)) (by dsimp [rUB]; norm_num)
  have hrUB_pos : 0 < rUB := by dsimp [rUB]; norm_num
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max (max (4 / eps) (300 / (eta ^ 2 * rUB)))
    (max (2 * Real.log 243 / (c0 * c1 ^ 2) + 1) (20 / rUB + 1)))
  let n : ℕ := max N0 1
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hn_ge : (N0 : ℝ) ≤ n := by exact_mod_cast le_max_left N0 1
  have hn1 : 4 / eps < (n : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN0) hn_ge
  have hn2 : 300 / (eta ^ 2 * rUB) < (n : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hN0) hn_ge
  have hn3 : 2 * Real.log 243 / (c0 * c1 ^ 2) + 1 < (n : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN0) hn_ge
  have hn4 : 20 / rUB + 1 < (n : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN0) hn_ge
  let k : ℕ := Nat.floor (rFinal * (n : ℝ))
  have hk_ge : rFinal * (n : ℝ) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
  have hrn_ge : rUB * (n : ℝ) + eps / 2 * (n : ℝ) ≤ (k : ℝ) := by
    have h1 : 1 < eps / 2 * (n : ℝ) := by
      have : 4 < (n : ℝ) * eps := (div_lt_iff₀ heps).mp hn1
      linarith
    dsimp [eps] at h1 ⊢; linarith
  refine ⟨n, hn_pos, ?_⟩
  let SmallT := {T : Fin n → Fin 243 // ∑ i : Fin n, sSz (T i) ≤ k}
  let W (T : SmallT) (h : Fin n → Fin 32) : ℝ :=
    (1 / M) * ∑ lam ∈ G, ∏ i : Fin n, qMix lam (T.val i) (h i)
  have hW_nn : ∀ T h, 0 ≤ W T h := fun T h =>
    mul_nonneg (div_nonneg zero_le_one hMpos.le)
      (Finset.sum_nonneg fun lam hlam => Finset.prod_nonneg fun i _ => qMix_nonneg (hGmem lam hlam) _ _)
  have hW_sum_le : ∀ T : SmallT, (∑ h : Fin n → Fin 32, W T h) ≤ 1 := fun T => by
    dsimp [W]
    rw [← Finset.mul_sum, Finset.sum_comm]
    calc (1 / M) * ∑ lam ∈ G, ∑ h : Fin n → Fin 32, ∏ i : Fin n, qMix lam (T.val i) (h i)
        = (1 / M) * ∑ lam ∈ G, ∏ i : Fin n, ∑ h : Fin 32, qMix lam (T.val i) h := by
          congr 1; refine Finset.sum_congr rfl fun lam _ => (Fintype.prod_sum _).symm
      _ ≤ (1 / M) * ∑ _lam ∈ G, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun lam hlam => ?_) (by positivity)
          refine prod_le_one_of_nonneg (fun i _ => Finset.sum_nonneg fun h _ => qMix_nonneg (hGmem lam hlam) _ _) fun i _ => ?_
          by_cases ht : sReal (T.val i) = true
          · exact (qMix_sum_one (hGmem lam hlam) (T.val i) ht).le
          · have h0 : ∀ h : Fin 32, qMix lam (T.val i) h = 0 := fun h =>
              Finset.sum_eq_zero fun k' _ => by dsimp [qR, qInt]; simp [ht]
            simp [h0]
      _ = 1 := by simp [M, hMpos.ne']
  let Wext (T : SmallT) (h : Fin n → Fin 32) : ℝ :=
    if h = fun _ => 0 then W T h + (1 - ∑ h' : Fin n → Fin 32, W T h') else W T h
  have hWext_nn : ∀ T h, 0 ≤ Wext T h := fun T h => by
    dsimp [Wext]; split_ifs
    · linarith [hW_nn T h, hW_sum_le T]
    · exact hW_nn T h
  have hWext_ge : ∀ T h, W T h ≤ Wext T h := fun T h => by
    dsimp [Wext]; split_ifs
    · linarith [hW_sum_le T]
    · exact le_rfl
  have hWext_sum : ∀ T : SmallT, (∑ h : Fin n → Fin 32, Wext T h) = 1 := fun T => by
    dsimp [Wext]
    have hsplit : (∑ h : Fin n → Fin 32,
        if h = fun _ => 0 then W T h + (1 - ∑ h' : Fin n → Fin 32, W T h') else W T h) =
        (∑ h : Fin n → Fin 32, W T h) +
        (∑ h : Fin n → Fin 32, if h = fun _ => 0 then 1 - ∑ h' : Fin n → Fin 32, W T h' else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => by split_ifs <;> ring
    rw [hsplit]; simp
  let Dec := SmallT → (Fin n → Fin 32)
  let probD (D : Dec) : ℝ := ∏ T : SmallT, Wext T (D T)
  have hprob_nn : ∀ D : Dec, 0 ≤ probD D := fun D => Finset.prod_nonneg fun T _ => hWext_nn T (D T)
  have hprob_sum : (∑ D : Dec, probD D) = 1 := by
    dsimp [probD]; rw [← Fintype.prod_sum]; simp [hWext_sum]
  let realS : Finset (Fin n → Fin 243) := Finset.univ.filter fun S => ∀ i, sReal (S i) = true
  let uncov (S : Fin n → Fin 243) (D : Dec) : ℝ :=
    ∏ T : SmallT, if (∀ i, sSub (T.val i) (S i) = true) ∧ (∀ i, sCompat (S i) (D T i) = true) then 0 else 1
  have huncov_exp : ∀ S ∈ realS,
      (∑ D : Dec, probD D * uncov S D) ≤
        ∏ T : SmallT, if (∀ i, sSub (T.val i) (S i) = true) then
          1 - (∑ h : Fin n → Fin 32, if (∀ i, sCompat (S i) (h i) = true) then W T h else 0)
        else 1 := by
    intro S _
    have hexact : (∑ D : Dec, probD D * uncov S D) =
        ∏ T : SmallT, ∑ h : Fin n → Fin 32,
          Wext T h * (if (∀ i, sSub (T.val i) (S i) = true) ∧ (∀ i, sCompat (S i) (h i) = true) then 0 else 1) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun D _ => ?_
      dsimp [probD, uncov]
      rw [← Finset.prod_mul_distrib]
    rw [hexact]
    refine prod_le_prod_of_nonneg (fun T _ => Finset.sum_nonneg fun h _ =>
        mul_nonneg (hWext_nn T h) (by split_ifs <;> norm_num)) fun T _ => ?_
    by_cases hsub : ∀ i, sSub (T.val i) (S i) = true
    · have h1 : (∑ h : Fin n → Fin 32,
          Wext T h * (if (∀ i, sSub (T.val i) (S i) = true) ∧ (∀ i, sCompat (S i) (h i) = true) then 0 else 1)) =
          1 - ∑ h : Fin n → Fin 32, if (∀ i, sCompat (S i) (h i) = true) then Wext T h else 0 := by
        nth_rw 2 [← hWext_sum T]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun h _ => ?_
        by_cases hc : ∀ i, sCompat (S i) (h i) = true
        · rw [ite_eq_left_iff.mpr fun hn => (hn ⟨hsub, hc⟩).elim,
            ite_eq_left_iff.mpr fun hn => (hn hc).elim]; ring
        · rw [ite_eq_right_iff.mpr fun hn => (hc hn.2).elim,
            ite_eq_right_iff.mpr fun hn => (hc hn).elim]; ring
      rw [h1, ite_eq_left_iff.mpr fun hn => (hn hsub).elim]
      refine sub_le_sub_left (Finset.sum_le_sum fun h _ => ?_) 1
      split_ifs
      · exact hWext_ge T h
      · exact le_rfl
    · rw [ite_eq_right_iff.mpr fun hn => (hsub hn).elim]
      have h1 : (∑ h : Fin n → Fin 32,
          Wext T h * (if (∀ i, sSub (T.val i) (S i) = true) ∧ (∀ i, sCompat (S i) (h i) = true) then 0 else 1)) = 1 := by
        nth_rw 2 [← hWext_sum T]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [ite_eq_right_iff.mpr fun hn => (hsub hn.1).elim, mul_one]
      rw [h1]
  have hW_cov_eq : ∀ (T : SmallT) (S : Fin n → Fin 243),
      (∑ h : Fin n → Fin 32, if (∀ i, sCompat (S i) (h i) = true) then W T h else 0) =
      (1 / M) * ∑ lam ∈ G, ∏ i : Fin n, pCov lam (T.val i) (S i) := by
    intro T S
    dsimp [W]
    have h2 : ∀ h : Fin n → Fin 32,
        (if (∀ i, sCompat (S i) (h i) = true) then
          (1 / M) * ∑ lam ∈ G, ∏ i : Fin n, qMix lam (T.val i) (h i)
        else 0) =
        (1 / M) * ∑ lam ∈ G, ∏ i : Fin n, if sCompat (S i) (h i) then qMix lam (T.val i) (h i) else 0 := by
      intro h
      by_cases hc : ∀ i, sCompat (S i) (h i) = true
      · rw [ite_eq_left_iff.mpr fun hn => (hn hc).elim]
        congr 1; refine Finset.sum_congr rfl fun lam _ =>
          Finset.prod_congr rfl fun i _ => (ite_eq_left_iff.mpr fun hn => (hn (hc i)).elim).symm
      · rw [ite_eq_right_iff.mpr fun hn => (hc hn).elim]; symm; rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun lam _ => ?_
        push Not at hc; rcases hc with ⟨i0, hi0⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])
    simp_rw [h2]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun lam _ =>
      (Fintype.prod_sum (fun (i : Fin n) (h : Fin 32) =>
        if sCompat (S i) h then qMix lam (T.val i) h else 0)).symm
  have hS_bound : ∀ S ∈ realS,
      (∑ D : Dec, probD D * uncov S D) ≤ Real.exp (-c0 * Real.exp (c1 * (n : ℝ))) := by
    intro S hSm
    have hSr : ∀ i, sReal (S i) = true := (Finset.mem_filter.mp hSm).2
    by_cases hsmall : ∑ i : Fin n, sSz (S i) ≤ k
    · have hle := huncov_exp S hSm
      let TS : SmallT := ⟨S, hsmall⟩
      have hzero_fac : (if (∀ i, sSub (TS.val i) (S i) = true) then
          1 - (∑ h : Fin n → Fin 32, if (∀ i, sCompat (S i) (h i) = true) then W TS h else 0)
        else 1) = 0 := by
        have hsubTS : ∀ i : Fin n, sSub (TS.val i) (S i) = true := fun i => sSub_refl (S i)
        rw [ite_eq_left_iff.mpr fun hn => (hn hsubTS).elim, hW_cov_eq TS S]
        have h3 : ∀ lam ∈ G, (∏ i : Fin n, pCov lam (S i) (S i)) = 1 := fun lam hlam =>
          Finset.prod_eq_one fun i _ => pCov_self_eq_one (hGmem lam hlam) (S i) (hSr i)
        rw [Finset.sum_congr rfl h3]
        simp [M, hMpos.ne']
      have hprod0 : (∏ T : SmallT, if (∀ i, sSub (T.val i) (S i) = true) then
          1 - (∑ h : Fin n → Fin 32, if (∀ i, sCompat (S i) (h i) = true) then W T h else 0)
        else 1) = 0 := Finset.prod_eq_zero (Finset.mem_univ TS) hzero_fac
      rw [hprod0] at hle
      exact hle.trans (Real.exp_pos _).le
    · push Not at hsmall
      rcases exists_large_pCov_sum hGmem hGcov heps heta (min_le_left _ _) (min_le_right _ _)
          hn_pos hn2 hn4 hrn_ge S hSr hsmall with ⟨lam, hlamG, hP_sum_ge⟩
      have hle_exp : (∑ D : Dec, probD D * uncov S D) ≤
          Real.exp (- ∑ T : SmallT, if (∀ i, sSub (T.val i) (S i) = true) then
            ∑ h : Fin n → Fin 32, if (∀ i, sCompat (S i) (h i) = true) then W T h else 0
          else 0) := by
        refine (huncov_exp S hSm).trans ?_
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
        refine prod_le_prod_of_nonneg (fun T _ => ?_) (fun T _ => ?_)
        · split_ifs
          · have h1 : (∑ h : Fin n → Fin 32, if (∀ i, sCompat (S i) (h i) = true) then W T h else 0) ≤
                ∑ h : Fin n → Fin 32, W T h :=
              Finset.sum_le_sum fun h _ => by split_ifs; exact le_rfl; exact hW_nn T h
            linarith only [h1, hW_sum_le T]
          · exact zero_le_one
        · split_ifs
          · have h1 := Real.add_one_le_exp (- ∑ h : Fin n → Fin 32, if (∀ i, sCompat (S i) (h i) = true) then W T h else 0)
            linarith only [h1]
          · simp
      refine hle_exp.trans (Real.exp_le_exp.mpr ?_)
      have hsum_ge : c0 * Real.exp (c1 * (n : ℝ)) ≤
          ∑ T : SmallT, if (∀ i, sSub (T.val i) (S i) = true) then
            ∑ h : Fin n → Fin 32, if (∀ i, sCompat (S i) (h i) = true) then W T h else 0
          else 0 := by
        have hc0_eq : c0 * Real.exp (c1 * (n : ℝ)) = (1 / M) * ((1 / 2) * Real.exp (c1 * (n : ℝ))) := by
          dsimp [c0]; ring
        rw [hc0_eq]
        have h1M_nn : (0 : ℝ) ≤ 1 / M := div_nonneg zero_le_one hMpos.le
        calc (1 / M) * ((1 / 2) * Real.exp (c1 * (n : ℝ)))
            ≤ (1 / M) * ∑ T : SmallT, if (∀ i, sSub (T.val i) (S i) = true) then
                ∏ i : Fin n, pCov lam (T.val i) (S i) else 0 :=
              mul_le_mul_of_nonneg_left hP_sum_ge h1M_nn
          _ = ∑ T : SmallT, if (∀ i, sSub (T.val i) (S i) = true) then
                (1 / M) * ∏ i : Fin n, pCov lam (T.val i) (S i) else 0 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
          _ ≤ ∑ T : SmallT, if (∀ i, sSub (T.val i) (S i) = true) then
                ∑ h : Fin n → Fin 32, if (∀ i, sCompat (S i) (h i) = true) then W T h else 0
              else 0 := by
              refine Finset.sum_le_sum fun T _ => ?_
              split_ifs
              · rw [hW_cov_eq T S]
                refine mul_le_mul_of_nonneg_left ?_ h1M_nn
                exact Finset.single_le_sum
                  (f := fun lam' => ∏ i : Fin n, pCov lam' (T.val i) (S i))
                  (fun lam' hlam' => Finset.prod_nonneg fun i _ => pCov_nonneg (hGmem lam' hlam') _ _)
                  hlamG
              · exact le_rfl
      linarith only [hsum_ge]
  have htotal_lt : (∑ D : Dec, probD D * (∑ S ∈ realS, uncov S D)) < ∑ D : Dec, probD D := by
    rw [hprob_sum]
    have hswap : (∑ D : Dec, probD D * (∑ S ∈ realS, uncov S D)) =
        ∑ S ∈ realS, ∑ D : Dec, probD D * uncov S D := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap]
    have hcard : (realS.card : ℝ) ≤ (243 : ℝ) ^ n := by
      have : realS.card ≤ Fintype.card (Fin n → Fin 243) := Finset.card_le_univ realS
      simpa [Fintype.card_fun, Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr this
    have hbound : (∑ S ∈ realS, ∑ D : Dec, probD D * uncov S D) ≤
        (243 : ℝ) ^ n * Real.exp (-c0 * Real.exp (c1 * (n : ℝ))) := by
      calc _ ≤ ∑ _S ∈ realS, Real.exp (-c0 * Real.exp (c1 * (n : ℝ))) :=
            Finset.sum_le_sum fun S hS => hS_bound S hS
        _ = (realS.card : ℝ) * Real.exp (-c0 * Real.exp (c1 * (n : ℝ))) := by simp
        _ ≤ (243 : ℝ) ^ n * Real.exp (-c0 * Real.exp (c1 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    refine hbound.trans_lt ?_
    have hexp_ge : (c1 * (n : ℝ)) ^ 2 / 2 ≤ Real.exp (c1 * (n : ℝ)) := by
      have hs := Real.sum_le_exp_of_nonneg (mul_nonneg hc1.le (Nat.cast_nonneg n)) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
      norm_num at hs
      have hnn : 0 ≤ c1 * (n : ℝ) := mul_nonneg hc1.le (Nat.cast_nonneg n)
      linarith only [hs, hnn]
    have hlog_lt : (n : ℝ) * Real.log 243 < c0 * Real.exp (c1 * (n : ℝ)) := by
      have h1 : 2 * Real.log 243 < (n : ℝ) * (c0 * c1 ^ 2) :=
        (div_lt_iff₀ (mul_pos hc0 (sq_pos_of_pos hc1))).mp (by linarith only [hn3] : 2 * Real.log 243 / (c0 * c1 ^ 2) < (n : ℝ))
      have hn_p : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have h2 : (n : ℝ) * Real.log 243 < c0 * ((c1 * (n : ℝ)) ^ 2 / 2) := by
        have hmul := mul_lt_mul_of_pos_left h1 hn_p
        linarith only [hmul]
      exact h2.trans_le (mul_le_mul_of_nonneg_left hexp_ge hc0.le)
    have h243 : (243 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 243) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h243, ← Real.exp_add, Real.exp_lt_one_iff]
    linarith only [hlog_lt]
  have hexD : ∃ D : Dec, ∑ S ∈ realS, uncov S D < 1 := by
    by_contra hall
    push Not at hall
    have hge : ∑ D : Dec, probD D ≤ ∑ D : Dec, probD D * ∑ S ∈ realS, uncov S D :=
      Finset.sum_le_sum fun D _ => by
        simpa using mul_le_mul_of_nonneg_left (hall D) (hprob_nn D)
    linarith only [htotal_lt, hge]
  rcases hexD with ⟨D, hDlt⟩
  have hD_cov : ∀ S ∈ realS, ∃ T : SmallT,
      (∀ i, sSub (T.val i) (S i) = true) ∧ (∀ i, sCompat (S i) (D T i) = true) := by
    intro S hSm
    have h01 : ∀ S' ∈ realS, uncov S' D = 0 ∨ uncov S' D = 1 := fun S' _ => by
      dsimp [uncov]
      by_cases hex : ∃ T : SmallT, (∀ i, sSub (T.val i) (S' i) = true) ∧ (∀ i, sCompat (S' i) (D T i) = true)
      · rcases hex with ⟨T, hT⟩
        left; exact Finset.prod_eq_zero (Finset.mem_univ T) (by simp [hT])
      · right
        push Not at hex
        exact Finset.prod_eq_one fun T _ => by
          by_cases h1 : ∀ i, sSub (T.val i) (S' i) = true
          · rcases hex T h1 with ⟨i0, hi0⟩
            have hnot : ¬ ∀ i, sCompat (S' i) (D T i) = true := fun hall => hi0 (hall i0)
            simp [h1, hnot]
          · simp [h1]
    have huncov_nn : ∀ S' ∈ realS, 0 ≤ uncov S' D := fun S' hS' => by
      rcases h01 S' hS' with h | h
      · rw [h]
      · rw [h]; exact zero_le_one
    have hle1 : uncov S D ≤ ∑ S' ∈ realS, uncov S' D := Finset.single_le_sum huncov_nn hSm
    have hzero : uncov S D = 0 := by
      rcases h01 S hSm with h | h
      · exact h
      · exfalso; linarith
    dsimp [uncov] at hzero
    rcases Finset.prod_eq_zero_iff.mp hzero with ⟨T, _, hTz⟩
    by_cases hcond : (∀ i, sSub (T.val i) (S i) = true) ∧ (∀ i, sCompat (S i) (D T i) = true)
    · exact ⟨T, hcond.1, hcond.2⟩
    · exfalso; simp only [hcond, ↓reduceIte] at hTz; norm_num at hTz
  let Dfin (Tset : Finset ((Fin n × Fin 5) × Bool)) (y : Fin n × Fin 5) : Bool :=
    if h : ∃ T : SmallT, toSample T.val = Tset then hEval (D h.choose y.1) y.2 else false
  refine ⟨Dfin, fun h => Bool.noConfusion h, ?_⟩
  intro Sset hreal
  rcases exists_of_realizable_sample Sset hreal with ⟨S, hSr, rfl⟩
  have hSm : S ∈ realS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSr⟩
  rcases hD_cov S hSm with ⟨T, hTsub, hTcmp⟩
  refine ⟨toSample T.val, toSample_subset_of_sSub hTsub, ?_, ?_⟩
  · rw [card_toSample]; exact T.property
  · intro ⟨i, x⟩ b hm
    have hx : sEval (S i) x = some b := (mem_toSample S i x b).mp hm
    have hex : ∃ T' : SmallT, toSample T'.val = toSample T.val := ⟨T, rfl⟩
    dsimp [Dfin]
    simp only [hex, ↓reduceDIte]
    have hch : hex.choose = T := Subtype.ext (toSample_injective hex.choose_spec)
    rw [hch]
    exact (sCompat_iff (S i) (D T i)).mp (hTcmp i) x b hx

private lemma pentagon_rate_main :
    ∃ k : ℕ → ℕ, (∀ n, Budget n (k n) ∧ ∀ a, Budget n a → k n ≤ a) ∧
      ∃ r : ℝ, 66748 / 100000 < r ∧ r < 66749 / 100000 ∧
        Filter.Tendsto (fun n : ℕ => (k n : ℝ) / n) Filter.atTop (nhds r) := by
  let r : ℝ := optKR_subadditive.lim
  have htend : Filter.Tendsto (fun n : ℕ => (optK n : ℝ) / n) Filter.atTop (nhds r) :=
    optKR_subadditive.tendsto_lim optKR_bddBelow
  refine ⟨optK, fun n => ⟨optK_spec n, optK_min n⟩, r, ?_, ?_, htend⟩
  · have hge : Real.log FLB / Real.log xLB ≤ r := by
      refine ge_of_tendsto htend ?_
      rw [Filter.eventually_atTop]
      refine ⟨1, fun n hn => budget_lower_bound (Nat.succ_le_iff.mp hn) (optK_spec n)⟩
    exact lb_ratio_gt.trans_le hge
  · rcases exists_upper_budget with ⟨n, hn, hbn⟩
    have h1 : r ≤ optKR n / (n : ℝ) := optKR_subadditive.lim_le_div optKR_bddBelow hn.ne'
    have h2 : (optK n : ℝ) ≤ (Nat.floor (rFinal * n) : ℝ) := by
      exact_mod_cast optK_min n _ hbn
    have h3 : (Nat.floor (rFinal * n) : ℝ) ≤ rFinal * (n : ℝ) :=
      Nat.floor_le (by dsimp [rFinal]; positivity)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h4 : optKR n / (n : ℝ) ≤ rFinal := by
      dsimp [optKR]
      rw [div_le_iff₀ hn_pos]
      exact h2.trans h3
    have h5 : rFinal < 66749 / 100000 := by dsimp [rFinal]; norm_num
    linarith


end PentagonRateProof

theorem Conjectures.SampleCompression.PentagonRate : (by
  classical
  let budget (X : Type) (H : Set (X → Bool)) (p : Bool) (n k : ℕ) : Prop :=
    ∃ D : Finset ((Fin n × X) × Bool) → (Fin n × X) → Bool,
      (p = true → ∀ T, ∀ i, (fun x => D T (i,x)) ∈ H) ∧
      ∀ S : Finset ((Fin n × X) × Bool),
        (∃ h : Fin n → X → Bool, (∀ i, h i ∈ H) ∧
          ∀ i x b, ((i,x),b) ∈ S → h i x = b) →
        ∃ T : Finset ((Fin n × X) × Bool), T ⊆ S ∧ T.card ≤ k ∧
          ∀ y b, (y,b) ∈ S → D T y = b
  let optimal (X : Type) (H : Set (X → Bool)) (p : Bool) (k : ℕ → ℕ) : Prop :=
    ∀ n, budget X H p n (k n) ∧ ∀ a, budget X H p n a → k n ≤ a
  let row (i : Fin 10) (x : Fin 5) :=
    Nat.testBit (![3,6,11,12,13,17,21,22,24,26] i : ℕ) x.val
  exact ∃ k : ℕ → ℕ, optimal (Fin 5) (Set.range row) false k ∧
    ∃ r : ℝ, 66748 / 100000 < r ∧ r < 66749 / 100000 ∧
      Filter.Tendsto (fun n : ℕ => (k n : ℝ) / n) Filter.atTop (nhds r)) := by
  exact PentagonRateProof.pentagon_rate_main
