import Mathlib

namespace Conjectures.Goldbach.RoughShiftedPrimeVaughanChowlaReductionAux

open Finset Filter ArithmeticFunction
open scoped Classical

private def gFun (isLiouville : Bool) (n : ℕ) : ℝ :=
  if isLiouville then (ArithmeticFunction.liouville n : ℝ)
  else (ArithmeticFunction.moebius n : ℝ)

private lemma abs_gFun_le_one (isLiouville : Bool) (n : ℕ) : |gFun isLiouville n| ≤ 1 := by
  cases isLiouville
  · simp only [gFun, Bool.false_eq_true, ↓reduceIte]
    have h : |ArithmeticFunction.moebius n| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
    exact_mod_cast h
  · simp only [gFun, ↓reduceIte]
    by_cases hn : n = 0
    · subst hn
      simp
    · rw [ArithmeticFunction.liouville_apply hn]
      push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]

private def isRough (z : ℝ) (n : ℕ) : Prop :=
  n = 1 ∨ z < (n.minFac : ℝ)

private lemma isRough_mul_iff {z : ℝ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    isRough z (a * b) ↔ isRough z a ∧ isRough z b := by
  constructor
  · intro hab
    constructor
    · by_cases ha1 : a = 1
      · exact Or.inl ha1
      · right
        have hab1 : a * b ≠ 1 := by
          intro h
          exact ha1 (Nat.eq_one_of_mul_eq_one_right h)
        have hlt : z < ((a * b).minFac : ℝ) := hab.resolve_left hab1
        have hdvd : a.minFac ∣ a * b := dvd_mul_of_dvd_left (Nat.minFac_dvd a) b
        have hle : (a * b).minFac ≤ a.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime ha1).two_le hdvd
        exact lt_of_lt_of_le hlt (by exact_mod_cast hle)
    · by_cases hb1 : b = 1
      · exact Or.inl hb1
      · right
        have hab1 : a * b ≠ 1 := by
          intro h
          exact hb1 (Nat.eq_one_of_mul_eq_one_left h)
        have hlt : z < ((a * b).minFac : ℝ) := hab.resolve_left hab1
        have hdvd : b.minFac ∣ a * b := dvd_mul_of_dvd_right (Nat.minFac_dvd b) a
        have hle : (a * b).minFac ≤ b.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hb1).two_le hdvd
        exact lt_of_lt_of_le hlt (by exact_mod_cast hle)
  · rintro ⟨hra, hrb⟩
    by_cases hab1 : a * b = 1
    · exact Or.inl hab1
    · right
      have hp : (a * b).minFac.Prime := Nat.minFac_prime hab1
      have hdvd : (a * b).minFac ∣ a * b := Nat.minFac_dvd (a * b)
      rcases hp.dvd_mul.mp hdvd with hda | hdb
      · have ha1 : a ≠ 1 := by
          intro h
          subst h
          exact hp.not_dvd_one hda
        have hlt : z < (a.minFac : ℝ) := hra.resolve_left ha1
        have hle : a.minFac ≤ (a * b).minFac := Nat.minFac_le_of_dvd hp.two_le hda
        exact lt_of_lt_of_le hlt (by exact_mod_cast hle)
      · have hb1 : b ≠ 1 := by
          intro h
          subst h
          exact hp.not_dvd_one hdb
        have hlt : z < (b.minFac : ℝ) := hrb.resolve_left hb1
        have hle : b.minFac ≤ (a * b).minFac := Nat.minFac_le_of_dvd hp.two_le hdb
        exact lt_of_lt_of_le hlt (by exact_mod_cast hle)

/-! ### Vaughan identity via Dirichlet convolution -/

private noncomputable def lamLe (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ V then ArithmeticFunction.vonMangoldt n else 0, by simp⟩

private noncomputable def lamGt (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if V < n then ArithmeticFunction.vonMangoldt n else 0, by simp⟩

private noncomputable def muLe (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩

private noncomputable def muGt (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if U < n then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩

private lemma filter_congr_eq {α : Type*} (s : Finset α) {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ x ∈ s, p x ↔ q x) :
    s.filter p = s.filter q := by
  ext x
  simp only [Finset.mem_filter]
  exact and_congr_right (h x)

private lemma pat_iff_pat {B K : ℕ} {p : ℕ → Prop} {J : Finset ℕ}
    {d1 d2 : DecidablePred p}
    {lt1 lt2 : ∀ a, DecidablePred (· < a)}
    {o1 : DecidablePred fun a =>
      (@Finset.filter _ (· < a) (lt1 a) (@Finset.filter _ p d1 (Finset.range B))).card < K}
    {o2 : DecidablePred fun a =>
      (@Finset.filter _ (· < a) (lt2 a) (@Finset.filter _ p d2 (Finset.range B))).card < K} :
    (@Finset.filter _ _ o1 (@Finset.filter _ p d1 (Finset.range B)) = J) ↔
    (@Finset.filter _ _ o2 (@Finset.filter _ p d2 (Finset.range B)) = J) := by
  have hS : @Finset.filter _ p d1 (Finset.range B) = @Finset.filter _ p d2 (Finset.range B) :=
    @filter_congr_eq _ (Finset.range B) p p d1 d2 fun _ _ => Iff.rfl
  have hF : @Finset.filter _ _ o1 (@Finset.filter _ p d1 (Finset.range B)) =
      @Finset.filter _ _ o2 (@Finset.filter _ p d2 (Finset.range B)) := by
    ext a
    simp only [Finset.mem_filter, hS]
    refine and_congr_right fun _ => ?_
    have hlt : @Finset.filter _ (· < a) (lt1 a) (@Finset.filter _ p d2 (Finset.range B)) =
        @Finset.filter _ (· < a) (lt2 a) (@Finset.filter _ p d2 (Finset.range B)) :=
      @filter_congr_eq _ _ _ _ (lt1 a) (lt2 a) fun _ _ => Iff.rfl
    rw [hlt]
  rw [hF]

private lemma abs_add_sub_add_le (a b c d : ℝ) :
    |a + b - c + d| ≤ |a| + |b| + |c| + |d| := by
  have h1 := abs_add_le (a + b - c) d
  have h2 : |a + b - c| ≤ |a + b| + |c| := by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le (a + b) (-c)
  have h3 := abs_add_le a b
  linarith

private lemma abs_sub_add_le (a b c : ℝ) : |a - b + c| ≤ |a| + |b| + |c| := by
  have h1 := abs_add_le (a - b) c
  have h2 : |a - b| ≤ |a| + |b| := by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
  linarith

private lemma abs_add3_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  have h1 := abs_add_le (a + b) c
  have h2 := abs_add_le a b
  linarith

private lemma minFac_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (p ^ k).minFac = p := by
  have hne1 : p ^ k ≠ 1 := by
    intro h
    have hge : 2 ≤ p ^ k := by
      calc
        2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    omega
  have hq : (p ^ k).minFac.Prime := Nat.minFac_prime hne1
  have hdvd : (p ^ k).minFac ∣ p := hq.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
  exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hq.ne_one

private lemma lamLe_add_lamGt (V : ℕ) : lamLe V + lamGt V = ArithmeticFunction.vonMangoldt := by
  ext n
  rw [add_apply]
  by_cases h : n ≤ V
  · have hnot : ¬ V < n := not_lt.mpr h
    simp [lamLe, lamGt, ArithmeticFunction.coe_mk, h, hnot]
  · have hlt : V < n := lt_of_not_ge h
    simp [lamLe, lamGt, ArithmeticFunction.coe_mk, h, hlt]

private lemma muLe_add_muGt (U : ℕ) :
    muLe U + muGt U = (ArithmeticFunction.moebius : ArithmeticFunction ℝ) := by
  ext n
  rw [add_apply]
  by_cases h : n ≤ U
  · have hnot : ¬ U < n := not_lt.mpr h
    simp [muLe, muGt, ArithmeticFunction.coe_mk, h, hnot]
  · have hlt : U < n := lt_of_not_ge h
    simp [muLe, muGt, ArithmeticFunction.coe_mk, h, hlt]

private lemma vaughan_arith (U V : ℕ) :
    ArithmeticFunction.vonMangoldt =
      lamLe V + muLe U * ArithmeticFunction.log -
        (muLe U * lamLe V) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
        muGt U * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamGt V) := by
  have h1 : lamGt V = ArithmeticFunction.vonMangoldt - lamLe V :=
    eq_sub_of_add_eq' (lamLe_add_lamGt V)
  have h2 : ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) * lamGt V = lamGt V := by
    rw [ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]
  calc
    ArithmeticFunction.vonMangoldt
        = lamLe V + lamGt V := (lamLe_add_lamGt V).symm
    _ = lamLe V + ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) * lamGt V := by rw [h2]
    _ = lamLe V + (muLe U + muGt U) *
          ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamGt V) := by
          rw [← muLe_add_muGt U, mul_assoc]
    _ = lamLe V + muLe U * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamGt V) +
          muGt U * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamGt V) := by
          rw [add_mul, add_assoc]
    _ = lamLe V + muLe U * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          (ArithmeticFunction.vonMangoldt - lamLe V)) +
          muGt U * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamGt V) := by
          rw [h1]
    _ = lamLe V + muLe U * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
          ArithmeticFunction.vonMangoldt) -
          (muLe U * lamLe V) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
          muGt U * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamGt V) := by
          ring
    _ = lamLe V + muLe U * ArithmeticFunction.log -
          (muLe U * lamLe V) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
          muGt U * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamGt V) := by
          rw [ArithmeticFunction.zeta_mul_vonMangoldt]

private lemma muLe_mul_lamLe_eq_zero_of_gt (U V q : ℕ) (hq : U * V < q) :
    (muLe U * lamLe V) q = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hmul : x.1 * x.2 = q := (Nat.mem_divisorsAntidiagonal.mp hx).1
  by_cases h1 : x.1 ≤ U
  · have h2 : ¬ x.2 ≤ V := by
      intro h2
      have : x.1 * x.2 ≤ U * V := Nat.mul_le_mul h1 h2
      omega
    simp [lamLe, h2]
  · simp [muLe, h1]

private lemma abs_muLe_mul_lamLe_le_log (U V q : ℕ) :
    |(muLe U * lamLe V) q| ≤ Real.log (q : ℝ) := by
  by_cases hq : q = 0
  · subst hq
    simp
  rw [ArithmeticFunction.mul_apply]
  calc
    |∑ x ∈ q.divisorsAntidiagonal, muLe U x.1 * lamLe V x.2|
        ≤ ∑ x ∈ q.divisorsAntidiagonal, |muLe U x.1 * lamLe V x.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ q.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt x.2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul]
        have hmu : |muLe U x.1| ≤ 1 := by
          dsimp [muLe]
          split_ifs
          · have hm : |ArithmeticFunction.moebius x.1| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
            exact_mod_cast hm
          · norm_num
        have hlam : |lamLe V x.2| ≤ ArithmeticFunction.vonMangoldt x.2 := by
          dsimp [lamLe]
          split_ifs
          · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          · rw [abs_zero]
            exact ArithmeticFunction.vonMangoldt_nonneg
        calc
          |muLe U x.1| * |lamLe V x.2| ≤ 1 * ArithmeticFunction.vonMangoldt x.2 :=
            mul_le_mul hmu hlam (abs_nonneg _) zero_le_one
          _ = ArithmeticFunction.vonMangoldt x.2 := one_mul _
    _ = ∑ d ∈ q.divisors, ArithmeticFunction.vonMangoldt d := by
        rw [Nat.sum_divisorsAntidiagonal' (fun _ b => ArithmeticFunction.vonMangoldt b)]
    _ = Real.log (q : ℝ) := ArithmeticFunction.vonMangoldt_sum

private lemma zeta_mul_lamGt_nonneg (V r : ℕ) :
    0 ≤ ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamGt V) r := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_nonneg fun x hx => ?_
  have h1 : x.1 ≠ 0 := by
    intro h0
    have hq : x.1 * x.2 = r := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hr : r ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hx).2
    rw [h0, zero_mul] at hq
    exact hr hq.symm
  have hzeta : (ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.1 = 1 := by
    simp [ArithmeticFunction.zeta_apply, h1]
  rw [hzeta, one_mul]
  dsimp [lamGt]
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

private lemma zeta_mul_lamGt_le_log (V r : ℕ) :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamGt V) r ≤ Real.log (r : ℝ) := by
  by_cases hr : r = 0
  · subst hr
    simp
  rw [ArithmeticFunction.mul_apply]
  calc
    ∑ x ∈ r.divisorsAntidiagonal,
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.1 * lamGt V x.2
        ≤ ∑ x ∈ r.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt x.2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have h1 : x.1 ≠ 0 := by
            intro h0
            have hq : x.1 * x.2 = r := (Nat.mem_divisorsAntidiagonal.mp hx).1
            rw [h0, zero_mul] at hq
            exact hr hq.symm
          have hzeta : (ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.1 = 1 := by
            simp [ArithmeticFunction.zeta_apply, h1]
          rw [hzeta, one_mul]
          dsimp [lamGt]
          split_ifs
          · exact le_rfl
          · exact ArithmeticFunction.vonMangoldt_nonneg
    _ = ∑ d ∈ r.divisors, ArithmeticFunction.vonMangoldt d := by
          rw [Nat.sum_divisorsAntidiagonal' (fun _ b => ArithmeticFunction.vonMangoldt b)]
    _ = Real.log (r : ℝ) := ArithmeticFunction.vonMangoldt_sum

private lemma zeta_mul_lamGt_eq_zero_of_le (V r : ℕ) (hr : r ≤ V) :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamGt V) r = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  have h2 : x.2 ≤ r := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisorsAntidiagonal.mp hx).2)
    (Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx))
  have hnot : ¬ V < x.2 := by omega
  simp [lamGt, hnot]

/-! ### Exact fiberwise pattern partition -/

private lemma card_firstK (T : Finset ℕ) (K : ℕ) (hK : K ≤ T.card) :
    (T.filter (fun j => (T.filter (· < j)).card < K)).card = K := by
  let e : Fin T.card ≃o T := T.orderIsoOfFin rfl
  have hrank : ∀ i : Fin T.card, (T.filter (· < (e i).val)).card = i.val := by
    intro i
    calc
      (T.filter (· < (e i).val)).card = (Finset.range i.val).card := by
        refine Finset.card_bij (fun x hx => (e.symm ⟨x, (Finset.mem_filter.mp hx).1⟩).val) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx
          rw [Finset.mem_range]
          have hlt : e.symm ⟨x, hx.1⟩ < i := by
            have hlt' : e (e.symm ⟨x, hx.1⟩) < e i := by
              rw [e.apply_symm_apply]
              exact Subtype.mk_lt_mk.mpr hx.2
            exact e.lt_iff_lt.mp hlt'
          exact hlt
        · intro x₁ hx₁ x₂ hx₂ heq
          rw [Finset.mem_filter] at hx₁ hx₂
          have hfin : e.symm ⟨x₁, hx₁.1⟩ = e.symm ⟨x₂, hx₂.1⟩ := Fin.ext heq
          have hsub : (⟨x₁, hx₁.1⟩ : T) = ⟨x₂, hx₂.1⟩ := e.symm.injective hfin
          exact congrArg Subtype.val hsub
        · intro j hj
          rw [Finset.mem_range] at hj
          have hj_lt : j < T.card := lt_trans hj i.isLt
          refine ⟨(e ⟨j, hj_lt⟩).val, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨(e ⟨j, hj_lt⟩).property, ?_⟩
            have : e ⟨j, hj_lt⟩ < e i := e.lt_iff_lt.mpr hj
            exact this
          · simp
      _ = i.val := Finset.card_range i.val
  calc
    (T.filter (fun j => (T.filter (· < j)).card < K)).card = (Finset.range K).card := by
      refine Finset.card_bij (fun x hx => (e.symm ⟨x, (Finset.mem_filter.mp hx).1⟩).val) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_range]
        have hx' : (e (e.symm ⟨x, hx.1⟩)).val = x := by simp
        have hr := hrank (e.symm ⟨x, hx.1⟩)
        rw [hx'] at hr
        omega
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_filter] at hx₁ hx₂
        have hfin : e.symm ⟨x₁, hx₁.1⟩ = e.symm ⟨x₂, hx₂.1⟩ := Fin.ext heq
        have hsub : (⟨x₁, hx₁.1⟩ : T) = ⟨x₂, hx₂.1⟩ := e.symm.injective hfin
        exact congrArg Subtype.val hsub
      · intro j hj
        rw [Finset.mem_range] at hj
        have hj_lt : j < T.card := lt_of_lt_of_le hj hK
        refine ⟨(e ⟨j, hj_lt⟩).val, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨(e ⟨j, hj_lt⟩).property, ?_⟩
          rw [hrank ⟨j, hj_lt⟩]
          exact hj
        · simp
    _ = K := Finset.card_range K

private lemma sum_typ_eq_sum_pat {B K : ℕ} (hit : ℕ → ℕ → Prop)
    (A : Finset ℕ) (H : ℕ) (F : ℕ → ℝ) :
    let S : ℕ → Finset ℕ := fun m => (Finset.range B).filter (fun j => hit j m)
    let typ : ℕ → Prop := fun m => K ≤ (S m).card
    let pat : Finset ℕ → ℕ → Prop := fun J m =>
      (S m).filter (fun j => ((S m).filter (· < j)).card < K) = J
    (∑ n ∈ A.filter (fun n => typ (H - n)), F n) =
      ∑ J ∈ (Finset.range B).powersetCard K,
        ∑ n ∈ A.filter (fun n => pat J (H - n)), F n := by
  dsimp only
  let S : ℕ → Finset ℕ := fun m => (Finset.range B).filter (fun j => hit j m)
  let first : ℕ → Finset ℕ := fun n =>
    (S (H - n)).filter (fun j => ((S (H - n)).filter (· < j)).card < K)
  have hmaps : ∀ n ∈ A.filter (fun n => K ≤ (S (H - n)).card),
      first n ∈ (Finset.range B).powersetCard K := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_powersetCard]
    refine ⟨?_, card_firstK (S (H - n)) K hn.2⟩
    intro j hj
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
  change (∑ n ∈ A.filter (fun n => K ≤ (S (H - n)).card), F n) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [Finset.mem_powersetCard] at hJ
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext n
  simp only [Finset.mem_filter, first]
  constructor
  · rintro ⟨⟨hnA, _⟩, hpat⟩
    exact ⟨hnA, hpat⟩
  · rintro ⟨hnA, hpat⟩
    refine ⟨⟨hnA, ?_⟩, hpat⟩
    have hcard : ((S (H - n)).filter (fun j => ((S (H - n)).filter (· < j)).card < K)).card = K := by
      rw [hpat, hJ.2]
    calc
      K = ((S (H - n)).filter (fun j => ((S (H - n)).filter (· < j)).card < K)).card := hcard.symm
      _ ≤ (S (H - n)).card := Finset.card_le_card (Finset.filter_subset _ _)

/-! ### Sum-reindexing lemmas for the three Vaughan convolution pieces -/

private lemma sum_conv_Icc {H U : ℕ} {z : ℝ} (P : ℕ → Prop) [DecidablePred P]
    (f₁ f₂ F : ℕ → ℝ) :
    (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ P n),
        (∑ x ∈ n.divisorsAntidiagonal, (if x.1 ≤ U then f₁ x.1 else 0) * f₂ x.2) * F n) =
      ∑ d ∈ (Finset.Icc 1 U).filter (fun d => isRough z d),
        f₁ d *
          ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => d * h < H ∧ isRough z h ∧ P (d * h)),
            f₂ h * F (d * h) := by
  classical
  have hlhs :
      (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ P n),
          (∑ x ∈ n.divisorsAntidiagonal, (if x.1 ≤ U then f₁ x.1 else 0) * f₂ x.2) * F n) =
      ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ P n),
        ∑ x ∈ n.divisorsAntidiagonal.filter (fun x => x.1 ≤ U),
          f₁ x.1 * (f₂ x.2 * F (x.1 * x.2)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    split_ifs
    · rw [hmul]; ring
    · simp
  rw [hlhs, Finset.sum_sigma']
  have hrhs :
      (∑ d ∈ (Finset.Icc 1 U).filter (fun d => isRough z d),
          f₁ d *
            ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => d * h < H ∧ isRough z h ∧ P (d * h)),
              f₂ h * F (d * h)) =
      ∑ p ∈ ((Finset.Icc 1 U).filter (fun d => isRough z d)).sigma
            (fun d => (Finset.Ioo 0 H).filter (fun h => d * h < H ∧ isRough z h ∧ P (d * h))),
          f₁ p.1 * (f₂ p.2 * F (p.1 * p.2)) := by
    calc
      (∑ d ∈ (Finset.Icc 1 U).filter (fun d => isRough z d),
          f₁ d *
            ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => d * h < H ∧ isRough z h ∧ P (d * h)),
              f₂ h * F (d * h))
          = ∑ d ∈ (Finset.Icc 1 U).filter (fun d => isRough z d),
              ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => d * h < H ∧ isRough z h ∧ P (d * h)),
                f₁ d * (f₂ h * F (d * h)) :=
            Finset.sum_congr rfl fun d _ => Finset.mul_sum _ _ _
      _ = ∑ p ∈ ((Finset.Icc 1 U).filter (fun d => isRough z d)).sigma
            (fun d => (Finset.Ioo 0 H).filter (fun h => d * h < H ∧ isRough z h ∧ P (d * h))),
            f₁ p.1 * (f₂ p.2 * F (p.1 * p.2)) :=
            Finset.sum_sigma' _ _ _
  rw [hrhs]
  refine Finset.sum_bij
    (fun q _ => (⟨q.2.1, q.2.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioo,
      Nat.mem_divisorsAntidiagonal, Finset.mem_Icc] at hq ⊢
    rcases hq with ⟨⟨⟨hn0, hnH⟩, hrough, hPn⟩, ⟨⟨hmul, _⟩, hdU⟩⟩
    have hd0 : 0 < q.2.1 := by
      by_contra h0
      have : q.2.1 = 0 := by omega
      rw [this, zero_mul] at hmul
      omega
    have hh0 : 0 < q.2.2 := by
      by_contra h0
      have : q.2.2 = 0 := by omega
      rw [this, mul_zero] at hmul
      omega
    have hr := (isRough_mul_iff hd0 hh0).mp (hmul.symm ▸ hrough)
    have hhH : q.2.2 < H := by nlinarith
    exact ⟨⟨⟨by omega, hdU⟩, hr.1⟩, ⟨hh0, hhH⟩, hmul.symm ▸ hnH, hr.2, hmul.symm ▸ hPn⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hq₁ hq₂
    have h1 : q₁.2.1 = q₂.2.1 := congrArg Sigma.fst heq
    have h2 : q₁.2.2 = q₂.2.2 := congrArg Sigma.snd heq
    have hfst : q₁.1 = q₂.1 := by
      rw [← hq₁.2.1.1, ← hq₂.2.1.1, h1, h2]
    cases q₁ with | mk n₁ x₁ =>
    cases q₂ with | mk n₂ x₂ =>
    cases x₁ with | mk d₁ h₁ =>
    cases x₂ with | mk d₂ h₂ =>
    dsimp at h1 h2 hfst
    subst h1; subst h2; subst hfst
    rfl
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo] at hp
    rcases hp with ⟨⟨⟨hd1, hdU⟩, hrd⟩, ⟨hh0, hhH⟩, hdhH, hrh, hP⟩
    have hdh0 : 0 < p.1 * p.2 := Nat.mul_pos (by omega) hh0
    have hrough : isRough z (p.1 * p.2) := (isRough_mul_iff (by omega) hh0).mpr ⟨hrd, hrh⟩
    refine ⟨⟨p.1 * p.2, (p.1, p.2)⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioo, Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨⟨hdh0, hdhH⟩, hrough, hP⟩, ⟨⟨trivial, by omega⟩, hdU⟩⟩
  · intro q _
    rfl

private lemma sum_conv_Ioo_typeII {H W : ℕ} (hW : 1 ≤ W) {z : ℝ} (P : ℕ → Prop) [DecidablePred P]
    (F : ℕ → ℝ) :
    let b : ℕ → ℝ := fun r =>
      if r < H ∧ isRough z r then
        ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamGt (W ^ 3)) r
      else 0
    (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ P n),
        (muGt (W ^ 2) * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamGt (W ^ 3))) n * F n) =
      ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => isRough z m),
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ P (m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * F (m * r) := by
  classical
  dsimp only
  let b : ℕ → ℝ := fun r =>
    if r < H ∧ isRough z r then
      ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamGt (W ^ 3)) r
    else 0
  have hW23 : W ^ 2 ≤ W ^ 3 := Nat.pow_le_pow_right hW (by omega)
  have hlhs :
      (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ P n),
          (muGt (W ^ 2) * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamGt (W ^ 3))) n * F n) =
      ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ P n),
        ∑ x ∈ n.divisorsAntidiagonal.filter (fun x => W ^ 2 < x.1 ∧ W ^ 2 < x.2),
          (ArithmeticFunction.moebius x.1 : ℝ) * b x.2 * F (x.1 * x.2) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_filter, Finset.mem_Ioo] at hn
    rw [ArithmeticFunction.mul_apply, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hx1_pos : 0 < x.1 := by
      by_contra h0
      have : x.1 = 0 := by omega
      rw [this, zero_mul] at hmul
      omega
    have hx2_pos : 0 < x.2 := by
      by_contra h0
      have : x.2 = 0 := by omega
      rw [this, mul_zero] at hmul
      omega
    by_cases hcond : W ^ 2 < x.1 ∧ W ^ 2 < x.2
    · have hx2H : x.2 < H := by nlinarith [hn.1.2]
      have hrx : isRough z x.2 := ((isRough_mul_iff hx1_pos hx2_pos).mp (hmul.symm ▸ hn.2.1)).2
      simp only [hcond, ↓reduceIte, muGt, ArithmeticFunction.coe_mk, b, hx2H, hrx,
        and_self, hmul]
    · simp only [hcond, ↓reduceIte]
      by_cases hm : W ^ 2 < x.1
      · have hr : x.2 ≤ W ^ 2 := by omega
        have hle3 : x.2 ≤ W ^ 3 := le_trans hr hW23
        rw [zeta_mul_lamGt_eq_zero_of_le (W ^ 3) x.2 hle3]
        simp
      · simp [muGt, ArithmeticFunction.coe_mk, hm]
  rw [hlhs, Finset.sum_sigma']
  have hrhs :
      (∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => isRough z m),
          ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ P (m * r)),
            (ArithmeticFunction.moebius m : ℝ) * b r * F (m * r)) =
      ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => isRough z m),
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < H ∧ isRough z r ∧ P (m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * F (m * r) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : isRough z r
    · simp [hr]
    · have hb0 : b r = 0 := by simp [b, hr]
      simp [hr, hb0]
  rw [hrhs, Finset.sum_sigma']
  refine Finset.sum_bij
    (fun q _ => (⟨q.2.1, q.2.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioo,
      Nat.mem_divisorsAntidiagonal] at hq ⊢
    rcases hq with ⟨⟨⟨hn0, hnH⟩, hrough, hPn⟩, ⟨⟨hmul, _⟩, hmW, hrW⟩⟩
    have hm0 : 0 < q.2.1 := by omega
    have hr0 : 0 < q.2.2 := by omega
    have hrr := (isRough_mul_iff hm0 hr0).mp (hmul.symm ▸ hrough)
    have hmH : q.2.1 < H := by nlinarith
    have hrH : q.2.2 < H := by nlinarith
    exact ⟨⟨⟨hmW, hmH⟩, hrr.1⟩, ⟨hrW, hrH⟩, hmul.symm ▸ hnH, hrr.2, hmul.symm ▸ hPn⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hq₁ hq₂
    have h1 : q₁.2.1 = q₂.2.1 := congrArg Sigma.fst heq
    have h2 : q₁.2.2 = q₂.2.2 := congrArg Sigma.snd heq
    have hfst : q₁.1 = q₂.1 := by
      rw [← hq₁.2.1.1, ← hq₂.2.1.1, h1, h2]
    cases q₁ with | mk n₁ x₁ =>
    cases q₂ with | mk n₂ x₂ =>
    cases x₁ with | mk m₁ r₁ =>
    cases x₂ with | mk m₂ r₂ =>
    dsimp at h1 h2 hfst
    subst h1; subst h2; subst hfst
    rfl
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioo] at hp
    rcases hp with ⟨⟨⟨hmW, _⟩, hrm⟩, ⟨hrW, _⟩, hmrH, hrr, hP⟩
    have hm0 : 0 < p.1 := by omega
    have hr0 : 0 < p.2 := by omega
    have hmr0 : 0 < p.1 * p.2 := Nat.mul_pos hm0 hr0
    have hrough : isRough z (p.1 * p.2) := (isRough_mul_iff hm0 hr0).mpr ⟨hrm, hrr⟩
    refine ⟨⟨p.1 * p.2, (p.1, p.2)⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioo, Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨⟨hmr0, hmrH⟩, hrough, hP⟩, ⟨⟨trivial, by omega⟩, hmW, hrW⟩⟩
  · intro q _
    rfl

/-! ### Elementary error block bounds -/

private lemma sum_nonrough_vonMangoldt_le {H : ℕ} (hH : 4 ≤ H) {z : ℝ} (hz : 1 ≤ z)
    (isLiouville : Bool) :
    |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => ¬ isRough z n),
        ArithmeticFunction.vonMangoldt n * gFun isLiouville (H - n)| ≤
      (z + 1) * (Real.log (H : ℝ) / Real.log 2 + 1) * Real.log (H : ℝ) := by
  classical
  have hL_nonneg : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let E := (Finset.Ioo 0 H).filter (fun n => ¬ isRough z n ∧ IsPrimePow n)
  have hfilt :
      (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => ¬ isRough z n),
          ArithmeticFunction.vonMangoldt n * gFun isLiouville (H - n)) =
        ∑ n ∈ E, ArithmeticFunction.vonMangoldt n * gFun isLiouville (H - n) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hnr : ¬ isRough z n
    · by_cases hpp : IsPrimePow n
      · simp [hnr, hpp]
      · have h0 : ArithmeticFunction.vonMangoldt n = 0 :=
          ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
        simp [hnr, hpp, h0]
    · simp [hnr]
  rw [hfilt]
  have hcard : E.card ≤ (⌊z⌋₊ + 1) * (Nat.log 2 H + 1) := by
    have hinj : E.card ≤ (Finset.range (⌊z⌋₊ + 1) ×ˢ Finset.range (Nat.log 2 H + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun n => (n.minFac, n.factorization n.minFac)) ?_ ?_
      · intro n hn
        simp only [E, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_product,
          Finset.mem_range] at hn ⊢
        rcases hn with ⟨⟨hn0, hnH⟩, hnr, hpp⟩
        have hnr' : n ≠ 1 ∧ (n.minFac : ℝ) ≤ z := by
          unfold isRough at hnr
          push Not at hnr
          exact hnr
        have hmf_le : n.minFac ≤ ⌊z⌋₊ := Nat.le_floor hnr'.2
        rcases hpp with ⟨p, k, hp_prime, hk_pos, hpk⟩
        have hp : p.Prime := Nat.prime_iff.mpr hp_prime
        have hmf : n.minFac = p := by
          rw [← hpk]
          exact minFac_prime_pow hp hk_pos
        have hfac : n.factorization n.minFac = k := by
          rw [hmf, ← hpk, Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
        have hpow_le : 2 ^ k ≤ H := by
          calc
            2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
            _ = n := hpk
            _ ≤ H := le_of_lt hnH
        have hk_le : k ≤ Nat.log 2 H := Nat.le_log_of_pow_le one_lt_two hpow_le
        omega
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [E, Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
        have hrec : ∀ (n : ℕ), IsPrimePow n → n.minFac ^ (n.factorization n.minFac) = n := by
          intro n hpp
          rcases hpp with ⟨p, k, hp_prime, hk_pos, hpk⟩
          have hp : p.Prime := Nat.prime_iff.mpr hp_prime
          have hmf : n.minFac = p := by
            rw [← hpk]
            exact minFac_prime_pow hp hk_pos
          have hfac : n.factorization n.minFac = k := by
            rw [hmf, ← hpk, Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
          rw [hfac, hmf, hpk]
        have h1 : n₁.minFac = n₂.minFac := congrArg Prod.fst heq
        have h2 : n₁.factorization n₁.minFac = n₂.factorization n₂.minFac := congrArg Prod.snd heq
        rw [← hrec n₁ hn₁.2.2, ← hrec n₂ hn₂.2.2, h2, h1]
    simpa [Finset.card_product, Finset.card_range] using hinj
  have hlog_nat_le : (Nat.log 2 H : ℝ) ≤ Real.log (H : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hpow : (2 : ℝ) ^ (Nat.log 2 H) ≤ (H : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : H ≠ 0)
    have h1 := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h1
  have hfloor_le : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le (by linarith)
  calc
    |∑ n ∈ E, ArithmeticFunction.vonMangoldt n * gFun isLiouville (H - n)|
        ≤ ∑ n ∈ E, |ArithmeticFunction.vonMangoldt n * gFun isLiouville (H - n)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ E, Real.log (H : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_filter, Finset.mem_Ioo] at hn
          rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          calc
            ArithmeticFunction.vonMangoldt n * |gFun isLiouville (H - n)|
                ≤ ArithmeticFunction.vonMangoldt n * 1 :=
                  mul_le_mul_of_nonneg_left (abs_gFun_le_one isLiouville (H - n))
                    ArithmeticFunction.vonMangoldt_nonneg
            _ = ArithmeticFunction.vonMangoldt n := mul_one _
            _ ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
            _ ≤ Real.log (H : ℝ) :=
                  Real.log_le_log (by exact_mod_cast hn.1.1) (by exact_mod_cast le_of_lt hn.1.2)
    _ = (E.card : ℝ) * Real.log (H : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((⌊z⌋₊ + 1 : ℕ) * (Nat.log 2 H + 1) : ℕ) * Real.log (H : ℝ) := by
          gcongr
    _ ≤ (z + 1) * (Real.log (H : ℝ) / Real.log 2 + 1) * Real.log (H : ℝ) := by
          push_cast
          gcongr

private lemma sum_nonprime_vonMangoldt_le {H : ℕ} (hH : 4 ≤ H) (P : ℕ → Prop) [DecidablePred P]
    (isLiouville : Bool) :
    |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => ¬ n.Prime ∧ P n),
        ArithmeticFunction.vonMangoldt n * gFun isLiouville (H - n)| ≤
      2 * Real.sqrt (H : ℝ) * Real.log (H : ℝ) := by
  calc
    |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => ¬ n.Prime ∧ P n),
        ArithmeticFunction.vonMangoldt n * gFun isLiouville (H - n)|
        ≤ ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => ¬ n.Prime ∧ P n),
            |ArithmeticFunction.vonMangoldt n * gFun isLiouville (H - n)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => ¬ n.Prime ∧ P n),
          ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          calc
            ArithmeticFunction.vonMangoldt n * |gFun isLiouville (H - n)|
                ≤ ArithmeticFunction.vonMangoldt n * 1 :=
                  mul_le_mul_of_nonneg_left (abs_gFun_le_one isLiouville (H - n))
                    ArithmeticFunction.vonMangoldt_nonneg
            _ = ArithmeticFunction.vonMangoldt n := mul_one _
    _ ≤ ∑ n ∈ (Finset.Ioc 0 ⌊(H : ℝ)⌋₊).filter (fun n => ¬ n.Prime),
          ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
            ArithmeticFunction.vonMangoldt_nonneg)
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ioc, Nat.floor_natCast] at hn ⊢
          exact ⟨⟨hn.1.1, le_of_lt hn.1.2⟩, hn.2.1⟩
    _ = Chebyshev.psi (H : ℝ) - Chebyshev.theta (H : ℝ) :=
          (Chebyshev.psi_sub_theta_eq_sum_not_prime (H : ℝ)).symm
    _ ≤ 2 * Real.sqrt (H : ℝ) * Real.log (H : ℝ) :=
          Chebyshev.psi_sub_theta_le (by exact_mod_cast (by omega : 1 ≤ H))

private lemma sum_lamLe_le {H V : ℕ} (hH : 4 ≤ H) (P : ℕ → Prop) [DecidablePred P]
    (isLiouville : Bool) :
    |∑ n ∈ (Finset.Ioo 0 H).filter P, lamLe V n * gFun isLiouville (H - n)| ≤
      (V : ℝ) * Real.log (H : ℝ) := by
  have hL_nonneg : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
  calc
    |∑ n ∈ (Finset.Ioo 0 H).filter P, lamLe V n * gFun isLiouville (H - n)|
        ≤ ∑ n ∈ (Finset.Ioo 0 H).filter P, |lamLe V n * gFun isLiouville (H - n)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ (Finset.Icc 1 V), Real.log (H : ℝ) := by
          have h1 :
              (∑ n ∈ (Finset.Ioo 0 H).filter P, |lamLe V n * gFun isLiouville (H - n)|) =
              ∑ n ∈ ((Finset.Ioo 0 H).filter P).filter (fun n => n ≤ V),
                |lamLe V n * gFun isLiouville (H - n)| := by
            symm
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ => ?_
            by_cases hle : n ≤ V
            · simp [hle]
            · simp [lamLe, ArithmeticFunction.coe_mk, hle]
          rw [h1]
          have h2 :
              (∑ n ∈ ((Finset.Ioo 0 H).filter P).filter (fun n => n ≤ V),
                |lamLe V n * gFun isLiouville (H - n)|) ≤
              ∑ n ∈ ((Finset.Ioo 0 H).filter P).filter (fun n => n ≤ V), Real.log (H : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            simp only [Finset.mem_filter, Finset.mem_Ioo] at hn
            simp only [lamLe, ArithmeticFunction.coe_mk, hn.2, ↓reduceIte, abs_mul,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            calc
              ArithmeticFunction.vonMangoldt n * |gFun isLiouville (H - n)|
                  ≤ ArithmeticFunction.vonMangoldt n * 1 :=
                    mul_le_mul_of_nonneg_left (abs_gFun_le_one isLiouville (H - n))
                      ArithmeticFunction.vonMangoldt_nonneg
              _ = ArithmeticFunction.vonMangoldt n := mul_one _
              _ ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
              _ ≤ Real.log (H : ℝ) :=
                    Real.log_le_log (by exact_mod_cast hn.1.1.1) (by exact_mod_cast le_of_lt hn.1.1.2)
          refine h2.trans ?_
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hL_nonneg)
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc] at hn ⊢
          omega
    _ = (V : ℝ) * Real.log (H : ℝ) := by
          simp [Nat.card_Icc]

private lemma sum_prime_log_div_le (H : ℕ) (_hH : 2 ≤ H) :
    (∑ p ∈ (Finset.range H).filter Nat.Prime, (Real.log (H : ℝ) - Real.log (p : ℝ))) ≤
      (Nat.primeCounting H : ℝ) * Real.log (H : ℝ) - Chebyshev.theta (H : ℝ) := by
  have hsub : (Finset.range H).filter Nat.Prime ⊆ (Finset.Ioc 0 H).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.2.pos, le_of_lt hp.1⟩, hp.2⟩
  have hnonneg : ∀ p ∈ (Finset.Ioc 0 H).filter Nat.Prime,
      0 ≤ Real.log (H : ℝ) - Real.log (p : ℝ) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    rw [sub_nonneg]
    exact Real.log_le_log (by exact_mod_cast hp.1.1) (by exact_mod_cast hp.1.2)
  have hle :
      (∑ p ∈ (Finset.range H).filter Nat.Prime, (Real.log (H : ℝ) - Real.log (p : ℝ))) ≤
        ∑ p ∈ (Finset.Ioc 0 H).filter Nat.Prime, (Real.log (H : ℝ) - Real.log (p : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hnonneg p hp
  have heq :
      (∑ p ∈ (Finset.Ioc 0 H).filter Nat.Prime, (Real.log (H : ℝ) - Real.log (p : ℝ))) =
        (Nat.primeCounting H : ℝ) * Real.log (H : ℝ) - Chebyshev.theta (H : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have htheta :
        (∑ p ∈ (Finset.Ioc 0 H).filter Nat.Prime, Real.log (p : ℝ)) = Chebyshev.theta (H : ℝ) := by
      simp [Chebyshev.theta]
    have hcard : ((Finset.Ioc 0 H).filter Nat.Prime).card = Nat.primeCounting H := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hpH⟩, hp⟩
        exact ⟨by omega, hp⟩
      · rintro ⟨hpH, hp⟩
        exact ⟨⟨hp.pos, by omega⟩, hp⟩
    rw [htheta, hcard]
  linarith

/-! ### Asymptotic helper bounds for large H -/

private lemma eventually_log_mul_le_linear (c a : ℝ) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, c * Real.log x ≤ a * x := by
  have hlo : Real.log =o[atTop] (fun x : ℝ => x ^ (1 : ℝ)) :=
    isLittleO_log_rpow_atTop zero_lt_one
  have hbound : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (a / (|c| + 1)) * ‖x ^ (1 : ℝ)‖ :=
    hlo.bound (by positivity)
  filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hx_nn : 0 ≤ x := by linarith
  rw [Real.rpow_one, Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hx_nn] at hx
  have hc_le : c ≤ |c| + 1 := by linarith [le_abs_self c]
  have h1 : c * Real.log x ≤ (|c| + 1) * Real.log x := mul_le_mul_of_nonneg_right hc_le hlog_nn
  have h2 : (|c| + 1) * Real.log x ≤ (|c| + 1) * ((a / (|c| + 1)) * x) :=
    mul_le_mul_of_nonneg_left hx (by positivity)
  have hne : |c| + 1 ≠ 0 := by positivity
  have h3 : (|c| + 1) * ((a / (|c| + 1)) * x) = a * x := by field_simp [hne]
  linarith

private lemma eventually_asymp_bounds (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (k : ℕ) (_hk : 1 ≤ k) :
    ∀ᶠ H : ℕ in atTop,
      let L := Real.log (H : ℝ)
      let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
      let z := Real.exp (L ^ ((3 : ℝ) / 4))
      let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
      4 ≤ H ∧
      3 ≤ L ∧
      1 ≤ W ∧
      W ^ 5 < H ∧
      (((Finset.range B).powersetCard (3 * k)).card : ℝ) ≤ L ∧
      (W : ℝ) ^ 3 * L ≤ (H : ℝ) / L ^ (10 : ℝ) ∧
      (z + 1) * (L / Real.log 2 + 1) * L ≤ (H : ℝ) / L ^ (2 : ℝ) ∧
      2 * Real.sqrt (H : ℝ) * L ≤ (H : ℝ) / L ^ (2 : ℝ) := by
  have hnat_log : Tendsto (fun H : ℕ => Real.log (H : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL_ge : ∀ᶠ H : ℕ in atTop, (3 : ℝ) ≤ Real.log (H : ℝ) :=
    hnat_log.eventually_ge_atTop 3
  have hH_ge4 : ∀ᶠ H : ℕ in atTop, 4 ≤ H := eventually_ge_atTop 4
  have hW_ge1 : ∀ᶠ H : ℕ in atTop, 1 ≤ ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ := by
    filter_upwards [eventually_ge_atTop 1] with H hH
    have h1 : (1 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) :=
      Real.one_le_rpow (by exact_mod_cast hH) (by norm_num)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr h1).ne'
  -- log L / L bounds
  have hlogL_1 : ∀ᶠ H : ℕ in atTop, 11 * Real.log (Real.log (H : ℝ)) ≤ (0.9 : ℝ) * Real.log (H : ℝ) :=
    hnat_log.eventually (eventually_log_mul_le_linear 11 0.9 (by norm_num))
  have hlogL_2 : ∀ᶠ H : ℕ in atTop, 6 * Real.log (Real.log (H : ℝ)) ≤ (0.2 : ℝ) * Real.log (H : ℝ) :=
    hnat_log.eventually (eventually_log_mul_le_linear 6 0.2 (by norm_num))
  have hlogL_3 : ∀ᶠ H : ℕ in atTop,
      Real.log 2 + 3 * Real.log (Real.log (H : ℝ)) ≤ (0.5 : ℝ) * Real.log (H : ℝ) := by
    have hsub := hnat_log.eventually (eventually_log_mul_le_linear 3 0.25 (by norm_num))
    have hlin := hnat_log.eventually_ge_atTop (4 * Real.log 2)
    filter_upwards [hsub, hlin] with H h1 h2
    linarith
  have hL34 : ∀ᶠ H : ℕ in atTop, (Real.log (H : ℝ)) ^ ((3 : ℝ) / 4) ≤ (0.5 : ℝ) * Real.log (H : ℝ) := by
    filter_upwards [hnat_log.eventually_ge_atTop 16] with H hL
    have hL_pos : 0 < Real.log (H : ℝ) := by linarith
    have h1 : (Real.log (H : ℝ)) ^ ((3 : ℝ) / 4) / Real.log (H : ℝ) =
        (Real.log (H : ℝ)) ^ (-(1 / 4 : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one (Real.log (H : ℝ))]
      rw [← Real.rpow_sub hL_pos]
      norm_num
    have h2 : (Real.log (H : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ (16 : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg hL_pos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16)]
      gcongr
    have h16 : (16 : ℝ) ^ (-(1 / 4 : ℝ)) = (0.5 : ℝ) := by
      have h16eq : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [h16eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h16] at h2
    have h3 : (Real.log (H : ℝ)) ^ ((3 : ℝ) / 4) =
        (Real.log (H : ℝ)) ^ (-(1 / 4 : ℝ)) * Real.log (H : ℝ) := by
      rw [← h1, div_mul_cancel₀ _ hL_pos.ne']
    nlinarith
  have hB_pow : ∀ᶠ H : ℕ in atTop,
      ((⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊ : ℝ)) ^ (3 * k) ≤
        Real.log (H : ℝ) := by
    have hu_top : Tendsto (fun H : ℕ => Real.log (Real.log (H : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp hnat_log
    have h2u_top : Tendsto (fun H : ℕ => 2 * Real.log (Real.log (H : ℝ))) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr hu_top
    have hbound := h2u_top.eventually (eventually_log_mul_le_linear (3 * (k : ℝ)) (1 / 2) (by norm_num))
    filter_upwards [hbound, hu_top.eventually_ge_atTop 1, hL_ge] with H hb hu1 hL3
    set L := Real.log (H : ℝ)
    set u := Real.log L
    have hu_pos : 0 < u := by linarith
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hB_le : (⌊(1 / 2 - ε / 4) * u / Real.log 2⌋₊ : ℝ) ≤ 2 * u := by
      have hnn : 0 ≤ (1 / 2 - ε / 4) * u / Real.log 2 := by
        have : 0 < 1 / 2 - ε / 4 := by linarith
        positivity
      calc
        (⌊(1 / 2 - ε / 4) * u / Real.log 2⌋₊ : ℝ) ≤ (1 / 2 - ε / 4) * u / Real.log 2 :=
          Nat.floor_le hnn
        _ ≤ (1 * u) / (1 / 2) := by
          gcongr
          linarith
        _ = 2 * u := by ring
    have hB_nn : 0 ≤ (⌊(1 / 2 - ε / 4) * u / Real.log 2⌋₊ : ℝ) := Nat.cast_nonneg _
    calc
      (⌊(1 / 2 - ε / 4) * u / Real.log 2⌋₊ : ℝ) ^ (3 * k)
          ≤ (2 * u) ^ (3 * k) := pow_le_pow_left₀ hB_nn hB_le (3 * k)
      _ = Real.exp ((3 * (k : ℝ)) * Real.log (2 * u)) := by
          rw [← Real.exp_log (pow_pos (by positivity : 0 < 2 * u) (3 * k)), Real.log_pow]
          push_cast
          ring_nf
      _ ≤ Real.exp u := by
          apply Real.exp_le_exp.mpr
          have : (1 / 2 : ℝ) * (2 * u) = u := by ring
          linarith
      _ = L := Real.exp_log (by linarith)
  filter_upwards [hH_ge4, hL_ge, hW_ge1, hlogL_1, hlogL_2, hlogL_3, hL34, hB_pow] with
    H hH4 hL3 hW1 hl1 hl2 hl3 hl34 hBp
  set L := Real.log (H : ℝ)
  set B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
  set z := Real.exp (L ^ ((3 : ℝ) / 4))
  set W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL_pos : 0 < L := by linarith
  have hexpL : Real.exp L = (H : ℝ) := Real.exp_log hH_pos
  have hW_le : (W : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := Nat.floor_le (by positivity)
  have hW5 : W ^ 5 < H := by
    have h1 : ((W ^ 5 : ℕ) : ℝ) < (H : ℝ) := by
      calc
        ((W ^ 5 : ℕ) : ℝ) = (W : ℝ) ^ 5 := by push_cast; rfl
        _ ≤ ((H : ℝ) ^ ((1 : ℝ) / 100)) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg W) hW_le 5
        _ = (H : ℝ) ^ ((5 : ℝ) / 100) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]
            norm_num
        _ < (H : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < H))
            (by norm_num)
        _ = (H : ℝ) := Real.rpow_one _
    exact_mod_cast h1
  have hcard_le : (((Finset.range B).powersetCard (3 * k)).card : ℝ) ≤ L := by
    have hch : Nat.choose B (3 * k) ≤ B ^ (3 * k) := Nat.choose_le_pow B (3 * k)
    rw [Finset.card_powersetCard, Finset.card_range]
    calc
      ((Nat.choose B (3 * k) : ℕ) : ℝ) ≤ ((B ^ (3 * k) : ℕ) : ℝ) := by exact_mod_cast hch
      _ = (B : ℝ) ^ (3 * k) := by push_cast; rfl
      _ ≤ L := hBp
  have hterm0 : (W : ℝ) ^ 3 * L ≤ (H : ℝ) / L ^ (10 : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have hW3 : (W : ℝ) ^ 3 ≤ Real.exp ((0.03 : ℝ) * L) := by
      calc
        (W : ℝ) ^ 3 ≤ ((H : ℝ) ^ ((1 : ℝ) / 100)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg W) hW_le 3
        _ = (H : ℝ) ^ ((3 : ℝ) / 100) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]
          norm_num
        _ = Real.exp ((0.03 : ℝ) * L) := by
          rw [Real.rpow_def_of_pos hH_pos]
          dsimp only [L]
          ring_nf
    have hL11 : L * L ^ (10 : ℝ) = Real.exp (11 * Real.log L) := by
      rw [← Real.exp_log (by positivity : 0 < L * L ^ (10 : ℝ)),
        Real.log_mul hL_pos.ne' (by positivity), Real.log_rpow hL_pos]
      ring_nf
    calc
      (W : ℝ) ^ 3 * L * L ^ (10 : ℝ)
          = (W : ℝ) ^ 3 * (L * L ^ (10 : ℝ)) := by ring
      _ ≤ Real.exp ((0.03 : ℝ) * L) * Real.exp (11 * Real.log L) := by
          rw [hL11]
          exact mul_le_mul_of_nonneg_right hW3 (Real.exp_pos _).le
      _ = Real.exp ((0.03 : ℝ) * L + 11 * Real.log L) := (Real.exp_add _ _).symm
      _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
      _ = (H : ℝ) := hexpL
  have hblock1 : (z + 1) * (L / Real.log 2 + 1) * L ≤ (H : ℝ) / L ^ (2 : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have hz1 : 1 ≤ z := Real.one_le_exp (by positivity)
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hdiv_le : L / Real.log 2 ≤ 2 * L := by
      rw [div_le_iff₀ (Real.log_pos one_lt_two)]
      nlinarith
    have hfac : (z + 1) * (L / Real.log 2 + 1) * L * L ^ (2 : ℝ) ≤ z * L ^ (6 : ℝ) := by
      have hpow2 : L ^ (2 : ℝ) = L ^ 2 := by norm_cast
      have hpow6 : L ^ (6 : ℝ) = L ^ 6 := by norm_cast
      rw [hpow2, hpow6]
      have h1 : z + 1 ≤ 2 * z := by linarith
      have h2 : L / Real.log 2 + 1 ≤ 3 * L := by linarith
      have h3 : (z + 1) * (L / Real.log 2 + 1) ≤ (2 * z) * (3 * L) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have h4 : (2 * z) * (3 * L) * L * L ^ 2 = 6 * z * L ^ 4 := by ring
      have hL2 : (6 : ℝ) ≤ L ^ 2 := by nlinarith
      have h5 : 6 * L ^ 4 ≤ L ^ 6 := by
        calc
          6 * L ^ 4 ≤ L ^ 2 * L ^ 4 := mul_le_mul_of_nonneg_right hL2 (by positivity)
          _ = L ^ 6 := by ring
      calc
        (z + 1) * (L / Real.log 2 + 1) * L * L ^ 2
            ≤ (2 * z) * (3 * L) * L * L ^ 2 := by
              have hnn : 0 ≤ L * L ^ 2 := by positivity
              calc
                (z + 1) * (L / Real.log 2 + 1) * L * L ^ 2
                    = ((z + 1) * (L / Real.log 2 + 1)) * (L * L ^ 2) := by ring
                _ ≤ ((2 * z) * (3 * L)) * (L * L ^ 2) := mul_le_mul_of_nonneg_right h3 hnn
                _ = (2 * z) * (3 * L) * L * L ^ 2 := by ring
        _ = z * (6 * L ^ 4) := by ring
        _ ≤ z * L ^ 6 := mul_le_mul_of_nonneg_left h5 (by positivity)
    refine hfac.trans ?_
    have hL6 : L ^ (6 : ℝ) = Real.exp (6 * Real.log L) := by
      rw [Real.rpow_def_of_pos hL_pos]
      ring_nf
    rw [hL6]
    calc
      z * Real.exp (6 * Real.log L)
          = Real.exp (L ^ ((3 : ℝ) / 4) + 6 * Real.log L) := (Real.exp_add _ _).symm
      _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
      _ = (H : ℝ) := hexpL
  have hnonp : 2 * Real.sqrt (H : ℝ) * L ≤ (H : ℝ) / L ^ (2 : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : Real.sqrt (H : ℝ) = Real.exp ((0.5 : ℝ) * L) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hH_pos]
      dsimp only [L]
      ring_nf
    have h2L3 : 2 * L * L ^ (2 : ℝ) = Real.exp (Real.log 2 + 3 * Real.log L) := by
      rw [← Real.exp_log (by positivity : 0 < 2 * L * L ^ (2 : ℝ)),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) hL_pos.ne', Real.log_rpow hL_pos]
      ring_nf
    calc
      2 * Real.sqrt (H : ℝ) * L * L ^ (2 : ℝ)
          = Real.sqrt (H : ℝ) * (2 * L * L ^ (2 : ℝ)) := by ring
      _ = Real.exp ((0.5 : ℝ) * L) * Real.exp (Real.log 2 + 3 * Real.log L) := by
          rw [hsq, h2L3]
      _ = Real.exp ((0.5 : ℝ) * L + (Real.log 2 + 3 * Real.log L)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
      _ = (H : ℝ) := hexpL
  exact ⟨hH4, hL3, hW1, hW5, hcard_le, hterm0, hblock1, hnonp⟩

private lemma prime_bound_of_vonMangoldt_bound {H : ℕ} {ε C_lam C_cheb : ℝ}
    (hH4 : 4 ≤ H) (hL3 : 3 ≤ Real.log (H : ℝ)) (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    (hnonp : 2 * Real.sqrt (H : ℝ) * Real.log (H : ℝ) ≤ (H : ℝ) / (Real.log (H : ℝ)) ^ (2 : ℝ))
    (hcheb : |(Nat.primeCounting H : ℝ) - Chebyshev.theta (H : ℝ) / Real.log (H : ℝ)| ≤
      (|C_cheb| + 1) * ((H : ℝ) / (Real.log (H : ℝ)) ^ 2))
    (isLiouville : Bool)
    (hLam_bound :
      |∑ n ∈ Finset.Ioo 0 H, ArithmeticFunction.vonMangoldt n * gFun isLiouville (H - n)| ≤
        C_lam * (H : ℝ) / (Real.log (H : ℝ)) ^ ((1 : ℝ) / 2 - ε)) :
    |∑ p ∈ (Finset.range H).filter Nat.Prime, gFun isLiouville (H - p)| ≤
      (C_lam + 1 + (|C_cheb| + 1)) * (H : ℝ) / (Real.log (H : ℝ)) ^ ((3 : ℝ) / 2 - ε) := by
  set L := Real.log (H : ℝ)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  let fLam : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n * gFun isLiouville (H - n)
  have hdecomp_p :
      (∑ p ∈ (Finset.range H).filter Nat.Prime, gFun isLiouville (H - p)) =
        (1 / L) * (∑ n ∈ Finset.Ioo 0 H, fLam n) -
        (1 / L) * (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => ¬ n.Prime ∧ True), fLam n) +
        (1 / L) * (∑ p ∈ (Finset.range H).filter Nat.Prime,
          (L - Real.log (p : ℝ)) * gFun isLiouville (H - p)) := by
    have hsp :
        (∑ n ∈ Finset.Ioo 0 H, fLam n) -
          (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => ¬ n.Prime ∧ True), fLam n) =
          ∑ p ∈ (Finset.range H).filter Nat.Prime, Real.log (p : ℝ) * gFun isLiouville (H - p) := by
      have h := (Finset.sum_filter_add_sum_filter_not (Finset.Ioo 0 H) Nat.Prime fLam).symm
      have hnot :
          ((Finset.Ioo 0 H).filter (fun n => ¬ n.Prime ∧ True)) =
          (Finset.Ioo 0 H).filter (fun n => ¬ n.Prime) := by
        ext n; simp
      have hpr :
          (∑ n ∈ (Finset.Ioo 0 H).filter Nat.Prime, fLam n) =
            ∑ p ∈ (Finset.range H).filter Nat.Prime, Real.log (p : ℝ) * gFun isLiouville (H - p) := by
        have hset : (Finset.Ioo 0 H).filter Nat.Prime = (Finset.range H).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range]
          constructor
          · rintro ⟨⟨_, hpH⟩, hp⟩; exact ⟨hpH, hp⟩
          · rintro ⟨hpH, hp⟩; exact ⟨⟨hp.pos, hpH⟩, hp⟩
        rw [hset]
        refine Finset.sum_congr rfl fun p hp => ?_
        dsimp only [fLam]
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
      rw [hnot, ← hpr]
      linarith
    have hcomb :
        (1 / L) * (∑ n ∈ Finset.Ioo 0 H, fLam n) -
          (1 / L) * (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => ¬ n.Prime ∧ True), fLam n) =
        (1 / L) * ∑ p ∈ (Finset.range H).filter Nat.Prime,
          Real.log (p : ℝ) * gFun isLiouville (H - p) := by
      rw [← mul_sub, hsp]
    rw [hcomb, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    field_simp [hL_pos.ne']
    ring
  have hP1 :
      |(1 / L) * (∑ n ∈ Finset.Ioo 0 H, fLam n)| ≤ C_lam * (H : ℝ) / L ^ ((3 : ℝ) / 2 - ε) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / L)]
    calc
      (1 / L) * |∑ n ∈ Finset.Ioo 0 H, fLam n|
          ≤ (1 / L) * (C_lam * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε)) :=
            mul_le_mul_of_nonneg_left hLam_bound (by positivity)
      _ = C_lam * (H : ℝ) / L ^ ((3 : ℝ) / 2 - ε) := by
            have hexp : L ^ ((3 : ℝ) / 2 - ε) = L ^ ((1 : ℝ) / 2 - ε) * L := by
              conv_rhs => rhs; rw [← Real.rpow_one L]
              rw [← Real.rpow_add hL_pos]
              congr 1; ring
            rw [hexp]
            field_simp [hL_pos.ne']
  have hP2 :
      |(1 / L) * (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => ¬ n.Prime ∧ True), fLam n)| ≤
        1 * (H : ℝ) / L ^ ((3 : ℝ) / 2 - ε) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / L)]
    have h1 := (sum_nonprime_vonMangoldt_le hH4 (fun _ => True) isLiouville).trans hnonp
    calc
      (1 / L) * |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => ¬ n.Prime ∧ True), fLam n|
          ≤ (1 / L) * ((H : ℝ) / L ^ (2 : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (H : ℝ) / L ^ (3 : ℝ) := by
            have hexp : L ^ (3 : ℝ) = L ^ (2 : ℝ) * L := by
              conv_rhs => rhs; rw [← Real.rpow_one L]
              rw [← Real.rpow_add hL_pos]
              norm_num
            rw [hexp]
            field_simp [hL_pos.ne']
      _ ≤ 1 * (H : ℝ) / L ^ ((3 : ℝ) / 2 - ε) := by
            rw [one_mul]
            gcongr
            linarith
  have hP3 :
      |(1 / L) * (∑ p ∈ (Finset.range H).filter Nat.Prime,
        (L - Real.log (p : ℝ)) * gFun isLiouville (H - p))| ≤
        (|C_cheb| + 1) * (H : ℝ) / L ^ ((3 : ℝ) / 2 - ε) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / L)]
    have hcheb_mul :
        (Nat.primeCounting H : ℝ) * L - Chebyshev.theta (H : ℝ) ≤
          (|C_cheb| + 1) * (H : ℝ) / L := by
      have hle := (le_abs_self _).trans hcheb
      have hmul := mul_le_mul_of_nonneg_right hle hL_pos.le
      have h1 : ((Nat.primeCounting H : ℝ) - Chebyshev.theta (H : ℝ) / L) * L =
          (Nat.primeCounting H : ℝ) * L - Chebyshev.theta (H : ℝ) := by
        field_simp [hL_pos.ne']
      have h2 : (|C_cheb| + 1) * ((H : ℝ) / L ^ 2) * L = (|C_cheb| + 1) * (H : ℝ) / L := by
        field_simp [hL_pos.ne']
      linarith
    have hsum_le :
        |∑ p ∈ (Finset.range H).filter Nat.Prime,
          (L - Real.log (p : ℝ)) * gFun isLiouville (H - p)| ≤
        (|C_cheb| + 1) * (H : ℝ) / L := by
      calc
        |∑ p ∈ (Finset.range H).filter Nat.Prime,
            (L - Real.log (p : ℝ)) * gFun isLiouville (H - p)|
            ≤ ∑ p ∈ (Finset.range H).filter Nat.Prime,
                |(L - Real.log (p : ℝ)) * gFun isLiouville (H - p)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ (Finset.range H).filter Nat.Prime, (L - Real.log (p : ℝ)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              rw [Finset.mem_filter, Finset.mem_range] at hp
              have hnn : 0 ≤ L - Real.log (p : ℝ) := by
                rw [sub_nonneg]
                exact Real.log_le_log (by exact_mod_cast hp.2.pos) (by exact_mod_cast le_of_lt hp.1)
              rw [abs_mul, abs_of_nonneg hnn]
              calc
                (L - Real.log (p : ℝ)) * |gFun isLiouville (H - p)|
                    ≤ (L - Real.log (p : ℝ)) * 1 :=
                      mul_le_mul_of_nonneg_left (abs_gFun_le_one isLiouville (H - p)) hnn
                _ = L - Real.log (p : ℝ) := mul_one _
        _ ≤ (Nat.primeCounting H : ℝ) * L - Chebyshev.theta (H : ℝ) :=
              sum_prime_log_div_le H (by omega)
        _ ≤ (|C_cheb| + 1) * (H : ℝ) / L := hcheb_mul
    calc
      (1 / L) * |∑ p ∈ (Finset.range H).filter Nat.Prime,
          (L - Real.log (p : ℝ)) * gFun isLiouville (H - p)|
          ≤ (1 / L) * ((|C_cheb| + 1) * (H : ℝ) / L) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (|C_cheb| + 1) * (H : ℝ) / L ^ (2 : ℝ) := by
            have h2 : L ^ (2 : ℝ) = L * L := by
              rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.rpow_add hL_pos, Real.rpow_one]
            rw [h2]
            field_simp [hL_pos.ne']
      _ ≤ (|C_cheb| + 1) * (H : ℝ) / L ^ ((3 : ℝ) / 2 - ε) := by
            gcongr
            linarith
  rw [hdecomp_p]
  have htri := abs_sub_add_le
    ((1 / L) * (∑ n ∈ Finset.Ioo 0 H, fLam n))
    ((1 / L) * (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => ¬ n.Prime ∧ True), fLam n))
    ((1 / L) * (∑ p ∈ (Finset.range H).filter Nat.Prime,
      (L - Real.log (p : ℝ)) * gFun isLiouville (H - p)))
  calc
    _ ≤ _ := htri
    _ ≤ C_lam * (H : ℝ) / L ^ ((3 : ℝ) / 2 - ε) +
          1 * (H : ℝ) / L ^ ((3 : ℝ) / 2 - ε) +
          (|C_cheb| + 1) * (H : ℝ) / L ^ ((3 : ℝ) / 2 - ε) := by linarith
    _ = (C_lam + 1 + (|C_cheb| + 1)) * (H : ℝ) / L ^ ((3 : ℝ) / 2 - ε) := by ring

end Conjectures.Goldbach.RoughShiftedPrimeVaughanChowlaReductionAux

theorem Conjectures.Goldbach.RoughShiftedPrimeVaughanChowlaReduction : (by
  classical
  exact
    let g : Bool → ℕ → ℝ := fun isLiouville n =>
      if isLiouville then (ArithmeticFunction.liouville n : ℝ)
      else (ArithmeticFunction.moebius n : ℝ)
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : ℝ, 0 < A → ∀ k : ℕ, 1 ≤ k →
      ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let z := Real.exp (L ^ ((3 : ℝ) / 4))
        let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
        let hit := fun j n : ℕ =>
          ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
            Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
            p ∣ n
        let pat := fun (J : Finset ℕ) (n : ℕ) =>
          let S := (Finset.range B).filter (fun j => hit j n)
          S.filter (fun j => (S.filter (· < j)).card < 3 * k) = J
        ∀ J ∈ (Finset.range B).powersetCard (3 * k),
        ∀ isLiouville : Bool,
          |∑ d ∈ (Finset.Icc 1 (W ^ 2)).filter (fun d : ℕ => d = 1 ∨ z < (d.minFac : ℝ)),
            (ArithmeticFunction.moebius d : ℝ) *
              ∑ h ∈ (Finset.Ioo 0 H).filter (fun h : ℕ =>
                d * h < H ∧ (h = 1 ∨ z < (h.minFac : ℝ)) ∧ pat J (H - d * h)),
                Real.log (h : ℝ) * g isLiouville (H - d * h)| ≤
            C * (H : ℝ) / L ^ A) →
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : ℝ, 0 < A → ∀ k : ℕ, 1 ≤ k →
      ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let z := Real.exp (L ^ ((3 : ℝ) / 4))
        let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
        let hit := fun j n : ℕ =>
          ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
            Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
            p ∣ n
        let pat := fun (J : Finset ℕ) (n : ℕ) =>
          let S := (Finset.range B).filter (fun j => hit j n)
          S.filter (fun j => (S.filter (· < j)).card < 3 * k) = J
        ∀ J ∈ (Finset.range B).powersetCard (3 * k),
        ∀ a : ℕ → ℝ, (∀ q : ℕ, |a q| ≤ L) →
        ∀ isLiouville : Bool,
          |∑ q ∈ (Finset.Icc 1 (W ^ 5)).filter (fun q : ℕ => q = 1 ∨ z < (q.minFac : ℝ)),
            a q *
              ∑ h ∈ (Finset.Ioo 0 H).filter (fun h : ℕ =>
                q * h < H ∧ (h = 1 ∨ z < (h.minFac : ℝ)) ∧ pat J (H - q * h)),
                g isLiouville (H - q * h)| ≤
            C * (H : ℝ) / L ^ A) →
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ C_β A : ℝ, 0 < C_β → 0 < A →
      ∃ k : ℕ, 1 ≤ k ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let z := Real.exp (L ^ ((3 : ℝ) / 4))
        let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
        let hit := fun j n : ℕ =>
          ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
            Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
            p ∣ n
        let pat := fun (J : Finset ℕ) (n : ℕ) =>
          let S := (Finset.range B).filter (fun j => hit j n)
          S.filter (fun j => (S.filter (· < j)).card < 3 * k) = J
        ∀ J ∈ (Finset.range B).powersetCard (3 * k),
        ∀ b : ℕ → ℝ, (∀ r : ℕ, |b r| ≤ L ^ C_β) →
        ∀ isLiouville : Bool,
          |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m : ℕ => m = 1 ∨ z < (m.minFac : ℝ)),
            ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r : ℕ => m * r < H ∧ pat J (H - m * r)),
              (ArithmeticFunction.moebius m : ℝ) * b r * g isLiouville (H - m * r)| ≤
            C * (H : ℝ) / L ^ A) →
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ k : ℕ, 1 ≤ k →
      ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
        let hit := fun j n : ℕ =>
          ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
            Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
            p ∣ n
        let typ := fun n : ℕ => 3 * k ≤ ((Finset.range B).filter (fun j => hit j n)).card
        (((Finset.range H).filter (fun p : ℕ => p.Prime ∧ ¬ typ (H - p))).card : ℝ) ≤
          C * (H : ℝ) / L ^ ((3 : ℝ) / 2 - ε / 2)) →
    ∀ ε : ℝ, 0 < ε → ε < (1 / 2 : ℝ) →
      ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
        let L := Real.log (H : ℝ)
        ∀ isLiouville : Bool,
          |∑ n ∈ Finset.Ioo 0 H,
            ArithmeticFunction.vonMangoldt n * g isLiouville (H - n)| ≤
            C * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε) ∧
          |∑ p ∈ (Finset.range H).filter Nat.Prime,
            g isLiouville (H - p)| ≤
            C * (H : ℝ) / L ^ ((3 : ℝ) / 2 - ε)) :=
  open Conjectures.Goldbach.RoughShiftedPrimeVaughanChowlaReductionAux in by
  classical
  dsimp only
  intro h1 h2 h3 h4 ε hε0 hεhalf
  have hε1 : ε < 1 := by linarith
  rcases h3 ε hε0 hε1 1 10 zero_lt_one (by norm_num) with ⟨k, hk, C₃, hC₃, H₃, hH₃, h3_bound⟩
  rcases h1 ε hε0 hε1 10 (by norm_num) k hk with ⟨C₁, hC₁, H₁, hH₁, h1_bound⟩
  rcases h2 ε hε0 hε1 10 (by norm_num) k hk with ⟨C₂, hC₂, H₂, hH₂, h2_bound⟩
  rcases h4 ε hε0 hε1 k hk with ⟨C₄, hC₄, H₄, hH₄, h4_bound⟩
  -- Extract Chebyshev prime-tail BigO bound
  obtain ⟨C_cheb, hCheb_ev⟩ := Chebyshev.primeCounting_sub_theta_div_log_isBigO.bound
  have hCheb_nat : ∀ᶠ H : ℕ in Filter.atTop,
      |(Nat.primeCounting H : ℝ) - Chebyshev.theta (H : ℝ) / Real.log (H : ℝ)| ≤
        (|C_cheb| + 1) * ((H : ℝ) / (Real.log (H : ℝ)) ^ 2) := by
    have hnat_ev := tendsto_natCast_atTop_atTop.eventually hCheb_ev
    filter_upwards [hnat_ev, Filter.eventually_ge_atTop 4] with H hH hH4
    have hL_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
    have hfloor : ⌊(H : ℝ)⌋₊ = H := Nat.floor_natCast H
    rw [hfloor, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hH
    have hC_le : C_cheb ≤ |C_cheb| + 1 := by linarith [le_abs_self C_cheb]
    exact hH.trans (mul_le_mul_of_nonneg_right hC_le (by positivity))
  obtain ⟨H₅, hH₅⟩ := Filter.eventually_atTop.mp (eventually_asymp_bounds ε hε0 hεhalf k hk)
  obtain ⟨H₆, hH₆⟩ := Filter.eventually_atTop.mp hCheb_nat
  let C_lam : ℝ := 3 + C₁ + C₂ + C₃ + C₄
  let C : ℝ := C_lam + 1 + (|C_cheb| + 1)
  have hC_pos : 0 < C := by positivity
  let H₀ : ℕ := max 4 (max H₁ (max H₂ (max H₃ (max H₄ (max H₅ H₆)))))
  refine ⟨C, hC_pos, H₀, le_max_left _ _, ?_⟩
  intro H hH hHeven isLiouville
  have hH_1 : H₁ ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH
  have hH_2 : H₂ ≤ H :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hH
  have hH_3 : H₃ ≤ H :=
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)) hH
  have hH_4 : H₄ ≤ H :=
    le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hH
  have hH_5 : H₅ ≤ H :=
    le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _)
      (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
      (le_max_right _ _)) hH
  have hH_6 : H₆ ≤ H :=
    le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_right _ _)
      (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
      (le_max_right _ _)) hH
  rcases hH₅ H hH_5 with ⟨hH4, hL3, hW1, hW5, hcard_le, hterm0, hblock1, hnonp⟩
  set L := Real.log (H : ℝ)
  set B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
  set z := Real.exp (L ^ ((3 : ℝ) / 4))
  set W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
  let hit : ℕ → ℕ → Prop := fun j n =>
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
      Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
      p ∣ n
  let pat : Finset ℕ → ℕ → Prop := fun J n =>
    let S := (Finset.range B).filter (fun j => hit j n)
    S.filter (fun j => (S.filter (· < j)).card < 3 * k) = J
  let typ : ℕ → Prop := fun n => 3 * k ≤ ((Finset.range B).filter (fun j => hit j n)).card
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hz_ge1 : 1 ≤ z := Real.one_le_exp (by positivity)
  have h1H := h1_bound H hH_1 hHeven
  have h2H := h2_bound H hH_2 hHeven
  have h3H := h3_bound H hH_3 hHeven
  have h4H := h4_bound H hH_4 hHeven
  -- Step 1: Split Ioo 0 H into non-rough, rough & ¬typ, and rough & typ
  let fLam : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n * gFun isLiouville (H - n)
  have hsplit1 :
      (∑ n ∈ Finset.Ioo 0 H, fLam n) =
        (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => ¬ isRough z n), fLam n) +
        (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ ¬ typ (H - n)), fLam n) +
        (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ typ (H - n)), fLam n) := by
    have ha := (Finset.sum_filter_add_sum_filter_not (Finset.Ioo 0 H) (fun n => isRough z n) fLam).symm
    have hb := (Finset.sum_filter_add_sum_filter_not
      ((Finset.Ioo 0 H).filter (fun n => isRough z n)) (fun n => typ (H - n)) fLam).symm
    simp only [Finset.filter_filter] at hb
    linarith
  -- Bound Block 1: non-rough
  have hB1 : |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => ¬ isRough z n), fLam n| ≤
      (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε) := by
    have h1 := sum_nonrough_vonMangoldt_le hH4 hz_ge1 isLiouville
    have hle_exp : (H : ℝ) / L ^ (2 : ℝ) ≤ (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε) := by
      gcongr
      linarith
    exact (h1.trans hblock1).trans hle_exp
  -- Bound Block 2: rough & ¬typ (split into prime and non-prime)
  have hB2 : |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ ¬ typ (H - n)), fLam n| ≤
      (1 + C₄) * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε) := by
    have hsp2 :
        (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ ¬ typ (H - n)), fLam n) =
          (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => n.Prime ∧ (isRough z n ∧ ¬ typ (H - n))), fLam n) +
          (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => ¬ n.Prime ∧ (isRough z n ∧ ¬ typ (H - n))), fLam n) := by
      have h := (Finset.sum_filter_add_sum_filter_not
        ((Finset.Ioo 0 H).filter (fun n => isRough z n ∧ ¬ typ (H - n))) Nat.Prime fLam).symm
      simp only [Finset.filter_filter] at h
      have h1 :
          ((Finset.Ioo 0 H).filter (fun n => (isRough z n ∧ ¬ typ (H - n)) ∧ n.Prime)) =
          (Finset.Ioo 0 H).filter (fun n => n.Prime ∧ (isRough z n ∧ ¬ typ (H - n))) := by
        ext n; simp only [Finset.mem_filter]; tauto
      have h2 :
          ((Finset.Ioo 0 H).filter (fun n => (isRough z n ∧ ¬ typ (H - n)) ∧ ¬ n.Prime)) =
          (Finset.Ioo 0 H).filter (fun n => ¬ n.Prime ∧ (isRough z n ∧ ¬ typ (H - n))) := by
        ext n; simp only [Finset.mem_filter]; tauto
      rw [h1, h2] at h
      exact h
    have hB2_prime :
        |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => n.Prime ∧ (isRough z n ∧ ¬ typ (H - n))), fLam n| ≤
          C₄ * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε) := by
      calc
        |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => n.Prime ∧ (isRough z n ∧ ¬ typ (H - n))), fLam n|
            ≤ ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => n.Prime ∧ (isRough z n ∧ ¬ typ (H - n))),
                |fLam n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ (Finset.Ioo 0 H).filter (fun n => n.Prime ∧ (isRough z n ∧ ¬ typ (H - n))), L := by
            refine Finset.sum_le_sum fun n hn => ?_
            simp only [Finset.mem_filter, Finset.mem_Ioo] at hn
            dsimp only [fLam]
            rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            calc
              ArithmeticFunction.vonMangoldt n * |gFun isLiouville (H - n)|
                  ≤ ArithmeticFunction.vonMangoldt n * 1 :=
                    mul_le_mul_of_nonneg_left (abs_gFun_le_one isLiouville (H - n))
                      ArithmeticFunction.vonMangoldt_nonneg
              _ = ArithmeticFunction.vonMangoldt n := mul_one _
              _ ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
              _ ≤ L := Real.log_le_log (by exact_mod_cast hn.1.1) (by exact_mod_cast le_of_lt hn.1.2)
        _ ≤ ∑ _n ∈ (Finset.range H).filter (fun p => p.Prime ∧ ¬ typ (H - p)), L := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hL_pos.le)
            intro n hn
            simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range] at hn ⊢
            exact ⟨hn.1.2, hn.2.1, hn.2.2.2⟩
        _ = (((Finset.range H).filter (fun p => p.Prime ∧ ¬ typ (H - p))).card : ℝ) * L := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C₄ * (H : ℝ) / L ^ ((3 : ℝ) / 2 - ε / 2)) * L := by
            gcongr
        _ = C₄ * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε / 2) := by
            have hexp : L ^ ((3 : ℝ) / 2 - ε / 2) = L ^ ((1 : ℝ) / 2 - ε / 2) * L := by
              conv_rhs => rhs; rw [← Real.rpow_one L]
              rw [← Real.rpow_add hL_pos]
              congr 1; ring
            rw [hexp]
            field_simp [hL_pos.ne']
        _ ≤ C₄ * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε) := by
            gcongr
            linarith
    have hB2_nonp :
        |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => ¬ n.Prime ∧ (isRough z n ∧ ¬ typ (H - n))), fLam n| ≤
          (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε) := by
      have h1 := sum_nonprime_vonMangoldt_le hH4 (fun n => isRough z n ∧ ¬ typ (H - n)) isLiouville
      have hle_exp : (H : ℝ) / L ^ (2 : ℝ) ≤ (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε) := by
        gcongr
        linarith
      exact (h1.trans hnonp).trans hle_exp
    rw [hsp2]
    calc
      |(∑ n ∈ (Finset.Ioo 0 H).filter (fun n => n.Prime ∧ (isRough z n ∧ ¬ typ (H - n))), fLam n) +
        (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => ¬ n.Prime ∧ (isRough z n ∧ ¬ typ (H - n))), fLam n)|
          ≤ |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => n.Prime ∧ (isRough z n ∧ ¬ typ (H - n))), fLam n| +
            |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => ¬ n.Prime ∧ (isRough z n ∧ ¬ typ (H - n))), fLam n| :=
            abs_add_le _ _
      _ ≤ C₄ * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε) + (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε) := by
            linarith
      _ = (1 + C₄) * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε) := by ring
  -- Bound Block 3: rough & typ, decomposed by pat J and Vaughan's identity
  have hB3 : |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ typ (H - n)), fLam n| ≤
      (1 + C₁ + C₂ + C₃) * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε) := by
    have hpat_decomp :
        (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ typ (H - n)), fLam n) =
          ∑ J ∈ (Finset.range B).powersetCard (3 * k),
            ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ pat J (H - n)), fLam n := by
      have hff :
          ((Finset.Ioo 0 H).filter (fun n => isRough z n ∧ typ (H - n))) =
          ((Finset.Ioo 0 H).filter (fun n => isRough z n)).filter (fun n => typ (H - n)) := by
        rw [Finset.filter_filter]
      rw [hff, sum_typ_eq_sum_pat hit ((Finset.Ioo 0 H).filter (fun n => isRough z n)) H fLam]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.filter_filter]
    rw [hpat_decomp]
    have hperJ : ∀ J ∈ (Finset.range B).powersetCard (3 * k),
        |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ pat J (H - n)), fLam n| ≤
          (1 + C₁ + C₂ + C₃) * (H : ℝ) / L ^ (10 : ℝ) := by
      intro J hJ
      let PJ : ℕ → Prop := fun n => pat J (H - n)
      let gH : ℕ → ℝ := fun n => gFun isLiouville (H - n)
      let aFun : ℕ → ℝ := fun q => (muLe (W ^ 2) * lamLe (W ^ 3)) q
      let bFun : ℕ → ℝ := fun r =>
        if r < H ∧ isRough z r then
          ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamGt (W ^ 3)) r
        else 0
      -- Apply Vaughan's identity pointwise
      have hv :
          (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ PJ n), fLam n) =
            (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ PJ n),
              lamLe (W ^ 3) n * gH n) +
            (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ PJ n),
              (muLe (W ^ 2) * ArithmeticFunction.log) n * gH n) -
            (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ PJ n),
              ((muLe (W ^ 2) * lamLe (W ^ 3)) *
                (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n * gH n) +
            (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ PJ n),
              (muGt (W ^ 2) *
                ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamGt (W ^ 3))) n * gH n) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hpt := congrArg (fun (φ : ArithmeticFunction ℝ) => φ n) (vaughan_arith (W ^ 2) (W ^ 3))
        dsimp only [fLam, gH]
        rw [hpt]
        simp only [add_apply, sub_apply]
        ring
      -- Term 0 bound
      have hT0 :
          |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ PJ n),
            lamLe (W ^ 3) n * gH n| ≤ (H : ℝ) / L ^ (10 : ℝ) := by
        have h := sum_lamLe_le (V := W ^ 3) hH4 (fun n => isRough z n ∧ PJ n) isLiouville
        have hcast : ((W ^ 3 : ℕ) : ℝ) * L = (W : ℝ) ^ 3 * L := by push_cast; rfl
        rw [hcast] at h
        exact h.trans hterm0
      -- Term 1 bound (matches h1)
      have hT1 :
          |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ PJ n),
            (muLe (W ^ 2) * ArithmeticFunction.log) n * gH n| ≤ C₁ * (H : ℝ) / L ^ (10 : ℝ) := by
        have heq1 :
            (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ PJ n),
              (muLe (W ^ 2) * ArithmeticFunction.log) n * gH n) =
            ∑ d ∈ (Finset.Icc 1 (W ^ 2)).filter (fun d => isRough z d),
              (ArithmeticFunction.moebius d : ℝ) *
                ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => d * h < H ∧ isRough z h ∧ PJ (d * h)),
                  Real.log (h : ℝ) * gH (d * h) := by
          have hrew :
              (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ PJ n),
                (muLe (W ^ 2) * ArithmeticFunction.log) n * gH n) =
              ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ PJ n),
                (∑ x ∈ n.divisorsAntidiagonal,
                  (if x.1 ≤ W ^ 2 then (ArithmeticFunction.moebius x.1 : ℝ) else 0) *
                    Real.log (x.2 : ℝ)) * gH n := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [ArithmeticFunction.mul_apply]
            rfl
          rw [hrew]
          exact sum_conv_Icc (U := W ^ 2) PJ
            (fun d => (ArithmeticFunction.moebius d : ℝ)) (fun h => Real.log (h : ℝ)) gH
        rw [heq1]
        refine (le_of_eq ?_).trans (h1H J hJ isLiouville)
        congr 1
        refine Finset.sum_congr (filter_congr_eq _ fun _ _ => Iff.rfl) fun d _ => ?_
        congr 1
        refine Finset.sum_congr (filter_congr_eq _ fun h _ =>
          and_congr_right fun _ => and_congr_right fun _ => pat_iff_pat) fun h _ => rfl
      -- Term 2 bound (matches h2)
      have hT2 :
          |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ PJ n),
            ((muLe (W ^ 2) * lamLe (W ^ 3)) *
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n * gH n| ≤
            C₂ * (H : ℝ) / L ^ (10 : ℝ) := by
        have ha_bound : ∀ q : ℕ, |aFun q| ≤ L := by
          intro q
          by_cases hq : q ≤ W ^ 5
          · by_cases hq0 : q = 0
            · subst hq0
              simp [aFun, hL_pos.le]
            · calc
                |aFun q| ≤ Real.log (q : ℝ) := abs_muLe_mul_lamLe_le_log (W ^ 2) (W ^ 3) q
                _ ≤ L := Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hq0))
                    (by exact_mod_cast (le_trans hq (le_of_lt hW5)))
          · have hgt : W ^ 2 * W ^ 3 < q := by
              have : W ^ 2 * W ^ 3 = W ^ 5 := by ring
              omega
            have h0 : aFun q = 0 := muLe_mul_lamLe_eq_zero_of_gt (W ^ 2) (W ^ 3) q hgt
            rw [h0, abs_zero]
            exact hL_pos.le
        have heq2 :
            (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ PJ n),
              ((muLe (W ^ 2) * lamLe (W ^ 3)) *
                (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n * gH n) =
            ∑ q ∈ (Finset.Icc 1 (W ^ 5)).filter (fun q => isRough z q),
              aFun q *
                ∑ h ∈ (Finset.Ioo 0 H).filter (fun h => q * h < H ∧ isRough z h ∧ PJ (q * h)),
                  gH (q * h) := by
          have hrew :
              (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ PJ n),
                ((muLe (W ^ 2) * lamLe (W ^ 3)) *
                  (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n * gH n) =
              ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ PJ n),
                (∑ x ∈ n.divisorsAntidiagonal,
                  (if x.1 ≤ W ^ 5 then aFun x.1 else 0) * (1 : ℝ)) * gH n := by
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [Finset.mem_filter, Finset.mem_Ioo] at hn
            rw [ArithmeticFunction.mul_apply]
            congr 1
            refine Finset.sum_congr rfl fun x hx => ?_
            have hx2_ne : x.2 ≠ 0 := by
              intro h0
              have hm := (Nat.mem_divisorsAntidiagonal.mp hx).1
              rw [h0, mul_zero] at hm
              omega
            have hz2 : (ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.2 = 1 := by
              simp [ArithmeticFunction.zeta_apply, hx2_ne]
            rw [hz2, mul_one, mul_one]
            by_cases hle : x.1 ≤ W ^ 5
            · simp [aFun, hle]
            · have hgt : W ^ 2 * W ^ 3 < x.1 := by
                have : W ^ 2 * W ^ 3 = W ^ 5 := by ring
                omega
              simp [aFun, hle, muLe_mul_lamLe_eq_zero_of_gt (W ^ 2) (W ^ 3) x.1 hgt]
          rw [hrew]
          have hconv := sum_conv_Icc (H := H) (U := W ^ 5) (z := z) PJ aFun (fun _ => (1 : ℝ)) gH
          simpa only [one_mul] using hconv
        rw [heq2]
        refine (le_of_eq ?_).trans (h2H J hJ aFun ha_bound isLiouville)
        congr 1
        refine Finset.sum_congr (filter_congr_eq _ fun _ _ => Iff.rfl) fun q _ => ?_
        congr 1
        refine Finset.sum_congr (filter_congr_eq _ fun h _ =>
          and_congr_right fun _ => and_congr_right fun _ => pat_iff_pat) fun h _ => rfl
      -- Term 3 bound (matches h3)
      have hT3 :
          |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ PJ n),
            (muGt (W ^ 2) *
              ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamGt (W ^ 3))) n * gH n| ≤
            C₃ * (H : ℝ) / L ^ (10 : ℝ) := by
        have hb_bound : ∀ r : ℕ, |bFun r| ≤ L ^ (1 : ℝ) := by
          intro r
          rw [Real.rpow_one]
          dsimp only [bFun]
          split_ifs with h
          · by_cases hr0 : r = 0
            · subst hr0
              simp [hL_pos.le]
            · rw [abs_of_nonneg (zeta_mul_lamGt_nonneg (W ^ 3) r)]
              calc
                ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamGt (W ^ 3)) r
                    ≤ Real.log (r : ℝ) := zeta_mul_lamGt_le_log (W ^ 3) r
                _ ≤ L := Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hr0))
                    (by exact_mod_cast le_of_lt h.1)
          · rw [abs_zero]
            exact hL_pos.le
        rw [sum_conv_Ioo_typeII hW1 PJ gH]
        refine (le_of_eq ?_).trans (h3H J hJ bFun hb_bound isLiouville)
        congr 1
        refine Finset.sum_congr (filter_congr_eq _ fun _ _ => Iff.rfl) fun m _ => ?_
        refine Finset.sum_congr (filter_congr_eq _ fun r _ =>
          and_congr_right fun _ => pat_iff_pat) fun r _ => rfl
      rw [hv]
      have htri := abs_add_sub_add_le
        (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ PJ n), lamLe (W ^ 3) n * gH n)
        (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ PJ n),
          (muLe (W ^ 2) * ArithmeticFunction.log) n * gH n)
        (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ PJ n),
          ((muLe (W ^ 2) * lamLe (W ^ 3)) *
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n * gH n)
        (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ PJ n),
          (muGt (W ^ 2) *
            ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lamGt (W ^ 3))) n * gH n)
      calc
        _ ≤ _ := htri
        _ ≤ (H : ℝ) / L ^ (10 : ℝ) + C₁ * (H : ℝ) / L ^ (10 : ℝ) +
              C₂ * (H : ℝ) / L ^ (10 : ℝ) + C₃ * (H : ℝ) / L ^ (10 : ℝ) := by linarith
        _ = (1 + C₁ + C₂ + C₃) * (H : ℝ) / L ^ (10 : ℝ) := by ring
    calc
      |∑ J ∈ (Finset.range B).powersetCard (3 * k),
          ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ pat J (H - n)), fLam n|
          ≤ ∑ J ∈ (Finset.range B).powersetCard (3 * k),
              |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ pat J (H - n)), fLam n| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _J ∈ (Finset.range B).powersetCard (3 * k),
            (1 + C₁ + C₂ + C₃) * (H : ℝ) / L ^ (10 : ℝ) :=
            Finset.sum_le_sum hperJ
      _ = (((Finset.range B).powersetCard (3 * k)).card : ℝ) *
            ((1 + C₁ + C₂ + C₃) * (H : ℝ) / L ^ (10 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ L * ((1 + C₁ + C₂ + C₃) * (H : ℝ) / L ^ (10 : ℝ)) := by
            gcongr
      _ = (1 + C₁ + C₂ + C₃) * (H : ℝ) / L ^ (9 : ℝ) := by
            have hexp : L ^ (10 : ℝ) = L ^ (9 : ℝ) * L := by
              conv_rhs => rhs; rw [← Real.rpow_one L]
              rw [← Real.rpow_add hL_pos]
              norm_num
            rw [hexp]
            field_simp [hL_pos.ne']
      _ ≤ (1 + C₁ + C₂ + C₃) * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε) := by
            gcongr
            linarith
  -- Combine Blocks 1, 2, 3 for the vonMangoldt bound
  have hLam_bound :
      |∑ n ∈ Finset.Ioo 0 H, fLam n| ≤ C_lam * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε) := by
    rw [hsplit1]
    have htri := abs_add3_le
      (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => ¬ isRough z n), fLam n)
      (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ ¬ typ (H - n)), fLam n)
      (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => isRough z n ∧ typ (H - n)), fLam n)
    calc
      _ ≤ _ := htri
      _ ≤ (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε) +
            (1 + C₄) * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε) +
            (1 + C₁ + C₂ + C₃) * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε) := by linarith
      _ = C_lam * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε) := by
            dsimp only [C_lam]; ring
  have hGoal1 :
      |∑ n ∈ Finset.Ioo 0 H, ArithmeticFunction.vonMangoldt n * gFun isLiouville (H - n)| ≤
        C * (H : ℝ) / L ^ ((1 : ℝ) / 2 - ε) := by
    refine hLam_bound.trans ?_
    have hCle : C_lam ≤ C := by dsimp only [C]; linarith [abs_nonneg C_cheb]
    gcongr
  -- Step 2: Deduce the prime sum bound via 1 = log p / L + (L - log p) / L
  have hGoal2 :
      |∑ p ∈ (Finset.range H).filter Nat.Prime, gFun isLiouville (H - p)| ≤
        C * (H : ℝ) / L ^ ((3 : ℝ) / 2 - ε) :=
    prime_bound_of_vonMangoldt_bound hH4 hL3 hε0 hεhalf hnonp (hH₆ H hH_6) isLiouville hLam_bound
  refine ⟨hGoal1, ?_⟩
  refine (le_of_eq ?_).trans hGoal2
  congr 1
