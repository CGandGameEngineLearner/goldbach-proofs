import Mathlib
import Conjectures.CenterManuscripts.NodeFixedSectionProjection.GenericPolyBase

noncomputable section

namespace Conjectures.CenterManuscripts.NodeAlg

open MvPolynomial IntermediateField Module Curve WithZero LaurentSeries

/-- Leading-term predicate for Laurent series `x ∈ L'⸨X⸩`: order `≥ m` and coefficient `m` equals `c`. -/
def lStartsWith {L' : Type} [Field L'] (x : L'⸨X⸩) (m : ℤ) (c : L') : Prop :=
  (m : WithTop ℤ) ≤ x.orderTop ∧ x.coeff m = c

lemma lStartsWith_ne_zero {L' : Type} [Field L'] {x : L'⸨X⸩} {m : ℤ} {c : L'}
    (h : lStartsWith x m c) (hc : c ≠ 0) : x ≠ 0 := by
  intro h0; rw [h0] at h; exact hc (by simpa [lStartsWith] using h.2.symm)

lemma lStartsWith_order_eq {L' : Type} [Field L'] {x : L'⸨X⸩} {m : ℤ} {c : L'}
    (h : lStartsWith x m c) (hc : c ≠ 0) : x.order = m := by
  have hne : x ≠ 0 := lStartsWith_ne_zero h hc
  have hle : (m : WithTop ℤ) ≤ (x.order : WithTop ℤ) := by
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hne]; exact h.1
  have hge : (x.order : WithTop ℤ) ≤ (m : WithTop ℤ) := by
    rw [HahnSeries.order_eq_orderTop_of_ne_zero hne]
    exact HahnSeries.orderTop_le_of_coeff_ne_zero (h.2.symm ▸ hc)
  exact_mod_cast le_antisymm hge hle

lemma lStartsWith_mul {L' : Type} [Field L'] {x y : L'⸨X⸩} {m n : ℤ} {c d : L'}
    (hx : lStartsWith x m c) (hy : lStartsWith y n d) (hc : c ≠ 0) (hd : d ≠ 0) :
    lStartsWith (x * y) (m + n) (c * d) := by
  have hx0 := lStartsWith_ne_zero hx hc
  have hy0 := lStartsWith_ne_zero hy hd
  have hox := lStartsWith_order_eq hx hc
  have hoy := lStartsWith_order_eq hy hd
  have hord : (x * y).order = m + n := by rw [HahnSeries.order_mul hx0 hy0, hox, hoy]
  refine ⟨by rw [← HahnSeries.order_eq_orderTop_of_ne_zero (mul_ne_zero hx0 hy0), hord], ?_⟩
  have hfx := (LaurentSeries.single_order_mul_powerSeriesPart x).symm
  have hfy := (LaurentSeries.single_order_mul_powerSeriesPart y).symm
  rw [hox] at hfx; rw [hoy] at hfy
  rw [hfx, hfy, show HahnSeries.single m (1 : L') * (x.powerSeriesPart : L'⸨X⸩) *
      (HahnSeries.single n 1 * (y.powerSeriesPart : L'⸨X⸩)) =
      HahnSeries.single (m + n) 1 * ((x.powerSeriesPart * y.powerSeriesPart : PowerSeries L') : L'⸨X⸩) by
        calc HahnSeries.single m (1 : L') * (x.powerSeriesPart : L'⸨X⸩) *
              (HahnSeries.single n 1 * (y.powerSeriesPart : L'⸨X⸩))
            = (HahnSeries.single m 1 * HahnSeries.single n 1) *
              ((x.powerSeriesPart : L'⸨X⸩) * (y.powerSeriesPart : L'⸨X⸩)) := by ring
          _ = HahnSeries.single (m + n) 1 *
              ((x.powerSeriesPart * y.powerSeriesPart : PowerSeries L') : L'⸨X⸩) := by
              rw [HahnSeries.single_mul_single, mul_one, map_mul]]
  rw [HahnSeries.coeff_single_mul, sub_self, one_mul,
    show ((0 : ℤ)) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    LaurentSeries.powerSeriesPart_coeff, LaurentSeries.powerSeriesPart_coeff, hox, hoy,
    Int.ofNat_zero, add_zero, add_zero, hx.2, hy.2]

lemma lStartsWith_pow {L' : Type} [Field L'] {x : L'⸨X⸩} {m : ℤ} {c : L'}
    (hx : lStartsWith x m c) (hc : c ≠ 0) :
    ∀ k : ℕ, lStartsWith (x ^ k) ((k : ℤ) * m) (c ^ k)
  | 0 => by simp [lStartsWith]
  | k + 1 => by
    rw [pow_succ, pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact lStartsWith_mul (lStartsWith_pow hx hc k) hx (pow_ne_zero _ hc) hc

lemma lorder_inv {L' : Type} [Field L'] {x : L'⸨X⸩} (hx : x ≠ 0) :
    x⁻¹.order = -x.order := by
  have h := HahnSeries.order_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, HahnSeries.order_one] at h
  omega

lemma lorder_div {L' : Type} [Field L'] {x y : L'⸨X⸩} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x / y).order = x.order - y.order := by
  rw [div_eq_mul_inv, HahnSeries.order_mul hx (inv_ne_zero hy), lorder_inv hy, sub_eq_add_neg]

lemma lle_orderTop_of_forall {L' : Type} [Field L'] {x : L'⸨X⸩} {m : ℤ}
    (h : ∀ j < m, x.coeff j = 0) : (m : WithTop ℤ) ≤ x.orderTop := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx]
    by_contra hlt; push Not at hlt
    exact (mt HahnSeries.coeff_order_eq_zero.mp hx) (h x.order (by exact_mod_cast hlt))

lemma lStartsWith_inv {L' : Type} [Field L'] {x : L'⸨X⸩} {m : ℤ} {c : L'}
    (hx : lStartsWith x m c) (hc : c ≠ 0) :
    lStartsWith x⁻¹ (-m) c⁻¹ := by
  have hx0 := lStartsWith_ne_zero hx hc
  have hox := lStartsWith_order_eq hx hc
  have hord : x⁻¹.order = -m := by rw [lorder_inv hx0, hox]
  refine ⟨by rw [← HahnSeries.order_eq_orderTop_of_ne_zero (inv_ne_zero hx0), hord], ?_⟩
  have h1 : lStartsWith (x * x⁻¹) (m + (-m)) (c * x⁻¹.coeff (-m)) :=
    lStartsWith_mul hx ⟨by rw [← HahnSeries.order_eq_orderTop_of_ne_zero (inv_ne_zero hx0), hord], rfl⟩
      hc (by rw [← hord]; exact mt HahnSeries.coeff_order_eq_zero.mp (inv_ne_zero hx0))
  rw [mul_inv_cancel₀ hx0, add_neg_cancel] at h1
  exact eq_inv_of_mul_eq_one_right (h1.2.symm.trans (by simp))

lemma lStartsWith_zpow {L' : Type} [Field L'] {x : L'⸨X⸩} {m : ℤ} {c : L'}
    (hx : lStartsWith x m c) (hc : c ≠ 0) :
    ∀ k : ℤ, lStartsWith (x ^ k) (k * m) (c ^ k)
  | (n : ℕ) => by simpa [zpow_natCast] using lStartsWith_pow hx hc n
  | Int.negSucc n => by
    rw [zpow_negSucc, zpow_negSucc, Int.negSucc_eq, neg_mul]
    simpa [Nat.cast_add, Nat.cast_one] using lStartsWith_inv (lStartsWith_pow hx hc (n + 1)) (pow_ne_zero _ hc)

/-- Two power series agreeing on all coefficients `≤ N` have powers agreeing on all coefficients `≤ N`. -/
lemma powerSeries_coeff_pow_eq_of_eq {L' : Type} [CommRing L'] {a b : PowerSeries L'} {N : ℕ}
    (h : ∀ j ≤ N, PowerSeries.coeff j a = PowerSeries.coeff j b) :
    ∀ d j, j ≤ N → PowerSeries.coeff j (a ^ d) = PowerSeries.coeff j (b ^ d) := by
  intro d; induction d with
  | zero => intro j _; rfl
  | succ d ih =>
    intro j hj; rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [ih p.1 (by omega), h p.2 (by omega)]

/-- If `a ∈ L'⟦X⟧` has all coefficients `< k` equal to `0`, then `a ^ d` has all coefficients `< d * k` equal to `0`. -/
lemma powerSeries_coeff_pow_eq_zero_of_lt {L' : Type} [CommRing L'] {a : PowerSeries L'} {k : ℕ}
    (ha : ∀ j < k, PowerSeries.coeff j a = 0) :
    ∀ d j, j < d * k → PowerSeries.coeff j (a ^ d) = 0 := by
  intro d; induction d with
  | zero => intro j hj; simp at hj
  | succ d ih =>
    intro j hj; rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases h1 : p.1 < d * k
    · rw [ih p.1 h1, zero_mul]
    · rw [ha p.2 (by nlinarith), mul_zero]

/-- Every power series `w ∈ L'⟦X⟧` with nonzero constant term over an algebraically closed
characteristic-0 field has an `m`-th root `v ∈ L'⟦X⟧` (`m ≥ 1`). -/
lemma powerSeries_exists_pow_eq {L' : Type} [Field L'] [IsAlgClosed L'] [CharZero L']
    {m : ℕ} (hm : 1 ≤ m) {w : PowerSeries L'} (hw : PowerSeries.constantCoeff w ≠ 0) :
    ∃ v : PowerSeries L', v ^ m = w ∧ PowerSeries.constantCoeff v ≠ 0 := by
  classical
  obtain ⟨c0, hc0⟩ : ∃ c0 : L', c0 ^ m = PowerSeries.constantCoeff w := by
    let p : Polynomial L' := Polynomial.X ^ m - Polynomial.C (PowerSeries.constantCoeff w)
    have hdeg : p.degree ≠ 0 := by
      have hlt : (Polynomial.C (PowerSeries.constantCoeff w)).degree < (Polynomial.X ^ m : Polynomial L').degree := by
        rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (by omega : 0 < m))
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
      simp [show m ≠ 0 by omega]
    obtain ⟨c0, hc0⟩ := IsAlgClosed.exists_root p hdeg
    exact ⟨c0, sub_eq_zero.mp (by simpa [p] using hc0)⟩
  have hc0_ne : c0 ≠ 0 := fun h0 => hw (by rw [← hc0, h0, zero_pow (by omega)])
  have hmc_ne : (m : L') * c0 ^ (m - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hc0_ne)
  let c : ℕ → L' := WellFounded.fix Nat.lt_wfRel.wf (C := fun _ => L') fun k f =>
    if hk : k = 0 then c0
    else
      let trunc : PowerSeries L' :=
        ∑ i ∈ Finset.range k, PowerSeries.C (if hi : i < k then f i hi else 0) * PowerSeries.X ^ i
      (PowerSeries.coeff k w - PowerSeries.coeff k (trunc ^ m)) / ((m : L') * c0 ^ (m - 1))
  let v : PowerSeries L' := PowerSeries.mk c
  have hc_zero : c 0 = c0 := by dsimp only [c]; rw [WellFounded.fix_eq]; simp
  have hv_pow : ∀ k : ℕ, PowerSeries.coeff k (v ^ m) = PowerSeries.coeff k w := by
    intro k
    by_cases hk : k = 0
    · subst hk
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        map_pow, show PowerSeries.constantCoeff v = c 0 by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk], hc_zero, hc0]
    · let trunc : PowerSeries L' := ∑ i ∈ Finset.range k, PowerSeries.C (c i) * PowerSeries.X ^ i
      let rem : PowerSeries L' := PowerSeries.mk fun j => if j < k then 0 else c j
      have hv_eq : v = trunc + rem := by
        ext j; simp only [v, trunc, rem, map_add, PowerSeries.coeff_mk, map_sum,
          PowerSeries.coeff_C_mul_X_pow]
        by_cases hj : j < k
        · rw [Finset.sum_eq_single j (fun i _ hne => by simp [hne.symm])
            (fun hn => (hn (Finset.mem_range.mpr hj)).elim)]; simp [hj]
        · rw [Finset.sum_eq_zero fun i hi => by
            have := Finset.mem_range.mp hi; simp [show j ≠ i by omega]]; simp [hj]
      have hrem_lt : ∀ j < k, PowerSeries.coeff j rem = 0 := fun j hj => by
        simp [rem, hj]
      have htrunc0 : PowerSeries.coeff 0 trunc = c0 := by
        simp only [trunc, map_sum, PowerSeries.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single 0 (fun i _ hne => by simp [hne.symm])
          (fun hn => (hn (Finset.mem_range.mpr (by omega))).elim)]; simp [hc_zero]
      have hsplit : PowerSeries.coeff k (v ^ m) =
          PowerSeries.coeff k (trunc ^ m) + (m : L') * c0 ^ (m - 1) * c k := by
        rw [hv_eq, add_comm trunc rem, add_pow, map_sum]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos m))]
        have hterm0 : PowerSeries.coeff k (rem ^ 0 * trunc ^ (m - 0) * (m.choose 0 : PowerSeries L')) =
            PowerSeries.coeff k (trunc ^ m) := by simp
        rw [hterm0]; congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_range.mpr (by omega : 1 < m + 1)⟩)]
        have hrest0 : ∑ i ∈ (Finset.range (m + 1) |>.erase 0).erase 1,
            PowerSeries.coeff k (rem ^ i * trunc ^ (m - i) * (m.choose i : PowerSeries L')) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have h1 : i ≠ 1 := (Finset.mem_erase.mp hi).1
          have h0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          have hi2 : 2 ≤ i := by omega
          rw [mul_assoc, PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hp_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
          rw [powerSeries_coeff_pow_eq_zero_of_lt hrem_lt i p.1 (by nlinarith), zero_mul]
        rw [hrest0, add_zero, pow_one, Nat.choose_one_right, mul_assoc, PowerSeries.coeff_mul,
          Finset.sum_eq_single (k, 0)
            (fun p hp hne => by
              have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
              have hlt : p.1 < k := by
                by_contra hge; exact hne (Prod.ext (by omega) (by omega))
              rw [hrem_lt p.1 hlt, zero_mul])
            (fun hn => (hn (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero k))).elim)]
        have hremk : PowerSeries.coeff k rem = c k := by simp [rem]
        have htpow0 : PowerSeries.coeff 0 (trunc ^ (m - 1) * (m : PowerSeries L')) =
            c0 ^ (m - 1) * (m : L') := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow,
            ← PowerSeries.coeff_zero_eq_constantCoeff_apply, htrunc0, map_natCast]
        rw [hremk, htpow0]; ring
      have hck : c k = (PowerSeries.coeff k w - PowerSeries.coeff k (trunc ^ m)) / ((m : L') * c0 ^ (m - 1)) := by
        dsimp only [c]; rw [WellFounded.fix_eq]; simp only [dite_eq_right hk]
        have htr_eq : (∑ i ∈ Finset.range k, PowerSeries.C (if hi : i < k then
            WellFounded.fix Nat.lt_wfRel.wf (C := fun _ => L') (fun k f =>
              if hk : k = 0 then c0
              else
                let trunc : PowerSeries L' :=
                  ∑ i ∈ Finset.range k, PowerSeries.C (if hi : i < k then f i hi else 0) * PowerSeries.X ^ i
                (PowerSeries.coeff k w - PowerSeries.coeff k (trunc ^ m)) / ((m : L') * c0 ^ (m - 1))) i
            else 0) * PowerSeries.X ^ i) = trunc :=
          Finset.sum_congr rfl fun i hi => by
            have hik : i < k := Finset.mem_range.mp hi
            rw [dif_pos hik]
        rw [htr_eq]
      rw [hsplit, hck, mul_div_cancel₀ _ hmc_ne]; ring
  exact ⟨v, PowerSeries.ext hv_pow, by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, hc_zero]; exact hc0_ne⟩

/-- Substitution `f ↦ f.subst a` in `L'⟦X⟧` where `a` starts with `c * X^k` (`k ≥ 1`, `c ≠ 0`). -/
lemma powerSeries_subst_order_and_lead {L' : Type} [Field L']
    {a : PowerSeries L'} {k : ℕ} (hk : 1 ≤ k) {c : L'} (hc : c ≠ 0)
    (ha_lt : ∀ j < k, PowerSeries.coeff j a = 0) (ha_k : PowerSeries.coeff k a = c) :
    let ha : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact ha_lt 0 (by omega))
    Function.Injective (PowerSeries.substAlgHom ha : PowerSeries L' →ₐ[L'] PowerSeries L') ∧
    ∀ f : PowerSeries L', f ≠ 0 →
      let d := f.order.toNat
      (∀ j < d * k, PowerSeries.coeff j (f.subst a) = 0) ∧
      PowerSeries.coeff (d * k) (f.subst a) = PowerSeries.coeff d f * c ^ d := by
  intro ha
  have hpow_lead (d : ℕ) : (∀ j < d * k, PowerSeries.coeff j (a ^ d) = 0) ∧
      PowerSeries.coeff (d * k) (a ^ d) = c ^ d := by
    induction d with
    | zero => exact ⟨fun j hj => by simp at hj, by simp⟩
    | succ d ih =>
      refine ⟨powerSeries_coeff_pow_eq_zero_of_lt ha_lt (d + 1), ?_⟩
      rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (d * k, k)
        (fun p hp hne => by
          have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          by_cases h1 : p.1 < d * k
          · rw [ih.1 p.1 h1, zero_mul]
          · have h2 : p.2 < k := by
              by_contra hge; exact hne (Prod.ext (by nlinarith) (by nlinarith))
            rw [ha_lt p.2 h2, mul_zero])
        (fun hn => (hn (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by ring))).elim),
        ih.2, ha_k, pow_succ]
  have hmain : ∀ f : PowerSeries L', f ≠ 0 →
      let d := f.order.toNat
      (∀ j < d * k, PowerSeries.coeff j (f.subst a) = 0) ∧
      PowerSeries.coeff (d * k) (f.subst a) = PowerSeries.coeff d f * c ^ d := by
    intro f hf d
    have hd_spec : f.order = (d : ℕ∞) := by
      have hne_top : f.order ≠ ⊤ := mt PowerSeries.order_eq_top.mp hf
      exact (ENat.coe_toNat hne_top).symm
    have hfd_lt : ∀ i < d, PowerSeries.coeff i f = 0 := fun i hi =>
      PowerSeries.coeff_of_lt_order i (by rw [hd_spec]; exact_mod_cast hi)
    constructor
    · intro j hj
      rw [PowerSeries.coeff_subst' ha]
      refine finsum_eq_zero_of_forall_eq_zero fun i => ?_
      by_cases hi : i < d
      · rw [hfd_lt i hi, zero_smul]
      · rw [smul_eq_mul, (hpow_lead i).1 j (by nlinarith), mul_zero]
    · rw [PowerSeries.coeff_subst' ha]
      rw [finsum_eq_single _ d fun i hne => ?_]
      · rw [smul_eq_mul, (hpow_lead d).2]
      · by_cases hi : i < d
        · rw [hfd_lt i hi, zero_smul]
        · have hgt : d < i := lt_of_le_of_ne (not_lt.mp hi) hne.symm
          rw [smul_eq_mul, (hpow_lead i).1 (d * k) (by nlinarith), mul_zero]
  refine ⟨?_, hmain⟩
  rw [injective_iff_map_eq_zero]
  intro f hf; by_contra hne
  have h1 := (hmain f hne).2
  have hf0 : f.subst a = 0 := by simpa [PowerSeries.coe_substAlgHom] using hf
  rw [hf0, map_zero] at h1
  have hcd_ne : PowerSeries.coeff f.order.toNat f ≠ 0 := PowerSeries.coeff_order hne
  exact mul_ne_zero hcd_ne (pow_ne_zero _ hc) h1.symm

/-- Given `a ∈ L'⟦X⟧` starting with `c * X^k` (`k ≥ 1`, `c ≠ 0`), lift substitution
`f ↦ f.subst a` to an `L'`-algebra embedding `L'⸨X⸩ →ₐ[L'] L'⸨X⸩` multiplying orders by `k`. -/
lemma laurent_subst_of_lead {L' : Type} [Field L']
    {a : PowerSeries L'} {k : ℕ} (hk : 1 ≤ k) {c : L'} (hc : c ≠ 0)
    (ha_lt : ∀ j < k, PowerSeries.coeff j a = 0) (ha_k : PowerSeries.coeff k a = c) :
    ∃ ψ : L'⸨X⸩ →ₐ[L'] L'⸨X⸩,
      (∀ p : PowerSeries L', ψ (HahnSeries.ofPowerSeries ℤ L' p) =
        HahnSeries.ofPowerSeries ℤ L' (p.subst a)) ∧
      (∀ f : L'⸨X⸩, (ψ f).order = (k : ℤ) * f.order) ∧
      (∀ f : L'⸨X⸩, f ≠ 0 →
        (ψ f).coeff ((k : ℤ) * f.order) = f.coeff f.order * c ^ f.order) := by
  let ha : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact ha_lt 0 (by omega))
  obtain ⟨hinj_ps, hlead_ps⟩ := powerSeries_subst_order_and_lead hk hc ha_lt ha_k
  let ι : PowerSeries L' →+* L'⸨X⸩ :=
    (HahnSeries.ofPowerSeries ℤ L').comp (PowerSeries.substAlgHom ha).toRingHom
  have hι_inj : Function.Injective ι := HahnSeries.ofPowerSeries_injective.comp hinj_ps
  let ψ0 : L'⸨X⸩ →+* L'⸨X⸩ := IsFractionRing.lift hι_inj
  let ψ : L'⸨X⸩ →ₐ[L'] L'⸨X⸩ :=
    { ψ0 with
      commutes' := fun c => by
        have hC : algebraMap L' L'⸨X⸩ c = algebraMap (PowerSeries L') L'⸨X⸩ (PowerSeries.C c) := by
          rw [LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_C, LaurentSeries.algebraMap_apply]
        change ψ0 (algebraMap L' L'⸨X⸩ c) = algebraMap L' L'⸨X⸩ c
        rw [hC, IsFractionRing.lift_algebraMap hι_inj (PowerSeries.C c)]
        dsimp only [ι, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [show (PowerSeries.substAlgHom ha) (PowerSeries.C c) = PowerSeries.C c from
          (PowerSeries.substAlgHom ha).commutes c,
          ← LaurentSeries.coe_algebraMap] }
  have hψ_ps (p : PowerSeries L') :
      ψ (HahnSeries.ofPowerSeries ℤ L' p) = HahnSeries.ofPowerSeries ℤ L' (p.subst a) := by
    have h1 : ψ (HahnSeries.ofPowerSeries ℤ L' p) = ψ0 (algebraMap (PowerSeries L') L'⸨X⸩ p) := rfl
    rw [h1, IsFractionRing.lift_algebraMap hι_inj p]
    dsimp only [ι, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [PowerSeries.coe_substAlgHom]
  have hps_info (p : PowerSeries L') (hp : p ≠ 0) :
      let m := p.order.toNat
      (ψ (HahnSeries.ofPowerSeries ℤ L' p)).order = (k : ℤ) * (m : ℤ) ∧
      (ψ (HahnSeries.ofPowerSeries ℤ L' p)).coeff ((k : ℤ) * (m : ℤ)) =
        PowerSeries.coeff m p * c ^ m := by
    intro m
    have hlt := (hlead_ps p hp).1
    have hmk := (hlead_ps p hp).2
    have hpm_ne : PowerSeries.coeff m p ≠ 0 := PowerSeries.coeff_order hp
    have hcm_ne : PowerSeries.coeff m p * c ^ m ≠ 0 := mul_ne_zero hpm_ne (pow_ne_zero _ hc)
    have hsw : lStartsWith (HahnSeries.ofPowerSeries ℤ L' (p.subst a)) ((m * k : ℕ) : ℤ) (PowerSeries.coeff m p * c ^ m) := by
      constructor
      · refine lle_orderTop_of_forall fun j hj => ?_
        by_cases hneg : j < 0
        · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
          rintro ⟨jn, hjn⟩; simp at hjn; omega
        · obtain ⟨jn, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hneg)
          rw [HahnSeries.ofPowerSeries_apply_coeff]; exact hlt jn (by exact_mod_cast hj)
      · rw [HahnSeries.ofPowerSeries_apply_coeff]; exact hmk
    rw [hψ_ps]
    refine ⟨?_, ?_⟩
    · have := lStartsWith_order_eq hsw hcm_ne; simpa [mul_comm] using this
    · have := hsw.2; simpa [mul_comm] using this
  have hord_ps (p : PowerSeries L') (hp : p ≠ 0) :
      (HahnSeries.ofPowerSeries ℤ L' p).order = (p.order.toNat : ℤ) := by
    let m := p.order.toNat
    have hne_top : p.order ≠ ⊤ := mt PowerSeries.order_eq_top.mp hp
    have hd_spec : p.order = (m : ℕ∞) := (ENat.coe_toNat hne_top).symm
    have hsw : lStartsWith (HahnSeries.ofPowerSeries ℤ L' p) (m : ℤ) (PowerSeries.coeff m p) := by
      constructor
      · refine lle_orderTop_of_forall fun j hj => ?_
        by_cases hneg : j < 0
        · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
          rintro ⟨jn, hjn⟩; simp at hjn; omega
        · obtain ⟨jn, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hneg)
          rw [HahnSeries.ofPowerSeries_apply_coeff]
          exact PowerSeries.coeff_of_lt_order jn (by rw [hd_spec]; exact_mod_cast hj)
      · rw [HahnSeries.ofPowerSeries_apply_coeff]
    exact lStartsWith_order_eq hsw (PowerSeries.coeff_order hp)
  have hord_all : ∀ f : L'⸨X⸩, (ψ f).order = (k : ℤ) * f.order := fun f => by
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := PowerSeries L') f
    by_cases hp : p = 0
    · simp [hp]
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have hpn : HahnSeries.ofPowerSeries ℤ L' p ≠ 0 := fun h => hp (HahnSeries.ofPowerSeries_injective (h.trans (map_zero _).symm))
    have hqn : HahnSeries.ofPowerSeries ℤ L' q ≠ 0 := fun h => hq0 (HahnSeries.ofPowerSeries_injective (h.trans (map_zero _).symm))
    change (ψ (HahnSeries.ofPowerSeries ℤ L' p / HahnSeries.ofPowerSeries ℤ L' q)).order =
      (k : ℤ) * (HahnSeries.ofPowerSeries ℤ L' p / HahnSeries.ofPowerSeries ℤ L' q).order
    rw [show ψ (HahnSeries.ofPowerSeries ℤ L' p / HahnSeries.ofPowerSeries ℤ L' q) =
          ψ (HahnSeries.ofPowerSeries ℤ L' p) / ψ (HahnSeries.ofPowerSeries ℤ L' q) from map_div₀ ψ _ _,
      lorder_div ((map_ne_zero_iff ψ ψ.injective).mpr hpn) ((map_ne_zero_iff ψ ψ.injective).mpr hqn),
      lorder_div hpn hqn, (hps_info p hp).1, (hps_info q hq0).1, hord_ps p hp, hord_ps q hq0]
    ring
  have hcoeff_all : ∀ f : L'⸨X⸩, f ≠ 0 →
      (ψ f).coeff ((k : ℤ) * f.order) = f.coeff f.order * c ^ f.order := by
    intro f hf
    let d := f.order
    let p : PowerSeries L' := f.powerSeriesPart
    have hf_eq : HahnSeries.ofPowerSeries ℤ L' p = HahnSeries.single (-d) 1 * f :=
      LaurentSeries.ofPowerSeries_powerSeriesPart f
    have hp0 : p ≠ 0 := fun hz => by
      have : HahnSeries.single (-d) (1 : L') * f = 0 := by rw [← hf_eq, hz, map_zero]
      exact hf ((mul_eq_zero.mp this).resolve_left (HahnSeries.single_ne_zero one_ne_zero))
    have hp_ord0 : p.order.toNat = 0 := by
      have h := hord_ps p hp0
      rw [hf_eq, HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) hf,
        HahnSeries.order_single one_ne_zero, neg_add_cancel] at h
      omega
    have hp_c0 : PowerSeries.coeff 0 p = f.coeff d := by
      have := congrArg (fun s : L'⸨X⸩ => s.coeff 0) hf_eq
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
        HahnSeries.coeff_single_mul] at this
      simpa [d] using this
    have hX_sw : lStartsWith (ψ (HahnSeries.single 1 1)) (k : ℤ) c := by
      have hX_eq : HahnSeries.single (1 : ℤ) (1 : L') = HahnSeries.ofPowerSeries ℤ L' PowerSeries.X :=
        HahnSeries.ofPowerSeries_X.symm
      rw [hX_eq, hψ_ps, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' (by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact ha_lt 0 (by omega)))]
      constructor
      · refine lle_orderTop_of_forall fun j hj => ?_
        by_cases hneg : j < 0
        · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
          rintro ⟨jn, hjn⟩; simp at hjn; omega
        · obtain ⟨jn, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hneg)
          rw [HahnSeries.ofPowerSeries_apply_coeff]; exact ha_lt jn (by exact_mod_cast hj)
      · rw [HahnSeries.ofPowerSeries_apply_coeff]; exact ha_k
    have hsingle_zpow (n : ℤ) : (HahnSeries.single (1 : ℤ) (1 : L')) ^ n = HahnSeries.single n 1 := by
      cases n with
      | ofNat m => simp [HahnSeries.single_pow]
      | negSucc m =>
        rw [zpow_negSucc, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
        exact (eq_inv_of_mul_eq_one_left (by
          rw [HahnSeries.single_mul_single, one_mul, Int.negSucc_eq,
            show -((m : ℤ) + 1) + ((m + 1 : ℕ) : ℤ) = 0 by omega,
            HahnSeries.single_zero_one])).symm
    have hXd_sw : lStartsWith (ψ (HahnSeries.single d 1)) ((k : ℤ) * d) (c ^ d) := by
      rw [← hsingle_zpow d, map_zpow₀]
      simpa [mul_comm] using lStartsWith_zpow hX_sw hc d
    have hpn_ne : HahnSeries.ofPowerSeries ℤ L' p ≠ 0 := fun h => hp0 (HahnSeries.ofPowerSeries_injective (h.trans (map_zero _).symm))
    have hp_sw : lStartsWith (ψ (HahnSeries.ofPowerSeries ℤ L' p)) 0 (f.coeff d) := by
      have hi := hps_info p hp0
      dsimp only at hi
      rw [hp_ord0, Nat.cast_zero, mul_zero, pow_zero, mul_one, hp_c0] at hi
      exact ⟨by rw [← HahnSeries.order_eq_orderTop_of_ne_zero ((map_ne_zero_iff ψ ψ.injective).mpr hpn_ne), hi.1], hi.2⟩
    have hf_fac : f = HahnSeries.single d 1 * HahnSeries.ofPowerSeries ℤ L' p := by
      rw [hf_eq, ← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one, one_mul]
    have hf_cd_ne : f.coeff d ≠ 0 := mt HahnSeries.coeff_order_eq_zero.mp hf
    have hprod_sw := lStartsWith_mul hXd_sw hp_sw (zpow_ne_zero _ hc) hf_cd_ne
    rw [add_zero] at hprod_sw
    change (ψ f).coeff ((k : ℤ) * d) = f.coeff d * c ^ d
    rw [show ψ f = ψ (HahnSeries.single d 1) * ψ (HahnSeries.ofPowerSeries ℤ L' p) by
      rw [← map_mul, ← hf_fac], hprod_sw.2, mul_comm]
  exact ⟨ψ, hψ_ps, hord_all, hcoeff_all⟩

open Classical in
/-- Master Laurent-series factoring lemma: given `z ∈ L'⟮s₁⟯` with `poles L' z = D_z`,
`deg D_z = n`, `L'⟮s₁, s₂⟯ = E_L`, and a monic degree-`n` polynomial `F(T) ∈ L'⟨X⸩[T]`
obtained by evaluating the curve equation at `z ↦ X^M` (where `M = lcm_{P ∈ (div z)⁺} P.ord z`),
`F` splits completely in `L'⟨X⸩[T]` into `n` distinct linear factors indexed by `(P, ζ)` with
`P ∈ (div L' z)⁺.support` and `ζ ∈ μ_{P.ord z}(L')`. -/
lemma laurent_factor_at_zero {L' E_L : Type} [Field L'] [IsAlgClosed L'] [CharZero L']
    [Field E_L] [Algebra L' E_L] [IsFunctionField L' E_L]
    {s₁ s₂ z : E_L} (hz_ne : z ≠ 0) (hz_tr : Transcendental L' z)
    {n : ℕ} (hfin : Module.finrank L'⟮z⟯ E_L = n) (hbir : L'⟮s₁, s₂⟯ = ⊤)
    (hs1_mem : s₁ ∈ L'⟮z⟯)
    (g_z : Polynomial L'⸨X⸩) (hg_mon : g_z.Monic) (hg_deg : g_z.natDegree = n)
    (hg_ev : ∀ σ : E_L →ₐ[L'] L'⸨X⸩,
      σ z = HahnSeries.single ((((div L' z)⁺.support).lcm fun P => (P.ord z).toNat : ℕ) : ℤ) 1 →
      g_z.eval (σ s₂) = 0) :
    let S := (div L' z)⁺.support
    let e : Place L' E_L → ℕ := fun P => (P.ord z).toNat
    let M : ℕ := S.lcm e
    let μ (m : ℕ) : Finset L' := ((Polynomial.X ^ m - 1 : Polynomial L').roots).toFinset
    ∃ σ : ∀ P : Place L' E_L, L' → (E_L →ₐ[L'] L'⸨X⸩),
      (∀ P ∈ S, ∀ ζ ∈ μ (e P),
        σ P ζ z = HahnSeries.single (M : ℤ) 1 ∧
        (∀ f : E_L, (σ P ζ f).order = ((M / e P : ℕ) : ℤ) * P.ord f) ∧
        (∀ f : E_L, f ≠ 0 → ∃ c : L', c ≠ 0 ∧
          (∀ ζ' ∈ μ (e P),
            (σ P ζ' f).coeff (((M / e P : ℕ) : ℤ) * P.ord f) = c * ζ' ^ P.ord f))) ∧
      g_z = ∏ P ∈ S, ∏ ζ ∈ μ (e P), (Polynomial.X - Polynomial.C (σ P ζ s₂)) := by
  classical
  intro S e M μ
  haveI : FiniteDimensional L'⟮z⟯ E_L := Curve.finiteDimensional_adjoin hz_tr
  have hS_pos : ∀ P ∈ S, 1 ≤ e P := fun P hP => by
    have hne : (div L' z)⁺ P ≠ 0 := Finsupp.mem_support_iff.mp hP
    have h1 : (div L' z)⁺ P = max (P.ord z) 0 := by
      change max ((Curve.div L' z) P) 0 = max (P.ord z) 0; rw [Curve.div_apply]
    have hpos : 0 < P.ord z := by
      by_contra hle; push Not at hle; exact hne (by rw [h1, max_eq_right hle])
    change 1 ≤ (P.ord z).toNat; omega
  have hdeg_pos_z : (div L' z)⁺.deg = (Module.finrank L'⟮z⟯ E_L : ℤ) :=
    Curve.deg_posPart_div z
  have hM_pos : 1 ≤ M := by
    have hS_ne : S.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      have hdeg := hdeg_pos_z
      rw [Finsupp.support_eq_empty.mp he, map_zero] at hdeg
      have := Module.finrank_pos (R := L'⟮z⟯) (M := E_L); omega
    have hM_ne : M ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun Q hQ => by have := hS_pos Q hQ; omega
    exact Nat.pos_of_ne_zero hM_ne
  have hsum_e : ∑ P ∈ S, e P = n := by
    have hdeg := hdeg_pos_z
    have hdeg_s : (div L' z)⁺.deg = ∑ P ∈ S, (div L' z)⁺ P := by
      change (div L' z)⁺.support.sum (fun P => (div L' z)⁺ P • (P.deg : ℤ)) = ∑ P ∈ S, (div L' z)⁺ P
      exact Finset.sum_congr rfl fun P _ => by rw [P.deg_eq_one]; simp
    rw [hdeg_s] at hdeg
    have hsum : (∑ P ∈ S, (div L' z)⁺ P) = (∑ P ∈ S, (e P : ℤ)) :=
      Finset.sum_congr rfl fun P hP => by
        have h1 : (div L' z)⁺ P = max (P.ord z) 0 := by
          change max ((Curve.div L' z) P) 0 = max (P.ord z) 0; rw [Curve.div_apply]
        have hpos : 0 ≤ P.ord z := by have := hS_pos P hP; change 1 ≤ (P.ord z).toNat at this; omega
        rw [h1, max_eq_left hpos]; exact (Int.toNat_of_nonneg hpos).symm
    have htot : (∑ P ∈ S, (e P : ℤ)) = (n : ℤ) := by
      rw [← hsum]; exact hdeg.trans (by exact_mod_cast hfin)
    exact_mod_cast htot
  have hμ_card (m : ℕ) (hm : 1 ≤ m) : (μ m).card = m := by
    have hsep : (Polynomial.X ^ m - 1 : Polynomial L').Separable := by
      simpa using Polynomial.separable_X_pow_sub_C (1 : L') (Nat.cast_ne_zero.mpr (by omega) : (m : L') ≠ 0) one_ne_zero
    have hdeg : (Polynomial.X ^ m - 1 : Polynomial L').natDegree = m := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one]; omega),
        Polynomial.natDegree_X_pow]
    dsimp only [μ]
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have hμ_mem (m : ℕ) (hm : 1 ≤ m) (ζ : L') : ζ ∈ μ m ↔ ζ ^ m = 1 := by
    have hne : (Polynomial.X ^ m - 1 : Polynomial L') ≠ 0 := by
      intro h0; have := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one]; omega),
        Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at this; omega
    simp [μ, Polynomial.mem_roots hne, sub_eq_zero]
  -- For each P ∈ S, construct ι_P, v_P, u_P, and σ P ζ!
  have hbuild : ∀ P ∈ S, ∃ (σP : L' → (E_L →ₐ[L'] L'⸨X⸩)),
      (∀ ζ ∈ μ (e P),
        σP ζ z = HahnSeries.single (M : ℤ) 1 ∧
        (∀ f : E_L, (σP ζ f).order = ((M / e P : ℕ) : ℤ) * P.ord f) ∧
        (∀ f : E_L, f ≠ 0 → ∃ c : L', c ≠ 0 ∧
          ∀ ζ' ∈ μ (e P),
            (σP ζ' f).coeff (((M / e P : ℕ) : ℤ) * P.ord f) = c * ζ' ^ P.ord f)) ∧
      (∀ ζ₁ ∈ μ (e P), ∀ ζ₂ ∈ μ (e P), σP ζ₁ s₂ = σP ζ₂ s₂ → ζ₁ = ζ₂) := by
    intro P hP
    have heP : 1 ≤ e P := hS_pos P hP
    have hkP_mul : (M / e P) * e P = M := Nat.div_mul_cancel (Finset.dvd_lcm hP)
    have hkP_pos : 1 ≤ M / e P := by
      by_contra h0
      have hzero : M / e P = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
      rw [hzero, zero_mul] at hkP_mul; omega
    let ιP := P.expansion P.deg_eq_one P.ord_uniformizer
    have hιP_spec := P.isExpansionAlong_expansion P.deg_eq_one P.ord_uniformizer
    have hz_ord_P : (ιP z).order = (e P : ℤ) := by
      rw [hιP_spec.order_map z]
      have hpos : 0 ≤ P.ord z := by have := hS_pos P hP; change 1 ≤ (P.ord z).toNat at this; omega
      exact (Int.toNat_of_nonneg hpos).symm
    let wP : PowerSeries L' := (ιP z).powerSeriesPart
    have hwP_eq : HahnSeries.ofPowerSeries ℤ L' wP = HahnSeries.single (-(e P : ℤ)) 1 * ιP z := by
      rw [← hz_ord_P]; exact LaurentSeries.ofPowerSeries_powerSeriesPart (ιP z)
    have hwP_c0 : PowerSeries.constantCoeff wP ≠ 0 := by
      have hw0 : PowerSeries.coeff 0 wP = (HahnSeries.ofPowerSeries ℤ L' wP).coeff ((0 : ℕ) : ℤ) :=
        (HahnSeries.ofPowerSeries_apply_coeff wP 0).symm
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hw0,
        hwP_eq, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, Nat.cast_zero, zero_add, ← hz_ord_P]
      exact mt HahnSeries.coeff_order_eq_zero.mp ((map_ne_zero_iff _ ιP.injective).mpr hz_ne)
    obtain ⟨vP, hvP_pow, hvP_c0⟩ := powerSeries_exists_pow_eq heP hwP_c0
    let sP : PowerSeries L' := PowerSeries.X * vP
    have hsP_0 : sP.constantCoeff = 0 := by simp [sP]
    have hsP_1_eq : sP.coeff 1 = PowerSeries.constantCoeff vP := by
      change PowerSeries.coeff (0 + 1) (PowerSeries.X * vP) = _
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hsP_1 : IsUnit (sP.coeff 1) := by
      rw [hsP_1_eq]; exact isUnit_iff_ne_zero.mpr hvP_c0
    let uP : PowerSeries L' := sP.substInvOfIsUnit hsP_1
    have huP_0 : uP.constantCoeff = 0 := PowerSeries.constantCoeff_substInvOfIsUnit sP hsP_1
    have huP_1 : uP.coeff 1 = (PowerSeries.constantCoeff vP)⁻¹ := by
      rw [show uP = sP.substInvOfIsUnit hsP_1 from rfl, PowerSeries.coeff_one_substInvOfIsUnit,
        Units.val_inv_eq_inv_val, hsP_1.unit_spec, hsP_1_eq]
    let mk_a (ζ : L') : PowerSeries L' := uP.subst (PowerSeries.C ζ * PowerSeries.X ^ (M / e P))
    have hmk_a_lead (ζ : L') (hζ : ζ ≠ 0) :
        (∀ j < M / e P, PowerSeries.coeff j (mk_a ζ) = 0) ∧
        PowerSeries.coeff (M / e P) (mk_a ζ) = (PowerSeries.constantCoeff vP)⁻¹ * ζ := by
      let bζ : PowerSeries L' := PowerSeries.C ζ * PowerSeries.X ^ (M / e P)
      have hbζ_lt : ∀ j < M / e P, PowerSeries.coeff j bζ = 0 := fun j hj => by
        simp [bζ, PowerSeries.coeff_C_mul_X_pow, show j ≠ M / e P by omega]
      have hbζ_k : PowerSeries.coeff (M / e P) bζ = ζ := by simp [bζ, PowerSeries.coeff_C_mul_X_pow]
      have ⟨_, hlead⟩ := powerSeries_subst_order_and_lead hkP_pos hζ hbζ_lt hbζ_k
      have hu_ne : uP ≠ 0 := fun hz => by rw [hz, map_zero] at huP_1; exact inv_ne_zero hvP_c0 huP_1.symm
      have huP_ord : uP.order.toNat = 1 := by
        have h1 : uP.coeff 1 ≠ 0 := by rw [huP_1]; exact inv_ne_zero hvP_c0
        have h0 : uP.coeff 0 = 0 := by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
        have hord_eq : uP.order = 1 :=
          le_antisymm (PowerSeries.order_le 1 h1)
            (by
              by_contra hlt; push Not at hlt
              have h0' : uP.order = 0 := Order.lt_one_iff.mp hlt
              exact absurd h0 (by simpa [h0'] using PowerSeries.coeff_order hu_ne))
        simp [hord_eq]
      have hres := hlead uP hu_ne
      dsimp only at hres
      rw [huP_ord, one_mul, pow_one, huP_1] at hres
      exact hres
    have hσ_ex (ζ : L') : ∃ ψ : L'⸨X⸩ →ₐ[L'] L'⸨X⸩,
        ζ ∈ μ (e P) →
        (∀ p : PowerSeries L', ψ (HahnSeries.ofPowerSeries ℤ L' p) = HahnSeries.ofPowerSeries ℤ L' (p.subst (mk_a ζ))) ∧
        (∀ f : L'⸨X⸩, (ψ f).order = ((M / e P : ℕ) : ℤ) * f.order) ∧
        (∀ f : L'⸨X⸩, f ≠ 0 →
          (ψ f).coeff (((M / e P : ℕ) : ℤ) * f.order) =
            f.coeff f.order * ((PowerSeries.constantCoeff vP)⁻¹ * ζ) ^ f.order) := by
      by_cases hζ : ζ ∈ μ (e P)
      · have hζ_ne : ζ ≠ 0 := fun h0 => by
          have := (hμ_mem (e P) heP ζ).mp hζ; rw [h0, zero_pow (by omega)] at this; exact zero_ne_one this
        have ⟨hlt, hk⟩ := hmk_a_lead ζ hζ_ne
        obtain ⟨ψ, h1, h2, h3⟩ := laurent_subst_of_lead hkP_pos (mul_ne_zero (inv_ne_zero hvP_c0) hζ_ne) hlt hk
        exact ⟨ψ, fun _ => ⟨h1, h2, h3⟩⟩
      · exact ⟨AlgHom.id L' L'⸨X⸩, fun h => (hζ h).elim⟩
    choose ψP hψP using hσ_ex
    let σP (ζ : L') : E_L →ₐ[L'] L'⸨X⸩ := (ψP ζ).comp ιP
    have hσ_z (ζ : L') (hζ : ζ ∈ μ (e P)) : σP ζ z = HahnSeries.single (M : ℤ) 1 := by
      have hι_z : ιP z = HahnSeries.ofPowerSeries ℤ L' (sP ^ e P) := by
        rw [show sP ^ e P = PowerSeries.X ^ e P * wP by dsimp only [sP]; rw [mul_pow, hvP_pow],
          map_mul, map_pow, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow,
          nsmul_eq_mul, mul_one, one_pow, hwP_eq, ← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one, one_mul]
      change ψP ζ (ιP z) = _
      rw [hι_z, (hψP ζ hζ).1, PowerSeries.subst_pow (PowerSeries.HasSubst.of_constantCoeff_zero' (by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact (hmk_a_lead ζ (fun h0 => by
          have := (hμ_mem (e P) heP ζ).mp hζ; rw [h0, zero_pow (by omega)] at this; exact zero_ne_one this)).1 0 (by omega)))]
      have hsb : sP.subst (mk_a ζ) = PowerSeries.C ζ * PowerSeries.X ^ (M / e P) := by
        have hb_has : PowerSeries.HasSubst (PowerSeries.C ζ * PowerSeries.X ^ (M / e P)) :=
          PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [show M / e P ≠ 0 by omega])
        dsimp only [mk_a]
        rw [← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.substInvOfIsUnit sP hsP_1) hb_has,
          PowerSeries.subst_substInvOfIsUnit_right sP hsP_0 hsP_1, PowerSeries.subst_X hb_has]
      rw [hsb, mul_pow, ← map_pow, (hμ_mem (e P) heP ζ).mp hζ, map_one, one_mul,
        ← pow_mul, hkP_mul, HahnSeries.ofPowerSeries_X_pow]
    refine ⟨σP, fun ζ hζ => ⟨hσ_z ζ hζ, fun f => by
      change (ψP ζ (ιP f)).order = _; rw [(hψP ζ hζ).2.1, hιP_spec.order_map],
      fun f hf => ⟨(ιP f).coeff (ιP f).order * (PowerSeries.constantCoeff vP)⁻¹ ^ P.ord f,
        mul_ne_zero (mt HahnSeries.coeff_order_eq_zero.mp ((map_ne_zero_iff _ ιP.injective).mpr hf))
          (zpow_ne_zero _ (inv_ne_zero hvP_c0)),
        fun ζ' hζ' => by
          change (ψP ζ' (ιP f)).coeff _ = _
          rw [← hιP_spec.order_map f, (hψP ζ' hζ').2.2 (ιP f) ((map_ne_zero_iff _ ιP.injective).mpr hf),
            mul_zpow, hιP_spec.order_map f]; ring⟩⟩, ?_⟩
    intro ζ₁ hζ₁ ζ₂ hζ₂ heq
    have hagree : σP ζ₁ = σP ζ₂ := by
      let eqF : IntermediateField L' E_L :=
        { toSubalgebra := AlgHom.equalizer (σP ζ₁) (σP ζ₂)
          inv_mem' := fun x hx => by change σP ζ₁ x⁻¹ = σP ζ₂ x⁻¹; rw [map_inv₀, map_inv₀, hx] }
      have hsub : L'⟮s₁, s₂⟯ ≤ eqF := by
        rw [adjoin_le_iff]; rintro _ (rfl | rfl)
        · have hz_eq : L'⟮z⟯ ≤ eqF := by
            rw [adjoin_le_iff]; intro w hw; rw [Set.mem_singleton_iff.mp hw]
            exact (hσ_z ζ₁ hζ₁).trans (hσ_z ζ₂ hζ₂).symm
          exact hz_eq hs1_mem
        · exact heq
      exact AlgHom.ext fun f => hsub (by rw [hbir]; trivial)
    have hu := congrArg (fun φ : E_L →ₐ[L'] L'⸨X⸩ => (φ P.uniformizer).coeff ((M / e P : ℕ) : ℤ)) hagree
    have hval (ζ : L') (hζ : ζ ∈ μ (e P)) :
        (σP ζ P.uniformizer).coeff ((M / e P : ℕ) : ℤ) = (PowerSeries.constantCoeff vP)⁻¹ * ζ := by
      change (ψP ζ (ιP P.uniformizer)).coeff ((M / e P : ℕ) : ℤ) = _
      rw [P.expansion_self P.deg_eq_one P.ord_uniformizer, ← HahnSeries.ofPowerSeries_X,
        (hψP ζ hζ).1, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' (by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact (hmk_a_lead ζ (fun h0 => by
            have := (hμ_mem (e P) heP ζ).mp hζ; rw [h0, zero_pow (by omega)] at this; exact zero_ne_one this)).1 0 (by omega))),
        HahnSeries.ofPowerSeries_apply_coeff]
      exact (hmk_a_lead ζ (fun h0 => by
        have := (hμ_mem (e P) heP ζ).mp hζ; rw [h0, zero_pow (by omega)] at this; exact zero_ne_one this)).2
    rw [hval ζ₁ hζ₁, hval ζ₂ hζ₂] at hu
    exact mul_left_cancel₀ (inv_ne_zero hvP_c0) hu
  choose σP hσP_spec hσP_inj using fun P : S => hbuild P.val P.property
  have hS_ne : S.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
    have hdeg : (div L' z)⁺.deg = (Module.finrank L'⟮z⟯ E_L : ℤ) := Curve.deg_posPart_div z
    rw [Finsupp.support_eq_empty.mp he, map_zero] at hdeg
    have := Module.finrank_pos (R := L'⟮z⟯) (M := E_L); omega
  let P_def : S := ⟨hS_ne.choose, hS_ne.choose_spec⟩
  let σ (P : Place L' E_L) (ζ : L') : E_L →ₐ[L'] L'⸨X⸩ :=
    if hP : P ∈ S then σP ⟨P, hP⟩ ζ else σP P_def ζ
  have hσ_eq (P : Place L' E_L) (hP : P ∈ S) (ζ : L') : σ P ζ = σP ⟨P, hP⟩ ζ := by
    simp [σ, hP]
  -- Show all n roots σ P ζ s₂ (P ∈ S, ζ ∈ μ (e P)) are pairwise distinct!
  let idx := Σ P : S, μ (e P.val)
  let rootOf : idx → L'⸨X⸩ := fun p => σP p.1 p.2.val s₂
  have hroot_inj : Function.Injective rootOf := by
    rintro ⟨P₁, ζ₁⟩ ⟨P₂, ζ₂⟩ heq
    have hσ1 := hσP_spec P₁ ζ₁.val ζ₁.property
    have hσ2 := hσP_spec P₂ ζ₂.val ζ₂.property
    have hagree : σP P₁ ζ₁.val = σP P₂ ζ₂.val := by
      let eqF : IntermediateField L' E_L :=
        { toSubalgebra := AlgHom.equalizer (σP P₁ ζ₁.val) (σP P₂ ζ₂.val)
          inv_mem' := fun x hx => by
            change σP P₁ ζ₁.val x⁻¹ = σP P₂ ζ₂.val x⁻¹; rw [map_inv₀, map_inv₀, hx] }
      have hsub : L'⟮s₁, s₂⟯ ≤ eqF := by
        rw [adjoin_le_iff]; rintro _ (rfl | rfl)
        · have hz_eq : L'⟮z⟯ ≤ eqF := by
            rw [adjoin_le_iff]; intro w hw; rw [Set.mem_singleton_iff.mp hw]
            exact hσ1.1.trans hσ2.1.symm
          exact hz_eq hs1_mem
        · exact heq
      exact AlgHom.ext fun f => hsub (by rw [hbir]; trivial)
    have hP_eq : P₁ = P₂ := by
      by_contra hne
      have hne_val : P₁.val ≠ P₂.val := fun h => hne (Subtype.ext h)
      -- Pick f ∈ E_L with P₁.val.ord f < 0 and P₂.val.ord f ≥ 0 (Riemann-Roch on D = (2g + 1) • P₁)!
      let D : Divisor L' E_L := Finsupp.single P₁.val ((2 * genus L' E_L + 1 : ℕ) : ℤ)
      have hD_deg : 2 * genus L' E_L ≤ D.deg := by
        change 2 * genus L' E_L ≤ Finsupp.weight (fun Q : Place L' E_L => (Q.deg : ℤ)) D
        dsimp only [D]; rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp),
          P₁.val.deg_eq_one]; simp
      obtain ⟨f, hfD, hf_val⟩ := Divisor.exists_mem_sections_valuation_eq hD_deg P₁.val.deg_eq_one
      have hf_ne : f ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hf_val; exact (WithZero.exp_ne_zero : exp (D P₁.val) ≠ 0) hf_val.symm
      have hord1 : P₁.val.ord f < 0 := by
        by_contra hnn; push Not at hnn
        have hle1 : P₁.val.1 f ≤ 1 := P₁.val.valuation_le_one_iff.mpr hnn
        rw [hf_val] at hle1
        have hD1 : (0 : ℤ) < D P₁.val := by dsimp only [D]; simp
        exact not_lt_of_ge hle1 (by simpa using (WithZero.exp_lt_exp.mpr hD1))
      have hord2 : 0 ≤ P₂.val.ord f :=
        P₂.val.valuation_le_one_iff.mp (by simpa [D, hne_val.symm] using hfD P₂.val)
      have ho := congrArg (fun φ : E_L →ₐ[L'] L'⸨X⸩ => (φ f).order) hagree
      rw [hσ1.2.1 f, hσ2.2.1 f] at ho
      have hk1 : (0 : ℤ) < ((M / e P₁.val : ℕ) : ℤ) := by
        have hm1 : (M / e P₁.val) * e P₁.val = M := Nat.div_mul_cancel (Finset.dvd_lcm P₁.property)
        have hpos : 1 ≤ M / e P₁.val := by
          by_contra h0
          have hz : M / e P₁.val = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
          rw [hz, zero_mul] at hm1; omega
        omega
      have hk2 : (0 : ℤ) < ((M / e P₂.val : ℕ) : ℤ) := by
        have hm2 : (M / e P₂.val) * e P₂.val = M := Nat.div_mul_cancel (Finset.dvd_lcm P₂.property)
        have hpos : 1 ≤ M / e P₂.val := by
          by_contra h0
          have hz : M / e P₂.val = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
          rw [hz, zero_mul] at hm2; omega
        omega
      nlinarith
    subst hP_eq
    have hζ_eq : ζ₁.val = ζ₂.val := hσP_inj P₁ ζ₁.val ζ₁.property ζ₂.val ζ₂.property heq
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hζ_eq))
  have hidx_card : Fintype.card idx = n := by
    simp only [idx, Fintype.card_sigma, Fintype.card_coe]
    rw [show ∑ P : S, (μ (e P.val)).card = ∑ P : S, e P.val from
      Finset.sum_congr rfl fun P _ => hμ_card (e P.val) (hS_pos P.val P.property),
      Finset.sum_coe_sort S e, hsum_e]
  have hroots_eq : g_z = ∏ p : idx, (Polynomial.X - Polynomial.C (rootOf p)) := by
    have hfac_dvd : ∀ s : Finset idx, (∏ p ∈ s, (Polynomial.X - Polynomial.C (rootOf p))) ∣ g_z := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hroot_a : g_z.IsRoot (rootOf a) :=
          hg_ev (σP a.1 a.2.val) (hσP_spec a.1 a.2.val a.2.property).1
        have hcop : IsCoprime (Polynomial.X - Polynomial.C (rootOf a))
            (∏ p ∈ s, (Polynomial.X - Polynomial.C (rootOf p))) :=
          IsCoprime.prod_right fun p hp => by
            have hne : rootOf a ≠ rootOf p := fun h => ha (hroot_inj h ▸ hp)
            exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
        exact hcop.mul_dvd (Polynomial.dvd_iff_isRoot.mpr hroot_a) ih
    have hdvd := hfac_dvd Finset.univ
    have hprod_mon : (∏ p : idx, (Polynomial.X - Polynomial.C (rootOf p))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun p _ => Polynomial.monic_X_sub_C _
    have hprod_deg : (∏ p : idx, (Polynomial.X - Polynomial.C (rootOf p))).natDegree = n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun p _ => Polynomial.monic_X_sub_C _)]
      simp [hidx_card]
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q ≠ 0 := fun h0 => hg_mon.ne_zero (by rw [hq, h0, mul_zero])
    have hqd : q.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hq
      rw [hg_deg, Polynomial.natDegree_mul hprod_mon.ne_zero hq0, hprod_deg] at this; omega
    have hq1 : q = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hqd]
      have hl := congrArg Polynomial.leadingCoeff hq
      rw [hg_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hprod_mon.leadingCoeff, one_mul,
        Polynomial.eq_C_of_natDegree_eq_zero hqd, Polynomial.leadingCoeff_C] at hl
      rw [← hl, map_one]
    rw [hq, hq1, mul_one]
  refine ⟨σ, fun P hP ζ hζ => ?_, ?_⟩
  · rw [hσ_eq P hP ζ]
    obtain ⟨h1, h2, h3⟩ := hσP_spec ⟨P, hP⟩ ζ hζ
    refine ⟨h1, h2, fun f hf => ?_⟩
    obtain ⟨c, hc, hcf⟩ := h3 f hf
    exact ⟨c, hc, fun ζ' hζ' => by rw [hσ_eq P hP ζ']; exact hcf ζ' hζ'⟩
  · rw [hroots_eq]
    have hsig : (∏ p : idx, (Polynomial.X - Polynomial.C (rootOf p))) =
        ∏ P : S, ∏ ζ ∈ μ (e P.val), (Polynomial.X - Polynomial.C (σP P ζ s₂)) := by
      rw [Fintype.prod_sigma]; refine Finset.prod_congr rfl fun P _ => ?_
      rw [← Finset.prod_coe_sort (μ (e P.val))]
    rw [hsig, ← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun P _ => Finset.prod_congr rfl fun ζ _ => by rw [hσ_eq P.val P.property ζ]

end Conjectures.CenterManuscripts.NodeAlg
