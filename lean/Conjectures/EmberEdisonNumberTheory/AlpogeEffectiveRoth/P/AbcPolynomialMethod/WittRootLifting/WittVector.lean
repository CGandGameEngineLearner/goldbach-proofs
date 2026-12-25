import Mathlib

section

noncomputable section

namespace ExplicitBounds.WittVectorSubfieldCarrier

open Polynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem wittVectorEqZero_2 (z : WittVector p S) {i j : ℕ} (h : i < j) :
    ((⇑WittVector.verschiebung)^[j] z).coeff i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)

theorem wittVectorEqCoeff_21 (z : WittVector p S) (j : ℕ) :
    ((⇑WittVector.verschiebung)^[j] z).coeff j = z.coeff 0 := by
  simpa using WittVector.iterate_verschiebung_coeff z j 0

theorem wittVectorIdentity_78 (y d : WittVector p S) (j : ℕ) :
    y * (⇑WittVector.verschiebung)^[j] d =
      (⇑WittVector.verschiebung)^[j] ((⇑WittVector.frobenius)^[j] y * d) := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply _ j d, ih, Function.iterate_succ_apply' (⇑WittVector.frobenius),
      Function.iterate_succ_apply (⇑WittVector.verschiebung), mul_comm _ d,
      WittVector.verschiebung_mul_frobenius, mul_comm]

theorem wittVectorEqCoeff_14 [CharP S p] (y : WittVector p S) (j : ℕ) :
    ((⇑WittVector.frobenius)^[j] y).coeff 0 = y.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

def mvPowerSeries_5 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then a.coeff i else 0

def wittVector_29 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then 0 else a.coeff i

theorem wittVectorEqA (a : WittVector p S) (j : ℕ) : mvPowerSeries_5 a j + wittVector_29 a j = a := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · simp only [mvPowerSeries_5, wittVector_29, WittVector.coeff_mk]; split_ifs <;> simp
  · intro k; simp only [mvPowerSeries_5, wittVector_29, WittVector.coeff_mk]; split_ifs <;> simp

theorem wittVectorIdentity_52 (a : WittVector p S) (j : ℕ) :
    wittVector_29 a j = (⇑WittVector.verschiebung)^[j] ((wittVector_29 a j).shift j) :=
  WittVector.eq_iterate_verschiebung fun i hi => by simp [wittVector_29, WittVector.coeff_mk, hi]

theorem wittVectorEqCoeff_4 (y e : WittVector p S) (j : ℕ) :
    (y + (⇑WittVector.verschiebung)^[j] e).coeff j = y.coeff j + e.coeff 0 := by
  have hsum : y + (⇑WittVector.verschiebung)^[j] e =
      mvPowerSeries_5 y j + (⇑WittVector.verschiebung)^[j] ((wittVector_29 y j).shift j + e) := by
    rw [iterate_map_add, ← wittVectorIdentity_52, ← add_assoc, wittVectorEqA]
  rw [hsum, WittVector.coeff_add_of_disjoint, wittVectorEqCoeff_21,
    WittVector.add_coeff_zero, WittVector.shift_coeff]
  · simp [mvPowerSeries_5, wittVector_29, WittVector.coeff_mk]
  · intro i
    by_cases hi : i < j
    · exact Or.inr (wittVectorEqZero_2 _ hi)
    · exact Or.inl (by simp [mvPowerSeries_5, WittVector.coeff_mk, hi])

theorem powerSeriesIdentity (g : (WittVector p S)[X]) (x : WittVector p S) :
    (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
  rw [eval_map]
  exact (eval₂_hom WittVector.constantCoeff x).symm

theorem evalIdentity_78 (f : (WittVector p S)[X]) {a b : WittVector p S}
    (h : a.coeff 0 = b.coeff 0) : (f.eval a).coeff 0 = (f.eval b).coeff 0 := by
  rw [powerSeriesIdentity, powerSeriesIdentity, h]

theorem evalIdentity_46 [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ}
    (hj : 0 < j) :
    (g.eval θ).coeff j =
      (g.eval (mvPowerSeries_5 θ j)).coeff j + ((derivative g).eval θ).coeff 0 ^ p ^ j * θ.coeff j := by
  obtain ⟨k, hk⟩ := binomExpansion g (mvPowerSeries_5 θ j) (wittVector_29 θ j)
  have key : g.eval θ = g.eval (mvPowerSeries_5 θ j) + (⇑WittVector.verschiebung)^[j]
      ((⇑WittVector.frobenius)^[j] ((derivative g).eval (mvPowerSeries_5 θ j) + k * wittVector_29 θ j) *
        (wittVector_29 θ j).shift j) := by
    rw [← wittVectorIdentity_78, ← wittVectorIdentity_52]
    conv_lhs => rw [← wittVectorEqA θ j]
    rw [hk]
    ring
  have hw : ((derivative g).eval (mvPowerSeries_5 θ j) + k * wittVector_29 θ j).coeff 0 =
      ((derivative g).eval θ).coeff 0 := by
    have h0 : (wittVector_29 θ j).coeff 0 = 0 := by simp [wittVector_29, WittVector.coeff_mk, hj]
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, h0, mul_zero, add_zero]
    exact evalIdentity_78 _ (by simp [mvPowerSeries_5, WittVector.coeff_mk, hj])
  rw [key, wittVectorEqCoeff_4, WittVector.mul_coeff_zero, wittVectorEqCoeff_14,
    hw, WittVector.shift_coeff]
  simp [wittVector_29, WittVector.coeff_mk]

end ExplicitBounds.WittVectorSubfieldCarrier
