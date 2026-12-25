import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaTagHoriz
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaTagLinear : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} (q : Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (e₁ e₂ : Fin u.d → ℤ) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : Fin u.r), Conjectures.Bsd.ShaAvArenaV2.tagV q (e₁ + e₂) x z b = Conjectures.Bsd.ShaAvArenaV2.tagV q e₁ x z b + (∑ i, ((b : ℤ) * e₂ i) • q i) ∧ Conjectures.Bsd.ShaAvArenaV2.tagV q (e₁ - e₂) x z b = Conjectures.Bsd.ShaAvArenaV2.tagV q e₁ x z b - (∑ i, ((b : ℤ) * e₂ i) • q i)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} (q : Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (e : Fin u.d → ℤ) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : Fin u.r) (n : ℕ), Conjectures.Bsd.ShaAvArenaV2.horizV (n • q) x = n • Conjectures.Bsd.ShaAvArenaV2.horizV q x ∧ Conjectures.Bsd.ShaAvArenaV2.tagV (n • q) e x z b = n • Conjectures.Bsd.ShaAvArenaV2.horizV q x + z + (∑ i, ((b : ℤ) * e i) • (n • q i))) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} (q : Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (e : Fin u.d → ℤ) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : Fin u.r) (n : ℤ), Conjectures.Bsd.ShaAvArenaV2.tagV q (n • e) x z b = Conjectures.Bsd.ShaAvArenaV2.horizV q x + z + n • (∑ i, ((b : ℤ) * e i) • q i)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} (q : Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (e e' : Fin u.d → ℤ) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : Fin u.r), Conjectures.Bsd.ShaAvArenaV2.tagV q e x z b - Conjectures.Bsd.ShaAvArenaV2.tagV q e' x z b = (∑ i, ((b : ℤ) * (e - e') i) • q i) ∧ Conjectures.Bsd.ShaAvArenaV2.tagV q 0 x z b = Conjectures.Bsd.ShaAvArenaV2.horizV q x + z)) := by
  have htag : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      (q : Fin u.d → pΓ u) (e : Fin u.d → ℤ) (x : pBox u) (z : pΓ u)
      (b : Fin u.r), tagV q e x z b =
        horizV q x + (∑ i, ((b : ℤ) * e i) • q i) + z :=
    fun q e x z b => Conjectures.Bsd.ShaAvArenaTagHoriz.1 q e x z b
  have hhoriz0 : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      (q : Fin u.d → pΓ u) (x : pBox u), horizV (0 : Fin u.d → pΓ u) x = 0 := by
    intro u q x
    have h := Conjectures.Bsd.ShaAvArenaTagHoriz.2.1 q (-q) x
    rw [add_neg_cancel,
      (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.1 q x).1, add_neg_cancel] at h
    exact h
  have hhorizn : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      (q : Fin u.d → pΓ u) (x : pBox u) (n : ℕ),
      horizV (n • q) x = n • horizV q x := by
    intro u q x n
    induction n with
    | zero => simpa using hhoriz0 q x
    | succ k ih =>
        rw [succ_nsmul, Conjectures.Bsd.ShaAvArenaTagHoriz.2.1, ih,
          succ_nsmul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u q e₁ e₂ x z b
    constructor
    · rw [htag q (e₁ + e₂) x z b, htag q e₁ x z b]
      have hsum : (∑ i, ((b : ℤ) * (e₁ + e₂) i) • q i) =
          (∑ i, ((b : ℤ) * e₁ i) • q i) +
            (∑ i, ((b : ℤ) * e₂ i) • q i) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp [Pi.add_apply, mul_add, add_smul]
      rw [hsum]
      abel
    · rw [htag q (e₁ - e₂) x z b, htag q e₁ x z b]
      have hsum : (∑ i, ((b : ℤ) * (e₁ - e₂) i) • q i) =
          (∑ i, ((b : ℤ) * e₁ i) • q i) -
            (∑ i, ((b : ℤ) * e₂ i) • q i) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp [Pi.sub_apply, mul_sub, sub_smul]
      rw [hsum]
      abel
  · intro u q e x z b n
    refine ⟨hhorizn q x n, ?_⟩
    rw [htag (n • q) e x z b, hhorizn q x n]
    have hsum : (∑ i, ((b : ℤ) * e i) • ((n • q) i)) =
        ∑ i, ((b : ℤ) * e i) • (n • q i) :=
      Finset.sum_congr rfl (fun i _ => by rw [Pi.smul_apply])
    rw [hsum]
    abel
  · intro u q e x z b n
    rw [htag q (n • e) x z b]
    have hsum : (∑ i, ((b : ℤ) * (n • e) i) • q i) =
        n • (∑ i, ((b : ℤ) * e i) • q i) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Pi.smul_apply, smul_eq_mul, show (b : ℤ) * (n * e i) = n * ((b : ℤ) * e i) by ring, mul_smul]
    rw [hsum]
    abel
  · intro u q e e' x z b
    constructor
    · rw [htag q e x z b, htag q e' x z b]
      have hsum : (∑ i, ((b : ℤ) * (e - e') i) • q i) =
          (∑ i, ((b : ℤ) * e i) • q i) -
            (∑ i, ((b : ℤ) * e' i) • q i) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp [Pi.sub_apply, mul_sub, sub_smul]
      rw [hsum]
      abel
    · rw [htag q 0 x z b]
      simp
