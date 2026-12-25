import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaTagHoriz

open Filter Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2

private lemma large_param : ∃ u : ParamV, 2 ≤ u.t := by
  obtain ⟨y,hy⟩ := exists_nat_gt (Real.exp 1e100)
  let Y := max y (stepsAux 1)
  have hc : Tendsto (fun t : ℕ => (t:ℝ) ^ (1e-8:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨t,ht,lt⟩ := ((hc.eventually (eventually_ge_atTop (Y:ℝ))).and
    (eventually_ge_atTop (max y 2))).exists
  have a : y ≤ t := (le_max_left _ _).trans lt
  refine ⟨⟨⟨t,hy.le.trans (Nat.cast_le.mpr a)⟩,1,Y,t,by decide,(Nat.mul_one t).symm,
    hy.le.trans (Nat.cast_le.mpr (le_max_left _ _)),ht,le_max_right _ _⟩,
    (le_max_right _ _).trans lt⟩


theorem Conjectures.Cuts.Refute559427cafa42234439b4bf29 : ¬ (((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} (n : ℕ) (q : Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (e : Fin u.d → ℤ) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : Fin u.r), Conjectures.Bsd.ShaAvArenaV2.horizV (n • q) x = n • Conjectures.Bsd.ShaAvArenaV2.horizV q x ∧ Conjectures.Bsd.ShaAvArenaV2.tagV (n • q) e x z b = n • Conjectures.Bsd.ShaAvArenaV2.horizV q x + n • (∑ i, ((b : ℤ) * e i) • q i) + z ∧ Conjectures.Bsd.ShaAvArenaV2.tagV q (n • e) x z b = Conjectures.Bsd.ShaAvArenaV2.horizV q x + n • (∑ i, ((b : ℤ) * e i) • q i) + z) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} (n m : ℕ) (q : Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (e : Fin u.d → ℤ) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : Fin u.r), Conjectures.Bsd.ShaAvArenaV2.tagV q e x (n • z) b = Conjectures.Bsd.ShaAvArenaV2.horizV q x + (∑ i, ((b : ℤ) * e i) • q i) + n • z ∧ Conjectures.Bsd.ShaAvArenaV2.tagV (n • q) (n • e) x (n • z) b = n • Conjectures.Bsd.ShaAvArenaV2.tagV q e x z b ∧ Conjectures.Bsd.ShaAvArenaV2.horizV (n • q) x + Conjectures.Bsd.ShaAvArenaV2.horizV (m • q) x = Conjectures.Bsd.ShaAvArenaV2.horizV ((n + m) • q) x) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} (n m : ℕ) (q : Fin u.d → Conjectures.Bsd.ShaAvArenaV2.pΓ u) (e : Fin u.d → ℤ) (x : Conjectures.Bsd.ShaAvArenaV2.pBox u) (z : Conjectures.Bsd.ShaAvArenaV2.pΓ u) (b : Fin u.r), Conjectures.Bsd.ShaAvArenaV2.tagV q ((n + m) • e) x z b = Conjectures.Bsd.ShaAvArenaV2.horizV q x + n • (∑ i, ((b : ℤ) * e i) • q i) + m • (∑ i, ((b : ℤ) * e i) • q i) + z ∧ Conjectures.Bsd.ShaAvArenaV2.tagV ((n + m) • q) e x z b = (n + m) • Conjectures.Bsd.ShaAvArenaV2.horizV q x + (n + m) • (∑ i, ((b : ℤ) * e i) • q i) + z ∧ Conjectures.Bsd.ShaAvArenaV2.horizV (n • (m • q)) x = (n * m) • Conjectures.Bsd.ShaAvArenaV2.horizV q x))) := by
  intro h
  obtain ⟨u,ht⟩ := large_param
  have hd : 0 < u.d := by change 0 < 2 ^ (10000 * u.big.t); positivity
  have hw : 0 < u.W := by change 0 < 2 ^ (6000100 * u.big.t); positivity
  have hr : 1 < u.r := by change 1 < 2 ^ u.t; exact Nat.one_lt_pow (by omega) (by decide)
  have hb : 2 < u.D := by
    change 2 < 2 ^ (100*Param.B*(u.t*(1+u.dim)))
    apply lt_of_le_of_lt _ Nat.lt_two_pow_self
    exact ht.trans ((Nat.le_mul_of_pos_right u.t (by omega : 0 < 1+u.dim)).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 100*Param.B)))
  let i : Fin u.d := ⟨0,hd⟩
  let j : Fin (2*u.dim) := ⟨0,by have := u.dim_pos;omega⟩
  let q := fun k : Fin u.d => if k=i then (fun _ => (1 : ZMod u.D) : pΓ u) else 0
  let x : pBox u := fun _ => ⟨0,hw⟩
  let b : Fin u.r := ⟨1,hr⟩
  have e := (h.2.1 2 0 q (fun _ => 1) x 0 b).2.1
  have f := congrFun e j
  simp [tagV, q, x, b, Pi.smul_apply, smul_ite, Finset.sum_apply,
    two_nsmul, add_smul] at f
  have a : ((2:ℕ):ZMod u.D) = 0 := by push_cast; linear_combination f
  have c := (ZMod.natCast_eq_zero_iff _ _).mp a
  exact hb.not_ge (Nat.le_of_dvd (by decide : 0 < 2) c)
