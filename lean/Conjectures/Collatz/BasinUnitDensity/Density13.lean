import Conjectures.Collatz.BasinUnitDensity.Density03

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.Tao.Fourier.Lemma74ThetaArithmetic
section
namespace Erdos1135

namespace Tao

noncomputable section

noncomputable def taoSection7SourceTheta
    (n : ℕ) (xi : ZMod (3 ^ n)) (p : TaoSection7Point) : ℝ :=
  taoSignedTheta (taoSection7ThetaResidue n xi p.j p.l)

theorem taoSection7SourceBlackPoint_iff_geometryBlack
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ)
    (p : TaoSection7Point) :
    taoSection7SourceBlackPoint n xi epsilon p ↔
      TaoSection7Black epsilon (taoSection7SourceTheta n xi) p := by
  rfl

theorem taoSection7SourceWhitePoint_iff_not_geometryBlack
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ)
    (p : TaoSection7Point) :
    taoSection7SourceWhitePoint n xi epsilon p ↔
      ¬ TaoSection7Black epsilon (taoSection7SourceTheta n xi) p := by
  exact taoSection7White_iff_not_black epsilon
    (taoSection7ThetaResidue n xi p.j p.l)

theorem taoSection7SourceBlackInDomain_geometryBlack
    {n J : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {p : TaoSection7Point}
    (hp : taoSection7SourceBlackInDomain n xi epsilon J p) :
    TaoSection7Black epsilon (taoSection7SourceTheta n xi) p := by
  exact (taoSection7SourceBlackPoint_iff_geometryBlack n xi epsilon p).1 hp.2

theorem taoSection7ThetaResidue_right
    (n : ℕ) (xi : ZMod (3 ^ n)) (p : TaoSection7Point) :
    taoSection7ThetaResidue n xi p.right.j p.right.l =
      9 * taoSection7ThetaResidue n xi p.j p.l := by
  have hj : 0 < (p.j : ℕ) := p.j.pos
  have hexp :
      2 * (((p.j : ℕ) + 1) - 1) = 2 + 2 * ((p.j : ℕ) - 1) := by
    omega
  unfold taoSection7ThetaResidue
  simp only [TaoSection7Point.right_j, TaoSection7Point.right_l]
  rw [hexp, pow_add]
  norm_num
  ring

theorem taoSection7ThetaResidue_down
    (n : ℕ) (xi : ZMod (3 ^ n)) (p : TaoSection7Point) :
    taoSection7ThetaResidue n xi p.down.j p.down.l =
      2 * taoSection7ThetaResidue n xi p.j p.l := by
  have htwo := two_mul_taoSection7TwoZPow_neg n (p.l - 1)
  have hpow :
      taoSection7TwoZPow n (1 - (p.l - 1)) =
        2 * taoSection7TwoZPow n (1 - p.l) := by
    simpa [show -(p.l - 1) = 1 - p.l by ring] using htwo.symm
  unfold taoSection7ThetaResidue
  simp only [TaoSection7Point.down_j, TaoSection7Point.down_l]
  rw [hpow]
  ring

theorem taoSection7ThetaResidue_eq_right_sub_four_down
    (n : ℕ) (xi : ZMod (3 ^ n)) (p : TaoSection7Point) :
    taoSection7ThetaResidue n xi p.j p.l =
      taoSection7ThetaResidue n xi p.right.j p.right.l -
        4 * taoSection7ThetaResidue n xi p.down.j p.down.l := by
  rw [taoSection7ThetaResidue_right, taoSection7ThetaResidue_down]
  ring

theorem taoSection7ThetaResidue_eq_nine_mul_left
    (n : ℕ) (xi : ZMod (3 ^ n)) (p : TaoSection7Point)
    (h : 1 < (p.j : ℕ)) :
    taoSection7ThetaResidue n xi p.j p.l =
      9 * taoSection7ThetaResidue n xi (p.left h).j (p.left h).l := by
  have hj : 0 < (p.j : ℕ) := p.j.pos
  have hexp :
      2 * ((p.j : ℕ) - 1) =
        2 + 2 * (((p.j : ℕ) - 1) - 1) := by
    omega
  unfold taoSection7ThetaResidue
  simp only [TaoSection7Point.left]
  rw [hexp, pow_add]
  norm_num
  ring

theorem taoSignedTheta_eq_intRatio_of_intCast_eq_of_abs_lt_half
    {N : ℕ} [NeZero N] (z : ZMod N) (m : ℤ)
    (hcast : (m : ZMod N) = z)
    (habs : |(m : ℝ) / (N : ℝ)| < (1 / 2 : ℝ)) :
    taoSignedTheta z = (m : ℝ) / (N : ℝ) := by
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hbounds := (abs_lt.mp habs)
  have hlreal : (-(N : ℝ)) < (m : ℝ) * 2 := by
    have h := (lt_div_iff₀ hN).mp hbounds.1
    nlinarith
  have hureal : (m : ℝ) * 2 < (N : ℝ) := by
    have h := (div_lt_iff₀ hN).mp hbounds.2
    nlinarith
  have hl : (-(N : ℤ)) < m * 2 := by exact_mod_cast hlreal
  have hu : m * 2 ≤ (N : ℤ) := by
    have : m * 2 < (N : ℤ) := by exact_mod_cast hureal
    omega
  have hm : z.valMinAbs = m :=
    (ZMod.valMinAbs_spec z m).2 ⟨hcast.symm, hl, hu⟩
  rw [taoSignedTheta, hm]

theorem taoSignedTheta_int_mul_of_abs_lt_half
    {N : ℕ} [NeZero N] (k : ℤ) (z : ZMod N)
    (habs : |(k : ℝ) * taoSignedTheta z| < (1 / 2 : ℝ)) :
    taoSignedTheta ((k : ZMod N) * z) =
      (k : ℝ) * taoSignedTheta z := by
  let m : ℤ := k * z.valMinAbs
  have hcast : (m : ZMod N) = (k : ZMod N) * z := by
    dsimp [m]
    rw [Int.cast_mul, ZMod.coe_valMinAbs]
  have hratio :
      (m : ℝ) / (N : ℝ) = (k : ℝ) * taoSignedTheta z := by
    dsimp [m, taoSignedTheta]
    push_cast
    ring
  rw [taoSignedTheta_eq_intRatio_of_intCast_eq_of_abs_lt_half
    ((k : ZMod N) * z) m hcast (by simpa [hratio] using habs), hratio]

theorem taoSignedTheta_eq_right_sub_four_down_of_abs_lt_half
    {N : ℕ} [NeZero N] (z zRight zDown : ZMod N)
    (hresidue : z = zRight - 4 * zDown)
    (habs :
      |taoSignedTheta zRight - 4 * taoSignedTheta zDown| <
        (1 / 2 : ℝ)) :
    taoSignedTheta z =
      taoSignedTheta zRight - 4 * taoSignedTheta zDown := by
  let m : ℤ := zRight.valMinAbs - 4 * zDown.valMinAbs
  have hcast : (m : ZMod N) = z := by
    dsimp [m]
    rw [Int.cast_sub, Int.cast_mul, ZMod.coe_valMinAbs,
      ZMod.coe_valMinAbs, hresidue]
    norm_num
  have hratio :
      (m : ℝ) / (N : ℝ) =
        taoSignedTheta zRight - 4 * taoSignedTheta zDown := by
    dsimp [m, taoSignedTheta]
    push_cast
    ring
  rw [taoSignedTheta_eq_intRatio_of_intCast_eq_of_abs_lt_half
    z m hcast (by simpa [hratio] using habs), hratio]

theorem taoSection7SourceTheta_right_of_abs_lt_half
    (n : ℕ) (xi : ZMod (3 ^ n)) (p : TaoSection7Point)
    (habs : |9 * taoSection7SourceTheta n xi p| < (1 / 2 : ℝ)) :
    taoSection7SourceTheta n xi p.right =
      9 * taoSection7SourceTheta n xi p := by
  unfold taoSection7SourceTheta
  rw [taoSection7ThetaResidue_right]
  simpa using taoSignedTheta_int_mul_of_abs_lt_half
    (N := 3 ^ n) 9 (taoSection7ThetaResidue n xi p.j p.l) habs

theorem taoSection7SourceTheta_down_of_abs_lt_half
    (n : ℕ) (xi : ZMod (3 ^ n)) (p : TaoSection7Point)
    (habs : |2 * taoSection7SourceTheta n xi p| < (1 / 2 : ℝ)) :
    taoSection7SourceTheta n xi p.down =
      2 * taoSection7SourceTheta n xi p := by
  unfold taoSection7SourceTheta
  rw [taoSection7ThetaResidue_down]
  simpa using taoSignedTheta_int_mul_of_abs_lt_half
    (N := 3 ^ n) 2 (taoSection7ThetaResidue n xi p.j p.l) habs

theorem taoSection7SourceTheta_eq_right_sub_four_down_of_abs_lt_half
    (n : ℕ) (xi : ZMod (3 ^ n)) (p : TaoSection7Point)
    (habs :
      |taoSection7SourceTheta n xi p.right -
          4 * taoSection7SourceTheta n xi p.down| < (1 / 2 : ℝ)) :
    taoSection7SourceTheta n xi p =
      taoSection7SourceTheta n xi p.right -
        4 * taoSection7SourceTheta n xi p.down := by
  unfold taoSection7SourceTheta at habs ⊢
  exact taoSignedTheta_eq_right_sub_four_down_of_abs_lt_half
    (taoSection7ThetaResidue n xi p.j p.l)
    (taoSection7ThetaResidue n xi p.right.j p.right.l)
    (taoSection7ThetaResidue n xi p.down.j p.down.l)
    (taoSection7ThetaResidue_eq_right_sub_four_down n xi p) habs

theorem taoSection7SourceTheta_eq_nine_mul_left_of_abs_lt_half
    (n : ℕ) (xi : ZMod (3 ^ n)) (p : TaoSection7Point)
    (h : 1 < (p.j : ℕ))
    (habs : |9 * taoSection7SourceTheta n xi (p.left h)| < (1 / 2 : ℝ)) :
    taoSection7SourceTheta n xi p =
      9 * taoSection7SourceTheta n xi (p.left h) := by
  unfold taoSection7SourceTheta
  rw [taoSection7ThetaResidue_eq_nine_mul_left n xi p h]
  simpa using taoSignedTheta_int_mul_of_abs_lt_half
    (N := 3 ^ n) 9
    (taoSection7ThetaResidue n xi (p.left h).j (p.left h).l) habs

theorem taoSection7SourceTheta_weakBlackAdjacency
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ) :
    TaoSection7WeakBlackAdjacency epsilon (taoSection7SourceTheta n xi) := by
  let theta := taoSection7SourceTheta n xi
  constructor
  · intro p hp hright
    have hp' : |theta p| ≤ (1 / 100 : ℝ) := hp
    have hguard : |9 * theta p| < (1 / 2 : ℝ) := by
      calc
        |9 * theta p| = 9 * |theta p| := by rw [abs_mul]; norm_num
        _ ≤ 9 * (1 / 100 : ℝ) := mul_le_mul_of_nonneg_left hp' (by norm_num)
        _ < 1 / 2 := by norm_num
    have htransport :=
      taoSection7SourceTheta_right_of_abs_lt_half n xi p hguard
    change theta p.right = 9 * theta p at htransport
    have hright' : |theta p.right| ≤ epsilon := hright
    have hepsilon : 0 ≤ epsilon := (abs_nonneg _).trans hright'
    rw [htransport] at hright'
    have hscaled : 9 * |theta p| ≤ epsilon := by
      simpa [abs_mul] using hright'
    show |theta p| ≤ epsilon
    nlinarith [abs_nonneg (theta p)]
  · intro p hp hdown
    have hp' : |theta p| ≤ (1 / 100 : ℝ) := hp
    have hguard : |2 * theta p| < (1 / 2 : ℝ) := by
      calc
        |2 * theta p| = 2 * |theta p| := by rw [abs_mul]; norm_num
        _ ≤ 2 * (1 / 100 : ℝ) := mul_le_mul_of_nonneg_left hp' (by norm_num)
        _ < 1 / 2 := by norm_num
    have htransport :=
      taoSection7SourceTheta_down_of_abs_lt_half n xi p hguard
    change theta p.down = 2 * theta p at htransport
    have hdown' : |theta p.down| ≤ epsilon := hdown
    have hepsilon : 0 ≤ epsilon := (abs_nonneg _).trans hdown'
    rw [htransport] at hdown'
    have hscaled : 2 * |theta p| ≤ epsilon := by
      simpa [abs_mul] using hdown'
    show |theta p| ≤ epsilon
    nlinarith [abs_nonneg (theta p)]
  · intro p hright hdown
    have hright' : |theta p.right| ≤ (1 / 100 : ℝ) := hright
    have hdown' : |theta p.down| ≤ (1 / 100 : ℝ) := hdown
    have hcandidate :
        |theta p.right - 4 * theta p.down| ≤ (5 / 100 : ℝ) := by
      calc
        |theta p.right - 4 * theta p.down| ≤
            |theta p.right| + |4 * theta p.down| := abs_sub _ _
        _ = |theta p.right| + 4 * |theta p.down| := by
          rw [abs_mul]
          norm_num
        _ ≤ (1 / 100 : ℝ) + 4 * (1 / 100 : ℝ) := add_le_add hright'
            (mul_le_mul_of_nonneg_left hdown' (by norm_num))
        _ = 5 / 100 := by norm_num
    have hguard :
        |theta p.right - 4 * theta p.down| < (1 / 2 : ℝ) :=
      hcandidate.trans_lt (by norm_num)
    have hrelation :=
      taoSection7SourceTheta_eq_right_sub_four_down_of_abs_lt_half
        n xi p hguard
    change theta p = theta p.right - 4 * theta p.down at hrelation
    have hp05 : |theta p| ≤ (5 / 100 : ℝ) := by
      rw [hrelation]
      exact hcandidate
    have hrightGuard : |9 * theta p| < (1 / 2 : ℝ) := by
      calc
        |9 * theta p| = 9 * |theta p| := by rw [abs_mul]; norm_num
        _ ≤ 9 * (5 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left hp05 (by norm_num)
        _ < 1 / 2 := by norm_num
    have hrightTransport :=
      taoSection7SourceTheta_right_of_abs_lt_half n xi p hrightGuard
    change theta p.right = 9 * theta p at hrightTransport
    rw [hrightTransport] at hright'
    have hsharp : 9 * |theta p| ≤ (1 / 100 : ℝ) := by
      simpa [abs_mul] using hright'
    show |theta p| ≤ (1 / 100 : ℝ)
    nlinarith [abs_nonneg (theta p)]

  · intro p h hleft hdown
    have hleft' : |theta (p.left h)| ≤ (1 / 100 : ℝ) := hleft
    have hdown' : |theta p.down| ≤ (1 / 100 : ℝ) := hdown
    have hleftGuard : |9 * theta (p.left h)| < (1 / 2 : ℝ) := by
      calc
        |9 * theta (p.left h)| = 9 * |theta (p.left h)| := by
          rw [abs_mul]
          norm_num
        _ ≤ 9 * (1 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left hleft' (by norm_num)
        _ < 1 / 2 := by norm_num
    have hleftTransport :=
      taoSection7SourceTheta_eq_nine_mul_left_of_abs_lt_half
        n xi p h hleftGuard
    change theta p = 9 * theta (p.left h) at hleftTransport
    have hp09 : |theta p| ≤ (9 / 100 : ℝ) := by
      calc
        |theta p| = 9 * |theta (p.left h)| := by
          rw [hleftTransport, abs_mul]
          norm_num
        _ ≤ 9 * (1 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left hleft' (by norm_num)
        _ = 9 / 100 := by ring
    have hdownGuard : |2 * theta p| < (1 / 2 : ℝ) := by
      calc
        |2 * theta p| = 2 * |theta p| := by rw [abs_mul]; norm_num
        _ ≤ 2 * (9 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left hp09 (by norm_num)
        _ < 1 / 2 := by norm_num
    have hdownTransport :=
      taoSection7SourceTheta_down_of_abs_lt_half n xi p hdownGuard
    change theta p.down = 2 * theta p at hdownTransport
    rw [hdownTransport] at hdown'
    have hsharp : 2 * |theta p| ≤ (1 / 100 : ℝ) := by
      simpa [abs_mul] using hdown'
    show |theta p| ≤ (1 / 100 : ℝ)
    nlinarith [abs_nonneg (theta p)]

theorem natAbs_valMinAbs_nsmul_le
    {N : ℕ} (k : ℕ) (z : ZMod N) :
    (k • z).valMinAbs.natAbs ≤ k * z.valMinAbs.natAbs := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [succ_nsmul]
      calc
        (k • z + z).valMinAbs.natAbs ≤
            ((k • z).valMinAbs + z.valMinAbs).natAbs :=
          ZMod.natAbs_valMinAbs_add_le (k • z) z
        _ ≤ (k • z).valMinAbs.natAbs + z.valMinAbs.natAbs :=
          Int.natAbs_add_le _ _
        _ ≤ k * z.valMinAbs.natAbs + z.valMinAbs.natAbs :=
          Nat.add_le_add_right ih _
        _ = (k + 1) * z.valMinAbs.natAbs := by ring

theorem abs_taoSignedTheta_natCast_mul_le
    {N : ℕ} [NeZero N] (k : ℕ) (z : ZMod N) :
    |taoSignedTheta ((k : ZMod N) * z)| ≤
      (k : ℝ) * |taoSignedTheta z| := by
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hmul : (k : ZMod N) * z = k • z := by
    rw [mul_comm]
    exact (nsmul_eq_mul' z k).symm
  have hnumNat := natAbs_valMinAbs_nsmul_le (N := N) k z
  have hnumInt :
      |(k • z).valMinAbs| ≤ (k : ℤ) * |z.valMinAbs| := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast hnumNat
  have hnum :
      |((((k • z).valMinAbs : ℤ) : ℝ))| ≤
        (k : ℝ) * |((z.valMinAbs : ℤ) : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_abs]
    exact_mod_cast hnumInt
  rw [taoSignedTheta, taoSignedTheta, hmul, abs_div, abs_div,
    abs_of_pos hN]
  calc
    |(((k • z).valMinAbs : ℤ) : ℝ)| / (N : ℝ) ≤
        ((k : ℝ) * |((z.valMinAbs : ℤ) : ℝ)|) / (N : ℝ) :=
      div_le_div_of_nonneg_right hnum hN.le
    _ = (k : ℝ) * (|((z.valMinAbs : ℤ) : ℝ)| / (N : ℝ)) := by ring

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Fourier.Lemma74PrimitiveStrip
section
namespace Erdos1135

namespace Tao

noncomputable section

theorem zmodThreePrimitive.isUnit
    {n : ℕ} {xi : ZMod (3 ^ n)} (hxi : zmodThreePrimitive n xi) :
    IsUnit xi := by
  have hthree : ¬ 3 ∣ xi.val := by
    rintro ⟨k, hk⟩
    apply hxi
    refine ⟨(k : ZMod (3 ^ n)), ?_⟩
    rw [← ZMod.natCast_zmod_val xi, hk, Nat.cast_mul]
    norm_num
  rw [← ZMod.natCast_zmod_val xi]
  exact (ZMod.isUnit_iff_coprime xi.val (3 ^ n)).2
    (Nat.prime_three.coprime_pow_of_not_dvd hthree)

theorem natAbs_valMinAbs_three_pow_pred_mul_unit
    {n : ℕ} (hn : 1 ≤ n) {u : ZMod (3 ^ n)} (hu : IsUnit u) :
    (((3 : ZMod (3 ^ n)) ^ (n - 1) * u).valMinAbs).natAbs =
      3 ^ (n - 1) := by
  let p : ℕ := 3 ^ (n - 1)
  let x : ZMod (3 ^ n) := (p : ZMod (3 ^ n)) * u
  have hp : 0 < p := by
    dsimp [p]
    positivity
  have hfactor : p * 3 = 3 ^ n := by
    dsimp [p]
    exact pow_sub_one_mul (by omega) 3
  have hp_lt : p < 3 ^ n := by
    rw [← hfactor]
    omega
  have hp_cast_ne : (p : ZMod (3 ^ n)) ≠ 0 := by
    intro hzero
    exact (Nat.not_dvd_of_pos_of_lt hp hp_lt)
      ((ZMod.natCast_eq_zero_iff p (3 ^ n)).1 hzero)
  have hx_ne : x ≠ 0 := by
    intro hx
    apply hp_cast_ne
    apply hu.mul_left_injective
    simpa [x] using hx
  have hthree_x : (3 : ZMod (3 ^ n)) * x = 0 := by
    dsimp [x]
    calc
      (3 : ZMod (3 ^ n)) * ((p : ZMod (3 ^ n)) * u) =
          ((p * 3 : ℕ) : ZMod (3 ^ n)) * u := by
            push_cast
            ring
      _ = 0 := by simp [hfactor]
  have hcast :
      (((3 : ℤ) * x.valMinAbs : ℤ) : ZMod (3 ^ n)) = 0 := by
    rw [Int.cast_mul, ZMod.coe_valMinAbs]
    simpa using hthree_x
  have hbig : ((3 ^ n : ℕ) : ℤ) ∣ (3 : ℤ) * x.valMinAbs :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hcast
  have hsmall : (p : ℤ) ∣ x.valMinAbs := by
    have hfactorInt : (3 : ℤ) * (p : ℤ) = ((3 ^ n : ℕ) : ℤ) := by
      exact_mod_cast (by simpa [mul_comm] using hfactor)
    apply Int.dvd_of_mul_dvd_mul_left (by norm_num : (3 : ℤ) ≠ 0)
    rwa [hfactorInt]
  have hsmallNat : p ∣ x.valMinAbs.natAbs :=
    Int.natCast_dvd.mp hsmall
  have hnum_ne : x.valMinAbs.natAbs ≠ 0 := by
    simpa [Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero] using hx_ne
  have hupper : x.valMinAbs.natAbs ≤ (3 ^ n) / 2 :=
    ZMod.natAbs_valMinAbs_le x
  have hhalf : (3 ^ n) / 2 < 2 * p := by
    rw [← hfactor]
    omega
  have hlt : x.valMinAbs.natAbs < 2 * p := hupper.trans_lt hhalf
  rcases hsmallNat with ⟨q, hq⟩
  have hq_pos : 0 < q := by
    apply Nat.pos_of_ne_zero
    intro hq_zero
    apply hnum_ne
    simpa [hq_zero] using hq
  have hq_lt : q < 2 := by
    apply (Nat.mul_lt_mul_left hp).mp
    simpa [hq, mul_comm] using hlt
  have hq_one : q = 1 := by omega
  subst q
  simpa [x, p] using hq

theorem abs_taoSignedTheta_three_pow_pred_mul_unit
    {n : ℕ} (hn : 1 ≤ n) {u : ZMod (3 ^ n)} (hu : IsUnit u) :
    |taoSignedTheta
      ((3 : ZMod (3 ^ n)) ^ (n - 1) * u)| = (1 : ℝ) / 3 := by
  let x : ZMod (3 ^ n) :=
    (3 : ZMod (3 ^ n)) ^ (n - 1) * u
  have hnumNat : x.valMinAbs.natAbs = 3 ^ (n - 1) := by
    simpa [x] using natAbs_valMinAbs_three_pow_pred_mul_unit hn hu
  have hnumReal :
      |((x.valMinAbs : ℤ) : ℝ)| = ((3 ^ (n - 1) : ℕ) : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hnumNat
  have hfactor :
      ((3 ^ n : ℕ) : ℝ) = 3 * ((3 ^ (n - 1) : ℕ) : ℝ) := by
    have hfactorNat : 3 ^ n = 3 * 3 ^ (n - 1) := by
      calc
        3 ^ n = 3 ^ (n - 1) * 3 :=
          (pow_sub_one_mul (by omega : n ≠ 0) 3).symm
        _ = 3 * 3 ^ (n - 1) := by ring
    exact_mod_cast hfactorNat
  have hpReal : (0 : ℝ) < ((3 ^ (n - 1) : ℕ) : ℝ) := by positivity
  rw [taoSignedTheta, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (3 ^ n : ℕ))]
  change |((x.valMinAbs : ℤ) : ℝ)| / ((3 ^ n : ℕ) : ℝ) = _
  rw [hnumReal, hfactor]
  field_simp

theorem taoSection7TwoZPow_mul_primitive_isUnit
    {n : ℕ} {xi : ZMod (3 ^ n)} (hxi : zmodThreePrimitive n xi)
    (l : ℤ) :
    IsUnit (taoSection7TwoZPow n (1 - l) * xi) := by
  have htwo : IsUnit (taoSection7TwoZPow n (1 - l)) := by
    unfold taoSection7TwoZPow
    exact Units.isUnit _
  exact htwo.mul hxi.isUnit

theorem three_pow_amplify_taoSection7ThetaResidue
    {n : ℕ} (xi : ZMod (3 ^ n)) (j : ℕ+) (l : ℤ)
    (hj : (j : ℕ) ≤ n / 2) :
    (3 : ZMod (3 ^ n)) ^ (n + 1 - 2 * (j : ℕ)) *
        taoSection7ThetaResidue n xi j l =
      (3 : ZMod (3 ^ n)) ^ (n - 1) *
        (taoSection7TwoZPow n (1 - l) * xi) := by
  have hexp :
      (n + 1 - 2 * (j : ℕ)) + 2 * ((j : ℕ) - 1) = n - 1 := by
    have hjpos : 0 < (j : ℕ) := j.pos
    omega
  unfold taoSection7ThetaResidue
  calc
    (3 : ZMod (3 ^ n)) ^ (n + 1 - 2 * (j : ℕ)) *
          (((3 : ZMod (3 ^ n)) ^ (2 * ((j : ℕ) - 1)) *
              taoSection7TwoZPow n (1 - l)) * xi) =
        (3 : ZMod (3 ^ n)) ^
            ((n + 1 - 2 * (j : ℕ)) + 2 * ((j : ℕ) - 1)) *
          (taoSection7TwoZPow n (1 - l) * xi) := by
            rw [pow_add]
            ring
    _ = _ := by rw [hexp]

theorem one_third_le_three_pow_mul_abs_taoSection7ThetaResidue
    {n : ℕ} {xi : ZMod (3 ^ n)} (hxi : zmodThreePrimitive n xi)
    (j : ℕ+) (hj : (j : ℕ) ≤ n / 2) (l : ℤ) :
    (1 : ℝ) / 3 ≤
      (3 : ℝ) ^ (n + 1 - 2 * (j : ℕ)) *
        |taoSignedTheta (taoSection7ThetaResidue n xi j l)| := by
  have hn : 1 ≤ n := by
    have hjpos : 0 < (j : ℕ) := j.pos
    omega
  have hu := taoSection7TwoZPow_mul_primitive_isUnit hxi l
  have hterminal := abs_taoSignedTheta_three_pow_pred_mul_unit hn hu
  have hscale := abs_taoSignedTheta_natCast_mul_le
    (N := 3 ^ n) (3 ^ (n + 1 - 2 * (j : ℕ)))
    (taoSection7ThetaResidue n xi j l)
  have hid := three_pow_amplify_taoSection7ThetaResidue xi j l hj
  have hcastIdentity :
      ((3 ^ (n + 1 - 2 * (j : ℕ)) : ℕ) : ZMod (3 ^ n)) *
          taoSection7ThetaResidue n xi j l =
        (3 : ZMod (3 ^ n)) ^ (n - 1) *
          (taoSection7TwoZPow n (1 - l) * xi) := by
    simpa using hid
  rw [hcastIdentity, hterminal] at hscale
  simpa using hscale

theorem one_third_le_three_pow_mul_epsilon_of_sourceBlackPoint
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi) (p : TaoSection7Point)
    (hp : (p.j : ℕ) ≤ n / 2)
    (hblack : taoSection7SourceBlackPoint n xi epsilon p) :
    (1 : ℝ) / 3 ≤
      (3 : ℝ) ^ (n + 1 - 2 * (p.j : ℕ)) * epsilon := by
  calc
    (1 : ℝ) / 3 ≤
        (3 : ℝ) ^ (n + 1 - 2 * (p.j : ℕ)) *
          |taoSection7SourceTheta n xi p| := by
            exact one_third_le_three_pow_mul_abs_taoSection7ThetaResidue
              hxi p.j hp p.l
    _ ≤ (3 : ℝ) ^ (n + 1 - 2 * (p.j : ℕ)) * epsilon := by
      exact mul_le_mul_of_nonneg_left hblack (by positivity)

theorem taoSection7SourceBlackPoint_raw_log_coordinate
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi) (hepsilon : 0 < epsilon)
    (p : TaoSection7Point) (hp : (p.j : ℕ) ≤ n / 2)
    (hblack : taoSection7SourceBlackPoint n xi epsilon p) :
    2 * (((p.j : ℕ) : ℝ)) +
        Real.log (1 / (3 * epsilon)) / Real.log 3 ≤
      (n : ℝ) + 1 := by
  have hamp := one_third_le_three_pow_mul_epsilon_of_sourceBlackPoint
    hxi p hp hblack
  have hthreeEpsilon : 0 < (3 : ℝ) * epsilon :=
    mul_pos (by norm_num) hepsilon
  have hdiv :
      (1 : ℝ) / (3 * epsilon) ≤
        (3 : ℝ) ^ (n + 1 - 2 * (p.j : ℕ)) := by
    rw [div_le_iff₀ hthreeEpsilon]
    nlinarith
  have hlog := Real.log_le_log (div_pos (by norm_num) hthreeEpsilon) hdiv
  rw [Real.log_pow] at hlog
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hquotient :
      Real.log (1 / (3 * epsilon)) / Real.log 3 ≤
        ((n + 1 - 2 * (p.j : ℕ) : ℕ) : ℝ) := by
    rw [div_le_iff₀ hlog3]
    simpa [mul_comm] using hlog
  have hsub : 2 * (p.j : ℕ) ≤ n + 1 := by omega
  have hcast :
      ((n + 1 - 2 * (p.j : ℕ) : ℕ) : ℝ) =
        (n : ℝ) + 1 - 2 * (((p.j : ℕ) : ℝ)) := by
    rw [Nat.cast_sub hsub]
    push_cast
    ring
  rw [hcast] at hquotient
  linarith

theorem one_add_taoSection7TriangleSeparation_le_logScale_div_log9
    {epsilon : ℝ} (hepsilon0 : 0 < epsilon)
    (hepsilon100 : epsilon ≤ (1 / 100 : ℝ)) :
    1 + taoSection7TriangleSeparation epsilon ≤
      taoSection7TriangleLogScale epsilon / Real.log 9 := by
  let L : ℝ := taoSection7TriangleLogScale epsilon
  have hlog9 : 0 < Real.log (9 : ℝ) := Real.log_pos (by norm_num)
  have hhundred : (100 : ℝ) ≤ 1 / epsilon := by
    rw [le_div_iff₀ hepsilon0]
    nlinarith
  have heightyOne : (81 : ℝ) ≤ 1 / epsilon := by linarith
  have htwoLog9 : 2 * Real.log 9 ≤ L := by
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 81) heightyOne
    rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.log_pow] at hlog
    simpa [L, taoSection7TriangleLogScale] using hlog
  have hlog3_le_two : Real.log (3 : ℝ) ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    norm_num at h
    exact h
  have hlog9_eq : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog9_le_five : Real.log (9 : ℝ) ≤ 5 := by
    rw [hlog9_eq]
    linarith
  have hL0 : 0 ≤ L := by linarith
  have hfirstHalf : Real.log 9 ≤ L / 2 := by linarith
  have hsecondHalf : L * Real.log 9 / 10 ≤ L / 2 := by
    have hproduct : 0 ≤ L * (5 - Real.log 9) :=
      mul_nonneg hL0 (sub_nonneg.mpr hlog9_le_five)
    nlinarith
  apply (le_div_iff₀ hlog9).2
  change (1 + (1 / 10 : ℝ) * L) * Real.log 9 ≤ L
  nlinarith

namespace TaoSection7Point

def upN (p : TaoSection7Point) (t : ℕ) : TaoSection7Point :=
  ⟨p.j, p.l + t⟩

@[simp] theorem upN_zero (p : TaoSection7Point) : p.upN 0 = p := by
  cases p
  simp [upN]

@[simp] theorem upN_j (p : TaoSection7Point) (t : ℕ) :
    (p.upN t).j = p.j := by
  rfl

@[simp] theorem upN_l (p : TaoSection7Point) (t : ℕ) :
    (p.upN t).l = p.l + t := by
  rfl

@[simp] theorem upN_succ_down (p : TaoSection7Point) (t : ℕ) :
    (p.upN (t + 1)).down = p.upN t := by
  cases p
  simp [upN, down]
  omega

end TaoSection7Point

theorem pow_two_mul_sourceTheta_upN_eq_of_black_prefix
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (p : TaoSection7Point) (t : ℕ) (hepsilon : epsilon < 1 / 100)
    (hblack : ∀ u, u ≤ t →
      taoSection7SourceBlackPoint n xi epsilon (p.upN u)) :
    (2 : ℝ) ^ t * taoSection7SourceTheta n xi (p.upN t) =
      taoSection7SourceTheta n xi p := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hupper := hblack (t + 1) (by omega)
      have hguard :
          |2 * taoSection7SourceTheta n xi (p.upN (t + 1))| <
            (1 / 2 : ℝ) := by
        calc
          |2 * taoSection7SourceTheta n xi (p.upN (t + 1))| =
              2 * |taoSection7SourceTheta n xi (p.upN (t + 1))| := by
                rw [abs_mul]
                norm_num
          _ ≤ 2 * epsilon :=
            mul_le_mul_of_nonneg_left hupper (by norm_num)
          _ < 1 / 2 := by linarith
      have hdown := taoSection7SourceTheta_down_of_abs_lt_half
        n xi (p.upN (t + 1)) hguard
      rw [TaoSection7Point.upN_succ_down] at hdown
      have ih' := ih (fun u hu => hblack u (by omega))
      rw [pow_succ]
      calc
        (2 : ℝ) ^ t * 2 * taoSection7SourceTheta n xi (p.upN (t + 1)) =
            (2 : ℝ) ^ t * taoSection7SourceTheta n xi (p.upN t) := by
              rw [hdown]
              ring
        _ = taoSection7SourceTheta n xi p := ih'

theorem exists_sourceWhitePoint_upN_le_two_mul
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hn : 1 ≤ n) (hxi : zmodThreePrimitive n xi)
    (p : TaoSection7Point) (hp : (p.j : ℕ) ≤ n / 2)
    (hstart : taoSection7SourceBlackPoint n xi epsilon p)
    (hepsilon : epsilon < 1 / 100) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 2 * n ∧
      taoSection7SourceWhitePoint n xi epsilon (p.upN t) := by
  by_contra hnone
  have hall : ∀ u, u ≤ 2 * n →
      taoSection7SourceBlackPoint n xi epsilon (p.upN u) := by
    intro u hu
    by_cases hu0 : u = 0
    · simpa [hu0] using hstart
    · have hnotWhite :
          ¬ taoSection7SourceWhitePoint n xi epsilon (p.upN u) := by
        intro hwhite
        apply hnone
        exact ⟨u, Nat.one_le_iff_ne_zero.2 hu0, hu, hwhite⟩
      simpa [taoSection7SourceWhitePoint, taoSection7White,
        taoSection7SourceBlackPoint, taoSection7Black, not_lt] using hnotWhite
  have htransport := pow_two_mul_sourceTheta_upN_eq_of_black_prefix
    p (2 * n) hepsilon hall
  have hpowTwo : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by
    calc
      (2 : ℝ) ^ (2 * n) = ((2 : ℝ) ^ 2) ^ n := by rw [pow_mul]
      _ = (4 : ℝ) ^ n := by norm_num
  have hdecay :
      (4 : ℝ) ^ n *
          |taoSection7SourceTheta n xi (p.upN (2 * n))| ≤ epsilon := by
    calc
      (4 : ℝ) ^ n *
          |taoSection7SourceTheta n xi (p.upN (2 * n))| =
          |(2 : ℝ) ^ (2 * n) *
            taoSection7SourceTheta n xi (p.upN (2 * n))| := by
              rw [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                hpowTwo]
      _ = |taoSection7SourceTheta n xi p| := by rw [htransport]
      _ ≤ epsilon := hstart
  have hamp := one_third_le_three_pow_mul_abs_taoSection7ThetaResidue
    hxi p.j hp (p.upN (2 * n)).l
  have hamp' :
      (1 : ℝ) / 3 ≤
        (3 : ℝ) ^ (n + 1 - 2 * (p.j : ℕ)) *
          |taoSection7SourceTheta n xi (p.upN (2 * n))| := by
    simpa [taoSection7SourceTheta] using hamp
  have hexp : n + 1 - 2 * (p.j : ℕ) ≤ n - 1 := by
    have hjpos : 0 < (p.j : ℕ) := p.j.pos
    omega
  have hpowBound :
      (3 : ℝ) ^ (n + 1 - 2 * (p.j : ℕ)) ≤ (4 : ℝ) ^ n := by
    calc
      (3 : ℝ) ^ (n + 1 - 2 * (p.j : ℕ)) ≤
          (3 : ℝ) ^ (n - 1) :=
        pow_le_pow_right₀ (by norm_num) hexp
      _ ≤ (4 : ℝ) ^ (n - 1) := by
        gcongr
        norm_num
      _ ≤ (4 : ℝ) ^ n := by
        apply pow_le_pow_right₀ (by norm_num)
        omega
  have hscaled :
      (3 : ℝ) ^ (n + 1 - 2 * (p.j : ℕ)) *
          |taoSection7SourceTheta n xi (p.upN (2 * n))| ≤
        (4 : ℝ) ^ n *
          |taoSection7SourceTheta n xi (p.upN (2 * n))| :=
    mul_le_mul_of_nonneg_right hpowBound (abs_nonneg _)
  have hcontra : (1 : ℝ) / 3 < 1 / 3 :=
    hamp'.trans (hscaled.trans hdecay) |>.trans_lt
      (hepsilon.trans (by norm_num))
  exact (lt_irrefl ((1 : ℝ) / 3)) hcontra

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Fourier.Lemma74ClaimStarScalars
section
namespace Erdos1135

namespace Tao

noncomputable section

theorem taoSection7_exp_neg_six_lt_one_hundredth :
    Real.exp (-6) < (1 / 100 : ℝ) := by
  have hbase : (8 / 5 : ℝ) ≤ Real.exp (3 / 5 : ℝ) := by
    have h := Real.add_one_le_exp (3 / 5 : ℝ)
    norm_num at h ⊢
    exact h
  have hpow : (8 / 5 : ℝ) ^ 10 ≤ (Real.exp (3 / 5 : ℝ)) ^ 10 := by
    gcongr
  have hexpPow : (Real.exp (3 / 5 : ℝ)) ^ 10 = Real.exp 6 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hhundred : (100 : ℝ) < (8 / 5 : ℝ) ^ 10 := by norm_num
  have hhundredExp : (100 : ℝ) < Real.exp 6 := by
    rw [← hexpPow]
    exact hhundred.trans_le hpow
  simpa [Real.exp_neg] using
    (one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 100) hhundredExp)

structure TaoSection7ClaimStarScalarPacket (epsilon : ℝ) : Prop where
  epsilon_pos : 0 < epsilon
  separation_one : 1 ≤ taoSection7TriangleSeparation epsilon
  combined_weak :
    epsilon * Real.exp
        ((Real.log 9 + Real.log 2) *
          taoSection7TriangleSeparation epsilon) ≤
      (1 / 100 : ℝ)
  inset_margin :
    1 + taoSection7TriangleSeparation epsilon ≤
      taoSection7TriangleLogScale epsilon / Real.log 9

theorem TaoSection7ClaimStarScalarPacket.of_le_exp_neg_ten
    {epsilon : ℝ} (hepsilon0 : 0 < epsilon)
    (hepsilon10 : epsilon ≤ Real.exp (-10)) :
    TaoSection7ClaimStarScalarPacket epsilon := by
  let L : ℝ := taoSection7TriangleLogScale epsilon
  let rho : ℝ := taoSection7TriangleSeparation epsilon
  have hlogEpsilon : Real.log epsilon ≤ (-10 : ℝ) :=
    (Real.log_le_iff_le_exp hepsilon0).2 hepsilon10
  have hL : 10 ≤ L := by
    have hneg := neg_le_neg hlogEpsilon
    simpa [L, taoSection7TriangleLogScale, one_div, Real.log_inv] using hneg
  have hrho : rho = L / 10 := by
    simp only [rho, taoSection7TriangleSeparation, L]
    ring
  have hexpNegTen100 : Real.exp (-10) ≤ (1 / 100 : ℝ) := by
    exact (Real.exp_le_exp.mpr (by norm_num : (-10 : ℝ) ≤ -6)).trans
      taoSection7_exp_neg_six_lt_one_hundredth.le
  have hepsilon100 : epsilon ≤ (1 / 100 : ℝ) :=
    hepsilon10.trans hexpNegTen100
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlogThreeHalves : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    norm_num at h
    exact h
  have hlog3Eq :
      Real.log (3 : ℝ) = Real.log 2 + Real.log (3 / 2 : ℝ) := by
    calc
      Real.log (3 : ℝ) = Real.log (2 * (3 / 2 : ℝ)) := by norm_num
      _ = Real.log 2 + Real.log (3 / 2 : ℝ) := by
        rw [Real.log_mul (by norm_num) (by norm_num)]
  have hlog9Eq : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlogs : Real.log 9 + Real.log 2 ≤ 4 := by
    rw [hlog9Eq, hlog3Eq]
    linarith
  have hL0 : 0 ≤ L := by linarith
  have hweighted :
      (Real.log 9 + Real.log 2) * rho ≤ 2 * L / 5 := by
    rw [hrho]
    have hmul := mul_le_mul_of_nonneg_right hlogs
      (div_nonneg hL0 (by norm_num : (0 : ℝ) ≤ 10))
    nlinarith
  have hepsilonEq : epsilon = Real.exp (-L) := by
    have hnegL : -L = Real.log epsilon := by
      simp [L, taoSection7TriangleLogScale, one_div, Real.log_inv]
    calc
      epsilon = Real.exp (Real.log epsilon) := (Real.exp_log hepsilon0).symm
      _ = Real.exp (-L) := by rw [hnegL]
  refine
    { epsilon_pos := hepsilon0
      separation_one := ?_
      combined_weak := ?_
      inset_margin := ?_ }
  · change 1 ≤ rho
    rw [hrho]
    nlinarith
  · have harg :
        -L + (Real.log 9 + Real.log 2) * rho ≤ -6 := by
      linarith
    calc
      epsilon * Real.exp
          ((Real.log 9 + Real.log 2) * rho) =
          Real.exp (-L + (Real.log 9 + Real.log 2) * rho) := by
            rw [hepsilonEq, Real.exp_add]
      _ ≤ Real.exp (-6) := Real.exp_le_exp.mpr harg
      _ ≤ (1 / 100 : ℝ) :=
        taoSection7_exp_neg_six_lt_one_hundredth.le
  · exact one_add_taoSection7TriangleSeparation_le_logScale_div_log9
      hepsilon0 hepsilon100

theorem TaoSection7ClaimStarScalarPacket.epsilon_le_one_hundredth
    {epsilon : ℝ} (h : TaoSection7ClaimStarScalarPacket epsilon) :
    epsilon ≤ (1 / 100 : ℝ) := by
  have hrho : 0 ≤ taoSection7TriangleSeparation epsilon :=
    zero_le_one.trans h.separation_one
  have hlogs : 0 ≤ Real.log (9 : ℝ) + Real.log (2 : ℝ) := add_nonneg (Real.log_pos (by norm_num)).le
      (Real.log_pos (by norm_num)).le
  have harg :
      0 ≤ (Real.log 9 + Real.log 2) *
        taoSection7TriangleSeparation epsilon :=
    mul_nonneg hlogs hrho
  have honeExp :
      (1 : ℝ) ≤ Real.exp
        ((Real.log 9 + Real.log 2) *
          taoSection7TriangleSeparation epsilon) := by
    simpa using Real.exp_le_exp.mpr harg
  calc
    epsilon = epsilon * 1 := by ring
    _ ≤ epsilon * Real.exp
        ((Real.log 9 + Real.log 2) *
          taoSection7TriangleSeparation epsilon) :=
      mul_le_mul_of_nonneg_left honeExp h.epsilon_pos.le
    _ ≤ (1 / 100 : ℝ) := h.combined_weak

theorem TaoSection7ClaimStarScalarPacket.epsilon_lt_one_hundredth
    {epsilon : ℝ} (h : TaoSection7ClaimStarScalarPacket epsilon) :
    epsilon < (1 / 100 : ℝ) := by
  have hrho : 0 < taoSection7TriangleSeparation epsilon :=
    zero_lt_one.trans_le h.separation_one
  have hlogs : 0 < Real.log (9 : ℝ) + Real.log (2 : ℝ) := add_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have harg :
      0 < (Real.log 9 + Real.log 2) *
        taoSection7TriangleSeparation epsilon :=
    mul_pos hlogs hrho
  have honeExp :
      (1 : ℝ) < Real.exp
        ((Real.log 9 + Real.log 2) *
          taoSection7TriangleSeparation epsilon) := by
    simpa using Real.exp_lt_exp.mpr harg
  calc
    epsilon = epsilon * 1 := by ring
    _ < epsilon * Real.exp
        ((Real.log 9 + Real.log 2) *
          taoSection7TriangleSeparation epsilon) :=
      mul_lt_mul_of_pos_left honeExp h.epsilon_pos
    _ ≤ (1 / 100 : ℝ) := h.combined_weak

theorem TaoSection7ClaimStarScalarPacket.log_two_weak
    {epsilon : ℝ} (h : TaoSection7ClaimStarScalarPacket epsilon) :
    epsilon * Real.exp
        (Real.log 2 * taoSection7TriangleSeparation epsilon) ≤
      (1 / 100 : ℝ) := by
  have hrho : 0 ≤ taoSection7TriangleSeparation epsilon :=
    zero_le_one.trans h.separation_one
  have hlog9 : 0 ≤ Real.log (9 : ℝ) :=
    (Real.log_pos (by norm_num)).le
  calc
    epsilon * Real.exp
        (Real.log 2 * taoSection7TriangleSeparation epsilon) ≤
        epsilon * Real.exp
          ((Real.log 9 + Real.log 2) *
            taoSection7TriangleSeparation epsilon) := by
          apply mul_le_mul_of_nonneg_left _ h.epsilon_pos.le
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_right (by linarith) hrho
    _ ≤ (1 / 100 : ℝ) := h.combined_weak

theorem TaoSection7ClaimStarScalarPacket.log_nine_weak
    {epsilon : ℝ} (h : TaoSection7ClaimStarScalarPacket epsilon) :
    epsilon * Real.exp
        (Real.log 9 * taoSection7TriangleSeparation epsilon) ≤
      (1 / 100 : ℝ) := by
  have hrho : 0 ≤ taoSection7TriangleSeparation epsilon :=
    zero_le_one.trans h.separation_one
  have hlog2 : 0 ≤ Real.log (2 : ℝ) :=
    (Real.log_pos (by norm_num)).le
  calc
    epsilon * Real.exp
        (Real.log 9 * taoSection7TriangleSeparation epsilon) ≤
        epsilon * Real.exp
          ((Real.log 9 + Real.log 2) *
            taoSection7TriangleSeparation epsilon) := by
          apply mul_le_mul_of_nonneg_left _ h.epsilon_pos.le
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_right (by linarith) hrho
    _ ≤ (1 / 100 : ℝ) := h.combined_weak

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Fourier.Lemma74SoutheastTransport
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Point

theorem ext' {p q : TaoSection7Point}
    (hj : p.j = q.j) (hl : p.l = q.l) : p = q := by
  cases p
  cases q
  cases hj
  cases hl
  rfl

def rightN (p : TaoSection7Point) : ℕ → TaoSection7Point
  | 0 => p
  | h + 1 => (rightN p h).right

def downN (p : TaoSection7Point) (v : ℕ) : TaoSection7Point :=
  ⟨p.j, p.l - v⟩

@[simp] theorem rightN_zero (p : TaoSection7Point) : p.rightN 0 = p := by
  rfl

@[simp] theorem downN_zero (p : TaoSection7Point) : p.downN 0 = p := by
  cases p
  simp [downN]

theorem rightN_succ (p : TaoSection7Point) (h : ℕ) :
    p.rightN (h + 1) = (p.rightN h).right := by
  rfl

theorem downN_succ (p : TaoSection7Point) (v : ℕ) :
    p.downN (v + 1) = (p.downN v).down := by
  cases p
  simp [downN, down]
  omega

@[simp] theorem rightN_j (p : TaoSection7Point) (h : ℕ) :
    ((p.rightN h).j : ℕ) = (p.j : ℕ) + h :=
  by
    induction h with
    | zero => simp
    | succ h ih => simp [rightN_succ, ih, Nat.add_assoc]

@[simp] theorem rightN_l (p : TaoSection7Point) (h : ℕ) :
    (p.rightN h).l = p.l :=
  by
    induction h with
    | zero => simp
    | succ h ih => simp [rightN_succ, ih]

@[simp] theorem downN_j (p : TaoSection7Point) (v : ℕ) :
    (p.downN v).j = p.j :=
  rfl

end TaoSection7Point

theorem taoSection7ThetaResidue_rightN
    (n : ℕ) (xi : ZMod (3 ^ n)) (p : TaoSection7Point) (h : ℕ) :
    taoSection7ThetaResidue n xi (p.rightN h).j (p.rightN h).l =
      (9 : ZMod (3 ^ n)) ^ h *
        taoSection7ThetaResidue n xi p.j p.l := by
  induction h with
  | zero => simp
  | succ h ih =>
      rw [show h + 1 = Nat.succ h by omega,
        TaoSection7Point.rightN_succ]
      rw [taoSection7ThetaResidue_right, ih, pow_succ]
      ring

theorem taoSection7ThetaResidue_downN
    (n : ℕ) (xi : ZMod (3 ^ n)) (p : TaoSection7Point) (v : ℕ) :
    taoSection7ThetaResidue n xi (p.downN v).j (p.downN v).l =
      (2 : ZMod (3 ^ n)) ^ v *
        taoSection7ThetaResidue n xi p.j p.l := by
  induction v with
  | zero => simp
  | succ v ih =>
      rw [show v + 1 = Nat.succ v by omega,
        TaoSection7Point.downN_succ]
      rw [taoSection7ThetaResidue_down, ih, pow_succ]
      ring

def taoSection7SoutheastH (a q : TaoSection7Point) : ℕ :=
  (q.j : ℕ) - (a.j : ℕ)

def taoSection7SoutheastV (a q : TaoSection7Point) : ℕ :=
  (a.l - q.l).toNat

theorem taoSection7SoutheastV_intCast
    (a q : TaoSection7Point) (hl : q.l ≤ a.l) :
    (taoSection7SoutheastV a q : ℤ) = a.l - q.l := by
  exact Int.toNat_of_nonneg (sub_nonneg.mpr hl)

def taoSection7SoutheastMultiplier (a q : TaoSection7Point) : ℕ :=
  9 ^ taoSection7SoutheastH a q * 2 ^ taoSection7SoutheastV a q

def taoSection7SoutheastWeight (a q : TaoSection7Point) : ℝ :=
  (taoSection7SoutheastH a q : ℝ) * Real.log 9 +
    (taoSection7SoutheastV a q : ℝ) * Real.log 2

theorem taoSection7Point_eq_downN_rightN
    (a q : TaoSection7Point)
    (hj : (a.j : ℕ) ≤ (q.j : ℕ)) (hl : q.l ≤ a.l) :
    q = (a.rightN (taoSection7SoutheastH a q)).downN
      (taoSection7SoutheastV a q) := by
  apply TaoSection7Point.ext'
  · rw [TaoSection7Point.downN_j]
    apply Subtype.ext
    change (q.j : ℕ) = ((a.rightN (taoSection7SoutheastH a q)).j : ℕ)
    rw [TaoSection7Point.rightN_j]
    change (q.j : ℕ) = (a.j : ℕ) + ((q.j : ℕ) - (a.j : ℕ))
    omega
  · simp [taoSection7SoutheastV, TaoSection7Point.downN,
      Int.toNat_of_nonneg (sub_nonneg.mpr hl)]

@[simp] theorem taoSection7SoutheastH_downN_rightN
    (a : TaoSection7Point) (h v : ℕ) :
    taoSection7SoutheastH a ((a.rightN h).downN v) = h := by
  simp [taoSection7SoutheastH]

@[simp] theorem taoSection7SoutheastV_downN_rightN
    (a : TaoSection7Point) (h v : ℕ) :
    taoSection7SoutheastV a ((a.rightN h).downN v) = v := by
  simp [taoSection7SoutheastV, TaoSection7Point.downN]

theorem taoSection7ThetaResidue_southeast
    (n : ℕ) (xi : ZMod (3 ^ n)) (a q : TaoSection7Point)
    (hj : (a.j : ℕ) ≤ (q.j : ℕ)) (hl : q.l ≤ a.l) :
    taoSection7ThetaResidue n xi q.j q.l =
      (taoSection7SoutheastMultiplier a q : ZMod (3 ^ n)) *
        taoSection7ThetaResidue n xi a.j a.l := by
  rw [taoSection7Point_eq_downN_rightN a q hj hl]
  rw [taoSection7ThetaResidue_downN, taoSection7ThetaResidue_rightN]
  simp only [taoSection7SoutheastMultiplier,
    taoSection7SoutheastH_downN_rightN,
    taoSection7SoutheastV_downN_rightN, Nat.cast_mul, Nat.cast_pow]
  ring

theorem natCast_taoSection7SoutheastMultiplier_eq_exp_weight
    (a q : TaoSection7Point) :
    (taoSection7SoutheastMultiplier a q : ℝ) =
      Real.exp (taoSection7SoutheastWeight a q) := by
  unfold taoSection7SoutheastMultiplier taoSection7SoutheastWeight
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Real.exp_add]
  rw [Real.exp_nat_mul, Real.exp_nat_mul]
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 9),
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

theorem abs_taoSection7SourceTheta_southeast_le
    (n : ℕ) (xi : ZMod (3 ^ n)) (a q : TaoSection7Point)
    (hj : (a.j : ℕ) ≤ (q.j : ℕ)) (hl : q.l ≤ a.l) :
    |taoSection7SourceTheta n xi q| ≤
      Real.exp (taoSection7SoutheastWeight a q) *
        |taoSection7SourceTheta n xi a| := by
  unfold taoSection7SourceTheta
  rw [taoSection7ThetaResidue_southeast n xi a q hj hl]
  rw [← natCast_taoSection7SoutheastMultiplier_eq_exp_weight]
  exact abs_taoSignedTheta_natCast_mul_le
    (taoSection7SoutheastMultiplier a q)
    (taoSection7ThetaResidue n xi a.j a.l)

theorem taoSection7SourceTheta_southeast_of_abs_lt_half
    (n : ℕ) (xi : ZMod (3 ^ n)) (a q : TaoSection7Point)
    (hj : (a.j : ℕ) ≤ (q.j : ℕ)) (hl : q.l ≤ a.l)
    (hguard :
      |Real.exp (taoSection7SoutheastWeight a q) *
        taoSection7SourceTheta n xi a| < (1 / 2 : ℝ)) :
    taoSection7SourceTheta n xi q =
      Real.exp (taoSection7SoutheastWeight a q) *
        taoSection7SourceTheta n xi a := by
  unfold taoSection7SourceTheta at hguard ⊢
  rw [taoSection7ThetaResidue_southeast n xi a q hj hl]
  rw [← natCast_taoSection7SoutheastMultiplier_eq_exp_weight] at hguard ⊢
  simpa using taoSignedTheta_int_mul_of_abs_lt_half
    (taoSection7SoutheastMultiplier a q : ℤ)
    (taoSection7ThetaResidue n xi a.j a.l) hguard

theorem abs_taoSection7SourceTheta_southeast_eq_of_lt_half
    (n : ℕ) (xi : ZMod (3 ^ n)) (a q : TaoSection7Point)
    (hj : (a.j : ℕ) ≤ (q.j : ℕ)) (hl : q.l ≤ a.l)
    (hguard :
      Real.exp (taoSection7SoutheastWeight a q) *
        |taoSection7SourceTheta n xi a| < (1 / 2 : ℝ)) :
    |taoSection7SourceTheta n xi q| =
      Real.exp (taoSection7SoutheastWeight a q) *
        |taoSection7SourceTheta n xi a| := by
  have hsigned := taoSection7SourceTheta_southeast_of_abs_lt_half
    n xi a q hj hl (by
      simpa [abs_mul, abs_of_pos (Real.exp_pos _)] using hguard)
  rw [hsigned, abs_mul, abs_of_pos (Real.exp_pos _)]

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Fourier.Lemma74CanonicalRaw
section
namespace Erdos1135

namespace Tao

noncomputable section

noncomputable def taoSection7BoundedSet
    (P : ℕ → Prop) (lo hi : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc lo hi).filter P

theorem taoSection7BoundedLeast_nonempty
    (P : ℕ → Prop) (lo hi : ℕ)
    (hex : ∃ k, lo ≤ k ∧ k ≤ hi ∧ P k) :
    (taoSection7BoundedSet P lo hi).Nonempty := by
  classical
  rcases hex with ⟨k, hlo, hhi, hk⟩
  exact ⟨k, by simp [taoSection7BoundedSet, hlo, hhi, hk]⟩

noncomputable def taoSection7BoundedLeast
    (P : ℕ → Prop) (lo hi : ℕ)
    (hex : ∃ k, lo ≤ k ∧ k ≤ hi ∧ P k) : ℕ := by
  classical
  exact (taoSection7BoundedSet P lo hi).min'
    (taoSection7BoundedLeast_nonempty P lo hi hex)

theorem taoSection7BoundedLeast_spec
    (P : ℕ → Prop) (lo hi : ℕ)
    (hex : ∃ k, lo ≤ k ∧ k ≤ hi ∧ P k) :
    lo ≤ taoSection7BoundedLeast P lo hi hex ∧
      taoSection7BoundedLeast P lo hi hex ≤ hi ∧
      P (taoSection7BoundedLeast P lo hi hex) := by
  classical
  have hmem := Finset.min'_mem (taoSection7BoundedSet P lo hi)
    (taoSection7BoundedLeast_nonempty P lo hi hex)
  have hparts :
      taoSection7BoundedLeast P lo hi hex ∈ Finset.Icc lo hi ∧
        P (taoSection7BoundedLeast P lo hi hex) := by
    simpa [taoSection7BoundedSet, taoSection7BoundedLeast] using hmem
  have hinterval := Finset.mem_Icc.mp hparts.1
  exact ⟨hinterval.1, hinterval.2, hparts.2⟩

theorem taoSection7BoundedLeast_minimal
    (P : ℕ → Prop) (lo hi : ℕ)
    (hex : ∃ k, lo ≤ k ∧ k ≤ hi ∧ P k)
    {k : ℕ} (hlo : lo ≤ k)
    (hk : k < taoSection7BoundedLeast P lo hi hex) :
    ¬ P k := by
  classical
  intro hPk
  have htop := (taoSection7BoundedLeast_spec P lo hi hex).2.1
  have hmem : k ∈ taoSection7BoundedSet P lo hi := by
    simp [taoSection7BoundedSet, hlo, hk.le.trans htop, hPk]
  have hle := Finset.min'_le (taoSection7BoundedSet P lo hi) k hmem
  exact (not_le_of_gt hk) (by simpa [taoSection7BoundedLeast] using hle)

abbrev TaoSection7CanonicalBlackPoint
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ) :=
  {p : TaoSection7Point //
    taoSection7SourceBlackInDomain n xi epsilon (n / 2) p}

theorem taoSection7CanonicalWhiteOffset_exists
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 2 * n ∧
      taoSection7SourceWhitePoint n xi epsilon (p.1.upN t) := by
  have hn : 1 ≤ n := by
    have hjpos : 0 < (p.1.j : ℕ) := p.1.j.pos
    have hj : (p.1.j : ℕ) ≤ n / 2 := p.2.1
    omega
  exact exists_sourceWhitePoint_upN_le_two_mul
    hn hxi p.1 p.2.1 p.2.2 hscalar.epsilon_lt_one_hundredth

noncomputable def taoSection7CanonicalFirstWhiteOffset
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon) : ℕ :=
  taoSection7BoundedLeast
    (fun t => taoSection7SourceWhitePoint n xi epsilon (p.1.upN t))
    1 (2 * n) (taoSection7CanonicalWhiteOffset_exists hxi hscalar p)

theorem taoSection7CanonicalFirstWhiteOffset_spec
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon) :
    1 ≤ taoSection7CanonicalFirstWhiteOffset hxi hscalar p ∧
      taoSection7CanonicalFirstWhiteOffset hxi hscalar p ≤ 2 * n ∧
      taoSection7SourceWhitePoint n xi epsilon
        (p.1.upN (taoSection7CanonicalFirstWhiteOffset hxi hscalar p)) := by
  exact taoSection7BoundedLeast_spec _ _ _
    (taoSection7CanonicalWhiteOffset_exists hxi hscalar p)

theorem taoSection7CanonicalFirstWhiteOffset_prefix_black
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon)
    {u : ℕ} (hu : u < taoSection7CanonicalFirstWhiteOffset hxi hscalar p) :
    taoSection7SourceBlackPoint n xi epsilon (p.1.upN u) := by
  by_cases hu0 : u = 0
  · simpa [hu0] using p.2.2
  · have hnotWhite := taoSection7BoundedLeast_minimal
      (fun t => taoSection7SourceWhitePoint n xi epsilon (p.1.upN t))
      1 (2 * n) (taoSection7CanonicalWhiteOffset_exists hxi hscalar p)
      (Nat.one_le_iff_ne_zero.2 hu0) hu
    simpa [taoSection7SourceWhitePoint, taoSection7White,
      taoSection7SourceBlackPoint, taoSection7Black, not_lt] using hnotWhite

noncomputable def taoSection7CanonicalLStar
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon) : ℤ :=
  p.1.l + (taoSection7CanonicalFirstWhiteOffset hxi hscalar p : ℤ) - 1

theorem taoSection7CanonicalLStar_point_eq
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon) :
    ({ j := p.1.j, l := taoSection7CanonicalLStar hxi hscalar p } :
        TaoSection7Point) =
      p.1.upN (taoSection7CanonicalFirstWhiteOffset hxi hscalar p - 1) := by
  apply TaoSection7Point.ext'
  · rfl
  · simp [taoSection7CanonicalLStar, TaoSection7Point.upN]
    have ht := (taoSection7CanonicalFirstWhiteOffset_spec hxi hscalar p).1
    omega

theorem taoSection7CanonicalLStar_black
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon) :
    taoSection7SourceBlackPoint n xi epsilon
      ⟨p.1.j, taoSection7CanonicalLStar hxi hscalar p⟩ := by
  rw [taoSection7CanonicalLStar_point_eq hxi hscalar p]
  exact taoSection7CanonicalFirstWhiteOffset_prefix_black hxi hscalar p (by
    have ht := (taoSection7CanonicalFirstWhiteOffset_spec hxi hscalar p).1
    omega)

theorem taoSection7CanonicalLStar_up_white
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon) :
    taoSection7SourceWhitePoint n xi epsilon
      ⟨p.1.j, taoSection7CanonicalLStar hxi hscalar p + 1⟩ := by
  have hwhite :=
    (taoSection7CanonicalFirstWhiteOffset_spec hxi hscalar p).2.2
  convert hwhite using 1
  apply TaoSection7Point.ext'
  · rfl
  · simp [taoSection7CanonicalLStar, TaoSection7Point.upN]

theorem taoSection7CanonicalLStar_unique
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon)
    (LStar : ℤ) (hlower : p.1.l ≤ LStar)
    (hblack : ∀ q : TaoSection7Point,
      q.j = p.1.j → p.1.l ≤ q.l → q.l ≤ LStar →
        taoSection7SourceBlackPoint n xi epsilon q)
    (hwhite : taoSection7SourceWhitePoint n xi epsilon
      ⟨p.1.j, LStar + 1⟩) :
    LStar = taoSection7CanonicalLStar hxi hscalar p := by
  let t := taoSection7CanonicalFirstWhiteOffset hxi hscalar p
  let u : ℕ := (LStar + 1 - p.1.l).toNat
  have huCast : (u : ℤ) = LStar + 1 - p.1.l := by
    exact Int.toNat_of_nonneg (by omega)
  have hupEq : p.1.upN u =
      ({ j := p.1.j, l := LStar + 1 } : TaoSection7Point) := by
    apply TaoSection7Point.ext'
    · rfl
    · simp [TaoSection7Point.upN, huCast]
  have hwhiteU : taoSection7SourceWhitePoint n xi epsilon (p.1.upN u) := by
    rw [hupEq]
    exact hwhite
  have htLe : t ≤ u := by
    by_contra hnot
    have huLt : u < t := by omega
    have hblackU := taoSection7CanonicalFirstWhiteOffset_prefix_black
      hxi hscalar p huLt
    exact
      (taoSection7SourceWhitePoint_iff_not_geometryBlack n xi epsilon _).1
        hwhiteU
        ((taoSection7SourceBlackPoint_iff_geometryBlack n xi epsilon _).1
          hblackU)
  have huLe : u ≤ t := by
    by_contra hnot
    have htLt : t < u := by omega
    have htSpec := (taoSection7CanonicalFirstWhiteOffset_spec hxi hscalar p).2.2
    have hpointBlack :
        taoSection7SourceBlackPoint n xi epsilon (p.1.upN t) := by
      apply hblack (p.1.upN t)
      · rfl
      · simp [TaoSection7Point.upN]
      · simp [TaoSection7Point.upN]
        omega
    exact
      (taoSection7SourceWhitePoint_iff_not_geometryBlack n xi epsilon _).1
        htSpec
        ((taoSection7SourceBlackPoint_iff_geometryBlack n xi epsilon _).1
          hpointBlack)
  have htu : t = u := Nat.le_antisymm htLe huLe
  unfold taoSection7CanonicalLStar
  dsimp [t] at htu
  omega

def taoSection7BlackSuffix
    (black : TaoSection7Point → Prop) (jEnd : ℕ+) (lStar : ℤ)
    (jStart : ℕ) : Prop :=
  ∀ q : ℕ+, jStart ≤ (q : ℕ) → q ≤ jEnd → black ⟨q, lStar⟩

noncomputable def taoSection7TerminalBlackRunStart
    (black : TaoSection7Point → Prop) (jEnd : ℕ+) (lStar : ℤ)
    (hend : black ⟨jEnd, lStar⟩) : ℕ :=
  taoSection7BoundedLeast (taoSection7BlackSuffix black jEnd lStar)
    1 jEnd ⟨jEnd, jEnd.pos, le_rfl, by
      intro q hleft hright
      have hq : q = jEnd := by
        have hleftNat : (jEnd : ℕ) ≤ (q : ℕ) := hleft
        have hrightNat : (q : ℕ) ≤ (jEnd : ℕ) := by exact_mod_cast hright
        apply Subtype.ext
        exact Nat.le_antisymm hrightNat hleftNat
      simpa [hq] using hend⟩

theorem taoSection7TerminalBlackRunStart_spec
    (black : TaoSection7Point → Prop) (jEnd : ℕ+) (lStar : ℤ)
    (hend : black ⟨jEnd, lStar⟩) :
    1 ≤ taoSection7TerminalBlackRunStart black jEnd lStar hend ∧
      taoSection7TerminalBlackRunStart black jEnd lStar hend ≤ jEnd ∧
      taoSection7BlackSuffix black jEnd lStar
        (taoSection7TerminalBlackRunStart black jEnd lStar hend) := by
  exact taoSection7BoundedLeast_spec _ _ _ _

theorem taoSection7TerminalBlackRunStart_boundary
    (black : TaoSection7Point → Prop) (jEnd : ℕ+) (lStar : ℤ)
    (hend : black ⟨jEnd, lStar⟩) :
    taoSection7TerminalBlackRunStart black jEnd lStar hend = 1 ∨
      ∃ h : 1 < taoSection7TerminalBlackRunStart black jEnd lStar hend,
        ¬ black
          ⟨⟨taoSection7TerminalBlackRunStart black jEnd lStar hend - 1,
              by omega⟩, lStar⟩ := by
  let jStar := taoSection7TerminalBlackRunStart black jEnd lStar hend
  have hspec := taoSection7TerminalBlackRunStart_spec black jEnd lStar hend
  by_cases hOne : jStar = 1
  · exact Or.inl hOne
  · right
    have hj : 1 < jStar := by omega
    refine ⟨hj, ?_⟩
    intro hpred
    have hsuffix : taoSection7BlackSuffix black jEnd lStar (jStar - 1) := by
      intro q hleft hright
      by_cases hq : (q : ℕ) = jStar - 1
      · have hpoint : q = ⟨jStar - 1, by omega⟩ := by
          apply Subtype.ext
          exact hq
        simpa [hpoint] using hpred
      · exact hspec.2.2 q (by omega) hright
    have hminimal := taoSection7BoundedLeast_minimal
      (taoSection7BlackSuffix black jEnd lStar) 1 jEnd
      ⟨jEnd, jEnd.pos, le_rfl, by
        intro q hleft hright
        have hq : q = jEnd := by
          have hleftNat : (jEnd : ℕ) ≤ (q : ℕ) := hleft
          have hrightNat : (q : ℕ) ≤ (jEnd : ℕ) := by exact_mod_cast hright
          apply Subtype.ext
          exact Nat.le_antisymm hrightNat hleftNat
        simpa [hq] using hend⟩
      (by omega : 1 ≤ jStar - 1) (by omega : jStar - 1 < jStar)
    exact hminimal hsuffix

theorem taoSection7TerminalBlackRunStart_unique
    (black : TaoSection7Point → Prop) (jEnd : ℕ+) (lStar : ℤ)
    (hend : black ⟨jEnd, lStar⟩)
    (a : ℕ) (haPos : 1 ≤ a) (haEnd : a ≤ (jEnd : ℕ))
    (haSuffix : taoSection7BlackSuffix black jEnd lStar a)
    (haBoundary : a = 1 ∨
      ∃ h : 1 < a, ¬ black ⟨⟨a - 1, by omega⟩, lStar⟩) :
    a = taoSection7TerminalBlackRunStart black jEnd lStar hend := by
  let jStar := taoSection7TerminalBlackRunStart black jEnd lStar hend
  have hspec := taoSection7TerminalBlackRunStart_spec black jEnd lStar hend
  have hjLe : jStar ≤ a := by
    by_contra hnot
    have haLt : a < jStar := by omega
    have hex : ∃ k, 1 ≤ k ∧ k ≤ (jEnd : ℕ) ∧
        taoSection7BlackSuffix black jEnd lStar k :=
      ⟨jEnd, jEnd.pos, le_rfl, by
        intro q hleft hright
        have hleftNat : (jEnd : ℕ) ≤ (q : ℕ) := hleft
        have hrightNat : (q : ℕ) ≤ (jEnd : ℕ) := by exact_mod_cast hright
        have hq : q = jEnd := by
          apply Subtype.ext
          exact Nat.le_antisymm hrightNat hleftNat
        simpa [hq] using hend⟩
    have hminimal := taoSection7BoundedLeast_minimal
      (taoSection7BlackSuffix black jEnd lStar) 1 jEnd hex haPos
      (by simpa [jStar, taoSection7TerminalBlackRunStart] using haLt)
    exact hminimal haSuffix
  have haLe : a ≤ jStar := by
    by_contra hnot
    have hjLt : jStar < a := by omega
    rcases haBoundary with hOne | hpred
    · omega
    · rcases hpred with ⟨haTwo, hnotPred⟩
      have hjPred : jStar ≤ a - 1 := by omega
      let pred : ℕ+ := ⟨a - 1, by omega⟩
      have hpredEnd : pred ≤ jEnd := by
        exact_mod_cast (show a - 1 ≤ (jEnd : ℕ) by omega)
      exact hnotPred (hspec.2.2 pred hjPred hpredEnd)
  exact Nat.le_antisymm haLe hjLe

theorem taoSection7CanonicalLStar_blackInDomain
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon) :
    taoSection7SourceBlackInDomain n xi epsilon (n / 2)
      ⟨p.1.j, taoSection7CanonicalLStar hxi hscalar p⟩ :=
  ⟨p.2.1, taoSection7CanonicalLStar_black hxi hscalar p⟩

noncomputable def taoSection7CanonicalJStart
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon) : ℕ :=
  taoSection7TerminalBlackRunStart
    (taoSection7SourceBlackInDomain n xi epsilon (n / 2))
    p.1.j (taoSection7CanonicalLStar hxi hscalar p)
    (taoSection7CanonicalLStar_blackInDomain hxi hscalar p)

theorem taoSection7CanonicalJStart_spec
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon) :
    1 ≤ taoSection7CanonicalJStart hxi hscalar p ∧
      taoSection7CanonicalJStart hxi hscalar p ≤ (p.1.j : ℕ) ∧
      taoSection7BlackSuffix
        (taoSection7SourceBlackInDomain n xi epsilon (n / 2))
        p.1.j (taoSection7CanonicalLStar hxi hscalar p)
        (taoSection7CanonicalJStart hxi hscalar p) := by
  exact taoSection7TerminalBlackRunStart_spec _ _ _ _

noncomputable def taoSection7CanonicalJStar
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon) : ℕ+ :=
  ⟨taoSection7CanonicalJStart hxi hscalar p,
    (taoSection7CanonicalJStart_spec hxi hscalar p).1⟩

theorem taoSection7CanonicalJStart_boundary
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon) :
    taoSection7CanonicalJStart hxi hscalar p = 1 ∨
      ∃ h : 1 < taoSection7CanonicalJStart hxi hscalar p,
        ¬ taoSection7SourceBlackInDomain n xi epsilon (n / 2)
          ⟨⟨taoSection7CanonicalJStart hxi hscalar p - 1, by omega⟩,
            taoSection7CanonicalLStar hxi hscalar p⟩ := by
  exact taoSection7TerminalBlackRunStart_boundary _ _ _ _

theorem taoSection7CanonicalVertical_black
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon)
    (q : TaoSection7Point) (hqj : q.j = p.1.j)
    (hqlower : p.1.l ≤ q.l)
    (hqupper : q.l ≤ taoSection7CanonicalLStar hxi hscalar p) :
    taoSection7SourceBlackInDomain n xi epsilon (n / 2) q := by
  let u : ℕ := (q.l - p.1.l).toNat
  have huCast : (u : ℤ) = q.l - p.1.l := by
    exact Int.toNat_of_nonneg (sub_nonneg.mpr hqlower)
  have hqEq : q = p.1.upN u := by
    apply TaoSection7Point.ext'
    · exact hqj
    · simp [TaoSection7Point.upN, huCast]
  have huLt : u < taoSection7CanonicalFirstWhiteOffset hxi hscalar p := by
    have ht := (taoSection7CanonicalFirstWhiteOffset_spec hxi hscalar p).1
    unfold taoSection7CanonicalLStar at hqupper
    omega
  refine ⟨?_, ?_⟩
  · unfold taoSection7SourcePointInDomain
    rw [hqj]
    exact p.2.1
  · rw [hqEq]
    exact taoSection7CanonicalFirstWhiteOffset_prefix_black
      hxi hscalar p huLt

noncomputable def taoSection7CanonicalTopLeftWitness
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon) :
    TaoSection7TopLeftWitness
      (taoSection7SourceBlackInDomain n xi epsilon (n / 2)) p.1 := by
  let jStar := taoSection7CanonicalJStar hxi hscalar p
  let lStar := taoSection7CanonicalLStar hxi hscalar p
  refine
    { topLeft := ⟨jStar, lStar⟩
      topLeft_j_le := ?_
      source_l_le_topLeft_l := ?_
      vertical_black := ?_
      vertical_up_white := ?_
      horizontal_black := ?_
      left_boundary_white := ?_ }
  · exact_mod_cast (taoSection7CanonicalJStart_spec hxi hscalar p).2.1
  · have ht := (taoSection7CanonicalFirstWhiteOffset_spec hxi hscalar p).1
    dsimp [lStar, taoSection7CanonicalLStar]
    omega
  · intro q hqj hqlower hqupper
    exact taoSection7CanonicalVertical_black hxi hscalar p q hqj hqlower hqupper
  · intro hblack
    exact
      (taoSection7SourceWhitePoint_iff_not_geometryBlack n xi epsilon _).1
        (taoSection7CanonicalLStar_up_white hxi hscalar p)
        ((taoSection7SourceBlackPoint_iff_geometryBlack n xi epsilon _).1
          hblack.2)
  · intro q hleft hright hql
    have hsuffix := (taoSection7CanonicalJStart_spec hxi hscalar p).2.2
    have hb := hsuffix q.j (by exact_mod_cast hleft) hright
    have hqpoint :
        ({ j := q.j, l := taoSection7CanonicalLStar hxi hscalar p } :
          TaoSection7Point) = q := by
      apply TaoSection7Point.ext'
      · rfl
      · simpa [jStar, lStar] using hql.symm
    rwa [hqpoint] at hb
  · rcases taoSection7CanonicalJStart_boundary hxi hscalar p with hOne | hpred
    · exact Or.inl (by simpa [jStar, taoSection7CanonicalJStar] using hOne)
    · right
      rcases hpred with ⟨h, hwhite⟩
      refine ⟨by simpa [jStar, taoSection7CanonicalJStar] using h, ?_⟩
      simpa [jStar, lStar, taoSection7CanonicalJStar,
        TaoSection7Point.left] using hwhite

noncomputable def taoSection7CanonicalTriangleSize
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon) : ℝ :=
  Real.log
    (epsilon /
      |taoSection7SourceTheta n xi
        (taoSection7CanonicalTopLeftWitness hxi hscalar p).topLeft|)

noncomputable def taoSection7CanonicalTriangle
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon) : TaoSection7Triangle :=
  (taoSection7CanonicalTopLeftWitness hxi hscalar p).triangle
    (taoSection7CanonicalTriangleSize hxi hscalar p)

theorem taoSection7CanonicalTopLeft_abs_pos
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon) :
    0 < |taoSection7SourceTheta n xi
      (taoSection7CanonicalTopLeftWitness hxi hscalar p).topLeft| := by
  let w := taoSection7CanonicalTopLeftWitness hxi hscalar p
  have hdomain := (w.topLeft_black).1
  have hamp := one_third_le_three_pow_mul_abs_taoSection7ThetaResidue
    hxi w.topLeft.j hdomain w.topLeft.l
  change (1 : ℝ) / 3 ≤
    (3 : ℝ) ^ (n + 1 - 2 * (w.topLeft.j : ℕ)) *
      |taoSection7SourceTheta n xi w.topLeft| at hamp
  by_contra hnot
  have hzero : |taoSection7SourceTheta n xi w.topLeft| = 0 :=
    le_antisymm (not_lt.mp hnot) (abs_nonneg _)
  rw [hzero] at hamp
  norm_num at hamp

theorem taoSection7CanonicalTriangleSize_nonneg
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon) :
    0 ≤ taoSection7CanonicalTriangleSize hxi hscalar p := by
  let w := taoSection7CanonicalTopLeftWitness hxi hscalar p
  have hblack := (w.topLeft_black).2
  have habs := taoSection7CanonicalTopLeft_abs_pos hxi hscalar p
  unfold taoSection7CanonicalTriangleSize
  change |taoSection7SourceTheta n xi w.topLeft| ≤ epsilon at hblack
  exact Real.log_nonneg ((le_div_iff₀ habs).2 (by simpa using hblack))

theorem taoSection7CanonicalTopLeft_abs_eq
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon) :
    |taoSection7SourceTheta n xi
      (taoSection7CanonicalTopLeftWitness hxi hscalar p).topLeft| =
      epsilon * Real.exp
        (-taoSection7CanonicalTriangleSize hxi hscalar p) := by
  have habs := taoSection7CanonicalTopLeft_abs_pos hxi hscalar p
  have hepsilon := hscalar.epsilon_pos
  unfold taoSection7CanonicalTriangleSize
  rw [Real.exp_neg, Real.exp_log (div_pos hepsilon habs)]
  field_simp

theorem taoSection7CanonicalTriangle_rightEdge
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon) :
    TaoSection7TriangleRightEdgeInStrip
      (taoSection7TriangleRightBound n epsilon)
      (taoSection7CanonicalTriangle hxi hscalar p) := by
  let w := taoSection7CanonicalTopLeftWitness hxi hscalar p
  let A := |taoSection7SourceTheta n xi w.topLeft|
  let L := taoSection7TriangleLogScale epsilon
  let rho := taoSection7TriangleSeparation epsilon
  have hApos : 0 < A := taoSection7CanonicalTopLeft_abs_pos hxi hscalar p
  have hdomain := (w.topLeft_black).1
  have hraw := taoSection7SourceBlackPoint_raw_log_coordinate
    hxi hApos w.topLeft hdomain (by
      unfold taoSection7SourceBlackPoint taoSection7Black
      exact le_rfl)
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hlog9Eq : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have harg : (1 : ℝ) / (3 * A) = (1 / A) / 3 := by field_simp
  have hratio :
      Real.log (1 / (3 * A)) / Real.log 3 =
        2 * (Real.log (1 / A) / Real.log 9) - 1 := by
    rw [harg, Real.log_div (one_div_ne_zero hApos.ne') (by norm_num),
      hlog9Eq]
    field_simp [hlog3.ne']
  rw [hratio] at hraw
  have hcoord :
      ((w.topLeft.j : ℕ) : ℝ) + Real.log (1 / A) / Real.log 9 ≤
        (n : ℝ) / 2 + 1 := by
    linarith
  have hsizeEq :
      taoSection7CanonicalTriangleSize hxi hscalar p =
        Real.log (1 / A) - L := by
    unfold taoSection7CanonicalTriangleSize
    rw [Real.log_div hscalar.epsilon_pos.ne' hApos.ne',
      show Real.log (1 / A) = -Real.log A by
        rw [one_div, Real.log_inv],
      show L = -Real.log epsilon by
        simp [L, taoSection7TriangleLogScale, one_div, Real.log_inv]]
    ring
  have hmargin := hscalar.inset_margin
  change 1 + rho ≤ L / Real.log 9 at hmargin
  unfold TaoSection7TriangleRightEdgeInStrip
  change ((w.topLeft.j : ℕ) : ℝ) +
      taoSection7CanonicalTriangleSize hxi hscalar p / Real.log 9 ≤
    (n : ℝ) / 2 - rho
  rw [hsizeEq]
  have hdiv :
      (Real.log (1 / A) - L) / Real.log 9 =
        Real.log (1 / A) / Real.log 9 - L / Real.log 9 := by ring
  rw [hdiv]
  linarith

theorem taoSection7CanonicalTriangle_member_jReal_le_rightEdge
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon)
    {q : TaoSection7Point}
    (hq : (taoSection7CanonicalTriangle hxi hscalar p).Mem q) :
    q.jReal ≤
      (((taoSection7CanonicalTriangle hxi hscalar p).cornerJ : ℕ) : ℝ) +
        (taoSection7CanonicalTriangle hxi hscalar p).size / Real.log 9 := by
  let Δ := taoSection7CanonicalTriangle hxi hscalar p
  change Δ.Mem q at hq
  change q.jReal ≤ ((Δ.cornerJ : ℕ) : ℝ) + Δ.size / Real.log 9
  have hlog9 : 0 < Real.log (9 : ℝ) := Real.log_pos (by norm_num)
  have hdepth := TaoSection7Triangle.horizontalDepth_real_eq_sub_of_cornerJ_le
    (Δ := Δ) (jStar := q.j) (lStar := q.l)
    (show Δ.cornerJ ≤ q.j from hq.1)
  have hvertical := TaoSection7Triangle.verticalDepth_nonneg_of_mem hq
  have hverticalTerm :
      0 ≤ ((Δ.verticalDepth q : ℤ) : ℝ) * Real.log 2 :=
    mul_nonneg (by exact_mod_cast hvertical)
      (Real.log_pos (by norm_num)).le
  have hweight := hq.2.2
  have hhorizontal :
      (q.jReal - ((Δ.cornerJ : ℕ) : ℝ)) * Real.log 9 ≤ Δ.size := by
    rw [hdepth] at hweight
    dsimp [TaoSection7Point.jReal]
    linarith
  have hdiv :
      q.jReal - ((Δ.cornerJ : ℕ) : ℝ) ≤ Δ.size / Real.log 9 :=
    (le_div_iff₀ hlog9).2 (by simpa [mul_comm] using hhorizontal)
  exact by linarith

theorem taoSection7CanonicalTriangle_blackOn
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon) :
    (taoSection7CanonicalTriangle hxi hscalar p).BlackOn
      (taoSection7SourceBlackInDomain n xi epsilon (n / 2)) := by
  let w := taoSection7CanonicalTopLeftWitness hxi hscalar p
  let Δ := taoSection7CanonicalTriangle hxi hscalar p
  intro q hq
  have hj : (w.topLeft.j : ℕ) ≤ (q.j : ℕ) := by
    exact_mod_cast hq.1
  have hl : q.l ≤ w.topLeft.l := hq.2.1
  have hweight :
      taoSection7SoutheastWeight w.topLeft q ≤
        taoSection7CanonicalTriangleSize hxi hscalar p := by
    have hm := hq.2.2
    change
      ((((q.j : ℕ) - (w.topLeft.j : ℕ) : ℕ) : ℝ) * Real.log 9 +
          (((w.topLeft.l - q.l : ℤ) : ℝ)) * Real.log 2 ≤
        taoSection7CanonicalTriangleSize hxi hscalar p) at hm
    unfold taoSection7SoutheastWeight taoSection7SoutheastH
      taoSection7SoutheastV
    have hv := Int.toNat_of_nonneg (sub_nonneg.mpr hl)
    have hvReal :
        (((w.topLeft.l - q.l).toNat : ℕ) : ℝ) =
          ((w.topLeft.l - q.l : ℤ) : ℝ) := by
      exact_mod_cast hv
    rw [hvReal]
    exact hm
  have htheta : |taoSection7SourceTheta n xi q| ≤ epsilon := by
    calc
      |taoSection7SourceTheta n xi q| ≤
          Real.exp (taoSection7SoutheastWeight w.topLeft q) *
            |taoSection7SourceTheta n xi w.topLeft| :=
        abs_taoSection7SourceTheta_southeast_le n xi w.topLeft q hj hl
      _ ≤ Real.exp (taoSection7CanonicalTriangleSize hxi hscalar p) *
          |taoSection7SourceTheta n xi w.topLeft| := by
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hweight)
          (abs_nonneg _)
      _ = epsilon := by
        rw [taoSection7CanonicalTopLeft_abs_eq hxi hscalar p]
        calc
          Real.exp (taoSection7CanonicalTriangleSize hxi hscalar p) *
              (epsilon * Real.exp
                (-taoSection7CanonicalTriangleSize hxi hscalar p)) =
              epsilon *
                (Real.exp (taoSection7CanonicalTriangleSize hxi hscalar p) *
                  Real.exp
                    (-taoSection7CanonicalTriangleSize hxi hscalar p)) := by ring
          _ = epsilon := by rw [← Real.exp_add]; simp
  have hqEdge :=
    taoSection7CanonicalTriangle_member_jReal_le_rightEdge hxi hscalar p hq
  have hright := taoSection7CanonicalTriangle_rightEdge hxi hscalar p
  have hqRight : q.jReal ≤ taoSection7TriangleRightBound n epsilon :=
    hqEdge.trans hright
  have hqHalf : q.jReal ≤ (n : ℝ) / 2 :=
    hqRight.trans (taoSection7TriangleRightBound_le_half
      hscalar.epsilon_pos
      (hscalar.epsilon_le_one_hundredth.trans (by norm_num)))
  have htwoReal : (2 * (q.j : ℕ) : ℝ) ≤ (n : ℝ) := by
    dsimp [TaoSection7Point.jReal] at hqHalf
    nlinarith
  have htwoNat : 2 * (q.j : ℕ) ≤ n := by exact_mod_cast htwoReal
  exact ⟨by
    unfold taoSection7SourcePointInDomain
    omega, htheta⟩

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Fourier.Lemma74ClaimStarMetric
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Point

theorem abs_jReal_sub_le_of_distSq_le_sq
    (p q : TaoSection7Point) {rho : ℝ} (hrho : 0 ≤ rho)
    (hdist : p.distSq q ≤ rho ^ 2) :
    |p.jReal - q.jReal| ≤ rho := by
  apply abs_le_of_sq_le_sq
  · dsimp [distSq] at hdist
    nlinarith [sq_nonneg (p.lReal - q.lReal)]
  · exact hrho

theorem abs_lReal_sub_le_of_distSq_le_sq
    (p q : TaoSection7Point) {rho : ℝ} (hrho : 0 ≤ rho)
    (hdist : p.distSq q ≤ rho ^ 2) :
    |p.lReal - q.lReal| ≤ rho := by
  apply abs_le_of_sq_le_sq
  · dsimp [distSq] at hdist
    nlinarith [sq_nonneg (p.jReal - q.jReal)]
  · exact hrho

end TaoSection7Point

theorem taoSection7SoutheastWeight_eq_coordinates
    (a q : TaoSection7Point)
    (hj : (a.j : ℕ) ≤ (q.j : ℕ)) (hl : q.l ≤ a.l) :
    taoSection7SoutheastWeight a q =
      (q.jReal - a.jReal) * Real.log 9 +
        (a.lReal - q.lReal) * Real.log 2 := by
  have hH :
      ((taoSection7SoutheastH a q : ℕ) : ℝ) =
        ((q.j : ℕ) : ℝ) - ((a.j : ℕ) : ℝ) := by
    simp [taoSection7SoutheastH, Nat.cast_sub hj]
  have hVInt := taoSection7SoutheastV_intCast a q hl
  have hV :
      ((taoSection7SoutheastV a q : ℕ) : ℝ) =
        ((a.l : ℤ) : ℝ) - ((q.l : ℤ) : ℝ) := by
    exact_mod_cast hVInt
  rw [taoSection7SoutheastWeight, hH, hV]
  rfl

theorem taoSection7Triangle_mem_iff_southeastWeight_le
    (Delta : TaoSection7Triangle) (q : TaoSection7Point)
    (hj : Delta.cornerJ ≤ q.j) (hl : q.l ≤ Delta.cornerL) :
    Delta.Mem q ↔
      taoSection7SoutheastWeight Delta.topLeft q ≤ Delta.size := by
  have hjNat : (Delta.cornerJ : ℕ) ≤ (q.j : ℕ) := by
    exact_mod_cast hj
  simp only [TaoSection7Triangle.Mem]
  constructor
  · intro h
    have hweight := h.2.2
    rw [taoSection7SoutheastWeight_eq_coordinates Delta.topLeft q hjNat hl]
    simpa [TaoSection7Point.jReal, TaoSection7Point.lReal,
      TaoSection7Triangle.topLeft, TaoSection7Triangle.horizontalDepth,
      TaoSection7Triangle.verticalDepth, Nat.cast_sub hjNat] using hweight
  · intro hweight
    refine ⟨hj, hl, ?_⟩
    rw [taoSection7SoutheastWeight_eq_coordinates Delta.topLeft q hjNat hl]
      at hweight
    simpa [TaoSection7Point.jReal, TaoSection7Point.lReal,
      TaoSection7Triangle.topLeft, TaoSection7Triangle.horizontalDepth,
      TaoSection7Triangle.verticalDepth, Nat.cast_sub hjNat] using hweight

theorem taoSection7ClaimStar_case1_weight_bounds
    (Delta : TaoSection7Triangle) (q : TaoSection7Point) {rho : ℝ}
    (hrho : 0 ≤ rho) (hqOut : ¬ Delta.Mem q) (hqNear : Delta.Near rho q)
    (hj : Delta.cornerJ ≤ q.j) (hl : q.l ≤ Delta.cornerL) :
    Delta.size < taoSection7SoutheastWeight Delta.topLeft q ∧
      taoSection7SoutheastWeight Delta.topLeft q ≤
        Delta.size + (Real.log 9 + Real.log 2) * rho := by
  have hstrict :
      Delta.size < taoSection7SoutheastWeight Delta.topLeft q := by
    exact lt_of_not_ge (fun hle => hqOut
      ((taoSection7Triangle_mem_iff_southeastWeight_le Delta q hj hl).2 hle))
  rcases hqNear with ⟨r, hrMem, hdist⟩
  have hrj : Delta.cornerJ ≤ r.j := hrMem.1
  have hrl : r.l ≤ Delta.cornerL := hrMem.2.1
  have hrWeight :
      taoSection7SoutheastWeight Delta.topLeft r ≤ Delta.size :=
    (taoSection7Triangle_mem_iff_southeastWeight_le Delta r hrj hrl).1 hrMem
  have hjCoord := TaoSection7Point.abs_jReal_sub_le_of_distSq_le_sq
    q r hrho hdist
  have hlCoord := TaoSection7Point.abs_lReal_sub_le_of_distSq_le_sq
    q r hrho hdist
  have hjDiff : q.jReal - r.jReal ≤ rho :=
    (le_abs_self _).trans hjCoord
  have hlDiff : r.lReal - q.lReal ≤ rho := by
    have hneg : -(q.lReal - r.lReal) ≤ rho :=
      (neg_le_abs _).trans hlCoord
    linarith
  have hlog9 : 0 ≤ Real.log (9 : ℝ) := (Real.log_pos (by norm_num)).le
  have hlog2 : 0 ≤ Real.log (2 : ℝ) := (Real.log_pos (by norm_num)).le
  have hjTerm :
      (q.jReal - r.jReal) * Real.log 9 ≤ rho * Real.log 9 :=
    mul_le_mul_of_nonneg_right hjDiff hlog9
  have hlTerm :
      (r.lReal - q.lReal) * Real.log 2 ≤ rho * Real.log 2 :=
    mul_le_mul_of_nonneg_right hlDiff hlog2
  have hjNat : (Delta.topLeft.j : ℕ) ≤ (q.j : ℕ) := by
    exact_mod_cast hj
  have hrjNat : (Delta.topLeft.j : ℕ) ≤ (r.j : ℕ) := by
    exact_mod_cast hrj
  constructor
  · exact hstrict
  · rw [taoSection7SoutheastWeight_eq_coordinates Delta.topLeft q hjNat hl]
    calc
      (q.jReal - Delta.topLeft.jReal) * Real.log 9 +
          (Delta.topLeft.lReal - q.lReal) * Real.log 2 =
        ((r.jReal - Delta.topLeft.jReal) * Real.log 9 +
          (Delta.topLeft.lReal - r.lReal) * Real.log 2) +
            (q.jReal - r.jReal) * Real.log 9 +
              (r.lReal - q.lReal) * Real.log 2 := by ring
      _ ≤ taoSection7SoutheastWeight Delta.topLeft r +
          rho * Real.log 9 + rho * Real.log 2 := by
        rw [taoSection7SoutheastWeight_eq_coordinates Delta.topLeft r hrjNat hrl]
        linarith
      _ ≤ Delta.size + (Real.log 9 + Real.log 2) * rho := by
        nlinarith

theorem taoSection7CanonicalClaimStar_case1
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    (p : TaoSection7CanonicalBlackPoint n xi epsilon)
    (q : TaoSection7Point)
    (hqOut :
      ¬ (taoSection7CanonicalTriangle hxi hscalar p).Mem q)
    (hqNear :
      (taoSection7CanonicalTriangle hxi hscalar p).Near
        (taoSection7TriangleSeparation epsilon) q)
    (hj :
      (taoSection7CanonicalTriangle hxi hscalar p).cornerJ ≤ q.j)
    (hl : q.l ≤
      (taoSection7CanonicalTriangle hxi hscalar p).cornerL) :
    taoSection7SourceWhitePoint n xi epsilon q := by
  let w := taoSection7CanonicalTopLeftWitness hxi hscalar p
  let Delta := taoSection7CanonicalTriangle hxi hscalar p
  let rho := taoSection7TriangleSeparation epsilon
  let D := taoSection7SoutheastWeight w.topLeft q
  have hrho : 0 ≤ rho := hscalar.separation_one.trans' (by norm_num)
  have hbounds := taoSection7ClaimStar_case1_weight_bounds
    Delta q hrho hqOut hqNear hj hl
  have hDgt : Delta.size < D := by
    simpa [D, Delta, w, taoSection7CanonicalTriangle,
      TaoSection7TopLeftWitness.triangle,
      taoSection7CanonicalTopLeftWitness] using! hbounds.1
  have hDupper : D ≤ Delta.size + (Real.log 9 + Real.log 2) * rho := by
    simpa [D, Delta, w, taoSection7CanonicalTriangle,
      TaoSection7TopLeftWitness.triangle,
      taoSection7CanonicalTopLeftWitness] using! hbounds.2
  have htop := taoSection7CanonicalTopLeft_abs_eq hxi hscalar p
  have hpredEq :
      Real.exp D * |taoSection7SourceTheta n xi w.topLeft| =
        epsilon * Real.exp (-Delta.size + D) := by
    rw [htop]
    change Real.exp D * (epsilon * Real.exp (-Delta.size)) =
      epsilon * Real.exp (-Delta.size + D)
    calc
      Real.exp D * (epsilon * Real.exp (-Delta.size)) =
          epsilon * (Real.exp (-Delta.size) * Real.exp D) := by ring
      _ = epsilon * Real.exp (-Delta.size + D) := by rw [Real.exp_add]
  have hpredLower :
      epsilon < Real.exp D * |taoSection7SourceTheta n xi w.topLeft| := by
    rw [hpredEq]
    have hexp : 1 < Real.exp (-Delta.size + D) :=
      (Real.one_lt_exp_iff).2 (by linarith)
    nlinarith [hscalar.epsilon_pos]
  have hpredUpper :
      Real.exp D * |taoSection7SourceTheta n xi w.topLeft| ≤
        epsilon * Real.exp ((Real.log 9 + Real.log 2) * rho) := by
    rw [hpredEq]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) hscalar.epsilon_pos.le
  have hguard :
      Real.exp D * |taoSection7SourceTheta n xi w.topLeft| < (1 / 2 : ℝ) :=
    (hpredUpper.trans hscalar.combined_weak).trans_lt (by norm_num)
  have hjNat : (w.topLeft.j : ℕ) ≤ (q.j : ℕ) := by
    exact_mod_cast hj
  have hexact := abs_taoSection7SourceTheta_southeast_eq_of_lt_half
    n xi w.topLeft q hjNat hl hguard
  unfold taoSection7SourceWhitePoint taoSection7White
  change epsilon < |taoSection7SourceTheta n xi q|
  rw [hexact]
  exact hpredLower

end

end Tao

end Erdos1135
end
