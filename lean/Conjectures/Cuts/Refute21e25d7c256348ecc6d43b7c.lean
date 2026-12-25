import Main
import Conjectures.Goldbach.GrhProgressionError
import Mathlib
import Conjectures.Bsd.ClosureExportErUpperMegaA

/-!
The fixture is inhabited, even though its analytic assumption is substantial.
We separate the analytic input from the construction of the countermodel.

Source credits (Goldbach proofs, Apache-2.0, revision 733fdab8):
* The scale interpolation lemmas through 'larger' are adapted from
  Conjectures.Cuts.Refute5578a43c8b4a3342a9f2a6f9 (RunObstruction namespace).
* The estimate comparing psi and theta is adapted from
  Conjectures.Bsd.ClosureDotPort02.PntEffectiveCore.
-/
open Conjectures.Bsd.ErUpperMegaA
open Conjectures.Bsd.ErUpperMegaA.NSA
open Conjectures.Bsd.ErUpperMegaA.Growth
open Conjectures.Bsd.ErUpperMegaA.Square
open Filter

noncomputable section
namespace SqEngineAward

/-- Take an intermediate power between the base and a far larger bound. -/
def betweenPow (x y : ℝ) : ℝ :=
  if h : 1 < x then
    x ^ Nat.sqrt (Nat.find (show ∃ j : ℕ, y ≤ x^j from
      let ⟨j,hj⟩ := pow_unbounded_of_one_lt y h
      ⟨j,hj.le⟩) - 1)
  else 0

lemma between_spec {x y : ℝ} (hx : 2 ≤ x) (n : ℕ)
    (h : x^((n+1)*(n+1)) < y) :
    x^n < betweenPow x y ∧ betweenPow x y ^ n < y := by
  have hx' : 1 < x := by linarith
  have e : ∃ j : ℕ, y ≤ x^j := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt y hx'
    exact ⟨j,hj.le⟩
  let k := Nat.find e
  have hk : (n+1)*(n+1) < k := by
    by_contra! hh
    exact h.not_ge ((Nat.find_spec e).trans (pow_le_pow_right₀ hx'.le hh))
  have hn : n + 1 ≤ Nat.sqrt (k-1) := Nat.le_sqrt.mpr (by omega)
  unfold betweenPow
  rw [dite_eq_left hx']
  refine ⟨pow_lt_pow_right₀ hx' hn, ?_⟩
  rw [← pow_mul]
  apply lt_of_not_ge
  apply Nat.find_min e
  have h1 := (Nat.mul_le_mul_left (Nat.sqrt (k-1)) (Nat.le_of_succ_le hn)).trans
    (Nat.sqrt_le (k-1))
  change Nat.sqrt (k-1) * n < k
  omega

lemma mapPow (x : HReal) (n : ℕ) :
    hyVal (x ^ n) = Germ.map (fun u : ℝ => u ^ n) (hyVal x) :=
  hyVal_lift1 (fun u : ℝ => u ^ n) x

lemma between_spec_hyper {x y : HReal} (hx : 2 ≤ x) (n : ℕ)
    (h : x^((n+1)*(n+1)) < y) :
    x^n < hyLift2 betweenPow x y ∧ hyLift2 betweenPow x y ^ n < y := by
  change hyVal (std (2 : ℝ)) ≤ hyVal x at hx
  change hyVal (x^((n+1)*(n+1))) < hyVal y at h
  change hyVal (x^n) < hyVal (hyLift2 betweenPow x y) ∧
    hyVal (hyLift2 betweenPow x y ^ n) < hyVal y
  rw [hyVal_std] at hx
  rw [mapPow] at h
  rw [mapPow, mapPow, hyVal_lift2]
  generalize hyVal x = a, hyVal y = b at *
  induction a using Germ.inductionOn with
  | h f =>
    induction b using Germ.inductionOn with
    | h g =>
      simp only [Germ.map_coe,Germ.map₂_coe,Germ.coe_lt] at h ⊢
      have hh := Germ.coe_le.mp hx
      constructor
      · exact (hh.and h).mono fun i hi => (between_spec hi.1 n hi.2).1
      · exact (hh.and h).mono fun i hi => (between_spec hi.1 n hi.2).2

lemma growChain {x y z : HReal} (a : Grow y x 1) (b : Grow z y 1) : Grow z x 1 := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  simp only [abs_one,mul_one] at hi hj
  have hz : (2 : HReal) ≤ max 2 |z| := le_max_left _ _
  have ho : (1 : HReal) ≤ max 2 |z| := by linarith
  have hy : max 2 |y| ≤ max 2 |z| ^ (j+1) :=
    max_le (hz.trans (le_self_pow₀ ho (Nat.succ_ne_zero _)))
      (hj.trans (pow_le_pow_right₀ ho (Nat.le_succ _)))
  refine ⟨(j+1)*i,?_⟩
  rw [abs_one,mul_one,pow_mul]
  exact hi.trans (pow_le_pow_left₀ (by positivity) hy i)

lemma growAtV (G : Scale) : Grow G.cls.out G.v 1 := by
  refine ⟨1,?_⟩
  rw [pow_one,abs_one,mul_one]
  unfold Scale.v
  split
  · rw [abs_of_pos (by norm_num)]
    exact le_max_left _ _
  · rw [abs_of_pos (by positivity)]

lemma outAtV (G : Scale) : Grow G.v G.cls.out 1 := by
  unfold Scale.v
  split
  · next he =>
      rw [he]
      exact (Quotient.exact (Quotient.out_eq (Quotient.mk scaleSetoid 2))).1
  · refine ⟨1,?_⟩
    rw [pow_one,abs_one,mul_one,abs_of_pos (by positivity : 0 < max (2 : HReal) |G.cls.out|)]
    exact (le_max_right _ _).trans (le_max_right _ _)

/-- Every scale here has a strictly larger scale below the same horizon. -/
lemma larger (G : Scale) : ∃ L, Scale.lt G L := by
  let x := max (2 : HReal) |G.v|
  have hx : 2 ≤ x := le_max_left _ _
  have hh (n : ℕ) : x^n < |horizonH| := by
    by_contra! he
    exact G.bound (growChain (y := G.v) ⟨n, by simpa only [abs_one,mul_one] using he⟩
      (growAtV G))
  let z := hyLift2 betweenPow x |horizonH|
  have hm (n : ℕ) : x^n < z ∧ z^n < |horizonH| :=
    between_spec_hyper hx n (hh _)
  have hz : 2 ≤ z := hx.trans (by simpa using (hm 1).1.le)
  have hb : BelowHorizon z := by
    rintro ⟨n,hn⟩
    rw [abs_one,mul_one,abs_of_pos (by linarith : 0 < z),max_eq_right hz] at hn
    exact (hm n).2.not_ge hn
  let c := Quotient.mk scaleSetoid z
  have hc : Grow z c.out 1 ∧ Grow c.out z 1 := Quotient.exact (Quotient.out_eq c)
  let L : Scale := ⟨c, fun he => hb (growChain he hc.1)⟩
  refine ⟨L,?_⟩
  intro hl
  obtain ⟨n,hn⟩ := growChain hc.2 (growChain (outAtV L) hl)
  rw [abs_one,mul_one,abs_of_pos (by linarith : 0 < z)] at hn
  exact (hm n).1.not_ge hn

lemma scaleTwo (G : Scale) : 2 ≤ G.v := by
  unfold Scale.v
  split
  · exact le_rfl
  · exact le_max_left _ _

lemma belowV (G : Scale) : BelowHorizon G.v :=
  fun h => G.bound (growChain h (growAtV G))

lemma horizonLarge (b : ℝ) : (std b : HReal) < |horizonH| := by
  let G : Scale := ⟨Quotient.mk scaleSetoid 2, belowHorizon_two⟩
  obtain ⟨n,hn⟩ := (G.mod_std b).1
  refine (le_trans (le_abs_self _) hn).trans_lt ?_
  exact lt_of_not_ge fun h => belowV G ⟨n,h⟩

lemma logSmall : BelowHorizon (hlog |horizonH|) := by
  rintro ⟨n,hn⟩
  have he : ∀ᶠ x : ℝ in atTop, 2 ≤ Real.log x ∧ (Real.log x)^n < x := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2,
      eventually_gt_atTop (0:ℝ),
      (isLittleO_log_rpow_rpow_atTop (n : ℝ) (show (0:ℝ) < 1 by norm_num)).bound
        (show (0:ℝ) < 1/2 by norm_num)] with x hx hp hb
    simp only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs, abs_of_pos hp] at hb
    exact ⟨hx, (le_trans (le_abs_self _) hb).trans_lt (by linarith)⟩
  obtain ⟨b,hb⟩ := eventually_atTop.1 he
  have aux (x : HReal) (h : (std b : HReal) < x) :
      2 ≤ hlog x ∧ hlog x ^ n < x := by
    change hyVal (std b) < hyVal x at h
    change hyVal (std (2:ℝ)) ≤ hyVal (hlog x) ∧ hyVal (hlog x ^ n) < hyVal x
    rw [hyVal_std] at h
    rw [mapPow, hlog, hyVal_lift1, hyVal_std]
    generalize hyVal x = a at *
    induction a using Germ.inductionOn with
    | h f =>
      simp only [Germ.map_coe]
      have hf := Germ.coe_lt.mp h
      exact ⟨Germ.coe_le.mpr (hf.mono fun i hi => (hb _ hi.le).1),
        Germ.coe_lt.mpr (hf.mono fun i hi => (hb _ hi.le).2)⟩
  obtain ⟨ha,hlt⟩ := aux _ (horizonLarge b)
  rw [abs_one, mul_one, abs_of_nonneg (by linarith : 0 ≤ hlog |horizonH|),
    max_eq_right ha] at hn
  exact hlt.not_ge hn

lemma logBounds (R : Scale) :
    (std (Real.log 2) : HReal) ≤ hlog R.v ∧ hlog R.v ≤ hlog |horizonH| := by
  have h₁ : hyVal (std (2:ℝ)) ≤ hyVal R.v := scaleTwo R
  have h₂ : hyVal R.v ≤ hyVal |horizonH| := by
    have hh : R.v < |horizonH| := by
      by_contra! h
      apply belowV R
      exact ⟨1, by rw [pow_one,abs_one,mul_one]; exact h.trans ((le_abs_self _).trans (le_max_right ..))⟩
    exact hh.le
  change hyVal (std (Real.log 2)) ≤ hyVal (hlog R.v) ∧ hyVal (hlog R.v) ≤ hyVal (hlog |horizonH|)
  rw [hyVal_std] at h₁
  simp only [hlog, hyVal_lift1, hyVal_std]
  generalize hyVal R.v = a, hyVal |horizonH| = b at *
  induction a using Germ.inductionOn with
  | h f =>
    induction b using Germ.inductionOn with
    | h g =>
      simp only [Germ.map_coe, Germ.coe_le] at h₁ h₂ ⊢
      exact ⟨h₁.mono fun _ h => Real.log_le_log (by norm_num) h,
        (h₁.and h₂).mono fun _ h => Real.log_le_log (lt_of_lt_of_le (by norm_num) h.1) h.2⟩

lemma logScale : ∃ g : Scale, ∀ R : Scale, g.Mod (hlog R.v) := by
  let x := hlog |horizonH|
  let c := Quotient.mk scaleSetoid x
  have hc : Grow x c.out 1 ∧ Grow c.out x 1 := Quotient.exact (Quotient.out_eq c)
  let g : Scale := ⟨c, fun h => logSmall (growChain h hc.1)⟩
  refine ⟨g,fun R => ?_⟩
  have ha : (0:HReal) < std (Real.log 2) := by
    change hyVal (std (0:ℝ)) < hyVal (std (Real.log 2))
    exact Germ.coe_lt.mpr (Eventually.of_forall fun _ => Real.log_pos (by norm_num))
  obtain ⟨hl,hu⟩ := logBounds R
  have hp := ha.trans_le hl
  constructor
  · obtain ⟨n,hn⟩ := growChain hc.2 (outAtV g)
    exact ⟨n, by rw [abs_of_pos hp]; exact hu.trans ((le_abs_self _).trans hn)⟩
  · right
    rcases (g.mod_std (Real.log 2)).2 with h|⟨n,hn⟩
    · exact (ha.ne' h).elim
    · refine ⟨n,hn.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
      rwa [abs_of_pos hp,abs_of_pos ha]

private theorem w_eq_theta (x : ℝ) : PNT.W x = Chebyshev.theta (Real.exp x) := by
  classical
  let S := (Window.finite_logp_le x).toFinset
  have mem (p : Nat.Primes) : p ∈ S ↔ PNT.logp p ≤ x := Set.Finite.mem_toFinset _
  rw [PNT.W, tsum_eq_sum (s := S) (fun p h => ite_eq_right (mt (mem p).mpr h)),
    Chebyshev.theta_eq_sum_primesLE]
  have hl (p : Nat.Primes) : PNT.logp p ≤ x ↔ p.val ≤ Nat.floor (Real.exp x) := by
    change Real.log (p.val : ℝ) ≤ x ↔ p.val ≤ Nat.floor (Real.exp x)
    rw [Real.log_le_iff_le_exp (by exact_mod_cast p.property.pos),
      Nat.le_floor_iff (Real.exp_pos x).le]
  refine Finset.sum_bij (fun p _ => p.val) ?_ ?_ ?_ ?_
  · exact fun p hp => Nat.mem_primesLE.mpr ⟨(hl p).mp ((mem p).mp hp), p.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro p hp
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp
    exact ⟨⟨p,hpr⟩,(mem _).mpr ((hl ⟨p,hpr⟩).mpr hle),rfl⟩
  · intro p hp
    exact ite_eq_left ((mem p).mp hp)

def ProgressionBound : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2

private theorem psi_est (hg : ProgressionBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      |Chebyshev.psi (X : ℝ) - (X : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * Real.log (2 * (X : ℝ)) ^ 2 := by
  obtain ⟨C,hC,h⟩ := hg
  refine ⟨C,hC,fun X hX => ?_⟩
  have hsum : Finset.sum (Finset.range (X+1)) (fun k => ArithmeticFunction.vonMangoldt k) =
      Chebyshev.psi (X : ℝ) := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.range_succ_eq_Icc_zero]
  have h₁ := h 1 1 X (by decide) (by decide) hX
  simpa [Nat.mod_one, Nat.totient_one, hsum] using h₁

theorem effective (hg : ProgressionBound) : PNT.Effective := by
  unfold PNT.Effective
  obtain ⟨C,hC,hpsi⟩ := psi_est hg
  refine ⟨C+3,by linarith,fun x hx => ?_⟩
  rw [w_eq_theta, Chebyshev.theta_eq_theta_coe_floor]
  let X : ℕ := Nat.floor (Real.exp x)
  change |Chebyshev.theta (X : ℝ) - Real.exp x| ≤ (C+3)*Real.exp (x/2)*(1+x)^2
  have hXle : (X : ℝ) ≤ Real.exp x := Nat.floor_le (Real.exp_pos x).le
  have hXlt : Real.exp x < (X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hE : (1 : ℝ) ≤ Real.exp (x/2) := calc
    1 = Real.exp 0 := Real.exp_zero.symm
    _ ≤ Real.exp (x/2) := Real.exp_le_exp.mpr (by linarith)
  have hP : (1 : ℝ) ≤ (1+x)^2 := by nlinarith [sq_nonneg x]
  have hUnit : (1 : ℝ) ≤ Real.exp (x/2)*(1+x)^2 :=
    one_le_mul_of_one_le_of_one_le hE hP
  by_cases hX : 2 ≤ X
  · have hXone : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    have hXpos : (0 : ℝ) < X := by linarith
    have hsq : (Real.exp (x/2))^2 = Real.exp x := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hsqrt : Real.sqrt (Real.exp x) = Real.exp (x/2) := by
      rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
    have hsqrtX : Real.sqrt (X : ℝ) ≤ Real.exp (x/2) := by
      rw [← hsqrt]
      exact Real.sqrt_le_sqrt hXle
    have hlogX : Real.log (X : ℝ) ≤ x := (Real.log_le_iff_le_exp hXpos).mpr hXle
    have hlogXnn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hXone
    have hlogXpoly : Real.log (X : ℝ) ≤ (1+x)^2 := hlogX.trans (by nlinarith [sq_nonneg x])
    have hlog : Real.log (2*(X : ℝ)) ≤ 1+x := by
      rw [Real.log_mul (by norm_num) hXpos.ne']
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hlognn : 0 ≤ Real.log (2*(X : ℝ)) := Real.log_nonneg (by linarith)
    have hlog2 : Real.log (2*(X : ℝ))^2 ≤ (1+x)^2 := pow_le_pow_left₀ hlognn hlog 2
    have ha : |Chebyshev.psi (X : ℝ) - (X : ℝ)| ≤ C*Real.exp (x/2)*(1+x)^2 :=
      (hpsi X hX).trans (mul_le_mul (mul_le_mul_of_nonneg_left hsqrtX hC.le) hlog2 (by positivity) (by positivity))
    have hb : |Chebyshev.theta (X : ℝ) - Chebyshev.psi (X : ℝ)| ≤ 2*Real.exp (x/2)*(1+x)^2 := by
      rw [abs_sub_comm]
      exact (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hXone).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hsqrtX (by norm_num)) hlogXpoly hlogXnn (by positivity))
    have hc : |(X : ℝ)-Real.exp x| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hXle)]
      linarith
    calc
      _ = |(Chebyshev.theta (X : ℝ)-Chebyshev.psi (X : ℝ)) +
        (Chebyshev.psi (X : ℝ)-(X : ℝ)) + ((X : ℝ)-Real.exp x)| := by congr 1; ring
      _ ≤ |Chebyshev.theta (X : ℝ)-Chebyshev.psi (X : ℝ)| +
        |Chebyshev.psi (X : ℝ)-(X : ℝ)| + |(X : ℝ)-Real.exp x| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 2*Real.exp (x/2)*(1+x)^2 + C*Real.exp (x/2)*(1+x)^2 +
        Real.exp (x/2)*(1+x)^2 := add_le_add (add_le_add hb ha) (hc.trans hUnit)
      _ = _ := by ring
  · have hX₂ : (X : ℝ) < 2 := by exact_mod_cast (show X < 2 by omega)
    have hX₂' : (X : ℝ)+1 ≤ 2 := by exact_mod_cast (show X+1 ≤ 2 by omega)
    rw [Chebyshev.theta_eq_zero_of_lt_two hX₂, zero_sub, abs_neg, abs_of_pos (Real.exp_pos x)]
    calc
      Real.exp x ≤ 2 := hXlt.le.trans hX₂'
      _ ≤ C+3 := by linarith
      _ = (C+3)*1 := by ring
      _ ≤ (C+3)*(Real.exp (x/2)*(1+x)^2) := mul_le_mul_of_nonneg_left hUnit (by linarith)
      _ = _ := by ring


def sig (G : Scale) : HX.Sig G := ⟨fixed Unit, 1, one_pos⟩

def point (G : Scale) : HX.SpaceObj G (sig G) where
  Carrier := fixed Unit
  dim := 1
  dim_nonneg := zero_le_one
  volumeUnit := 1
  mass := 1
  Sub := Unit
  Flag := Unit
  Aut := Unit
  cut _ _ := ()
  subDim _ := 0
  subLe _ _ := True
  subInf _ _ := ()
  subTop := ()
  subBot := ()
  subDelta _ _ := 0
  subLeak _ _ := 0
  box _ _ := True
  nd _ _ := 0
  npair _ _ := 0
  ntail _ _ _ := 0
  ntr _ := 0
  nudged _ _ _ := True
  fits _ _ := True
  scaleFlag _ x := x
  addFlag x _ := x
  segFlag x _ _ := x
  moveAut _ x := x
  zeroFlag := ()
  unitPt _ := (0,0)

def curveAt (G : Scale) : Curve G (sig G) (sig G) where
  RoofH := G
  RoofH_pos := lt_of_lt_of_le (by norm_num) (scaleTwo G)
  pays := fixed Unit
  Bundle _ _ := Unit
  bundleHeight _ _ := 0
  bundlePair _ := ()
  bundleD _ _ := 0
  bundleSpec _ _ _ _ _ := True
  bundleRefund _ _ _ _ _ := 0
  graded := True
  compact := True

def twoP : HPrime := ⟨2, by norm_num, std (2:ℕ)⟩
def threeP : HPrime := ⟨3, by norm_num, std (3:ℕ)⟩
def fiveP : HPrime := ⟨5, by norm_num, std (5:ℕ)⟩
def sevenP : HPrime := ⟨7, by norm_num, std (7:ℕ)⟩

def station (u : Scale) : Station where
  G := u
  u := u
  d := u
  r := u
  κ := sig u
  κH := sig u
  X _ := point u
  Vsec _ := point u
  Hobj _ := point u
  curve := curveAt u
  n := u.v
  q := sevenP
  dg := u.v
  primes := fixed Nat.Primes
  Has _ := True
  Ram _ := False
  diff _ := 0
  price _ := 0
  scalar _ := 0
  fare _ _ := 0
  ht _ := 0
  rad _ := ⟨fun _ => 0,fun _ _ _ => 0,fun _ _ _ => 0⟩
  slotBundle _ _ _ := ()
  secBundle _ := ()
  ver _ _ := ⟨id⟩
  ev _ _ := ⟨id⟩
  vx _ _ _ := ⟨id⟩
  res _ _ := ⟨id⟩
  Stable _ _ _ := True
  ScalarStable _ _ _ := True
  Live _ := True
  Pairing _ _ _ _ := True
  Budget _ _ _ _ _ := True
  moveAut _ x := x
  tax _ := 0
  solvent := True
  pocket := True
  warm := True
  gridAction := True

def slot : Slot := ⟨1,2,2,one_pos,by norm_num,by norm_num⟩

lemma existsSetup (hp : PNT.Effective) : ∃ u : Scale, Nonempty (SQ.Setup (station u)) := by
  obtain ⟨g,hg⟩ := logScale
  obtain ⟨f,hf⟩ := larger g
  obtain ⟨w,hw⟩ := larger f
  obtain ⟨t,ht⟩ := larger w
  obtain ⟨j,hj⟩ := larger t
  obtain ⟨r,hr⟩ := larger j
  obtain ⟨o,ho⟩ := larger r
  obtain ⟨u,hu⟩ := larger o
  let fixture : SQ.Fixture (station u) := {
    p₀ := twoP
    p₁ := threeP
    p₂ := fiveP
    has₀ := trivial
    has₁ := trivial
    has₂ := trivial
    ne₀ := fun h => by have hh := congrArg HPrime.num h; change (2:HReal) = 7 at hh; norm_num at hh
    ne₁ := fun h => by have hh := congrArg HPrime.num h; change (3:HReal) = 7 at hh; norm_num at hh
    ne₂ := fun h => by have hh := congrArg HPrime.num h; change (5:HReal) = 7 at hh; norm_num at hh
    ne₀₁ := fun h => by have hh := congrArg HPrime.num h; change (2:HReal) = 3 at hh; norm_num at hh
    ne₀₂ := fun h => by have hh := congrArg HPrime.num h; change (2:HReal) = 5 at hh; norm_num at hh
    ne₁₂ := fun h => by have hh := congrArg HPrime.num h; change (3:HReal) = 5 at hh; norm_num at hh
    num₀ := ⟨3, by change |(2:HReal)| ≤ max 2 |(2:HReal)| ^ 3 * |1|; norm_num⟩
    num₁ := ⟨3, by change |(3:HReal)| ≤ max 2 |(2:HReal)| ^ 3 * |1|; norm_num⟩
    num₂ := ⟨3, by change |(5:HReal)| ≤ max 2 |(2:HReal)| ^ 3 * |1|; norm_num⟩
    small := ⟨3, by change |(7:HReal)| ≤ max 2 |(2:HReal)| ^ 3 * |1|; norm_num⟩
    ram := fun _ h => False.elim h
    diff := fun _ _ => ⟨0, by change |(0:HReal)| ≤ max 2 |(2:HReal)| ^ 0 * |1|; norm_num⟩
    effective := hp }
  exact ⟨u, ⟨{
    toFixture := fixture
    g := g
    f := f
    W := w
    T := t
    J := j
    R := r
    Ω := o
    gaps := ⟨hf,hw,ht,hj,hr,ho,hu⟩
    logR := hg r
    logn := hg u
    logdg := hg u
    cover := fun _ _ _ => trivial
    B := slot
    base := ⟨fun _ => 0, True⟩
    coat := ⟨fun _ => 0, True⟩
    corrC := 0
    len := 1
    len_pos := one_pos
    body := fun _ _ => ()
    globalSec := ()
    source := fun _ => id
    loss := fun _ _ => 0
    debt := fun _ => 0
    enter := fun _ => ⟨fun _ => 0,True⟩
    enterY := fun _ _ => ()
    loose := fun _ => id
    skin := fun _ => ()
    read := fun _ => id
    scan := fun _ => id
    cost := fun _ _ => 0
    energy := fun _ _ => 0
    spin := fun _ _ => ⟨id⟩
    command := fun _ _ => ⟨id⟩
    Regular := fun _ _ => True
    Clean := fun _ _ => True
    Fixed := fun _ => True
    Paid := fun _ _ => True
    Depicts := fun _ _ _ => True
    Carrier := fun _ => True
  }⟩⟩

/- A one-point board makes every play valid and every nudge possible. Its unit score exceeds the zero allowance for every candidate award. -/
lemma notSmall (g : HReal) : ¬ AlmostLE g 1 0 := by
  unfold AlmostLE Much
  rw [sub_zero, max_eq_left zero_le_one]
  exact fun h => h ⟨0, by simp⟩

def board (u : Scale) : SQ.Eng.Board (station u) Unit where
  s _ := slot
  d _ := 1
  Flags := Unit
  flagAt _ _ := ()
  Valid _ _ _ _ _ _ _ _ _ _ := True
  Routes _ _ := Unit
  Ideal _ _ _ := True
  Echo _ _ _ _ _ _ _ _ := True
  score _ _ _ _ _ _ _ := 1
  blemish _ _ _ := 0
  h := id
  v := id
  j _ := id
  reward _ _ _ := 0

theorem noAward (hp : PNT.Effective) : ¬ Targets.SqEngineAward := by
  intro h
  obtain ⟨u,⟨k⟩⟩ := existsSetup hp
  obtain ⟨R,ha⟩ := h.award (k := k) (Q := board u) (m := u) (ε := 1)
    (lam := 1) (b := 1) (τ := 0) (a := slot) (X := ()) (Y := ())
    (x := ()) (y := ()) trivial
  have ht := ha.single () () trivial
  change AlmostLE 2 1 (0 + 1000 * 0) at ht
  rw [mul_zero, add_zero] at ht
  exact notSmall _ ht

end SqEngineAward
end

theorem Conjectures.Cuts.Refute21e25d7c256348ecc6d43b7c : ¬ (Conjectures.Bsd.ErUpperMegaA.Targets.SqEngineAward) := by
  exact SqEngineAward.noAward (SqEngineAward.effective
    (Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re))
