import Mathlib

namespace Conjectures.MathEncyclopedia.ExactRank30

open WeierstrassCurve WeierstrassCurve.Affine

def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, b, e, m, acc =>
    if e = 0 then acc
    else powModAux fuel (b * b % m) (e / 2) m (if e % 2 = 1 then acc * b % m else acc)

def powMod (a e m : ℕ) : ℕ := powModAux e a e m 1

theorem powModAux_modEq (m : ℕ) : ∀ fuel b e acc : ℕ, e < 2 ^ fuel →
    powModAux fuel b e m acc ≡ acc * b ^ e [MOD m] := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc h
    have he : e = 0 := by simpa using h
    subst he
    simp [powModAux, Nat.ModEq]
  | succ n ih =>
    intro b e acc h
    simp only [powModAux]
    split_ifs with h0 h1
    · subst h0
      simp [Nat.ModEq]
    · have hlt : e / 2 < 2 ^ n := by
        rw [pow_succ] at h
        omega
      refine (ih _ _ _ hlt).trans ?_
      have hpow : b ^ e = (b * b) ^ (e / 2) * b := by
        rw [← pow_two, ← pow_mul, ← pow_succ]
        congr 1
        omega
      rw [hpow, ← mul_assoc, mul_right_comm]
      exact (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)
    · have hlt : e / 2 < 2 ^ n := by
        rw [pow_succ] at h
        omega
      refine (ih _ _ _ hlt).trans ?_
      have hpow : b ^ e = (b * b) ^ (e / 2) := by
        rw [← pow_two, ← pow_mul]
        congr 1
        omega
      rw [hpow]
      exact (Nat.ModEq.refl _).mul ((Nat.mod_modEq _ _).pow _)

theorem powMod_modEq (a e m : ℕ) : powMod a e m ≡ a ^ e [MOD m] := by
  have h := powModAux_modEq m e a e 1 Nat.lt_two_pow_self
  rw [one_mul] at h
  exact h

theorem prime_of_cert (p a : ℕ) (fs : List (ℕ × ℕ)) (hp : 1 < p)
    (hprod : (fs.map fun f => f.1 ^ f.2).prod = p - 1)
    (hprime : ∀ f ∈ fs, Nat.Prime f.1)
    (h1 : powMod a (p - 1) p % p = 1)
    (hq : ∀ f ∈ fs, powMod a ((p - 1) / f.1) p % p ≠ 1) : Nat.Prime p := by
  have key : ∀ e : ℕ, ((a : ZMod p) ^ e = 1) ↔ powMod a e p % p = 1 := by
    intro e
    have h0 : ((a : ZMod p) ^ e = 1) ↔ ((a ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [Nat.cast_pow, Nat.cast_one]
    have h := powMod_modEq a e p
    unfold Nat.ModEq at h
    rw [h0, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp, h]
  refine lucas_primality p (a : ZMod p) ((key _).mpr h1) ?_
  intro q hqp hqd
  rw [← hprod] at hqd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hqp.prime).mp hqd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
  have hqf : q = f.1 := (Nat.prime_dvd_prime_iff_eq hqp (hprime f hf)).mp (hqp.dvd_of_dvd_pow hqx)
  subst hqf
  exact fun h => hq f hf ((key _).mp h)

def subMod (N a b : ℕ) : ℕ := (a % N + (N - b % N)) % N

def discMod (N a b : ℕ) : ℕ :=
  (4 * (((a * a) % N) * a % N) + 27 * ((b * b) % N)) % N

def jDbl (N a : ℕ) (P : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let X := P.1
  let Y := P.2.1
  let Z := P.2.2
  let Y2 := (Y * Y) % N
  let S := (4 * X * Y2) % N
  let Z2 := (Z * Z) % N
  let Z4 := (Z2 * Z2) % N
  let M := (3 * ((X * X) % N) + a * Z4) % N
  let X3 := subMod N ((M * M) % N) ((2 * S) % N)
  let Y3 := subMod N ((M * subMod N S X3) % N) ((8 * ((Y2 * Y2) % N)) % N)
  let Z3 := (2 * Y * Z) % N
  (X3, Y3, Z3)

def jAddMixed (N : ℕ) (P : ℕ × ℕ × ℕ) (qx qy : ℕ) : ℕ × ℕ × ℕ :=
  let X := P.1
  let Y := P.2.1
  let Z := P.2.2
  let Z2 := (Z * Z) % N
  let U2 := (qx * Z2) % N
  let S2 := (qy * ((Z2 * Z) % N)) % N
  let H := subMod N U2 X
  let R := subMod N S2 Y
  let H2 := (H * H) % N
  let H3 := (H * H2) % N
  let U1H2 := (X * H2) % N
  let X3 := subMod N (subMod N ((R * R) % N) H3) ((2 * U1H2) % N)
  let Y3 := subMod N ((R * subMod N U1H2 X3) % N) ((Y * H3) % N)
  let Z3 := (Z * H) % N
  (X3, Y3, Z3)

def jMulAux (N a qx qy : ℕ) : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _ => (qx % N, qy % N, 1 % N)
  | fuel + 1, k =>
    if k ≤ 1 then (qx % N, qy % N, 1 % N)
    else
      let P := jMulAux N a qx qy fuel (k / 2)
      let P2 := jDbl N a P
      if k % 2 = 1 then jAddMixed N P2 qx qy else P2

def jMul (N a qx qy k : ℕ) : ℕ × ℕ × ℕ := jMulAux N a qx qy k k

def ecppCheck (N q a b qx qy : ℕ) : Bool :=
  let T := jMul N a qx qy (q - 1)
  let Z2 := (T.2.2 * T.2.2) % N
  let Z3 := (Z2 * T.2.2) % N
  decide (1 < N) &&
  decide (4 * N < (q - 1) ^ 2) &&
  decide (Nat.gcd 6 N = 1) &&
  decide (Nat.gcd (discMod N a b) N = 1) &&
  decide ((qy * qy) % N = ((((qx * qx) % N) * qx) % N + (a * qx) % N + b) % N) &&
  decide (Nat.gcd T.2.2 N = 1) &&
  decide (T.1 % N = (qx * Z2) % N) &&
  decide ((T.2.1 + qy * Z3) % N = 0)

private lemma cast_mod_of_dvd {N p : ℕ} (hp : p ∣ N) (x : ℕ) :
    ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  have hN : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hp
  have hdiv : N * (x / N) + x % N = x := Nat.div_add_mod x N
  have hc := congrArg (fun n : ℕ => (n : ZMod p)) hdiv
  simp only [Nat.cast_add, Nat.cast_mul, hN, zero_mul, zero_add] at hc
  exact hc

private lemma cast_subMod {N p : ℕ} (hN : 0 < N) (hp : p ∣ N) (a b : ℕ) :
    ((subMod N a b : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  unfold subMod
  rw [cast_mod_of_dvd hp, Nat.cast_add, Nat.cast_sub (le_of_lt (Nat.mod_lt b hN)),
    cast_mod_of_dvd hp, cast_mod_of_dvd hp, (ZMod.natCast_eq_zero_iff N p).mpr hp]
  ring

private lemma cast_ne_zero_of_gcd_eq_one {N p x : ℕ} [hp : Fact p.Prime]
    (hpdvd : p ∣ N) (hg : Nat.gcd x N = 1) : (x : ZMod p) ≠ 0 := by
  intro h0
  have hpx : p ∣ x := (ZMod.natCast_eq_zero_iff x p).mp h0
  have hp1 : p ∣ 1 := hg ▸ Nat.dvd_gcd hpx hpdvd
  exact hp.out.not_dvd_one hp1

private def shortW (p a b : ℕ) : WeierstrassCurve.Affine (ZMod p) where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := (a : ZMod p)
  a₆ := (b : ZMod p)

private lemma shortW_Δ (p a b : ℕ) :
    (shortW p a b).Δ = -16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, shortW]
  ring

private def JRep {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve.Affine (ZMod p))
    (T : ℕ × ℕ × ℕ) (P : W.Point) : Prop :=
  (T.2.2 : ZMod p) ≠ 0 ∧
    ∃ h : W.Nonsingular ((T.1 : ZMod p) / (T.2.2 : ZMod p) ^ 2)
                        ((T.2.1 : ZMod p) / (T.2.2 : ZMod p) ^ 3),
      P = .some _ _ h

private lemma cast_jDbl_X {N p a : ℕ} (hN : 0 < N) (hp : p ∣ N) (T : ℕ × ℕ × ℕ) :
    ((jDbl N a T).1 : ZMod p) =
      (3 * (T.1 : ZMod p) ^ 2 + (a : ZMod p) * (T.2.2 : ZMod p) ^ 4) ^ 2 -
        2 * (4 * (T.1 : ZMod p) * (T.2.1 : ZMod p) ^ 2) := by
  simp only [jDbl, cast_mod_of_dvd hp, cast_subMod hN hp, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  ring

private lemma cast_jDbl_Y {N p a : ℕ} (hN : 0 < N) (hp : p ∣ N) (T : ℕ × ℕ × ℕ) :
    ((jDbl N a T).2.1 : ZMod p) =
      (3 * (T.1 : ZMod p) ^ 2 + (a : ZMod p) * (T.2.2 : ZMod p) ^ 4) *
        (4 * (T.1 : ZMod p) * (T.2.1 : ZMod p) ^ 2 - ((jDbl N a T).1 : ZMod p)) -
        8 * (T.2.1 : ZMod p) ^ 4 := by
  rw [cast_jDbl_X hN hp]
  simp only [jDbl, cast_mod_of_dvd hp, cast_subMod hN hp, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  ring

private lemma cast_jDbl_Z {N p a : ℕ} (hp : p ∣ N) (T : ℕ × ℕ × ℕ) :
    ((jDbl N a T).2.2 : ZMod p) = 2 * (T.2.1 : ZMod p) * (T.2.2 : ZMod p) := by
  simp only [jDbl, cast_mod_of_dvd hp, Nat.cast_mul, Nat.cast_ofNat]

private lemma cast_jAddMixed_X {N p qx qy : ℕ} (hN : 0 < N) (hp : p ∣ N) (T : ℕ × ℕ × ℕ) :
    ((jAddMixed N T qx qy).1 : ZMod p) =
      ((qy : ZMod p) * (T.2.2 : ZMod p) ^ 3 - (T.2.1 : ZMod p)) ^ 2 -
        ((qx : ZMod p) * (T.2.2 : ZMod p) ^ 2 - (T.1 : ZMod p)) ^ 3 -
        2 * (T.1 : ZMod p) * ((qx : ZMod p) * (T.2.2 : ZMod p) ^ 2 - (T.1 : ZMod p)) ^ 2 := by
  simp only [jAddMixed, cast_mod_of_dvd hp, cast_subMod hN hp, Nat.cast_mul, Nat.cast_ofNat]
  ring

private lemma cast_jAddMixed_Y {N p qx qy : ℕ} (hN : 0 < N) (hp : p ∣ N) (T : ℕ × ℕ × ℕ) :
    ((jAddMixed N T qx qy).2.1 : ZMod p) =
      ((qy : ZMod p) * (T.2.2 : ZMod p) ^ 3 - (T.2.1 : ZMod p)) *
        ((T.1 : ZMod p) * ((qx : ZMod p) * (T.2.2 : ZMod p) ^ 2 - (T.1 : ZMod p)) ^ 2 -
          ((jAddMixed N T qx qy).1 : ZMod p)) -
        (T.2.1 : ZMod p) * ((qx : ZMod p) * (T.2.2 : ZMod p) ^ 2 - (T.1 : ZMod p)) ^ 3 := by
  rw [cast_jAddMixed_X hN hp]
  simp only [jAddMixed, cast_mod_of_dvd hp, cast_subMod hN hp, Nat.cast_mul, Nat.cast_ofNat]
  ring

private lemma cast_jAddMixed_Z {N p qx qy : ℕ} (hN : 0 < N) (hp : p ∣ N) (T : ℕ × ℕ × ℕ) :
    ((jAddMixed N T qx qy).2.2 : ZMod p) =
      (T.2.2 : ZMod p) * ((qx : ZMod p) * (T.2.2 : ZMod p) ^ 2 - (T.1 : ZMod p)) := by
  simp only [jAddMixed, cast_mod_of_dvd hp, cast_subMod hN hp, Nat.cast_mul]
  ring

private def shortWF {F : Type*} [CommRing F] (a b : F) : WeierstrassCurve.Affine F where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

private lemma shortW_dbl_eq {F : Type*} [Field F] [DecidableEq F]
    (a b X Y Z M S X' Y' Z' : F)
    (hZ : Z ≠ 0) (hY : Y ≠ 0) (h2 : (2 : F) ≠ 0)
    (hM : M = 3 * X ^ 2 + a * Z ^ 4)
    (hS : S = 4 * X * Y ^ 2)
    (hX' : X' = M ^ 2 - 2 * S)
    (hY' : Y' = M * (S - X') - 8 * Y ^ 4)
    (hZ' : Z' = 2 * Y * Z)
    (hns : (shortWF a b).Nonsingular (X / Z ^ 2) (Y / Z ^ 3)) :
    ∃ hns' : (shortWF a b).Nonsingular (X' / Z' ^ 2) (Y' / Z' ^ 3),
      Point.some _ _ hns + Point.some _ _ hns = Point.some _ _ hns' := by
  let W : WeierstrassCurve.Affine F := shortWF a b
  have hyne : Y / Z ^ 3 ≠ W.negY (X / Z ^ 2) (Y / Z ^ 3) := by
    simp only [W, shortWF, negY, zero_mul, sub_zero]
    intro heq
    have h2y : 2 * (Y / Z ^ 3) = 0 := by linear_combination heq
    have hdiv : Y / Z ^ 3 = 0 := (mul_eq_zero.mp h2y).resolve_left h2
    exact hY ((div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero 3 hZ))
  have hadd := Point.add_self_of_Y_ne (h₁ := hns) hyne
  have hslope : W.slope (X / Z ^ 2) (X / Z ^ 2) (Y / Z ^ 3) (Y / Z ^ 3) = M / (2 * Y * Z) := by
    rw [slope_of_Y_ne rfl hyne, hM]
    simp only [W, shortWF, negY, zero_mul, sub_zero, mul_zero, add_zero]
    have hd1 : Y / Z ^ 3 - -(Y / Z ^ 3) ≠ 0 := by
      have : Y / Z ^ 3 - -(Y / Z ^ 3) = 2 * Y / Z ^ 3 := by ring
      rw [this]
      exact div_ne_zero (mul_ne_zero h2 hY) (pow_ne_zero 3 hZ)
    have hd2 : 2 * Y * Z ≠ 0 := mul_ne_zero (mul_ne_zero h2 hY) hZ
    rw [div_eq_div_iff hd1 hd2]
    field_simp [hZ]
    ring
  have hXeq : W.addX (X / Z ^ 2) (X / Z ^ 2)
      (W.slope (X / Z ^ 2) (X / Z ^ 2) (Y / Z ^ 3) (Y / Z ^ 3)) = X' / Z' ^ 2 := by
    rw [hslope, hX', hS, hZ']
    simp only [W, shortWF, addX, zero_mul, add_zero, sub_zero]
    field_simp [hZ, hY, h2]
    ring
  have hYeq : W.addY (X / Z ^ 2) (X / Z ^ 2) (Y / Z ^ 3)
      (W.slope (X / Z ^ 2) (X / Z ^ 2) (Y / Z ^ 3) (Y / Z ^ 3)) = Y' / Z' ^ 3 := by
    rw [addY, negAddY, hXeq, hslope, hY', hS, hZ']
    simp only [W, shortWF, negY, zero_mul, sub_zero]
    field_simp [hZ, hY, h2]
    ring
  refine ⟨?_, ?_⟩
  · rw [← hXeq, ← hYeq]
    exact nonsingular_add hns hns fun hxy => hyne hxy.2
  · rw [hadd]
    simp only [Point.some.injEq]
    exact ⟨hXeq, hYeq⟩

private lemma shortW_add_eq {F : Type*} [Field F] [DecidableEq F]
    (a b X Y Z qx qy H R X' Y' Z' : F)
    (hZ : Z ≠ 0) (hH : H ≠ 0)
    (hH_eq : H = qx * Z ^ 2 - X)
    (hR_eq : R = qy * Z ^ 3 - Y)
    (hX' : X' = R ^ 2 - H ^ 3 - 2 * X * H ^ 2)
    (hY' : Y' = R * (X * H ^ 2 - X') - Y * H ^ 3)
    (hZ' : Z' = Z * H)
    (hns : (shortWF a b).Nonsingular (X / Z ^ 2) (Y / Z ^ 3))
    (hqns : (shortWF a b).Nonsingular qx qy) :
    ∃ hns' : (shortWF a b).Nonsingular (X' / Z' ^ 2) (Y' / Z' ^ 3),
      Point.some _ _ hns + Point.some _ _ hqns = Point.some _ _ hns' := by
  let W : WeierstrassCurve.Affine F := shortWF a b
  have hxne : X / Z ^ 2 ≠ qx := by
    intro heq
    apply hH
    have : X = qx * Z ^ 2 := (div_eq_iff (pow_ne_zero 2 hZ)).mp heq
    rw [hH_eq, this, sub_self]
  have hadd := Point.add_of_X_ne (h₁ := hns) (h₂ := hqns) hxne
  have hslope : W.slope (X / Z ^ 2) qx (Y / Z ^ 3) qy = R / (Z * H) := by
    rw [slope_of_X_ne hxne]
    have hd1 : X / Z ^ 2 - qx ≠ 0 := sub_ne_zero.mpr hxne
    have hd2 : Z * H ≠ 0 := mul_ne_zero hZ hH
    rw [div_eq_div_iff hd1 hd2, hH_eq, hR_eq]
    field_simp [hZ]
    ring
  have hXeq : W.addX (X / Z ^ 2) qx (W.slope (X / Z ^ 2) qx (Y / Z ^ 3) qy) = X' / Z' ^ 2 := by
    rw [hslope, hX', hZ']
    simp only [W, shortWF, addX, zero_mul, add_zero, sub_zero]
    have hqx : qx * Z ^ 2 = H + X := by linear_combination -hH_eq
    field_simp [hZ, hH]
    linear_combination -H ^ 2 * hqx
  have hYeq : W.addY (X / Z ^ 2) qx (Y / Z ^ 3) (W.slope (X / Z ^ 2) qx (Y / Z ^ 3) qy) =
      Y' / Z' ^ 3 := by
    rw [addY, negAddY, hXeq, hslope, hY', hZ']
    simp only [W, shortWF, negY, zero_mul, sub_zero]
    field_simp [hZ, hH]
    ring
  refine ⟨?_, ?_⟩
  · rw [← hXeq, ← hYeq]
    exact nonsingular_add hns hqns fun hxy => hxne hxy.1
  · rw [hadd]
    simp only [Point.some.injEq]
    exact ⟨hXeq, hYeq⟩

private lemma jDbl_rep {N p a b : ℕ} [Fact p.Prime] (hN : 0 < N) (hp : p ∣ N)
    (h2 : (2 : ZMod p) ≠ 0) {T : ℕ × ℕ × ℕ} {P : (shortW p a b).Point}
    (hT : JRep (shortW p a b) T P) (hZ' : ((jDbl N a T).2.2 : ZMod p) ≠ 0) :
    JRep (shortW p a b) (jDbl N a T) (P + P) := by
  rcases hT with ⟨hZ, hns, rfl⟩
  have hY : (T.2.1 : ZMod p) ≠ 0 := by
    intro h0
    apply hZ'
    rw [cast_jDbl_Z hp T, h0]
    ring
  refine ⟨hZ', shortW_dbl_eq (a : ZMod p) (b : ZMod p) (T.1 : ZMod p) (T.2.1 : ZMod p)
    (T.2.2 : ZMod p) _ _ ((jDbl N a T).1 : ZMod p) ((jDbl N a T).2.1 : ZMod p)
    ((jDbl N a T).2.2 : ZMod p) hZ hY h2 rfl rfl (cast_jDbl_X hN hp T) (cast_jDbl_Y hN hp T)
    (cast_jDbl_Z hp T) hns⟩

private lemma jAddMixed_rep {N p a b qx qy : ℕ} [Fact p.Prime] (hN : 0 < N) (hp : p ∣ N)
    {T : ℕ × ℕ × ℕ} {P Q : (shortW p a b).Point}
    (hT : JRep (shortW p a b) T P)
    (hqns : (shortW p a b).Nonsingular (qx : ZMod p) (qy : ZMod p))
    (hQ : Q = .some _ _ hqns)
    (hZ' : ((jAddMixed N T qx qy).2.2 : ZMod p) ≠ 0) :
    JRep (shortW p a b) (jAddMixed N T qx qy) (P + Q) := by
  rcases hT with ⟨hZ, hns, rfl⟩
  subst hQ
  have hH : (qx : ZMod p) * (T.2.2 : ZMod p) ^ 2 - (T.1 : ZMod p) ≠ 0 := by
    intro h0
    apply hZ'
    rw [cast_jAddMixed_Z hN hp T, h0, mul_zero]
  refine ⟨hZ', shortW_add_eq (a : ZMod p) (b : ZMod p) (T.1 : ZMod p) (T.2.1 : ZMod p)
    (T.2.2 : ZMod p) (qx : ZMod p) (qy : ZMod p) _ _ ((jAddMixed N T qx qy).1 : ZMod p)
    ((jAddMixed N T qx qy).2.1 : ZMod p) ((jAddMixed N T qx qy).2.2 : ZMod p) hZ hH rfl rfl
    (cast_jAddMixed_X hN hp T) (cast_jAddMixed_Y hN hp T) (cast_jAddMixed_Z hN hp T) hns hqns⟩

private lemma jMulAux_rep {N p a b qx qy : ℕ} [Fact p.Prime] (hN : 0 < N) (hp : p ∣ N)
    (h2 : (2 : ZMod p) ≠ 0)
    (hqns : (shortW p a b).Nonsingular (qx : ZMod p) (qy : ZMod p)) :
    ∀ fuel k : ℕ, 0 < k → k < 2 ^ fuel →
      ((jMulAux N a qx qy fuel k).2.2 : ZMod p) ≠ 0 →
      JRep (shortW p a b) (jMulAux N a qx qy fuel k)
        (k • (Point.some (qx : ZMod p) (qy : ZMod p) hqns)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk0 hlt
    omega
  | succ n ih =>
    intro k hk0 hlt hZ
    simp only [jMulAux] at hZ ⊢
    split_ifs at hZ ⊢ with hk1 hodd
    · have hk : k = 1 := by omega
      subst hk
      rw [one_nsmul]
      refine ⟨hZ, ?_⟩
      have h1 : (((qx % N : ℕ) : ZMod p) / ((1 % N : ℕ) : ZMod p) ^ 2) = (qx : ZMod p) := by
        simp only [cast_mod_of_dvd hp, Nat.cast_one, one_pow, div_one]
      have h2' : (((qy % N : ℕ) : ZMod p) / ((1 % N : ℕ) : ZMod p) ^ 3) = (qy : ZMod p) := by
        simp only [cast_mod_of_dvd hp, Nat.cast_one, one_pow, div_one]
      rw [h1, h2']
      exact ⟨hqns, rfl⟩
    · have hk2pos : 0 < k / 2 := by omega
      have hk2lt : k / 2 < 2 ^ n := by
        rw [pow_succ] at hlt
        omega
      set T := jMulAux N a qx qy n (k / 2)
      set T2 := jDbl N a T
      have hZ2 : (T2.2.2 : ZMod p) ≠ 0 := by
        intro h0
        apply hZ
        rw [cast_jAddMixed_Z hN hp T2, h0, zero_mul]
      have hZ1 : (T.2.2 : ZMod p) ≠ 0 := by
        intro h0
        apply hZ2
        rw [cast_jDbl_Z hp T, h0, mul_zero]
      have hrep1 := ih (k / 2) hk2pos hk2lt hZ1
      have hrep2 := jDbl_rep hN hp h2 hrep1 hZ2
      have hrep3 := jAddMixed_rep hN hp hrep2 hqns rfl hZ
      have hkEq : k = k / 2 + k / 2 + 1 := by omega
      rw [hkEq, add_nsmul, add_nsmul, one_nsmul]
      exact hrep3
    · have hk2pos : 0 < k / 2 := by omega
      have hk2lt : k / 2 < 2 ^ n := by
        rw [pow_succ] at hlt
        omega
      set T := jMulAux N a qx qy n (k / 2)
      have hZ1 : (T.2.2 : ZMod p) ≠ 0 := by
        intro h0
        apply hZ
        rw [cast_jDbl_Z hp T, h0, mul_zero]
      have hrep1 := ih (k / 2) hk2pos hk2lt hZ1
      have hrep2 := jDbl_rep hN hp h2 hrep1 hZ
      have hkEq : k = k / 2 + k / 2 := by omega
      rw [hkEq, add_nsmul]
      exact hrep2

private lemma card_shortW_point_le (p a b : ℕ) [Fact p.Prime] :
    ∃ _ : Fintype (shortW p a b).Point, Fintype.card (shortW p a b).Point ≤ 2 * p + 1 := by
  classical
  set W := shortW p a b
  let S : Finset (Option (ZMod p × ZMod p)) :=
    insert none ((Finset.univ : Finset (ZMod p)).biUnion fun x =>
      ((Finset.univ : Finset (ZMod p)).filter fun y => W.Equation x y).image fun y =>
        some (x, y))
  let f : W.Point → {u : Option (ZMod p × ZMod p) // u ∈ S}
    | 0 => ⟨none, Finset.mem_insert_self _ _⟩
    | .some x y h =>
      ⟨some (x, y), Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨x, Finset.mem_univ x, Finset.mem_image.mpr
          ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, h.1⟩, rfl⟩⟩)⟩
  have hf : Function.Injective f := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
    · rfl
    · simp [f] at h
    · simp [f] at h
    · simp only [f, Subtype.mk.injEq, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  let _ : Fintype W.Point := Fintype.ofInjective f hf
  refine ⟨inferInstance, ?_⟩
  have hle : Fintype.card W.Point ≤ S.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  refine hle.trans ?_
  set U : Finset (Option (ZMod p × ZMod p)) :=
    (Finset.univ : Finset (ZMod p)).biUnion fun x =>
      ((Finset.univ : Finset (ZMod p)).filter fun y => W.Equation x y).image fun y =>
        some (x, y)
  have hS : S.card ≤ 1 + U.card := by
    have := Finset.card_insert_le none U
    change (insert none U).card ≤ 1 + U.card
    omega
  have hU : U.card ≤ 2 * p := by
    refine (Finset.card_biUnion_le).trans ?_
    have hfib : ∀ x : ZMod p,
        (((Finset.univ : Finset (ZMod p)).filter fun y => W.Equation x y).image fun y =>
          some (x, y)).card ≤ 2 := by
      intro x
      refine Finset.card_image_le.trans ?_
      set T := (Finset.univ : Finset (ZMod p)).filter fun y => W.Equation x y
      rcases T.eq_empty_or_nonempty with hT | ⟨y₀, hy₀⟩
      · rw [hT, Finset.card_empty]
        omega
      · have hsub : T ⊆ {y₀, -y₀} := by
          intro y hy
          have h1 : W.Equation x y := (Finset.mem_filter.mp hy).2
          have h0 : W.Equation x y₀ := (Finset.mem_filter.mp hy₀).2
          rw [equation_iff] at h1 h0
          simp only [W, shortW, zero_mul, add_zero] at h1 h0
          have hsq : y ^ 2 = y₀ ^ 2 := by linear_combination h1 - h0
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> simp
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    calc ∑ x : ZMod p,
          (((Finset.univ : Finset (ZMod p)).filter fun y => W.Equation x y).image fun y =>
            some (x, y)).card
        ≤ ∑ _x : ZMod p, 2 := Finset.sum_le_sum fun x _ => hfib x
      _ = 2 * p := by simp [ZMod.card, mul_comm]
  omega

theorem prime_of_ecppCheck (N q a b qx qy : ℕ) (hq : Nat.Prime q)
    (h : ecppCheck N q a b qx qy = true) : Nat.Prime N := by
  simp only [ecppCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hN1, hbound⟩, h6⟩, hdisc⟩, hon⟩, hZgcd⟩, hXeq⟩, hYeq⟩
  have hN0 : 0 < N := by omega
  by_contra hnotp
  set p := N.minFac
  have hpPrime : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hpPrime⟩
  have hpDvd : p ∣ N := Nat.minFac_dvd N
  have hpsq : p ^ 2 ≤ N := Nat.minFac_sq_le_self hN0 hnotp
  have h6ne : (6 : ZMod p) ≠ 0 := cast_ne_zero_of_gcd_eq_one hpDvd h6
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    apply h6ne
    have : (6 : ZMod p) = 2 * 3 := by norm_num
    rw [this, h0, zero_mul]
  have hΔ : (shortW p a b).Δ ≠ 0 := by
    rw [shortW_Δ]
    have hdne : (discMod N a b : ZMod p) ≠ 0 := cast_ne_zero_of_gcd_eq_one hpDvd hdisc
    have hdeq : (discMod N a b : ZMod p) = 4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2 := by
      simp only [discMod, cast_mod_of_dvd hpDvd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [← hdeq]
    have h16 : (-16 : ZMod p) ≠ 0 := by
      have : (-16 : ZMod p) = -((2 : ZMod p) ^ 4) := by norm_num
      rw [this, neg_ne_zero]
      exact pow_ne_zero 4 h2ne
    exact mul_ne_zero h16 hdne
  have hEqQ : (shortW p a b).Equation (qx : ZMod p) (qy : ZMod p) := by
    rw [equation_iff]
    simp only [shortW, zero_mul, add_zero]
    have hc := congrArg (fun n : ℕ => (n : ZMod p)) hon
    simp only [cast_mod_of_dvd hpDvd, Nat.cast_add, Nat.cast_mul] at hc
    linear_combination hc
  have hqns : (shortW p a b).Nonsingular (qx : ZMod p) (qy : ZMod p) :=
    (equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hEqQ
  set Q : (shortW p a b).Point := .some (qx : ZMod p) (qy : ZMod p) hqns
  set T := jMul N a qx qy (q - 1)
  have hZne : (T.2.2 : ZMod p) ≠ 0 := cast_ne_zero_of_gcd_eq_one hpDvd hZgcd
  have hq1pos : 0 < q - 1 := by
    have := hq.two_le
    omega
  have hrep : JRep (shortW p a b) T ((q - 1) • Q) :=
    jMulAux_rep hN0 hpDvd h2ne hqns (q - 1) (q - 1) hq1pos Nat.lt_two_pow_self hZne
  rcases hrep with ⟨_, hTns, hTeq⟩
  have hXcast : (T.1 : ZMod p) / (T.2.2 : ZMod p) ^ 2 = (qx : ZMod p) := by
    have hc := congrArg (fun n : ℕ => (n : ZMod p)) hXeq
    simp only [cast_mod_of_dvd hpDvd, Nat.cast_mul] at hc
    rw [div_eq_iff (pow_ne_zero 2 hZne)]
    linear_combination hc
  have hYcast : (T.2.1 : ZMod p) / (T.2.2 : ZMod p) ^ 3 = (shortW p a b).negY (qx : ZMod p) (qy : ZMod p) := by
    have hc := congrArg (fun n : ℕ => (n : ZMod p)) hYeq
    simp only [cast_mod_of_dvd hpDvd, Nat.cast_add, Nat.cast_mul, Nat.cast_zero] at hc
    simp only [shortW, negY, zero_mul, sub_zero]
    rw [div_eq_iff (pow_ne_zero 3 hZne)]
    linear_combination hc
  have hqm1 : (q - 1) • Q = -Q := by
    rw [hTeq, Point.neg_some]
    simp only [Point.some.injEq]
    exact ⟨hXcast, hYcast⟩
  have hqQ : q • Q = 0 := by
    have hqeq : q = (q - 1) + 1 := by omega
    rw [hqeq, add_nsmul, one_nsmul, hqm1, neg_add_cancel]
  have hQne : Q ≠ 0 := Point.some_ne_zero hqns
  have hord : addOrderOf Q = q := by
    have hdvd : addOrderOf Q ∣ q := addOrderOf_dvd_of_nsmul_eq_zero hqQ
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | hq'
    · have h1Q : 1 • Q = 0 := h1 ▸ addOrderOf_nsmul_eq_zero Q
      rw [one_nsmul] at h1Q
      exact absurd h1Q hQne
    · exact hq'
  obtain ⟨hfin, hcard⟩ := card_shortW_point_le p a b
  let _ := hfin
  have hdvdCard : q ∣ Fintype.card (shortW p a b).Point := hord ▸ addOrderOf_dvd_card
  have hposCard : 0 < Fintype.card (shortW p a b).Point := Fintype.card_pos_iff.mpr ⟨0⟩
  have hqle : q ≤ 2 * p + 1 := (Nat.le_of_dvd hposCard hdvdCard).trans hcard
  have h4p2 : 4 * p ^ 2 < (q - 1) ^ 2 := lt_of_le_of_lt (Nat.mul_le_mul_left 4 hpsq) hbound
  have h2plt : 2 * p < q - 1 := by nlinarith
  omega

end Conjectures.MathEncyclopedia.ExactRank30
