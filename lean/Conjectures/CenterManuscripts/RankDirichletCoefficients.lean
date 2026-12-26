import Mathlib
import Conjectures.Bsd.EulerProductRational
import Conjectures.CenterManuscripts.FieldSystemVerification

/-!
# Computable Dirichlet coefficients for rational Weierstrass curves

Computes the integer coefficients `(W a).LFunction n` uniformly for rational
Weierstrass five-tuples `a` and natural indices `n` (returning `0` on singular
tuples or `n = 0`), and establishes `|c (a, n)| ≤ n ^ 2` for `n > 0`.

Uses `Conjectures.Bsd.EulerProductRational` (`LocalComparison.formalEuler`,
`LocalComparison.polyShape`) and `Conjectures.CenterManuscripts.FieldSystemVerification`
(`FieldSysCommon`) from `origin/main` (Apache-2.0).
-/

namespace RankDirichletAux

open FieldSysCommon Computable WeierstrassCurve

abbrev Tuple5 := ℚ × ℚ × ℚ × ℚ × ℚ
abbrev ZTuple5 := ℤ × ℤ × ℤ × ℤ × ℤ

def curveOf (a : Tuple5) : WeierstrassCurve ℚ :=
  ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩

def zCurveOf (c : ZTuple5) : WeierstrassCurve ℤ :=
  ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩

/-! ### Basic primitive recursive and computable arithmetic helpers -/

private lemma rat_num_computable : Computable Rat.num := by
  have cg : PrimrecPred good :=
    primrec_pos_coprime.comp (primrec_int_natAbs.comp Primrec.fst) Primrec.snd
  have ct : PrimrecRel (fun (q : ℚ) (p : ℤ × ℕ) => mkRatSafe p = q ∧ good p) :=
    (Primrec.eq.comp (primrec_mkRatSafe.comp Primrec.snd) Primrec.fst).and (cg.comp Primrec.snd)
  classical
  obtain ⟨f, hf, he⟩ := search ct.decide.to_comp
  refine (hf.map (Computable.fst.comp Computable.snd).to₂).of_eq_tot ?_
  intro q
  obtain ⟨p, hp, h⟩ := he q ⟨(q.num, q.den), decide_eq_true ⟨mkRatSafe_rat q, q.pos, q.reduced⟩⟩
  obtain ⟨heq, hgp⟩ := of_decide_eq_true h
  change q.num ∈ (f q).map Prod.fst
  rw [show q.num = p.1 by rw [← heq]; exact mkRatSafe_num hgp]
  exact Part.mem_map _ hp

private lemma rat_den_computable : Computable Rat.den := by
  have cg : PrimrecPred good :=
    primrec_pos_coprime.comp (primrec_int_natAbs.comp Primrec.fst) Primrec.snd
  have ct : PrimrecRel (fun (q : ℚ) (p : ℤ × ℕ) => mkRatSafe p = q ∧ good p) :=
    (Primrec.eq.comp (primrec_mkRatSafe.comp Primrec.snd) Primrec.fst).and (cg.comp Primrec.snd)
  classical
  obtain ⟨f, hf, he⟩ := search ct.decide.to_comp
  refine (hf.map (Computable.snd.comp Computable.snd).to₂).of_eq_tot ?_
  intro q
  obtain ⟨p, hp, h⟩ := he q ⟨(q.num, q.den), decide_eq_true ⟨mkRatSafe_rat q, q.pos, q.reduced⟩⟩
  obtain ⟨heq, hgp⟩ := of_decide_eq_true h
  change q.den ∈ (f q).map Prod.snd
  rw [show q.den = p.2 by rw [← heq]; exact mkRatSafe_den hgp]
  exact Part.mem_map _ hp

private lemma primrec_int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (primrec_int_add.comp Primrec.fst (primrec_int_neg.comp Primrec.snd)).of_eq fun p =>
    (sub_eq_add_neg p.1 p.2).symm

private lemma primrec_int_isNeg_lt : PrimrecPred (fun z : ℤ => z < 0) := by
  refine primrec_int_isNeg.of_eq fun z => ?_
  cases z with
  | ofNat n =>
    rw [int_encode_ofNat, Int.ofNat_eq_natCast]
    simp only [Nat.mul_mod_right, zero_ne_one, false_iff, not_lt]
    exact Int.natCast_nonneg n
  | negSucc n =>
    rw [int_encode_negSucc]
    simp only [Nat.mul_add_mod_self_left, Nat.one_mod, true_iff]
    exact Int.negSucc_lt_zero n

/-- Exact integer quotient by a positive natural number (sign-preserving). -/
def intDivNat (z : ℤ) (m : ℕ) : ℤ :=
  if z < 0 then -(Int.ofNat (z.natAbs / m)) else Int.ofNat (z.natAbs / m)

private lemma primrec_intDivNat : Primrec₂ intDivNat :=
  Primrec.ite (primrec_int_isNeg_lt.comp Primrec.fst)
    (primrec_int_neg.comp (primrec_int_ofNat.comp
      (Primrec.nat_div.comp (primrec_int_natAbs.comp Primrec.fst) Primrec.snd)))
    (primrec_int_ofNat.comp
      (Primrec.nat_div.comp (primrec_int_natAbs.comp Primrec.fst) Primrec.snd))

private lemma intDivNat_mul_left {m : ℕ} (hm : 0 < m) (k : ℤ) :
    intDivNat ((m : ℤ) * k) m = k := by
  unfold intDivNat
  have hnat : ((m : ℤ) * k).natAbs / m = k.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_div_cancel_left _ hm]
  rw [hnat]
  by_cases hk : k < 0
  · have hmk : (m : ℤ) * k < 0 := mul_neg_of_pos_of_neg (Int.natCast_pos.mpr hm) hk
    rw [ite_eq_left hmk, Int.ofNat_eq_natCast]
    omega
  · have hk' : 0 ≤ k := not_lt.mp hk
    have hmk : ¬ (m : ℤ) * k < 0 := not_lt.mpr (mul_nonneg (Int.natCast_nonneg m) hk')
    rw [ite_eq_right hmk, Int.ofNat_eq_natCast, Int.natAbs_of_nonneg hk']

private lemma int_dvd_nat_iff (m : ℕ) (z : ℤ) : (m : ℤ) ∣ z ↔ z.natAbs % m = 0 := by
  rw [Int.natCast_dvd, Nat.dvd_iff_mod_eq_zero]

private lemma primrec_int_dvd_nat : PrimrecRel (fun (m : ℕ) (z : ℤ) => (m : ℤ) ∣ z) :=
  (Primrec.eq.comp (Primrec.nat_mod.comp (primrec_int_natAbs.comp Primrec.snd) Primrec.fst)
    (Primrec.const 0)).of_eq fun p => (int_dvd_nat_iff p.1 p.2).symm

private lemma primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

private lemma nat_prime_iff_range (p : ℕ) :
    Nat.Prime p ↔ 2 ≤ p ∧ ∀ d ∈ List.range p, ¬ (2 ≤ d ∧ p % d = 0) := by
  constructor
  · intro hp
    refine ⟨hp.two_le, fun d hd h => ?_⟩
    have hlt : d < p := List.mem_range.mp hd
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h.2
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
  · rintro ⟨h2, hall⟩
    rw [Nat.prime_def_lt]
    refine ⟨h2, fun d hdp hdvd => ?_⟩
    by_contra hd1
    by_cases hd0 : d = 0
    · subst hd0
      have := zero_dvd_iff.mp hdvd
      omega
    · exact hall d (List.mem_range.mpr hdp) ⟨by omega, Nat.mod_eq_zero_of_dvd hdvd⟩

private lemma primrec_nat_prime : PrimrecPred Nat.Prime := by
  have hR : PrimrecRel (fun (d p : ℕ) => ¬ (2 ≤ d ∧ p % d = 0)) :=
    PrimrecPred.not (PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 2) Primrec.fst)
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)))
  have hall : PrimrecPred (fun p : ℕ => ∀ d ∈ List.range p, ¬ (2 ≤ d ∧ p % d = 0)) :=
    (PrimrecRel.forall_mem_list hR).comp Primrec.list_range Primrec.id
  exact (PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 2) Primrec.id) hall).of_eq
    fun p => (nat_prime_iff_range p).symm

/-- Bounded p-adic valuation of `n` at `p`. -/
def valAux (p n : ℕ) : ℕ :=
  (Nat.rec (motive := fun _ => ℕ × ℕ) (0, n)
    (fun _ acc => if 2 ≤ p ∧ acc.2 ≠ 0 ∧ acc.2 % p = 0 then (acc.1 + 1, acc.2 / p) else acc) n).1

private lemma primrec_valAux : Primrec₂ valAux := by
  have hstep : Primrec₂ (fun (pn : ℕ × ℕ) (ia : ℕ × ℕ × ℕ) =>
      if 2 ≤ pn.1 ∧ ia.2.2 ≠ 0 ∧ ia.2.2 % pn.1 = 0 then (ia.2.1 + 1, ia.2.2 / pn.1) else ia.2) := by
    have hp : Primrec (fun x : (ℕ × ℕ) × ℕ × ℕ × ℕ => x.1.1) := Primrec.fst.comp Primrec.fst
    have ha1 : Primrec (fun x : (ℕ × ℕ) × ℕ × ℕ × ℕ => x.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have ha2 : Primrec (fun x : (ℕ × ℕ) × ℕ × ℕ × ℕ => x.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hcond : PrimrecPred (fun x : (ℕ × ℕ) × ℕ × ℕ × ℕ =>
        2 ≤ x.1.1 ∧ x.2.2.2 ≠ 0 ∧ x.2.2.2 % x.1.1 = 0) :=
      PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 2) hp)
        (PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp ha2 (Primrec.const 0)))
          (Primrec.eq.comp (Primrec.nat_mod.comp ha2 hp) (Primrec.const 0)))
    exact (Primrec.ite hcond
      ((Primrec.nat_add.comp ha1 (Primrec.const 1)).pair (Primrec.nat_div.comp ha2 hp))
      (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.fst.comp (Primrec.nat_rec' Primrec.snd ((Primrec.const 0).pair Primrec.snd) hstep)

private lemma valAux_spec {p n : ℕ} (hp : Nat.Prime p) (hn : 0 < n) :
    valAux p n = n.factorization p := by
  let f : ℕ × ℕ → ℕ × ℕ := fun acc =>
    if 2 ≤ p ∧ acc.2 ≠ 0 ∧ acc.2 % p = 0 then (acc.1 + 1, acc.2 / p) else acc
  have hrec : ∀ k (s : ℕ × ℕ),
      Nat.rec (motive := fun _ => ℕ × ℕ) s (fun _ acc => f acc) (k + 1) =
        Nat.rec (motive := fun _ => ℕ × ℕ) (f s) (fun _ acc => f acc) k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ m ihm => intro s; exact congrArg f (ihm s)
  have hiter : ∀ k a b, 0 < b → b.factorization p ≤ k →
      (Nat.rec (motive := fun _ => ℕ × ℕ) (a, b) (fun _ acc => f acc) k).1 =
        a + b.factorization p := by
    intro k
    induction k with
    | zero =>
      intro a b hb hle
      have hf0 : b.factorization p = 0 := Nat.eq_zero_of_le_zero hle
      simp [hf0]
    | succ k ih =>
      intro a b hb hle
      rw [hrec]
      by_cases hd : p ∣ b
      · have hmod : b % p = 0 := Nat.mod_eq_zero_of_dvd hd
        have hf : f (a, b) = (a + 1, b / p) := by
          simp [f, hp.two_le, hb.ne', hmod]
        rw [hf]
        have hb' : 0 < b / p := Nat.div_pos (Nat.le_of_dvd hb hd) hp.pos
        have hfac : b.factorization p = (b / p).factorization p + 1 := by
          have hm : b = p * (b / p) := (Nat.mul_div_cancel' hd).symm
          conv_lhs => rw [hm]
          rw [Nat.factorization_mul hp.ne_zero hb'.ne', Finsupp.add_apply,
            hp.factorization_self, add_comm]
        rw [ih (a + 1) (b / p) hb' (by omega), hfac]
        omega
      · have hmod : b % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
        have hf : f (a, b) = (a, b) := by simp [f, hmod]
        have hfac0 : b.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hd
        rw [hf, ih a b hb (by omega), hfac0]
  have hle : n.factorization p ≤ n := by
    have hpow : p ^ n.factorization p ≤ n :=
      Nat.le_of_dvd hn (Nat.ordProj_dvd n p)
    have hlt : n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
    have h2p : 2 ^ n.factorization p ≤ p ^ n.factorization p := Nat.pow_le_pow_left hp.two_le _
    omega
  simpa [valAux, f] using hiter n 0 n hn hle

/-! ### Scaling a rational curve to an integral curve -/

def scaleToInt (a : Tuple5) : ZTuple5 :=
  let d1 := a.1.den
  let d2 := a.2.1.den
  let d3 := a.2.2.1.den
  let d4 := a.2.2.2.1.den
  let d6 := a.2.2.2.2.den
  let d := d1 * d2 * d3 * d4 * d6
  (a.1.num * (Int.ofNat (d2 * d3 * d4 * d6)),
   a.2.1.num * (Int.ofNat (d1 * d3 * d4 * d6 * d)),
   a.2.2.1.num * (Int.ofNat (d1 * d2 * d4 * d6 * (d ^ 2))),
   a.2.2.2.1.num * (Int.ofNat (d1 * d2 * d3 * d6 * (d ^ 3))),
   a.2.2.2.2.num * (Int.ofNat (d1 * d2 * d3 * d4 * (d ^ 5))))

private lemma scaleToInt_computable : Computable scaleToInt := by
  have hn1 : Computable (fun a : Tuple5 => a.1.num) := rat_num_computable.comp fst
  have hn2 : Computable (fun a : Tuple5 => a.2.1.num) := rat_num_computable.comp (fst.comp snd)
  have hn3 : Computable (fun a : Tuple5 => a.2.2.1.num) :=
    rat_num_computable.comp (fst.comp (snd.comp snd))
  have hn4 : Computable (fun a : Tuple5 => a.2.2.2.1.num) :=
    rat_num_computable.comp (fst.comp (snd.comp (snd.comp snd)))
  have hn6 : Computable (fun a : Tuple5 => a.2.2.2.2.num) :=
    rat_num_computable.comp (snd.comp (snd.comp (snd.comp snd)))
  have hd1 : Computable (fun a : Tuple5 => a.1.den) := rat_den_computable.comp fst
  have hd2 : Computable (fun a : Tuple5 => a.2.1.den) := rat_den_computable.comp (fst.comp snd)
  have hd3 : Computable (fun a : Tuple5 => a.2.2.1.den) :=
    rat_den_computable.comp (fst.comp (snd.comp snd))
  have hd4 : Computable (fun a : Tuple5 => a.2.2.2.1.den) :=
    rat_den_computable.comp (fst.comp (snd.comp (snd.comp snd)))
  have hd6 : Computable (fun a : Tuple5 => a.2.2.2.2.den) :=
    rat_den_computable.comp (snd.comp (snd.comp (snd.comp snd)))
  have nmul : ∀ {f g : Tuple5 → ℕ}, Computable f → Computable g →
      Computable (fun a => f a * g a) :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have imul : ∀ {f g : Tuple5 → ℤ}, Computable f → Computable g →
      Computable (fun a => f a * g a) :=
    fun hf hg => primrec_int_mul.to_comp.comp hf hg
  have npow : ∀ {f : Tuple5 → ℕ} (k : ℕ), Computable f → Computable (fun a => f a ^ k) :=
    fun k hf => primrec_nat_pow.to_comp.comp hf (const k)
  have iof : ∀ {f : Tuple5 → ℕ}, Computable f → Computable (fun a => Int.ofNat (f a)) :=
    fun hf => primrec_int_ofNat.to_comp.comp hf
  have hd : Computable (fun a : Tuple5 =>
      a.1.den * a.2.1.den * a.2.2.1.den * a.2.2.2.1.den * a.2.2.2.2.den) :=
    nmul (nmul (nmul (nmul hd1 hd2) hd3) hd4) hd6
  have hc1 := imul hn1 (iof (nmul (nmul (nmul hd2 hd3) hd4) hd6))
  have hc2 := imul hn2 (iof (nmul (nmul (nmul (nmul hd1 hd3) hd4) hd6) hd))
  have hc3 := imul hn3 (iof (nmul (nmul (nmul (nmul hd1 hd2) hd4) hd6) (npow 2 hd)))
  have hc4 := imul hn4 (iof (nmul (nmul (nmul (nmul hd1 hd2) hd3) hd6) (npow 3 hd)))
  have hc6 := imul hn6 (iof (nmul (nmul (nmul (nmul hd1 hd2) hd3) hd4) (npow 5 hd)))
  exact hc1.pair (hc2.pair (hc3.pair (hc4.pair hc6)))

private lemma scaleToInt_eq_smul (a : Tuple5) :
    ∃ u : ℚˣ, (zCurveOf (scaleToInt a)).baseChange ℚ =
      (⟨u, 0, 0, 0⟩ : VariableChange ℚ) • curveOf a := by
  let d : ℕ := a.1.den * a.2.1.den * a.2.2.1.den * a.2.2.2.1.den * a.2.2.2.2.den
  have hd_pos : 0 < d := by
    have h1 := a.1.pos; have h2 := a.2.1.pos; have h3 := a.2.2.1.pos
    have h4 := a.2.2.2.1.pos; have h6 := a.2.2.2.2.pos
    positivity
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  refine ⟨(Units.mk0 (d : ℚ) hd_ne)⁻¹, ?_⟩
  ext
  all_goals
    simp only [zCurveOf, scaleToInt, curveOf, baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, inv_inv, Units.val_mk0, mul_zero, add_zero, zero_mul, sub_zero,
      zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), Int.ofNat_eq_natCast,
      Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, eq_intCast]
  · have hq := Rat.num_div_den a.1
    have hden : (a.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.1.pos.ne'
    conv_rhs => rw [← hq]
    dsimp only [d]; push_cast; field_simp
  · have hq := Rat.num_div_den a.2.1
    have hden : (a.2.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.2.1.pos.ne'
    conv_rhs => rw [← hq]
    dsimp only [d]; push_cast; field_simp
  · have hq := Rat.num_div_den a.2.2.1
    have hden : (a.2.2.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.2.2.1.pos.ne'
    conv_rhs => rw [← hq]
    dsimp only [d]; push_cast; field_simp
  · have hq := Rat.num_div_den a.2.2.2.1
    have hden : (a.2.2.2.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.2.2.2.1.pos.ne'
    conv_rhs => rw [← hq]
    dsimp only [d]; push_cast; field_simp
  · have hq := Rat.num_div_den a.2.2.2.2
    have hden : (a.2.2.2.2.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.2.2.2.2.pos.ne'
    conv_rhs => rw [← hq]
    dsimp only [d]; push_cast; field_simp

/-! ### Integral Weierstrass invariants and one-step p-minimalization -/

def zB2 (c : ZTuple5) : ℤ := c.1 * c.1 + 4 * c.2.1
def zB4 (c : ZTuple5) : ℤ := 2 * c.2.2.2.1 + c.1 * c.2.2.1
def zB6 (c : ZTuple5) : ℤ := c.2.2.1 * c.2.2.1 + 4 * c.2.2.2.2
def zB8 (c : ZTuple5) : ℤ :=
  c.1 * c.1 * c.2.2.2.2 + 4 * c.2.1 * c.2.2.2.2 - c.1 * c.2.2.1 * c.2.2.2.1 +
    c.2.1 * c.2.2.1 * c.2.2.1 - c.2.2.2.1 * c.2.2.2.1
def zC4 (c : ZTuple5) : ℤ := zB2 c * zB2 c - 24 * zB4 c
def zDisc (c : ZTuple5) : ℤ :=
  -(zB2 c * zB2 c * zB8 c) - 8 * (zB4 c * zB4 c * zB4 c) - 27 * (zB6 c * zB6 c) +
    9 * (zB2 c * zB4 c * zB6 c)

private lemma zB2_eq (c : ZTuple5) : zB2 c = (zCurveOf c).b₂ := by
  simp [zB2, zCurveOf, b₂]; ring
private lemma zB4_eq (c : ZTuple5) : zB4 c = (zCurveOf c).b₄ := by
  simp [zB4, zCurveOf, b₄]
private lemma zB6_eq (c : ZTuple5) : zB6 c = (zCurveOf c).b₆ := by
  simp [zB6, zCurveOf, b₆]; ring
private lemma zB8_eq (c : ZTuple5) : zB8 c = (zCurveOf c).b₈ := by
  simp [zB8, zCurveOf, b₈]; ring
private lemma zC4_eq (c : ZTuple5) : zC4 c = (zCurveOf c).c₄ := by
  simp [zC4, zB2_eq, zB4_eq, c₄]; ring
private lemma zDisc_eq (c : ZTuple5) : zDisc c = (zCurveOf c).Δ := by
  simp [zDisc, zB2_eq, zB4_eq, zB6_eq, zB8_eq, Δ]; ring

private lemma primrec_zB2 : Primrec zB2 :=
  primrec_int_add.comp (primrec_int_mul.comp Primrec.fst Primrec.fst)
    (primrec_int_mul.comp (Primrec.const 4) (Primrec.fst.comp Primrec.snd))

private lemma primrec_zB4 : Primrec zB4 :=
  primrec_int_add.comp
    (primrec_int_mul.comp (Primrec.const 2)
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (primrec_int_mul.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))

private lemma primrec_zB6 : Primrec zB6 :=
  primrec_int_add.comp
    (primrec_int_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    (primrec_int_mul.comp (Primrec.const 4)
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

private lemma primrec_zB8 : Primrec zB8 := by
  have ha1 : Primrec (fun c : ZTuple5 => c.1) := Primrec.fst
  have ha2 : Primrec (fun c : ZTuple5 => c.2.1) := Primrec.fst.comp Primrec.snd
  have ha3 : Primrec (fun c : ZTuple5 => c.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ha4 : Primrec (fun c : ZTuple5 => c.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have ha6 : Primrec (fun c : ZTuple5 => c.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have m : ∀ {f g : ZTuple5 → ℤ}, Primrec f → Primrec g → Primrec (fun c => f c * g c) :=
    fun hf hg => primrec_int_mul.comp hf hg
  have a : ∀ {f g : ZTuple5 → ℤ}, Primrec f → Primrec g → Primrec (fun c => f c + g c) :=
    fun hf hg => primrec_int_add.comp hf hg
  have s : ∀ {f g : ZTuple5 → ℤ}, Primrec f → Primrec g → Primrec (fun c => f c - g c) :=
    fun hf hg => primrec_int_sub.comp hf hg
  exact s (a (s (a (m (m ha1 ha1) ha6) (m (m (Primrec.const 4) ha2) ha6))
    (m (m ha1 ha3) ha4)) (m (m ha2 ha3) ha3)) (m ha4 ha4)

private lemma primrec_zC4 : Primrec zC4 :=
  primrec_int_sub.comp (primrec_int_mul.comp primrec_zB2 primrec_zB2)
    (primrec_int_mul.comp (Primrec.const 24) primrec_zB4)

private lemma primrec_zDisc : Primrec zDisc := by
  have m : ∀ {f g : ZTuple5 → ℤ}, Primrec f → Primrec g → Primrec (fun c => f c * g c) :=
    fun hf hg => primrec_int_mul.comp hf hg
  have a : ∀ {f g : ZTuple5 → ℤ}, Primrec f → Primrec g → Primrec (fun c => f c + g c) :=
    fun hf hg => primrec_int_add.comp hf hg
  have s : ∀ {f g : ZTuple5 → ℤ}, Primrec f → Primrec g → Primrec (fun c => f c - g c) :=
    fun hf hg => primrec_int_sub.comp hf hg
  exact a
    (s (s (primrec_int_neg.comp (m (m primrec_zB2 primrec_zB2) primrec_zB8))
        (m (Primrec.const 8) (m (m primrec_zB4 primrec_zB4) primrec_zB4)))
      (m (Primrec.const 27) (m primrec_zB6 primrec_zB6)))
    (m (Primrec.const 9) (m (m primrec_zB2 primrec_zB4) primrec_zB6))

def num1 (c : ZTuple5) (s : ℤ) : ℤ := c.1 + 2 * s
def num2 (c : ZTuple5) (r s : ℤ) : ℤ := c.2.1 - s * c.1 + 3 * r - s * s
def num3 (c : ZTuple5) (r t : ℤ) : ℤ := c.2.2.1 + r * c.1 + 2 * t
def num4 (c : ZTuple5) (r s t : ℤ) : ℤ :=
  c.2.2.2.1 - s * c.2.2.1 + 2 * r * c.2.1 - (t + r * s) * c.1 + 3 * r * r - 2 * s * t
def num6 (c : ZTuple5) (r t : ℤ) : ℤ :=
  c.2.2.2.2 + r * c.2.2.2.1 + r * r * c.2.1 + r * r * r - t * c.2.2.1 - t * t - r * t * c.1

def shiftOK (p : ℕ) (c : ZTuple5) (r s t : ℕ) : Prop :=
  (p : ℤ) ∣ num1 c (Int.ofNat s) ∧
  ((p ^ 2 : ℕ) : ℤ) ∣ num2 c (Int.ofNat r) (Int.ofNat s) ∧
  ((p ^ 3 : ℕ) : ℤ) ∣ num3 c (Int.ofNat r) (Int.ofNat t) ∧
  ((p ^ 4 : ℕ) : ℤ) ∣ num4 c (Int.ofNat r) (Int.ofNat s) (Int.ofNat t) ∧
  ((p ^ 6 : ℕ) : ℤ) ∣ num6 c (Int.ofNat r) (Int.ofNat t)

def applyShift (p : ℕ) (c : ZTuple5) (r s t : ℕ) : ZTuple5 :=
  (intDivNat (num1 c (Int.ofNat s)) p,
   intDivNat (num2 c (Int.ofNat r) (Int.ofNat s)) (p ^ 2),
   intDivNat (num3 c (Int.ofNat r) (Int.ofNat t)) (p ^ 3),
   intDivNat (num4 c (Int.ofNat r) (Int.ofNat s) (Int.ofNat t)) (p ^ 4),
   intDivNat (num6 c (Int.ofNat r) (Int.ofNat t)) (p ^ 6))

/-- One-step `p`-reduction: searches `r, s, t < p ^ 6` for a valid `u = p` shift. -/
def stepReduce (p : ℕ) (c : ZTuple5) : ZTuple5 :=
  let B := p ^ 6
  let res : Option ZTuple5 :=
    Nat.rec (motive := fun _ => Option ZTuple5) none
      (fun m acc =>
        match acc with
        | some c' => some c'
        | none =>
          let r := m / (B * B)
          let s := (m / B) % B
          let t := m % B
          if (p : ℤ) ∣ num1 c (Int.ofNat s) ∧
             ((p ^ 2 : ℕ) : ℤ) ∣ num2 c (Int.ofNat r) (Int.ofNat s) ∧
             ((p ^ 3 : ℕ) : ℤ) ∣ num3 c (Int.ofNat r) (Int.ofNat t) ∧
             ((p ^ 4 : ℕ) : ℤ) ∣ num4 c (Int.ofNat r) (Int.ofNat s) (Int.ofNat t) ∧
             ((p ^ 6 : ℕ) : ℤ) ∣ num6 c (Int.ofNat r) (Int.ofNat t) then
            some (applyShift p c r s t)
          else none)
      (B * B * B)
  res.getD c

private lemma primrec_stepReduce : Primrec₂ stepReduce := by
  -- Extract inputs inside the nat_rec step function
  -- Env `e : ℕ × ZTuple5`, index `m : ℕ`, acc `o : Option ZTuple5`
  let S := (ℕ × ZTuple5) × ℕ × Option ZTuple5
  have hp : Primrec (fun x : S => x.1.1) := Primrec.fst.comp Primrec.fst
  have hc : Primrec (fun x : S => x.1.2) := Primrec.snd.comp Primrec.fst
  have hm : Primrec (fun x : S => x.2.1) := Primrec.fst.comp Primrec.snd
  have ho : Primrec (fun x : S => x.2.2) := Primrec.snd.comp Primrec.snd
  have ha1 : Primrec (fun x : S => x.1.2.1) := Primrec.fst.comp hc
  have ha2 : Primrec (fun x : S => x.1.2.2.1) := Primrec.fst.comp (Primrec.snd.comp hc)
  have ha3 : Primrec (fun x : S => x.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hc))
  have ha4 : Primrec (fun x : S => x.1.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc)))
  have ha6 : Primrec (fun x : S => x.1.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc)))
  have hB : Primrec (fun x : S => x.1.1 ^ 6) := primrec_nat_pow.comp hp (Primrec.const 6)
  have hB2 : Primrec (fun x : S => x.1.1 ^ 6 * x.1.1 ^ 6) := Primrec.nat_mul.comp hB hB
  have hrN : Primrec (fun x : S => x.2.1 / (x.1.1 ^ 6 * x.1.1 ^ 6)) := Primrec.nat_div.comp hm hB2
  have hsN : Primrec (fun x : S => (x.2.1 / x.1.1 ^ 6) % x.1.1 ^ 6) :=
    Primrec.nat_mod.comp (Primrec.nat_div.comp hm hB) hB
  have htN : Primrec (fun x : S => x.2.1 % x.1.1 ^ 6) := Primrec.nat_mod.comp hm hB
  have hr : Primrec (fun x : S => Int.ofNat (x.2.1 / (x.1.1 ^ 6 * x.1.1 ^ 6))) :=
    primrec_int_ofNat.comp hrN
  have hs : Primrec (fun x : S => Int.ofNat ((x.2.1 / x.1.1 ^ 6) % x.1.1 ^ 6)) :=
    primrec_int_ofNat.comp hsN
  have ht : Primrec (fun x : S => Int.ofNat (x.2.1 % x.1.1 ^ 6)) :=
    primrec_int_ofNat.comp htN
  have iadd : ∀ {f g : S → ℤ}, Primrec f → Primrec g → Primrec (fun x => f x + g x) :=
    fun hf hg => primrec_int_add.comp hf hg
  have isub : ∀ {f g : S → ℤ}, Primrec f → Primrec g → Primrec (fun x => f x - g x) :=
    fun hf hg => primrec_int_sub.comp hf hg
  have imul : ∀ {f g : S → ℤ}, Primrec f → Primrec g → Primrec (fun x => f x * g x) :=
    fun hf hg => primrec_int_mul.comp hf hg
  have hnum1 : Primrec (fun x : S => num1 x.1.2 (Int.ofNat ((x.2.1 / x.1.1 ^ 6) % x.1.1 ^ 6))) :=
    iadd ha1 (imul (Primrec.const 2) hs)
  have hnum2 : Primrec (fun x : S =>
      num2 x.1.2 (Int.ofNat (x.2.1 / (x.1.1 ^ 6 * x.1.1 ^ 6)))
        (Int.ofNat ((x.2.1 / x.1.1 ^ 6) % x.1.1 ^ 6))) :=
    isub (iadd (isub ha2 (imul hs ha1)) (imul (Primrec.const 3) hr)) (imul hs hs)
  have hnum3 : Primrec (fun x : S =>
      num3 x.1.2 (Int.ofNat (x.2.1 / (x.1.1 ^ 6 * x.1.1 ^ 6)))
        (Int.ofNat (x.2.1 % x.1.1 ^ 6))) :=
    iadd (iadd ha3 (imul hr ha1)) (imul (Primrec.const 2) ht)
  have hnum4 : Primrec (fun x : S =>
      num4 x.1.2 (Int.ofNat (x.2.1 / (x.1.1 ^ 6 * x.1.1 ^ 6)))
        (Int.ofNat ((x.2.1 / x.1.1 ^ 6) % x.1.1 ^ 6))
        (Int.ofNat (x.2.1 % x.1.1 ^ 6))) :=
    isub (iadd (isub (iadd (isub ha4 (imul hs ha3)) (imul (imul (Primrec.const 2) hr) ha2))
      (imul (iadd ht (imul hr hs)) ha1)) (imul (imul (Primrec.const 3) hr) hr))
      (imul (imul (Primrec.const 2) hs) ht)
  have hnum6 : Primrec (fun x : S =>
      num6 x.1.2 (Int.ofNat (x.2.1 / (x.1.1 ^ 6 * x.1.1 ^ 6)))
        (Int.ofNat (x.2.1 % x.1.1 ^ 6))) :=
    isub (isub (isub (iadd (iadd (iadd ha6 (imul hr ha4)) (imul (imul hr hr) ha2))
      (imul (imul hr hr) hr)) (imul ht ha3)) (imul ht ht)) (imul (imul hr ht) ha1)
  have hp2 : Primrec (fun x : S => x.1.1 ^ 2) := primrec_nat_pow.comp hp (Primrec.const 2)
  have hp3 : Primrec (fun x : S => x.1.1 ^ 3) := primrec_nat_pow.comp hp (Primrec.const 3)
  have hp4 : Primrec (fun x : S => x.1.1 ^ 4) := primrec_nat_pow.comp hp (Primrec.const 4)
  have hcond : PrimrecPred (fun x : S =>
      (x.1.1 : ℤ) ∣ num1 x.1.2 (Int.ofNat ((x.2.1 / x.1.1 ^ 6) % x.1.1 ^ 6)) ∧
      ((x.1.1 ^ 2 : ℕ) : ℤ) ∣ num2 x.1.2 (Int.ofNat (x.2.1 / (x.1.1 ^ 6 * x.1.1 ^ 6)))
        (Int.ofNat ((x.2.1 / x.1.1 ^ 6) % x.1.1 ^ 6)) ∧
      ((x.1.1 ^ 3 : ℕ) : ℤ) ∣ num3 x.1.2 (Int.ofNat (x.2.1 / (x.1.1 ^ 6 * x.1.1 ^ 6)))
        (Int.ofNat (x.2.1 % x.1.1 ^ 6)) ∧
      ((x.1.1 ^ 4 : ℕ) : ℤ) ∣ num4 x.1.2 (Int.ofNat (x.2.1 / (x.1.1 ^ 6 * x.1.1 ^ 6)))
        (Int.ofNat ((x.2.1 / x.1.1 ^ 6) % x.1.1 ^ 6))
        (Int.ofNat (x.2.1 % x.1.1 ^ 6)) ∧
      ((x.1.1 ^ 6 : ℕ) : ℤ) ∣ num6 x.1.2 (Int.ofNat (x.2.1 / (x.1.1 ^ 6 * x.1.1 ^ 6)))
        (Int.ofNat (x.2.1 % x.1.1 ^ 6))) :=
    PrimrecPred.and (primrec_int_dvd_nat.comp hp hnum1)
      (PrimrecPred.and (primrec_int_dvd_nat.comp hp2 hnum2)
        (PrimrecPred.and (primrec_int_dvd_nat.comp hp3 hnum3)
          (PrimrecPred.and (primrec_int_dvd_nat.comp hp4 hnum4)
            (primrec_int_dvd_nat.comp hB hnum6))))
  have hshift : Primrec (fun x : S =>
      applyShift x.1.1 x.1.2 (x.2.1 / (x.1.1 ^ 6 * x.1.1 ^ 6))
        ((x.2.1 / x.1.1 ^ 6) % x.1.1 ^ 6) (x.2.1 % x.1.1 ^ 6)) :=
    (primrec_intDivNat.comp hnum1 hp).pair
      ((primrec_intDivNat.comp hnum2 hp2).pair
        ((primrec_intDivNat.comp hnum3 hp3).pair
          ((primrec_intDivNat.comp hnum4 hp4).pair
            (primrec_intDivNat.comp hnum6 hB))))
  have hnone : Primrec (fun x : S =>
      if (x.1.1 : ℤ) ∣ num1 x.1.2 (Int.ofNat ((x.2.1 / x.1.1 ^ 6) % x.1.1 ^ 6)) ∧
         ((x.1.1 ^ 2 : ℕ) : ℤ) ∣ num2 x.1.2 (Int.ofNat (x.2.1 / (x.1.1 ^ 6 * x.1.1 ^ 6)))
           (Int.ofNat ((x.2.1 / x.1.1 ^ 6) % x.1.1 ^ 6)) ∧
         ((x.1.1 ^ 3 : ℕ) : ℤ) ∣ num3 x.1.2 (Int.ofNat (x.2.1 / (x.1.1 ^ 6 * x.1.1 ^ 6)))
           (Int.ofNat (x.2.1 % x.1.1 ^ 6)) ∧
         ((x.1.1 ^ 4 : ℕ) : ℤ) ∣ num4 x.1.2 (Int.ofNat (x.2.1 / (x.1.1 ^ 6 * x.1.1 ^ 6)))
           (Int.ofNat ((x.2.1 / x.1.1 ^ 6) % x.1.1 ^ 6))
           (Int.ofNat (x.2.1 % x.1.1 ^ 6)) ∧
         ((x.1.1 ^ 6 : ℕ) : ℤ) ∣ num6 x.1.2 (Int.ofNat (x.2.1 / (x.1.1 ^ 6 * x.1.1 ^ 6)))
           (Int.ofNat (x.2.1 % x.1.1 ^ 6)) then
        some (applyShift x.1.1 x.1.2 (x.2.1 / (x.1.1 ^ 6 * x.1.1 ^ 6))
          ((x.2.1 / x.1.1 ^ 6) % x.1.1 ^ 6) (x.2.1 % x.1.1 ^ 6))
      else none) :=
    Primrec.ite hcond (Primrec.option_some.comp hshift) (Primrec.const none)
  have hstep : Primrec (fun x : S =>
      Option.casesOn (motive := fun _ => Option ZTuple5) x.2.2
        (if (x.1.1 : ℤ) ∣ num1 x.1.2 (Int.ofNat ((x.2.1 / x.1.1 ^ 6) % x.1.1 ^ 6)) ∧
            ((x.1.1 ^ 2 : ℕ) : ℤ) ∣ num2 x.1.2 (Int.ofNat (x.2.1 / (x.1.1 ^ 6 * x.1.1 ^ 6)))
              (Int.ofNat ((x.2.1 / x.1.1 ^ 6) % x.1.1 ^ 6)) ∧
            ((x.1.1 ^ 3 : ℕ) : ℤ) ∣ num3 x.1.2 (Int.ofNat (x.2.1 / (x.1.1 ^ 6 * x.1.1 ^ 6)))
              (Int.ofNat (x.2.1 % x.1.1 ^ 6)) ∧
            ((x.1.1 ^ 4 : ℕ) : ℤ) ∣ num4 x.1.2 (Int.ofNat (x.2.1 / (x.1.1 ^ 6 * x.1.1 ^ 6)))
              (Int.ofNat ((x.2.1 / x.1.1 ^ 6) % x.1.1 ^ 6))
              (Int.ofNat (x.2.1 % x.1.1 ^ 6)) ∧
            ((x.1.1 ^ 6 : ℕ) : ℤ) ∣ num6 x.1.2 (Int.ofNat (x.2.1 / (x.1.1 ^ 6 * x.1.1 ^ 6)))
              (Int.ofNat (x.2.1 % x.1.1 ^ 6)) then
          some (applyShift x.1.1 x.1.2 (x.2.1 / (x.1.1 ^ 6 * x.1.1 ^ 6))
            ((x.2.1 / x.1.1 ^ 6) % x.1.1 ^ 6) (x.2.1 % x.1.1 ^ 6))
        else none)
        some) :=
    Primrec.option_casesOn ho hnone (Primrec.option_some.comp Primrec.snd).to₂
  have hB3 : Primrec (fun pc : ℕ × ZTuple5 => pc.1 ^ 6 * pc.1 ^ 6 * pc.1 ^ 6) :=
    Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (primrec_nat_pow.comp Primrec.fst (Primrec.const 6))
        (primrec_nat_pow.comp Primrec.fst (Primrec.const 6)))
      (primrec_nat_pow.comp Primrec.fst (Primrec.const 6))
  have hrec : Primrec (fun pc : ℕ × ZTuple5 =>
      Nat.rec (motive := fun _ => Option ZTuple5) none
        (fun m acc => Option.casesOn (motive := fun _ => Option ZTuple5) acc
          (if (pc.1 : ℤ) ∣ num1 pc.2 (Int.ofNat ((m / pc.1 ^ 6) % pc.1 ^ 6)) ∧
              ((pc.1 ^ 2 : ℕ) : ℤ) ∣ num2 pc.2 (Int.ofNat (m / (pc.1 ^ 6 * pc.1 ^ 6)))
                (Int.ofNat ((m / pc.1 ^ 6) % pc.1 ^ 6)) ∧
              ((pc.1 ^ 3 : ℕ) : ℤ) ∣ num3 pc.2 (Int.ofNat (m / (pc.1 ^ 6 * pc.1 ^ 6)))
                (Int.ofNat (m % pc.1 ^ 6)) ∧
              ((pc.1 ^ 4 : ℕ) : ℤ) ∣ num4 pc.2 (Int.ofNat (m / (pc.1 ^ 6 * pc.1 ^ 6)))
                (Int.ofNat ((m / pc.1 ^ 6) % pc.1 ^ 6))
                (Int.ofNat (m % pc.1 ^ 6)) ∧
              ((pc.1 ^ 6 : ℕ) : ℤ) ∣ num6 pc.2 (Int.ofNat (m / (pc.1 ^ 6 * pc.1 ^ 6)))
                (Int.ofNat (m % pc.1 ^ 6)) then
            some (applyShift pc.1 pc.2 (m / (pc.1 ^ 6 * pc.1 ^ 6))
              ((m / pc.1 ^ 6) % pc.1 ^ 6) (m % pc.1 ^ 6))
          else none)
          some)
        (pc.1 ^ 6 * pc.1 ^ 6 * pc.1 ^ 6)) :=
    Primrec.nat_rec' hB3 (Primrec.const none) hstep.to₂
  exact (Primrec.option_casesOn hrec Primrec.snd Primrec.snd.to₂).of_eq fun pc => by
    unfold stepReduce
    have hstep_eq :
        (fun m (acc : Option ZTuple5) => Option.casesOn (motive := fun _ => Option ZTuple5) acc
          (if (pc.1 : ℤ) ∣ num1 pc.2 (Int.ofNat ((m / pc.1 ^ 6) % pc.1 ^ 6)) ∧
              ((pc.1 ^ 2 : ℕ) : ℤ) ∣ num2 pc.2 (Int.ofNat (m / (pc.1 ^ 6 * pc.1 ^ 6)))
                (Int.ofNat ((m / pc.1 ^ 6) % pc.1 ^ 6)) ∧
              ((pc.1 ^ 3 : ℕ) : ℤ) ∣ num3 pc.2 (Int.ofNat (m / (pc.1 ^ 6 * pc.1 ^ 6)))
                (Int.ofNat (m % pc.1 ^ 6)) ∧
              ((pc.1 ^ 4 : ℕ) : ℤ) ∣ num4 pc.2 (Int.ofNat (m / (pc.1 ^ 6 * pc.1 ^ 6)))
                (Int.ofNat ((m / pc.1 ^ 6) % pc.1 ^ 6))
                (Int.ofNat (m % pc.1 ^ 6)) ∧
              ((pc.1 ^ 6 : ℕ) : ℤ) ∣ num6 pc.2 (Int.ofNat (m / (pc.1 ^ 6 * pc.1 ^ 6)))
                (Int.ofNat (m % pc.1 ^ 6)) then
            some (applyShift pc.1 pc.2 (m / (pc.1 ^ 6 * pc.1 ^ 6))
              ((m / pc.1 ^ 6) % pc.1 ^ 6) (m % pc.1 ^ 6))
          else none)
          some) =
        (fun m (acc : Option ZTuple5) => match acc with
          | some c' => some c'
          | none =>
            if (pc.1 : ℤ) ∣ num1 pc.2 (Int.ofNat ((m / pc.1 ^ 6) % pc.1 ^ 6)) ∧
               ((pc.1 ^ 2 : ℕ) : ℤ) ∣ num2 pc.2 (Int.ofNat (m / (pc.1 ^ 6 * pc.1 ^ 6)))
                 (Int.ofNat ((m / pc.1 ^ 6) % pc.1 ^ 6)) ∧
               ((pc.1 ^ 3 : ℕ) : ℤ) ∣ num3 pc.2 (Int.ofNat (m / (pc.1 ^ 6 * pc.1 ^ 6)))
                 (Int.ofNat (m % pc.1 ^ 6)) ∧
               ((pc.1 ^ 4 : ℕ) : ℤ) ∣ num4 pc.2 (Int.ofNat (m / (pc.1 ^ 6 * pc.1 ^ 6)))
                 (Int.ofNat ((m / pc.1 ^ 6) % pc.1 ^ 6))
                 (Int.ofNat (m % pc.1 ^ 6)) ∧
               ((pc.1 ^ 6 : ℕ) : ℤ) ∣ num6 pc.2 (Int.ofNat (m / (pc.1 ^ 6 * pc.1 ^ 6)))
                 (Int.ofNat (m % pc.1 ^ 6)) then
              some (applyShift pc.1 pc.2 (m / (pc.1 ^ 6 * pc.1 ^ 6))
                ((m / pc.1 ^ 6) % pc.1 ^ 6) (m % pc.1 ^ 6))
            else none) := by
      funext m acc; cases acc <;> rfl
    dsimp only
    rw [hstep_eq]
    cases Nat.rec (motive := fun _ => Option ZTuple5) none _ (pc.1 ^ 6 * pc.1 ^ 6 * pc.1 ^ 6) <;> rfl

/-- Iterate `stepReduce` enough times to reach a `p`-minimal integral model. -/
def minModel (p : ℕ) (c : ZTuple5) : ZTuple5 :=
  Nat.rec (motive := fun _ => ZTuple5) c (fun _ acc => stepReduce p acc) (zDisc c).natAbs

private lemma primrec_minModel : Primrec₂ minModel :=
  Primrec.nat_rec' (primrec_int_natAbs.comp (primrec_zDisc.comp Primrec.snd)) Primrec.snd
    (primrec_stepReduce.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd)).to₂

/-! ### Correctness of `minModel` -/

private lemma applyShift_smul {p : ℕ} (hp : 0 < p) {c : ZTuple5} {r s t : ℕ}
    (hok : shiftOK p c r s t) :
    let u : ℚˣ := Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne')
    (zCurveOf (applyShift p c r s t)).baseChange ℚ =
      (⟨u, (r : ℚ), (s : ℚ), (t : ℚ)⟩ : VariableChange ℚ) • (zCurveOf c).baseChange ℚ := by
  obtain ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩, ⟨k3, hk3⟩, ⟨k4, hk4⟩, ⟨k6, hk6⟩⟩ := hok
  have hp2 : 0 < p ^ 2 := by positivity
  have hp3 : 0 < p ^ 3 := by positivity
  have hp4 : 0 < p ^ 4 := by positivity
  have hp6 : 0 < p ^ 6 := by positivity
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  ext
  all_goals
    simp only [zCurveOf, applyShift, baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, Units.val_inv_eq_inv_val, Units.val_mk0, eq_intCast]
  · rw [hk1, intDivNat_mul_left hp k1]
    have hq : ((p : ℚ) * (k1 : ℚ)) = (c.1 : ℚ) + 2 * (s : ℚ) := by
      exact_mod_cast hk1.symm
    field_simp; linarith
  · rw [hk2, intDivNat_mul_left hp2 k2]
    have hq : ((p : ℚ) ^ 2 * (k2 : ℚ)) =
        (c.2.1 : ℚ) - (s : ℚ) * (c.1 : ℚ) + 3 * (r : ℚ) - (s : ℚ) ^ 2 := by
      have := congrArg (Int.cast (R := ℚ)) hk2.symm
      simpa [num2, sq] using this
    field_simp; linarith
  · rw [hk3, intDivNat_mul_left hp3 k3]
    have hq : ((p : ℚ) ^ 3 * (k3 : ℚ)) =
        (c.2.2.1 : ℚ) + (r : ℚ) * (c.1 : ℚ) + 2 * (t : ℚ) := by
      have := congrArg (Int.cast (R := ℚ)) hk3.symm
      simpa [num3] using this
    field_simp; linarith
  · rw [hk4, intDivNat_mul_left hp4 k4]
    have hq : ((p : ℚ) ^ 4 * (k4 : ℚ)) =
        (c.2.2.2.1 : ℚ) - (s : ℚ) * (c.2.2.1 : ℚ) + 2 * (r : ℚ) * (c.2.1 : ℚ) -
        ((t : ℚ) + (r : ℚ) * (s : ℚ)) * (c.1 : ℚ) + 3 * (r : ℚ) ^ 2 - 2 * (s : ℚ) * (t : ℚ) := by
      have := congrArg (Int.cast (R := ℚ)) hk4.symm
      simp only [num4, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_sub, Int.cast_add,
        Int.cast_natCast, Int.cast_ofNat, Int.cast_pow, Nat.cast_pow] at this
      linear_combination this
    field_simp; linarith
  · rw [hk6, intDivNat_mul_left hp6 k6]
    have hq : ((p : ℚ) ^ 6 * (k6 : ℚ)) =
        (c.2.2.2.2 : ℚ) + (r : ℚ) * (c.2.2.2.1 : ℚ) + (r : ℚ) ^ 2 * (c.2.1 : ℚ) + (r : ℚ) ^ 3 -
        (t : ℚ) * (c.2.2.1 : ℚ) - (t : ℚ) ^ 2 - (r : ℚ) * (t : ℚ) * (c.1 : ℚ) := by
      have := congrArg (Int.cast (R := ℚ)) hk6.symm
      simpa [num6, sq, pow_succ] using this
    field_simp; linarith

private lemma stepReduce_spec {p : ℕ} (hp : Nat.Prime p) (c : ZTuple5) :
    (stepReduce p c = c ∧ ∀ r s t : ℕ, r < p ^ 6 → s < p ^ 6 → t < p ^ 6 → ¬ shiftOK p c r s t) ∨
    (∃ r s t : ℕ, shiftOK p c r s t ∧ stepReduce p c = applyShift p c r s t) := by
  let B := p ^ 6
  have hB : 0 < B := pow_pos hp.pos 6
  let check : ℕ → Option ZTuple5 := fun m =>
    let r := m / (B * B)
    let s := (m / B) % B
    let t := m % B
    if (p : ℤ) ∣ num1 c (Int.ofNat s) ∧
       ((p ^ 2 : ℕ) : ℤ) ∣ num2 c (Int.ofNat r) (Int.ofNat s) ∧
       ((p ^ 3 : ℕ) : ℤ) ∣ num3 c (Int.ofNat r) (Int.ofNat t) ∧
       ((p ^ 4 : ℕ) : ℤ) ∣ num4 c (Int.ofNat r) (Int.ofNat s) (Int.ofNat t) ∧
       ((p ^ 6 : ℕ) : ℤ) ∣ num6 c (Int.ofNat r) (Int.ofNat t) then
      some (applyShift p c r s t)
    else none
  let recF : ℕ → Option ZTuple5 := fun n =>
    Nat.rec (motive := fun _ => Option ZTuple5) none
      (fun m acc => match acc with | some c' => some c' | none => check m) n
  have hrec : ∀ n, (recF n = none ∧ ∀ m < n, check m = none) ∨
      (∃ m < n, ∃ c', check m = some c' ∧ recF n = some c') := by
    intro n
    induction n with
    | zero => exact Or.inl ⟨rfl, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
    | succ k ih =>
      have hstep : recF (k + 1) = match recF k with | some c' => some c' | none => check k := rfl
      rcases ih with ⟨hn, hall⟩ | ⟨m, hm, c', hcm, hrk⟩
      · rw [hstep, hn]
        cases hck : check k with
        | none =>
          refine Or.inl ⟨rfl, fun m hm => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
          · exact hall m hlt
          · exact hck
        | some c' =>
          exact Or.inr ⟨k, Nat.lt_succ_self k, c', hck, rfl⟩
      · refine Or.inr ⟨m, Nat.lt_succ_of_lt hm, c', hcm, ?_⟩
        rw [hstep, hrk]
  rcases hrec (B * B * B) with ⟨hn, hall⟩ | ⟨m, _, c', hcm, hres⟩
  · refine Or.inl ⟨?_, fun r s t hr hs ht hok => ?_⟩
    · change (recF (B * B * B)).getD c = c
      rw [hn]; rfl
    · let m := r * (B * B) + s * B + t
      have hm_lt : m < B * B * B := by
        have h1 : s * B + t < B * B := by
          have hs1 : s + 1 ≤ B := hs
          calc s * B + t < s * B + B := Nat.add_lt_add_left ht _
            _ = (s + 1) * B := by ring
            _ ≤ B * B := Nat.mul_le_mul_right B hs1
        have hr1 : r + 1 ≤ B := hr
        calc m = r * (B * B) + (s * B + t) := by ring
          _ < r * (B * B) + B * B := Nat.add_lt_add_left h1 _
          _ = (r + 1) * (B * B) := by ring
          _ ≤ B * (B * B) := Nat.mul_le_mul_right (B * B) hr1
          _ = B * B * B := by ring
      have hB2 : 0 < B * B := Nat.mul_pos hB hB
      have hst : s * B + t < B * B := by
        calc s * B + t < s * B + B := Nat.add_lt_add_left ht _
          _ = (s + 1) * B := by ring
          _ ≤ B * B := Nat.mul_le_mul_right B hs
      have hmr : m / (B * B) = r := by
        have : m = (s * B + t) + B * B * r := by dsimp [m]; ring
        rw [this, Nat.add_mul_div_left _ _ hB2, Nat.div_eq_of_lt hst, zero_add]
      have hms : (m / B) % B = s := by
        have h1 : m = t + B * (r * B + s) := by dsimp [m]; ring
        rw [h1, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt ht, zero_add,
          Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs]
      have hmt : m % B = t := by
        have h1 : m = t + B * (r * B + s) := by dsimp [m]; ring
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
      have hnone := hall m hm_lt
      dsimp only [check] at hnone
      rw [hmr, hms, hmt] at hnone
      unfold shiftOK at hok
      rw [ite_eq_left hok] at hnone
      cases hnone
  · refine Or.inr ⟨m / (B * B), (m / B) % B, m % B, ?_, ?_⟩
    · dsimp only [check] at hcm
      split_ifs at hcm with hok
      exact hok
    · change (recF (B * B * B)).getD c = _
      rw [hres]
      dsimp only [check] at hcm
      split_ifs at hcm with hok
      injection hcm with hEq
      exact hEq.symm

/-! ### p-adic minimality from failure of one-step reduction -/

section PadicMinimal

variable {p : ℕ} [Fact p.Prime]

private lemma r_s_t_integral_of_u_padic {W W' : WeierstrassCurve ℚ_[p]}
    [IsIntegral ℤ_[p] W] [IsIntegral ℤ_[p] W']
    {C : VariableChange ℚ_[p]} (hC : C • W = W') {u₀ : ℤ_[p]} (hu : (u₀ : ℚ_[p]) = C.u) :
    (∃ r₀ : ℤ_[p], (r₀ : ℚ_[p]) = C.r) ∧
    (∃ s₀ : ℤ_[p], (s₀ : ℚ_[p]) = C.s) ∧
    (∃ t₀ : ℤ_[p], (t₀ : ℚ_[p]) = C.t) := by
  have hr : ∃ r₀ : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] r₀ = C.r := by
    refine IsIntegrallyClosed.isIntegral_iff.mp
      ⟨Polynomial.X ^ 4 - Polynomial.C (integralModel ℤ_[p] W).b₄ * Polynomial.X ^ 2 -
        Polynomial.C (u₀ ^ 6 * (integralModel ℤ_[p] W').b₆ +
          2 * (integralModel ℤ_[p] W).b₆) * Polynomial.X -
        Polynomial.C ((integralModel ℤ_[p] W).b₈ - u₀ ^ 8 * (integralModel ℤ_[p] W').b₈),
        by monicity!, ?_⟩
    simp [map_ofNat, hu, ← hC, integralModel_b₄_eq, integralModel_b₆_eq,
      integralModel_b₈_eq, variableChange_b₆, variableChange_b₈]
    ring1
  obtain ⟨r₀, hr₀⟩ := hr
  have hs : ∃ s₀ : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] s₀ = C.s := by
    refine IsIntegrallyClosed.isIntegral_iff.mp
      ⟨Polynomial.X ^ 2 + Polynomial.C (integralModel ℤ_[p] W).a₁ * Polynomial.X +
        Polynomial.C (u₀ ^ 2 * (integralModel ℤ_[p] W').a₂ -
          (integralModel ℤ_[p] W).a₂ - 3 * r₀), by monicity!, ?_⟩
    simp [map_ofNat, hu, hr₀, ← hC, integralModel_a₁_eq, integralModel_a₂_eq, variableChange_a₂]
    ring1
  have ht : ∃ t₀ : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] t₀ = C.t := by
    refine IsIntegrallyClosed.isIntegral_iff.mp
      ⟨Polynomial.X ^ 2 +
        Polynomial.C ((integralModel ℤ_[p] W).a₃ + r₀ * (integralModel ℤ_[p] W).a₁) *
          Polynomial.X +
        Polynomial.C (u₀ ^ 6 * (integralModel ℤ_[p] W').a₆ - (integralModel ℤ_[p] W).a₆ -
          r₀ * (integralModel ℤ_[p] W).a₄ - r₀ ^ 2 * (integralModel ℤ_[p] W).a₂ - r₀ ^ 3),
        by monicity!, ?_⟩
    simp [hu, hr₀, ← hC, integralModel_a₁_eq, integralModel_a₂_eq, integralModel_a₃_eq,
      integralModel_a₄_eq, integralModel_a₆_eq, variableChange_a₆]
    ring1
  exact ⟨⟨r₀, hr₀⟩, hs, ht⟩

private lemma p_dvd_of_val_lt_one {x : ℚ_[p]}
    (hx : (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] x < 1) :
    ∃ u₀ : ℤ_[p], (u₀ : ℚ_[p]) = x ∧ (p : ℤ_[p]) ∣ u₀ := by
  by_cases hx0 : x = 0
  · exact ⟨0, by simp [hx0], dvd_zero _⟩
  have hmem : ∃ u₀ : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] u₀ = x := by
    rcases ValuationRing.isInteger_or_isInteger (R := ℤ_[p]) x with h | h
    · exact h
    · exfalso
      obtain ⟨w₀, hw₀⟩ := h
      have hw_le : (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] x⁻¹ ≤ 1 := by
        rw [← hw₀]
        exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ w₀
      rw [map_inv₀] at hw_le
      have hge : 1 ≤ (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] x :=
        (inv_le_one_iff₀.mp hw_le).resolve_left (by simp [hx0])
      exact not_lt_of_ge hge hx
  obtain ⟨u₀, hu₀⟩ := hmem
  have hmax : u₀ ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    change u₀ ∈ (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).asIdeal
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := ℚ_[p])
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p])]
    change (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] (algebraMap ℤ_[p] ℚ_[p] u₀) < 1
    rw [hu₀]
    exact hx
  have hnu : ¬ IsUnit u₀ := fun hu =>
    (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top (Ideal.eq_top_of_isUnit_mem _ hmax hu)
  by_cases hu0 : u₀ = 0
  · exact ⟨0, by simpa [hu0] using hu₀, dvd_zero _⟩
  · obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hu0 PadicInt.irreducible_p
    have hn1 : 1 ≤ n := by
      by_contra h0
      have hnz : n = 0 := by omega
      subst hnz
      rw [pow_zero] at hn
      exact hnu (associated_one_iff_isUnit.mp hn)
    obtain ⟨w, hw⟩ := hn.symm.dvd
    refine ⟨u₀, hu₀, ?_⟩
    rw [hw]
    exact dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ_[p]) (by omega)) _

private lemma int_dvd_of_padic_dvd {j : ℕ} {expr : ℤ_[p]} {n : ℤ}
    (hmod : PadicInt.toZModPow j expr = (n : ZMod (p ^ j)))
    (hdvd : (p : ℤ_[p]) ^ j ∣ expr) :
    ((p ^ j : ℕ) : ℤ) ∣ n := by
  have hzero : PadicInt.toZModPow j expr = 0 := by
    obtain ⟨w, rfl⟩ := hdvd
    rw [map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  rw [hmod] at hzero
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd n (p ^ j)).mp hzero

private lemma minimal_of_no_step {c : ZTuple5} (hΔ : zDisc c ≠ 0)
    (hno : ∀ r s t : ℕ, r < p ^ 6 → s < p ^ 6 → t < p ^ 6 → ¬ shiftOK p c r s t) :
    IsMinimal ℤ_[p] ((zCurveOf c).baseChange ℚ_[p]) := by
  have hp : Nat.Prime p := Fact.out
  let W : WeierstrassCurve ℚ_[p] := (zCurveOf c).baseChange ℚ_[p]
  have hWint : IsIntegral ℤ_[p] W := by
    refine ⟨⟨(zCurveOf c).map (Int.castRingHom ℤ_[p]), ?_⟩⟩
    ext <;> simp [W, zCurveOf, baseChange]
  have hWΔ0 : W.Δ ≠ 0 := by
    rw [show W.Δ = ((zCurveOf c).Δ : ℚ_[p]) by simp [W, baseChange]]
    rw [← zDisc_eq]
    exact Int.cast_ne_zero.mpr hΔ
  refine ⟨⟨by simpa using hWint, ?_⟩⟩
  intro C hCint
  by_contra hlt
  push Not at hlt
  have hWint' : IsIntegral ℤ_[p] (C • W) := hCint
  have hval_lt : (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] W.Δ <
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] (C • W).Δ := by
    have h1 := valuation_Δ_aux_eq_of_isIntegral (R := ℤ_[p]) W
    have h2 := valuation_Δ_aux_eq_of_isIntegral (R := ℤ_[p]) (C • W)
    have hlt' : valuation_Δ_aux ℤ_[p] W < valuation_Δ_aux ℤ_[p] (C • W) := by
      simpa [one_smul, W] using hlt.2
    rw [← h1, ← h2]
    exact hlt'
  have hu_lt : (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] (C.u : ℚ_[p]) < 1 := by
    by_contra hge
    push Not at hge
    rw [variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀] at hval_lt
    have hinv : ((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] (C.u : ℚ_[p]))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ hge
    have hpow : (((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] (C.u : ℚ_[p]))⁻¹) ^ 12 ≤ 1 :=
      pow_le_one₀ zero_le hinv
    have hmul : (((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] (C.u : ℚ_[p]))⁻¹) ^ 12 *
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] W.Δ ≤
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] W.Δ := by
      simpa using mul_le_mul_of_nonneg_right hpow zero_le
    exact not_lt_of_ge hmul hval_lt
  obtain ⟨u₀, hu₀, hpu₀⟩ := p_dvd_of_val_lt_one hu_lt
  obtain ⟨⟨r₀, hr₀⟩, ⟨s₀, hs₀⟩, ⟨t₀, ht₀⟩⟩ :=
    r_s_t_integral_of_u_padic (W := W) (W' := C • W) rfl hu₀
  let W'int := integralModel ℤ_[p] (C • W)
  have hcoe_inj : Function.Injective (algebraMap ℤ_[p] ℚ_[p]) :=
    IsFractionRing.injective ℤ_[p] ℚ_[p]
  have hd1 : (p : ℤ_[p]) ∣ ((c.1 : ℤ_[p]) + 2 * s₀) := by
    have h1 : (u₀ : ℚ_[p]) * ((W'int.a₁ : ℤ_[p]) : ℚ_[p]) = (c.1 : ℚ_[p]) + 2 * (s₀ : ℚ_[p]) := by
      have ha := integralModel_a₁_eq ℤ_[p] (C • W)
      change (W'int.a₁ : ℚ_[p]) = (C • W).a₁ at ha
      rw [ha, variableChange_a₁, hu₀, hs₀]
      simp [W, zCurveOf, baseChange]
    have h1' : u₀ * W'int.a₁ = (c.1 : ℤ_[p]) + 2 * s₀ := hcoe_inj (by push_cast; exact h1)
    exact dvd_trans hpu₀ ⟨W'int.a₁, h1'.symm⟩
  have hd2 : (p : ℤ_[p]) ^ 2 ∣ ((c.2.1 : ℤ_[p]) - s₀ * (c.1 : ℤ_[p]) + 3 * r₀ - s₀ * s₀) := by
    have h2 : (u₀ : ℚ_[p]) ^ 2 * ((W'int.a₂ : ℤ_[p]) : ℚ_[p]) =
        (c.2.1 : ℚ_[p]) - (s₀ : ℚ_[p]) * (c.1 : ℚ_[p]) + 3 * (r₀ : ℚ_[p]) -
        (s₀ : ℚ_[p]) * (s₀ : ℚ_[p]) := by
      have ha := integralModel_a₂_eq ℤ_[p] (C • W)
      change (W'int.a₂ : ℚ_[p]) = (C • W).a₂ at ha
      rw [ha, variableChange_a₂, hu₀, hr₀, hs₀]
      simp only [W, zCurveOf, baseChange, map_a₁, map_a₂, Units.val_inv_eq_inv_val, eq_intCast]
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ C.u.ne_zero, one_pow, one_mul, sq]
    have h2' : u₀ ^ 2 * W'int.a₂ = (c.2.1 : ℤ_[p]) - s₀ * (c.1 : ℤ_[p]) + 3 * r₀ - s₀ * s₀ :=
      hcoe_inj (by push_cast; exact h2)
    exact dvd_trans (pow_dvd_pow_of_dvd hpu₀ 2) ⟨W'int.a₂, h2'.symm⟩
  have hd3 : (p : ℤ_[p]) ^ 3 ∣ ((c.2.2.1 : ℤ_[p]) + r₀ * (c.1 : ℤ_[p]) + 2 * t₀) := by
    have h3 : (u₀ : ℚ_[p]) ^ 3 * ((W'int.a₃ : ℤ_[p]) : ℚ_[p]) =
        (c.2.2.1 : ℚ_[p]) + (r₀ : ℚ_[p]) * (c.1 : ℚ_[p]) + 2 * (t₀ : ℚ_[p]) := by
      have ha := integralModel_a₃_eq ℤ_[p] (C • W)
      change (W'int.a₃ : ℚ_[p]) = (C • W).a₃ at ha
      rw [ha, variableChange_a₃, hu₀, hr₀, ht₀]
      simp only [W, zCurveOf, baseChange, map_a₁, map_a₃, Units.val_inv_eq_inv_val, eq_intCast]
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ C.u.ne_zero, one_pow, one_mul]
    have h3' : u₀ ^ 3 * W'int.a₃ = (c.2.2.1 : ℤ_[p]) + r₀ * (c.1 : ℤ_[p]) + 2 * t₀ :=
      hcoe_inj (by push_cast; exact h3)
    exact dvd_trans (pow_dvd_pow_of_dvd hpu₀ 3) ⟨W'int.a₃, h3'.symm⟩
  have hd4 : (p : ℤ_[p]) ^ 4 ∣
      ((c.2.2.2.1 : ℤ_[p]) - s₀ * (c.2.2.1 : ℤ_[p]) + 2 * r₀ * (c.2.1 : ℤ_[p]) -
        (t₀ + r₀ * s₀) * (c.1 : ℤ_[p]) + 3 * r₀ * r₀ - 2 * s₀ * t₀) := by
    have h4 : (u₀ : ℚ_[p]) ^ 4 * ((W'int.a₄ : ℤ_[p]) : ℚ_[p]) =
        (c.2.2.2.1 : ℚ_[p]) - (s₀ : ℚ_[p]) * (c.2.2.1 : ℚ_[p]) +
        2 * (r₀ : ℚ_[p]) * (c.2.1 : ℚ_[p]) -
        ((t₀ : ℚ_[p]) + (r₀ : ℚ_[p]) * (s₀ : ℚ_[p])) * (c.1 : ℚ_[p]) +
        3 * (r₀ : ℚ_[p]) * (r₀ : ℚ_[p]) - 2 * (s₀ : ℚ_[p]) * (t₀ : ℚ_[p]) := by
      have ha := integralModel_a₄_eq ℤ_[p] (C • W)
      change (W'int.a₄ : ℚ_[p]) = (C • W).a₄ at ha
      rw [ha, variableChange_a₄, hu₀, hr₀, hs₀, ht₀]
      simp only [W, zCurveOf, baseChange, map_a₁, map_a₂, map_a₃, map_a₄,
        Units.val_inv_eq_inv_val, eq_intCast]
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ C.u.ne_zero, one_pow, one_mul]
      ring
    have h4' : u₀ ^ 4 * W'int.a₄ =
        (c.2.2.2.1 : ℤ_[p]) - s₀ * (c.2.2.1 : ℤ_[p]) + 2 * r₀ * (c.2.1 : ℤ_[p]) -
        (t₀ + r₀ * s₀) * (c.1 : ℤ_[p]) + 3 * r₀ * r₀ - 2 * s₀ * t₀ :=
      hcoe_inj (by push_cast; exact h4)
    exact dvd_trans (pow_dvd_pow_of_dvd hpu₀ 4) ⟨W'int.a₄, h4'.symm⟩
  have hd6 : (p : ℤ_[p]) ^ 6 ∣
      ((c.2.2.2.2 : ℤ_[p]) + r₀ * (c.2.2.2.1 : ℤ_[p]) + r₀ * r₀ * (c.2.1 : ℤ_[p]) +
        r₀ * r₀ * r₀ - t₀ * (c.2.2.1 : ℤ_[p]) - t₀ * t₀ - r₀ * t₀ * (c.1 : ℤ_[p])) := by
    have h6 : (u₀ : ℚ_[p]) ^ 6 * ((W'int.a₆ : ℤ_[p]) : ℚ_[p]) =
        (c.2.2.2.2 : ℚ_[p]) + (r₀ : ℚ_[p]) * (c.2.2.2.1 : ℚ_[p]) +
        (r₀ : ℚ_[p]) * (r₀ : ℚ_[p]) * (c.2.1 : ℚ_[p]) +
        (r₀ : ℚ_[p]) * (r₀ : ℚ_[p]) * (r₀ : ℚ_[p]) -
        (t₀ : ℚ_[p]) * (c.2.2.1 : ℚ_[p]) - (t₀ : ℚ_[p]) * (t₀ : ℚ_[p]) -
        (r₀ : ℚ_[p]) * (t₀ : ℚ_[p]) * (c.1 : ℚ_[p]) := by
      have ha := integralModel_a₆_eq ℤ_[p] (C • W)
      change (W'int.a₆ : ℚ_[p]) = (C • W).a₆ at ha
      rw [ha, variableChange_a₆, hu₀, hr₀, ht₀]
      simp only [W, zCurveOf, baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
        Units.val_inv_eq_inv_val, eq_intCast]
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ C.u.ne_zero, one_pow, one_mul]
      ring
    have h6' : u₀ ^ 6 * W'int.a₆ =
        (c.2.2.2.2 : ℤ_[p]) + r₀ * (c.2.2.2.1 : ℤ_[p]) + r₀ * r₀ * (c.2.1 : ℤ_[p]) +
        r₀ * r₀ * r₀ - t₀ * (c.2.2.1 : ℤ_[p]) - t₀ * t₀ - r₀ * t₀ * (c.1 : ℤ_[p]) :=
      hcoe_inj (by push_cast; exact h6)
    exact dvd_trans (pow_dvd_pow_of_dvd hpu₀ 6) ⟨W'int.a₆, h6'.symm⟩
  let r := r₀.appr 6
  let s := s₀.appr 6
  let t := t₀.appr 6
  have hr_lt : r < p ^ 6 := PadicInt.appr_lt r₀ 6
  have hs_lt : s < p ^ 6 := PadicInt.appr_lt s₀ 6
  have ht_lt : t < p ^ 6 := PadicInt.appr_lt t₀ 6
  have hmod : ∀ (x : ℤ_[p]) (j : ℕ), j ≤ 6 →
      PadicInt.toZModPow j x = ((x.appr 6 : ℕ) : ZMod (p ^ j)) := by
    intro x j hj
    have hc := PadicInt.cast_toZModPow j 6 hj x
    rw [← hc]
    change ZMod.castHom (pow_dvd_pow p hj) (ZMod (p ^ j)) ((x.appr 6 : ℕ) : ZMod (p ^ 6)) = _
    rw [map_natCast]
  apply hno r s t hr_lt hs_lt ht_lt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 := int_dvd_of_padic_dvd (j := 1)
      (expr := (c.1 : ℤ_[p]) + 2 * s₀)
      (n := num1 c (Int.ofNat s))
      (by simp [num1, map_ofNat, hmod s₀ 1 (by decide), Int.ofNat_eq_natCast, s])
      (by simpa using hd1)
    simpa using h1
  · exact int_dvd_of_padic_dvd (j := 2)
      (expr := (c.2.1 : ℤ_[p]) - s₀ * (c.1 : ℤ_[p]) + 3 * r₀ - s₀ * s₀)
      (n := num2 c (Int.ofNat r) (Int.ofNat s))
      (by simp [num2, map_ofNat, hmod r₀ 2 (by decide), hmod s₀ 2 (by decide),
        Int.ofNat_eq_natCast, r, s])
      hd2
  · exact int_dvd_of_padic_dvd (j := 3)
      (expr := (c.2.2.1 : ℤ_[p]) + r₀ * (c.1 : ℤ_[p]) + 2 * t₀)
      (n := num3 c (Int.ofNat r) (Int.ofNat t))
      (by simp [num3, map_ofNat, hmod r₀ 3 (by decide), hmod t₀ 3 (by decide),
        Int.ofNat_eq_natCast, r, t])
      hd3
  · exact int_dvd_of_padic_dvd (j := 4)
      (expr := (c.2.2.2.1 : ℤ_[p]) - s₀ * (c.2.2.1 : ℤ_[p]) + 2 * r₀ * (c.2.1 : ℤ_[p]) -
        (t₀ + r₀ * s₀) * (c.1 : ℤ_[p]) + 3 * r₀ * r₀ - 2 * s₀ * t₀)
      (n := num4 c (Int.ofNat r) (Int.ofNat s) (Int.ofNat t))
      (by simp [num4, map_ofNat, hmod r₀ 4 (by decide), hmod s₀ 4 (by decide),
        hmod t₀ 4 (by decide), Int.ofNat_eq_natCast, r, s, t])
      hd4
  · exact int_dvd_of_padic_dvd (j := 6)
      (expr := (c.2.2.2.2 : ℤ_[p]) + r₀ * (c.2.2.2.1 : ℤ_[p]) + r₀ * r₀ * (c.2.1 : ℤ_[p]) +
        r₀ * r₀ * r₀ - t₀ * (c.2.2.1 : ℤ_[p]) - t₀ * t₀ - r₀ * t₀ * (c.1 : ℤ_[p]))
      (n := num6 c (Int.ofNat r) (Int.ofNat t))
      (by simp [num6, map_ofNat, hmod r₀ 6 (by decide), hmod t₀ 6 (by decide),
        Int.ofNat_eq_natCast, r, t])
      hd6

private lemma minModel_spec (c : ZTuple5) (hΔ : zDisc c ≠ 0) :
    (∃ C : VariableChange ℚ, (zCurveOf (minModel p c)).baseChange ℚ = C • (zCurveOf c).baseChange ℚ) ∧
    IsMinimal ℤ_[p] ((zCurveOf (minModel p c)).baseChange ℚ_[p]) := by
  have hp : Nat.Prime p := Fact.out
  let g : ℕ → ZTuple5 := fun k => Nat.rec (motive := fun _ => ZTuple5) c (fun _ acc => stepReduce p acc) k
  have hstep_smul : ∀ k, (∃ C : VariableChange ℚ,
      (zCurveOf (g k)).baseChange ℚ = C • (zCurveOf c).baseChange ℚ) ∧ zDisc (g k) ≠ 0 := by
    intro k
    induction k with
    | zero => exact ⟨⟨1, by simp [g]⟩, hΔ⟩
    | succ k ih =>
      obtain ⟨⟨C, hC⟩, hDk⟩ := ih
      rcases stepReduce_spec hp (g k) with ⟨heq, _⟩ | ⟨r, s, t, hok, heq⟩
      · refine ⟨⟨C, ?_⟩, ?_⟩
        · change (zCurveOf (stepReduce p (g k))).baseChange ℚ = _; rw [heq]; exact hC
        · change zDisc (stepReduce p (g k)) ≠ 0; rw [heq]; exact hDk
      · have hsm := applyShift_smul hp.pos hok
        let u : ℚˣ := Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)
        let C' : VariableChange ℚ := ⟨u, (r : ℚ), (s : ℚ), (t : ℚ)⟩
        refine ⟨⟨C' * C, ?_⟩, ?_⟩
        · change (zCurveOf (stepReduce p (g k))).baseChange ℚ = _
          rw [heq, hsm, hC, mul_smul]
        · intro h0
          have hq0 : ((zCurveOf (stepReduce p (g k))).baseChange ℚ).Δ = 0 := by
            rw [show ((zCurveOf (stepReduce p (g k))).baseChange ℚ).Δ =
                ((zCurveOf (stepReduce p (g k))).Δ : ℚ) by simp [baseChange]]
            rw [← zDisc_eq, h0, Int.cast_zero]
          rw [heq, hsm, variableChange_Δ] at hq0
          have hne : ((zCurveOf (g k)).baseChange ℚ).Δ ≠ 0 := by
            rw [show ((zCurveOf (g k)).baseChange ℚ).Δ = ((zCurveOf (g k)).Δ : ℚ) by simp [baseChange]]
            rw [← zDisc_eq]
            exact Int.cast_ne_zero.mpr hDk
          have hu0 : (C'.u⁻¹ : ℚ) ^ 12 ≠ 0 := pow_ne_zero 12 C'.u⁻¹.ne_zero
          exact hne ((mul_eq_zero.mp hq0).resolve_left hu0)
  have hdrop : ∀ k, (stepReduce p (g k) = g k) ∨
      (zDisc (stepReduce p (g k))).natAbs < (zDisc (g k)).natAbs := by
    intro k
    rcases stepReduce_spec hp (g k) with ⟨heq, _⟩ | ⟨r, s, t, hok, heq⟩
    · exact Or.inl heq
    · right
      have hsm := applyShift_smul hp.pos hok
      have hΔq : ((zDisc (stepReduce p (g k)) : ℚ)) = ((p : ℚ)⁻¹) ^ 12 * (zDisc (g k) : ℚ) := by
        have h1 : ((zCurveOf (stepReduce p (g k))).baseChange ℚ).Δ =
            ((p : ℚ)⁻¹) ^ 12 * ((zCurveOf (g k)).baseChange ℚ).Δ := by
          rw [heq, hsm, variableChange_Δ]; simp
        simpa [baseChange, zDisc_eq] using h1
      have hΔz : (p ^ 12 : ℤ) * zDisc (stepReduce p (g k)) = zDisc (g k) := by
        have hpq : (p : ℚ) ^ 12 ≠ 0 := pow_ne_zero 12 (Nat.cast_ne_zero.mpr hp.ne_zero)
        have h2 : (p : ℚ) ^ 12 * (zDisc (stepReduce p (g k)) : ℚ) = (zDisc (g k) : ℚ) := by
          rw [hΔq, inv_pow, ← mul_assoc, mul_inv_cancel₀ hpq, one_mul]
        exact_mod_cast h2
      have hnat : p ^ 12 * (zDisc (stepReduce p (g k))).natAbs = (zDisc (g k)).natAbs := by
        have := congrArg Int.natAbs hΔz
        simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
      have hpos : 0 < (zDisc (stepReduce p (g k))).natAbs := by
        have hne : zDisc (g (k + 1)) ≠ 0 := (hstep_smul (k + 1)).2
        exact Int.natAbs_pos.mpr hne
      have hp12 : 1 < p ^ 12 := one_lt_pow₀ hp.one_lt (by decide)
      calc (zDisc (stepReduce p (g k))).natAbs
          = 1 * (zDisc (stepReduce p (g k))).natAbs := (one_mul _).symm
        _ < p ^ 12 * (zDisc (stepReduce p (g k))).natAbs := Nat.mul_lt_mul_of_pos_right hp12 hpos
        _ = (zDisc (g k)).natAbs := hnat
  have hfixed : ∀ k, (zDisc (g k)).natAbs + k ≤ (zDisc c).natAbs ∨ stepReduce p (g k) = g k := by
    intro k
    induction k with
    | zero => exact Or.inl (by simp [g])
    | succ k ih =>
      rcases ih with hle | hfix
      · rcases hdrop k with hfk | hlt
        · right
          change stepReduce p (stepReduce p (g k)) = stepReduce p (g k)
          rw [hfk]
          exact hfk
        · left
          change (zDisc (stepReduce p (g k))).natAbs + (k + 1) ≤ (zDisc c).natAbs
          omega
      · right
        change stepReduce p (stepReduce p (g k)) = stepReduce p (g k)
        rw [hfix]
        exact hfix
  have hstop : stepReduce p (minModel p c) = minModel p c := by
    rcases hfixed (zDisc c).natAbs with hle | hfix
    · exfalso
      have hpos : 0 < (zDisc (g (zDisc c).natAbs)).natAbs :=
        Int.natAbs_pos.mpr (hstep_smul _).2
      omega
    · exact hfix
  refine ⟨(hstep_smul (zDisc c).natAbs).1, ?_⟩
  rcases stepReduce_spec hp (minModel p c) with ⟨_, hno⟩ | ⟨r, s, t, hok, heq⟩
  · exact minimal_of_no_step (hstep_smul (zDisc c).natAbs).2 hno
  · exfalso
    have hlt := (hdrop (zDisc c).natAbs).resolve_left (by
      intro h
      -- Wait: if stepReduce = id, we still can't have hlt, handled by hstop
      exact absurd h (by intro; exact False.elim (by
        have hsm := applyShift_smul hp.pos hok
        have hΔq : ((zDisc (minModel p c) : ℚ)) = ((p : ℚ)⁻¹) ^ 12 * (zDisc (minModel p c) : ℚ) := by
          have h1 : ((zCurveOf (stepReduce p (minModel p c))).baseChange ℚ).Δ =
              ((p : ℚ)⁻¹) ^ 12 * ((zCurveOf (minModel p c)).baseChange ℚ).Δ := by
            rw [heq, hsm, variableChange_Δ]; simp
          rw [hstop] at h1
          simpa [baseChange, zDisc_eq] using h1
        have hΔne : (zDisc (minModel p c) : ℚ) ≠ 0 :=
          Int.cast_ne_zero.mpr (hstep_smul (zDisc c).natAbs).2
        have hp1 : ((p : ℚ)⁻¹) ^ 12 = 1 := by
          have := mul_right_cancel₀ hΔne (by linarith : ((p : ℚ)⁻¹) ^ 12 * (zDisc (minModel p c) : ℚ) = 1 * (zDisc (minModel p c) : ℚ))
          exact this
        have hlt1 : ((p : ℚ)⁻¹) ^ 12 < 1 :=
          pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) (by decide)
        linarith)))
    exact absurd hlt (by
      change ¬ (zDisc (stepReduce p (minModel p c))).natAbs < (zDisc (minModel p c)).natAbs
      rw [hstop]; exact lt_irrefl _)

end PadicMinimal

/-! ### Local reduction mod `p` and computing `(a_p, b_p)` -/

def countAffineMod (p : ℕ) (c : ZTuple5) : ℕ :=
  let check : ℕ → ℕ := fun m =>
    let x : ℤ := Int.ofNat (m / p)
    let y : ℤ := Int.ofNat (m % p)
    let val : ℤ := y * y + c.1 * x * y + c.2.2.1 * y -
      (x * x * x + c.2.1 * x * x + c.2.2.2.1 * x + c.2.2.2.2)
    if (p : ℤ) ∣ val then 1 else 0
  Nat.rec (motive := fun _ => ℕ) 0 (fun m acc => acc + check m) (p * p)

def hasSplitRootMod (p : ℕ) (c : ZTuple5) : Bool :=
  let c4 := zC4 c
  let b2 := zB2 c
  let b4 := zB4 c
  let b6 := zB6 c
  let check : ℕ → Bool := fun t =>
    let tz : ℤ := Int.ofNat t
    let val : ℤ := c4 * tz * tz + c.1 * c4 * tz - (54 * b6 - 3 * b2 * b4 + c.2.1 * c4)
    decide ((p : ℤ) ∣ val)
  Nat.rec (motive := fun _ => Bool) false (fun t acc => acc || check t) p

/-- Compute `(a_p, b_p)` for an integral `p`-minimal curve `c`. -/
def localABOfMin (p : ℕ) (c : ZTuple5) : ℤ × ℤ :=
  if ¬ ((p : ℤ) ∣ zDisc c) then
    (Int.ofNat p - Int.ofNat (countAffineMod p c), Int.ofNat p)
  else if ¬ ((p : ℤ) ∣ zC4 c) then
    (if hasSplitRootMod p c then 1 else -1, 0)
  else
    (0, 0)

private lemma primrec_countAffineMod : Primrec₂ countAffineMod := by
  let S := (ℕ × ZTuple5) × ℕ × ℕ
  have hp : Primrec (fun x : S => x.1.1) := Primrec.fst.comp Primrec.fst
  have hc : Primrec (fun x : S => x.1.2) := Primrec.snd.comp Primrec.fst
  have hm : Primrec (fun x : S => x.2.1) := Primrec.fst.comp Primrec.snd
  have hacc : Primrec (fun x : S => x.2.2) := Primrec.snd.comp Primrec.snd
  have ha1 : Primrec (fun x : S => x.1.2.1) := Primrec.fst.comp hc
  have ha2 : Primrec (fun x : S => x.1.2.2.1) := Primrec.fst.comp (Primrec.snd.comp hc)
  have ha3 : Primrec (fun x : S => x.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hc))
  have ha4 : Primrec (fun x : S => x.1.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc)))
  have ha6 : Primrec (fun x : S => x.1.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc)))
  have hx : Primrec (fun x : S => Int.ofNat (x.2.1 / x.1.1)) :=
    primrec_int_ofNat.comp (Primrec.nat_div.comp hm hp)
  have hy : Primrec (fun x : S => Int.ofNat (x.2.1 % x.1.1)) :=
    primrec_int_ofNat.comp (Primrec.nat_mod.comp hm hp)
  have iadd : ∀ {f g : S → ℤ}, Primrec f → Primrec g → Primrec (fun x => f x + g x) :=
    fun hf hg => primrec_int_add.comp hf hg
  have isub : ∀ {f g : S → ℤ}, Primrec f → Primrec g → Primrec (fun x => f x - g x) :=
    fun hf hg => primrec_int_sub.comp hf hg
  have imul : ∀ {f g : S → ℤ}, Primrec f → Primrec g → Primrec (fun x => f x * g x) :=
    fun hf hg => primrec_int_mul.comp hf hg
  have hval : Primrec (fun x : S =>
      Int.ofNat (x.2.1 % x.1.1) * Int.ofNat (x.2.1 % x.1.1) +
        x.1.2.1 * Int.ofNat (x.2.1 / x.1.1) * Int.ofNat (x.2.1 % x.1.1) +
        x.1.2.2.2.1 * Int.ofNat (x.2.1 % x.1.1) -
        (Int.ofNat (x.2.1 / x.1.1) * Int.ofNat (x.2.1 / x.1.1) * Int.ofNat (x.2.1 / x.1.1) +
          x.1.2.2.1 * Int.ofNat (x.2.1 / x.1.1) * Int.ofNat (x.2.1 / x.1.1) +
          x.1.2.2.2.2.1 * Int.ofNat (x.2.1 / x.1.1) + x.1.2.2.2.2.2)) :=
    isub (iadd (iadd (imul hy hy) (imul (imul ha1 hx) hy)) (imul ha3 hy))
      (iadd (iadd (iadd (imul (imul hx hx) hx) (imul (imul ha2 hx) hx)) (imul ha4 hx)) ha6)
  have hstep : Primrec (fun x : S =>
      x.2.2 + if (x.1.1 : ℤ) ∣
        (Int.ofNat (x.2.1 % x.1.1) * Int.ofNat (x.2.1 % x.1.1) +
          x.1.2.1 * Int.ofNat (x.2.1 / x.1.1) * Int.ofNat (x.2.1 % x.1.1) +
          x.1.2.2.2.1 * Int.ofNat (x.2.1 % x.1.1) -
          (Int.ofNat (x.2.1 / x.1.1) * Int.ofNat (x.2.1 / x.1.1) * Int.ofNat (x.2.1 / x.1.1) +
            x.1.2.2.1 * Int.ofNat (x.2.1 / x.1.1) * Int.ofNat (x.2.1 / x.1.1) +
            x.1.2.2.2.2.1 * Int.ofNat (x.2.1 / x.1.1) + x.1.2.2.2.2.2)) then 1 else 0) :=
    Primrec.nat_add.comp hacc
      (Primrec.ite (primrec_int_dvd_nat.comp hp hval) (Primrec.const 1) (Primrec.const 0))
  exact Primrec.nat_rec' (Primrec.nat_mul.comp Primrec.fst Primrec.fst) (Primrec.const 0) hstep.to₂

private lemma primrec_hasSplitRootMod : Primrec₂ hasSplitRootMod := by
  let S := (ℕ × ZTuple5) × ℕ × Bool
  have hp : Primrec (fun x : S => x.1.1) := Primrec.fst.comp Primrec.fst
  have hc : Primrec (fun x : S => x.1.2) := Primrec.snd.comp Primrec.fst
  have ht : Primrec (fun x : S => Int.ofNat x.2.1) :=
    primrec_int_ofNat.comp (Primrec.fst.comp Primrec.snd)
  have hacc : Primrec (fun x : S => x.2.2) := Primrec.snd.comp Primrec.snd
  have ha1 : Primrec (fun x : S => x.1.2.1) := Primrec.fst.comp hc
  have ha2 : Primrec (fun x : S => x.1.2.2.1) := Primrec.fst.comp (Primrec.snd.comp hc)
  have hc4 : Primrec (fun x : S => zC4 x.1.2) := primrec_zC4.comp hc
  have hb2 : Primrec (fun x : S => zB2 x.1.2) := primrec_zB2.comp hc
  have hb4 : Primrec (fun x : S => zB4 x.1.2) := primrec_zB4.comp hc
  have hb6 : Primrec (fun x : S => zB6 x.1.2) := primrec_zB6.comp hc
  have iadd : ∀ {f g : S → ℤ}, Primrec f → Primrec g → Primrec (fun x => f x + g x) :=
    fun hf hg => primrec_int_add.comp hf hg
  have isub : ∀ {f g : S → ℤ}, Primrec f → Primrec g → Primrec (fun x => f x - g x) :=
    fun hf hg => primrec_int_sub.comp hf hg
  have imul : ∀ {f g : S → ℤ}, Primrec f → Primrec g → Primrec (fun x => f x * g x) :=
    fun hf hg => primrec_int_mul.comp hf hg
  have hval : Primrec (fun x : S =>
      zC4 x.1.2 * Int.ofNat x.2.1 * Int.ofNat x.2.1 +
        x.1.2.1 * zC4 x.1.2 * Int.ofNat x.2.1 -
        (54 * zB6 x.1.2 - 3 * zB2 x.1.2 * zB4 x.1.2 + x.1.2.2.1 * zC4 x.1.2)) :=
    isub (iadd (imul (imul hc4 ht) ht) (imul (imul ha1 hc4) ht))
      (iadd (isub (imul (Primrec.const 54) hb6) (imul (imul (Primrec.const 3) hb2) hb4))
        (imul ha2 hc4))
  have hstep : Primrec (fun x : S =>
      x.2.2 || decide ((x.1.1 : ℤ) ∣
        (zC4 x.1.2 * Int.ofNat x.2.1 * Int.ofNat x.2.1 +
          x.1.2.1 * zC4 x.1.2 * Int.ofNat x.2.1 -
          (54 * zB6 x.1.2 - 3 * zB2 x.1.2 * zB4 x.1.2 + x.1.2.2.1 * zC4 x.1.2)))) :=
    Primrec.or.comp hacc (primrec_int_dvd_nat.comp hp hval).decide
  exact Primrec.nat_rec' Primrec.fst (Primrec.const false) hstep.to₂

private lemma primrec_localABOfMin : Primrec₂ localABOfMin := by
  have hd : PrimrecPred (fun pc : ℕ × ZTuple5 => ¬ ((pc.1 : ℤ) ∣ zDisc pc.2)) :=
    PrimrecPred.not (primrec_int_dvd_nat.comp Primrec.fst (primrec_zDisc.comp Primrec.snd))
  have hc4 : PrimrecPred (fun pc : ℕ × ZTuple5 => ¬ ((pc.1 : ℤ) ∣ zC4 pc.2)) :=
    PrimrecPred.not (primrec_int_dvd_nat.comp Primrec.fst (primrec_zC4.comp Primrec.snd))
  have hgood : Primrec (fun pc : ℕ × ZTuple5 =>
      (Int.ofNat pc.1 - Int.ofNat (countAffineMod pc.1 pc.2), Int.ofNat pc.1)) :=
    (primrec_int_sub.comp (primrec_int_ofNat.comp Primrec.fst)
      (primrec_int_ofNat.comp primrec_countAffineMod)).pair (primrec_int_ofNat.comp Primrec.fst)
  have hmult : Primrec (fun pc : ℕ × ZTuple5 =>
      (if hasSplitRootMod pc.1 pc.2 = true then (1 : ℤ) else -1, (0 : ℤ))) :=
    (Primrec.ite (Primrec.eq.comp primrec_hasSplitRootMod (Primrec.const true))
      (Primrec.const (1 : ℤ)) (Primrec.const (-1 : ℤ))).pair (Primrec.const (0 : ℤ))
  exact (Primrec.ite hd hgood (Primrec.ite hc4 hmult (Primrec.const (0, 0)))).of_eq fun pc => by
    unfold localABOfMin
    rfl

/-! ### Matching `localABOfMin` to `LocalComparison.poly` -/

section LocalMatch

open Polynomial

private noncomputable def redPolyAux {F : Type} [Field F] (W : WeierstrassCurve F) : ℤ[X] := by
  classical
  let q : ℤ := Nat.card F
  let tan : F[X] := C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
    C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)
  exact if W.IsElliptic then 1 - C (q + 1 - Nat.card W.toAffine.Point) * X + C q * X ^ 2
    else if W.c₄ ≠ 0 then (if tan.Splits then 1 - X else 1 + X)
    else 1

private lemma tangent_change_aux {F : Type} [Field F] (W : WeierstrassCurve F)
    (D : VariableChange F) :
    let tan := fun (V : WeierstrassCurve F) =>
      C V.c₄ * X ^ 2 + C (V.a₁ * V.c₄) * X - C (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄)
    (tan (D • W)).comp (C (↑D.u⁻¹ : F) * (X - C D.s)) = C ((↑D.u⁻¹ : F) ^ 6) * tan W := by
  intro tan
  simp only [tan, variableChange_a₁, variableChange_a₂, variableChange_c₄,
    variableChange_b₂, variableChange_b₄, variableChange_b₆,
    Polynomial.add_comp, mul_comp, pow_comp, C_comp, X_comp, sub_comp]
  unfold WeierstrassCurve.c₄
  simp only [map_mul, map_pow, map_add, map_sub, map_ofNat]
  ring

private lemma redPolyAux_eq_of_smul {F : Type} [Field F] (W : WeierstrassCurve F)
    (D : VariableChange F) :
    redPolyAux W = redPolyAux (D • W) := by
  classical
  let tan := fun (V : WeierstrassCurve F) =>
    C V.c₄ * X ^ 2 + C (V.a₁ * V.c₄) * X - C (54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄)
  have he : (D • W).IsElliptic ↔ W.IsElliptic := by simp [isElliptic_iff, variableChange_Δ]
  have hc : (D • W).c₄ ≠ 0 ↔ W.c₄ ≠ 0 := by simp [variableChange_c₄]
  have hsp : (tan W).Splits ↔ (tan (D • W)).Splits := by
    have back : ∀ (V : WeierstrassCurve F) (E : VariableChange F),
        (tan (E • V)).Splits → (tan V).Splits := by
      intro V E h
      have h1 := h.comp_of_natDegree_le_one (g := C (↑E.u⁻¹ : F) * (X - C E.s))
        (by compute_degree!)
      rw [tangent_change_aux] at h1
      have h2 := (Splits.C ((E.u : F) ^ 6)).mul h1
      rwa [← mul_assoc, ← map_mul, ← mul_pow, Units.mul_inv, one_pow, map_one, one_mul] at h2
    exact ⟨fun h => back (D • W) D⁻¹ (by rwa [inv_smul_smul]), back W D⟩
  have hcard : W.IsElliptic → Nat.card W.toAffine.Point = Nat.card (D • W).toAffine.Point := by
    intro hE
    letI : W.IsElliptic := hE
    let e : F × F ≃ F × F :=
      { toFun := fun z => (z.1 * (D.u : F) ^ 2 + D.r,
          z.2 * (D.u : F) ^ 3 + z.1 * D.s * (D.u : F) ^ 2 + D.t)
        invFun := fun z => ((z.1 - D.r) / (D.u : F) ^ 2,
          (z.2 - D.t - (z.1 - D.r) * D.s) / (D.u : F) ^ 3)
        left_inv := fun ⟨x, y⟩ => by apply Prod.ext <;> dsimp <;> field_simp <;> ring
        right_inv := fun ⟨x, y⟩ => by apply Prod.ext <;> dsimp <;> field_simp <;> ring }
    symm
    apply Nat.card_congr
    refine (D • W).toAffine.nonsingularPointEquiv.trans (Equiv.trans ?_
      W.toAffine.nonsingularPointEquiv.symm)
    refine Equiv.optionCongr (Equiv.subtypeEquiv e ?_)
    rintro ⟨x, y⟩
    rw [← Affine.equation_iff_nonsingular, ← Affine.equation_iff_nonsingular,
      Affine.equation_iff_variableChange, Affine.equation_iff_variableChange (W := W.toAffine),
      Affine.equation_zero, Affine.equation_zero]
    simp only [toAffine, ← mul_smul, VariableChange.mul_def, variableChange_a₆]
    simp [e]
  unfold redPolyAux
  dsimp only [tan] at hsp
  simp only [he, hc, hsp]
  split_ifs with h
  · rw [hcard h]
  all_goals rfl

private lemma redPolyAux_map {F G : Type} [Field F] [Field G] (W : WeierstrassCurve F)
    (e : F ≃+* G) :
    redPolyAux W = redPolyAux (W.map e.toRingHom) := by
  classical
  have he : (W.map e.toRingHom).IsElliptic ↔ W.IsElliptic := by
    simp [isElliptic_iff]
  have hc : (W.map e.toRingHom).c₄ ≠ 0 ↔ W.c₄ ≠ 0 := by simp
  have hsp : (C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
      C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).Splits ↔
      (C (W.map e.toRingHom).c₄ * X ^ 2 + C ((W.map e.toRingHom).a₁ * (W.map e.toRingHom).c₄) * X -
      C (54 * (W.map e.toRingHom).b₆ - 3 * (W.map e.toRingHom).b₂ * (W.map e.toRingHom).b₄ +
        (W.map e.toRingHom).a₂ * (W.map e.toRingHom).c₄)).Splits := by
    have hmap : C (W.map e.toRingHom).c₄ * X ^ 2 +
        C ((W.map e.toRingHom).a₁ * (W.map e.toRingHom).c₄) * X -
        C (54 * (W.map e.toRingHom).b₆ - 3 * (W.map e.toRingHom).b₂ * (W.map e.toRingHom).b₄ +
          (W.map e.toRingHom).a₂ * (W.map e.toRingHom).c₄) =
        (C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
          C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).map e.toRingHom := by
      simp [map_ofNat]
    rw [hmap]
    refine ⟨fun h => h.map _, fun h => ?_⟩
    simpa [Polynomial.map_map, RingEquiv.symm_toRingHom_comp_toRingHom] using h.map e.symm.toRingHom
  have hcard : Nat.card W.toAffine.Point = Nat.card (W.map e.toRingHom).toAffine.Point := by
    apply Nat.card_congr
    refine W.toAffine.nonsingularPointEquiv.trans (Equiv.trans ?_
      ((W.map e.toRingHom).toAffine.nonsingularPointEquiv).symm)
    refine Equiv.optionCongr (Equiv.subtypeEquiv (Equiv.prodCongr e.toEquiv e.toEquiv) ?_)
    exact fun z => (Affine.map_nonsingular W (f := e.toRingHom) e.injective z.1 z.2).symm
  unfold redPolyAux
  simp only [he, hc, hsp, hcard, Nat.card_congr e.toEquiv]

private lemma localPoly_eq_redPolyAux {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ_[p])
    [W.IsElliptic] (V : WeierstrassCurve ℚ_[p]) [hV : IsMinimal ℤ_[p] V]
    (C : VariableChange ℚ_[p]) (hCV : V = C • W) :
    W.localPolynomial ℤ_[p] = redPolyAux (V.reduction ℤ_[p]) := by
  classical
  let M := W.minimal ℤ_[p]
  have hM_ell : M.IsElliptic := by unfold M minimal; infer_instance
  have hredM : W.localPolynomial ℤ_[p] = redPolyAux (M.reduction ℤ_[p]) := by
    have hgood := hasGoodReduction_iff_isElliptic_reduction (W := M) ℤ_[p]
    have hmult : ¬ M.HasGoodReduction ℤ_[p] →
        (M.HasMultiplicativeReduction ℤ_[p] ↔ (M.reduction ℤ_[p]).c₄ ≠ 0) := by
      intro hb
      have hbad : (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] M.Δ < 1 := by
        rw [hasGoodReduction_iff] at hb
        have h1 : (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]
            (algebraMap ℤ_[p] ℚ_[p] (integralModel ℤ_[p] M).Δ) ≤ 1 :=
          IsDedekindDomain.HeightOneSpectrum.valuation_le_one
            (K := ℚ_[p]) (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (integralModel ℤ_[p] M).Δ
        rw [integralModel_Δ_eq] at h1
        exact h1.lt_of_ne fun he => hb ⟨inferInstance, he⟩
      rw [hasMultiplicativeReduction_iff, reduction, map_c₄, ← integralModel_c₄_eq ℤ_[p] M]
      simp only [(inferInstance : IsMinimal ℤ_[p] M), hbad, true_and, ne_eq,
        IsLocalRing.residue_eq_zero_iff]
      have e := IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
        (K := ℚ_[p]) (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (integralModel ℤ_[p] M).c₄
      change (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]
          (algebraMap ℤ_[p] ℚ_[p] (integralModel ℤ_[p] M).c₄) = 1 ↔
        (integralModel ℤ_[p] M).c₄ ∉ (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).asIdeal
      rw [← e, not_lt]
      exact (IsDedekindDomain.HeightOneSpectrum.valuation_le_one (K := ℚ_[p])
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) _).ge_iff_eq.symm
    have hsplit : M.HasSplitMultiplicativeReduction ℤ_[p] ↔
        M.HasMultiplicativeReduction ℤ_[p] ∧
        (Polynomial.C (M.reduction ℤ_[p]).c₄ * X ^ 2 +
          Polynomial.C ((M.reduction ℤ_[p]).a₁ * (M.reduction ℤ_[p]).c₄) * X -
          Polynomial.C (54 * (M.reduction ℤ_[p]).b₆ -
            3 * (M.reduction ℤ_[p]).b₂ * (M.reduction ℤ_[p]).b₄ +
            (M.reduction ℤ_[p]).a₂ * (M.reduction ℤ_[p]).c₄)).Splits := by
      rw [hasSplitMultiplicativeReduction_iff]
      dsimp only [reduction]
      have hmp : Polynomial.map (algebraMap ℤ_[p] (IsLocalRing.ResidueField ℤ_[p]))
          (Polynomial.C (integralModel ℤ_[p] M).c₄ * X ^ 2 +
            Polynomial.C ((integralModel ℤ_[p] M).a₁ * (integralModel ℤ_[p] M).c₄) * X -
            Polynomial.C (54 * (integralModel ℤ_[p] M).b₆ -
              3 * (integralModel ℤ_[p] M).b₂ * (integralModel ℤ_[p] M).b₄ +
              (integralModel ℤ_[p] M).a₂ * (integralModel ℤ_[p] M).c₄)) =
          Polynomial.C ((integralModel ℤ_[p] M).map (IsLocalRing.residue ℤ_[p])).c₄ * X ^ 2 +
          Polynomial.C (((integralModel ℤ_[p] M).map (IsLocalRing.residue ℤ_[p])).a₁ *
            ((integralModel ℤ_[p] M).map (IsLocalRing.residue ℤ_[p])).c₄) * X -
          Polynomial.C (54 * ((integralModel ℤ_[p] M).map (IsLocalRing.residue ℤ_[p])).b₆ -
            3 * ((integralModel ℤ_[p] M).map (IsLocalRing.residue ℤ_[p])).b₂ *
              ((integralModel ℤ_[p] M).map (IsLocalRing.residue ℤ_[p])).b₄ +
            ((integralModel ℤ_[p] M).map (IsLocalRing.residue ℤ_[p])).a₂ *
              ((integralModel ℤ_[p] M).map (IsLocalRing.residue ℤ_[p])).c₄) := by
        simp [map_ofNat]
      constructor
      · rintro ⟨a, b⟩
        exact ⟨a, hmp ▸ b⟩
      · rintro ⟨a, b⟩
        exact ⟨a, hmp.symm ▸ b⟩
    unfold localPolynomial redPolyAux
    dsimp only [M] at hgood hmult hsplit ⊢
    by_cases hg : (W.minimal ℤ_[p]).HasGoodReduction ℤ_[p]
    · simp only [← hgood, ite_eq_left hg]
    · simp only [← hgood, hsplit, ← hmult hg, ite_eq_right hg]
      split_ifs <;> grind
  rw [hredM]
  let A := (W.exists_isMinimal ℤ_[p]).choose
  let D : VariableChange ℚ_[p] := C * A⁻¹
  have hDM : D • M = V := by
    change (C * A⁻¹) • (A • W) = V
    rw [mul_smul, inv_smul_smul, hCV]
  have hval_eq : (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] V.Δ =
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] M.Δ := by
    have h1 : valuation_Δ_aux ℤ_[p] V ≤ valuation_Δ_aux ℤ_[p] M := by
      have hm := (inferInstance : IsMinimal ℤ_[p] M).val_Δ_maximal.2
        (show IsIntegral ℤ_[p] (D • M) by rw [hDM]; infer_instance)
      dsimp only at hm
      rw [hDM, one_smul] at hm
      exact le_of_not_gt fun hlt => not_lt_of_ge (hm hlt.le) hlt
    have h2 : valuation_Δ_aux ℤ_[p] M ≤ valuation_Δ_aux ℤ_[p] V := by
      have hv := hV.val_Δ_maximal.2
        (show IsIntegral ℤ_[p] (D⁻¹ • V) by rw [← hDM, inv_smul_smul]; infer_instance)
      dsimp only at hv
      rw [one_smul] at hv
      have hDM' : D⁻¹ • V = M := by rw [← hDM, inv_smul_smul]
      rw [hDM'] at hv
      exact le_of_not_gt fun hlt => not_lt_of_ge (hv hlt.le) hlt
    have heq := le_antisymm h1 h2
    have eV := valuation_Δ_aux_eq_of_isIntegral (R := ℤ_[p]) V
    have eM := valuation_Δ_aux_eq_of_isIntegral (R := ℤ_[p]) M
    exact eV.symm.trans ((congrArg Subtype.val heq).trans eM)
  have hDu_val : (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] (D.u : ℚ_[p]) = 1 := by
    rw [← hDM, variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀] at hval_eq
    have hMΔ0 : (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] M.Δ ≠ 0 := by
      rcases hM_ell with ⟨hu⟩
      simp [hu.ne_zero]
    have hpow1 : (((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] (D.u : ℚ_[p]))⁻¹) ^ 12 = 1 :=
      mul_right_cancel₀ hMΔ0 (by simpa using hval_eq)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgt1 : 1 < ((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] (D.u : ℚ_[p]))⁻¹ := by
        have hpos : 0 < (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] (D.u : ℚ_[p]) := by
          exact zero_lt_iff.mpr (by simp [D.u.ne_zero])
        exact one_lt_inv₀ hpos |>.mpr hlt
      have := one_lt_pow₀ hgt1 (by decide : 12 ≠ 0)
      exact this.ne' hpow1
    · have hlt1 : ((IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] (D.u : ℚ_[p]))⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ hgt
      have := pow_lt_one₀ zero_le hlt1 (by decide : 12 ≠ 0)
      exact this.ne hpow1
  have hmem_of_one : ∀ x : ℚ_[p],
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] x = 1 →
      ∃ u : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] u = x := by
    intro x hx
    rcases ValuationRing.isInteger_or_isInteger (R := ℤ_[p]) x with h | h
    · exact h
    · obtain ⟨w, hw⟩ := h
      have hwnu : IsUnit w := by
        by_contra hnu
        have hmem : w ∈ (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).asIdeal :=
          (IsLocalRing.mem_maximalIdeal w).mpr hnu
        have hlt : (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p] (algebraMap ℤ_[p] ℚ_[p] w) < 1 :=
          (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem _ w).mpr hmem
        rw [hw, map_inv₀, hx, inv_one] at hlt
        exact lt_irrefl 1 hlt
      obtain ⟨u, rfl⟩ := hwnu
      refine ⟨(u⁻¹ : ℤ_[p]ˣ), ?_⟩
      have hx0 : x ≠ 0 := by intro h0; simp [h0] at hx
      have hmul : algebraMap ℤ_[p] ℚ_[p] (u : ℤ_[p]) * algebraMap ℤ_[p] ℚ_[p] (u⁻¹ : ℤ_[p]ˣ) = 1 := by
        rw [← map_mul]; simp
      rw [hw] at hmul
      exact mul_left_cancel₀ (inv_ne_zero hx0) (hmul.trans (inv_mul_cancel₀ hx0).symm)
  obtain ⟨u1, hu1⟩ := hmem_of_one D.u hDu_val
  obtain ⟨u2, hu2⟩ := hmem_of_one D.u⁻¹ (by rw [map_inv₀, hDu_val, inv_one])
  have hu_unit : IsUnit u1 := by
    refine isUnit_iff_exists_inv.mpr ⟨u2, ?_⟩
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    rw [map_mul, hu1, hu2, map_one, mul_inv_cancel₀ D.u.ne_zero]
  obtain ⟨uR, huR⟩ := hu_unit
  have huR' : algebraMap ℤ_[p] ℚ_[p] (uR : ℤ_[p]) = D.u := by rw [huR]; exact hu1
  obtain ⟨DR, hDR⟩ := variableChange_integral_of_u_integral hDM huR'
  have hint_eq : DR • integralModel ℤ_[p] M = integralModel ℤ_[p] V := by
    have hmap : ((DR • integralModel ℤ_[p] M).baseChange ℚ_[p]) =
        (integralModel ℤ_[p] V).baseChange ℚ_[p] := by
      calc (DR • integralModel ℤ_[p] M).baseChange ℚ_[p]
          = DR.baseChange ℚ_[p] • (integralModel ℤ_[p] M).baseChange ℚ_[p] := by
            exact (map_variableChange (integralModel ℤ_[p] M) DR (algebraMap ℤ_[p] ℚ_[p])).symm
        _ = D • M := by rw [hDR, baseChange_integralModel_eq]
        _ = V := hDM
        _ = (integralModel ℤ_[p] V).baseChange ℚ_[p] := (baseChange_integralModel_eq ℤ_[p] V).symm
    have h_inj := IsFractionRing.injective ℤ_[p] ℚ_[p]
    apply WeierstrassCurve.ext
    · exact h_inj (by simpa [baseChange] using congrArg WeierstrassCurve.a₁ hmap)
    · exact h_inj (by simpa [baseChange] using congrArg WeierstrassCurve.a₂ hmap)
    · exact h_inj (by simpa [baseChange] using congrArg WeierstrassCurve.a₃ hmap)
    · exact h_inj (by simpa [baseChange] using congrArg WeierstrassCurve.a₄ hmap)
    · exact h_inj (by simpa [baseChange] using congrArg WeierstrassCurve.a₆ hmap)
  have hred_eq : (DR.map (IsLocalRing.residue ℤ_[p])) • M.reduction ℤ_[p] = V.reduction ℤ_[p] := by
    unfold reduction
    rw [← hint_eq, map_variableChange]
  rw [← hred_eq]
  exact redPolyAux_eq_of_smul (M.reduction ℤ_[p]) (DR.map (IsLocalRing.residue ℤ_[p]))

private lemma countAffineMod_spec {p : ℕ} [Fact p.Prime] (c : ZTuple5)
    (hE : ((zCurveOf c).map (Int.castRingHom (ZMod p))).IsElliptic) :
    Nat.card ((zCurveOf c).map (Int.castRingHom (ZMod p))).toAffine.Point =
      1 + countAffineMod p c := by
  classical
  have hp : Nat.Prime p := Fact.out
  let Wp := (zCurveOf c).map (Int.castRingHom (ZMod p))
  have _ : Wp.IsElliptic := hE
  have hcard : Nat.card Wp.toAffine.Point =
      1 + Fintype.card {z : ZMod p × ZMod p // Wp.toAffine.Equation z.1 z.2} := by
    rw [Nat.card_congr Wp.toAffine.nonsingularPointEquiv]
    change Nat.card (Option {xy : ZMod p × ZMod p // Wp.toAffine.Nonsingular xy.1 xy.2}) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_option, add_comm]
    congr 1
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun z => Wp.toAffine.equation_iff_nonsingular.symm)
  rw [hcard]
  congr 1
  let P : ℕ → Prop := fun m =>
    let x : ℤ := Int.ofNat (m / p)
    let y : ℤ := Int.ofNat (m % p)
    (p : ℤ) ∣ (y * y + c.1 * x * y + c.2.2.1 * y -
      (x * x * x + c.2.1 * x * x + c.2.2.2.1 * x + c.2.2.2.2))
  have hcount : ∀ n, Nat.rec (motive := fun _ => ℕ) 0
      (fun m acc => acc + if P m then 1 else 0) n =
      ((Finset.range n).filter P).card := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      change Nat.rec (motive := fun _ => ℕ) 0 _ k + (if P k then 1 else 0) = _
      rw [ih, Finset.range_add_one, Finset.filter_insert]
      by_cases hPk : P k
      · rw [if_pos hPk, if_pos hPk, Finset.card_insert_of_notMem (by simp)]
      · rw [if_neg hPk, if_neg hPk, add_zero]
  change Fintype.card {z : ZMod p × ZMod p // Wp.toAffine.Equation z.1 z.2} =
    Nat.rec (motive := fun _ => ℕ) 0 (fun m acc => acc + if P m then 1 else 0) (p * p)
  rw [hcount (p * p)]
  -- Bijection between `{z : ZMod p × ZMod p // Wp.toAffine.Equation z.1 z.2}` and `(range (p*p)).filter P`
  rw [← Fintype.card_coe]
  apply Fintype.card_congr
  refine
    { toFun := fun ⟨⟨x, y⟩, hxy⟩ => ⟨x.val * p + y.val, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      invFun := fun ⟨m, hm⟩ => ⟨((m / p : ℕ), (m % p : ℕ)), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [Finset.mem_range]
    have hx : x.val < p := x.val_lt
    have hy : y.val < p := y.val_lt
    calc x.val * p + y.val < x.val * p + p := Nat.add_lt_add_left hy _
      _ = (x.val + 1) * p := by ring
      _ ≤ p * p := Nat.mul_le_mul_right p hx
  · have hdiv : (x.val * p + y.val) / p = x.val := by
      rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt y.val_lt, zero_add]
    have hmod : (x.val * p + y.val) % p = y.val := by
      rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.val_lt]
    dsimp only [P]
    rw [hdiv, hmod, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Affine.equation_iff] at hxy
    have hx' : ((Int.ofNat x.val : ℤ) : ZMod p) = x := by simp
    have hy' : ((Int.ofNat y.val : ℤ) : ZMod p) = y := by simp
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, hx', hy']
    simp only [Wp, zCurveOf, toAffine, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      eq_intCast] at hxy
    rw [sub_eq_zero]
    linear_combination hxy
  · obtain ⟨_, hPm⟩ := Finset.mem_filter.mp hm
    dsimp only [P] at hPm
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hPm
    rw [Affine.equation_iff]
    simp only [Wp, zCurveOf, toAffine, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, eq_intCast]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.ofNat_eq_natCast,
      Int.cast_natCast] at hPm
    rw [sub_eq_zero] at hPm
    linear_combination hPm
  · rintro ⟨⟨x, y⟩, hxy⟩
    apply Subtype.ext
    have hdiv : (x.val * p + y.val) / p = x.val := by
      rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt y.val_lt, zero_add]
    have hmod : (x.val * p + y.val) % p = y.val := by
      rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.val_lt]
    simp [hdiv, hmod]
  · rintro ⟨m, hm⟩
    apply Subtype.ext
    have hmlt : m < p * p := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    have hdiv_lt : m / p < p := Nat.div_lt_of_lt_mul hmlt
    have hmod_lt : m % p < p := Nat.mod_lt m hp.pos
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt, Nat.mod_eq_of_lt hmod_lt]
    rw [mul_comm]
    exact Nat.div_add_mod m p

private lemma hasSplitRootMod_spec {p : ℕ} [Fact p.Prime] (c : ZTuple5)
    (hc4 : ¬ ((p : ℤ) ∣ zC4 c)) :
    let Wp := (zCurveOf c).map (Int.castRingHom (ZMod p))
    let tan : (ZMod p)[X] := C Wp.c₄ * X ^ 2 + C (Wp.a₁ * Wp.c₄) * X -
      C (54 * Wp.b₆ - 3 * Wp.b₂ * Wp.b₄ + Wp.a₂ * Wp.c₄)
    hasSplitRootMod p c = true ↔ tan.Splits := by
  have hp : Nat.Prime p := Fact.out
  intro Wp tan
  let f : ℕ → Bool := fun t =>
    let tz : ℤ := Int.ofNat t
    decide ((p : ℤ) ∣ (zC4 c * tz * tz + c.1 * zC4 c * tz -
      (54 * zB6 c - 3 * zB2 c * zB4 c + c.2.1 * zC4 c)))
  have hrec : ∀ n, Nat.rec (motive := fun _ => Bool) false (fun t acc => acc || f t) n = true ↔
      ∃ t < n, f t = true := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      change (Nat.rec (motive := fun _ => Bool) false (fun t acc => acc || f t) k || f k) = true ↔ _
      rw [Bool.or_eq_true, ih]
      constructor
      · rintro (⟨t, ht, hft⟩ | hfk)
        · exact ⟨t, Nat.lt_succ_of_lt ht, hft⟩
        · exact ⟨k, Nat.lt_succ_self k, hfk⟩
      · rintro ⟨t, ht, hft⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
        · exact Or.inl ⟨t, hlt, hft⟩
        · exact Or.inr hft
  have hc4_ne : Wp.c₄ ≠ 0 := by
    intro h0
    apply hc4
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [Wp, zC4_eq] using h0
  have hdeg : tan.natDegree = 2 := by
    have h1 : (C Wp.c₄ * X ^ 2).natDegree = 2 := by
      rw [natDegree_C_mul hc4_ne, natDegree_X_pow]
    have h2 : (C (Wp.a₁ * Wp.c₄) * X - C (54 * Wp.b₆ - 3 * Wp.b₂ * Wp.b₄ + Wp.a₂ * Wp.c₄)).natDegree < 2 := by
      have ha : (C (Wp.a₁ * Wp.c₄) * X).natDegree ≤ 1 := by
        exact (natDegree_C_mul_le _ _).trans (by simp)
      have hb : (C (54 * Wp.b₆ - 3 * Wp.b₂ * Wp.b₄ + Wp.a₂ * Wp.c₄)).natDegree ≤ 0 := by
        rw [natDegree_C]
      have hsub := natDegree_sub_le (C (Wp.a₁ * Wp.c₄) * X)
        (C (54 * Wp.b₆ - 3 * Wp.b₂ * Wp.b₄ + Wp.a₂ * Wp.c₄))
      omega
    have heq : tan = C Wp.c₄ * X ^ 2 +
        (C (Wp.a₁ * Wp.c₄) * X - C (54 * Wp.b₆ - 3 * Wp.b₂ * Wp.b₄ + Wp.a₂ * Wp.c₄)) := by
      dsimp only [tan]; ring
    rw [heq, natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  have heval : ∀ t : ℕ, f t = true ↔ tan.eval (t : ZMod p) = 0 := by
    intro t
    dsimp only [f]
    rw [decide_eq_true_eq, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [tan, Wp, zCurveOf, zC4_eq, zB2_eq, zB4_eq, zB6_eq, eval_sub, eval_add,
      eval_mul, eval_C, eval_pow, eval_X, map_a₁, map_a₂, map_b₂, map_b₄, map_b₆, map_c₄,
      Int.cast_sub, Int.cast_add, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast,
      Int.cast_ofNat, eq_intCast]
    have hsq : ((t : ZMod p) ^ 2) = (t : ZMod p) * (t : ZMod p) := sq _
    rw [hsq]
    constructor <;> intro h <;> linear_combination h
  change Nat.rec (motive := fun _ => Bool) false (fun t acc => acc || f t) p = true ↔ tan.Splits
  rw [hrec p]
  constructor
  · rintro ⟨t, _, hft⟩
    exact Splits.of_natDegree_eq_two hdeg ((heval t).mp hft)
  · intro hsp
    have hdeg0 : tan.degree ≠ 0 := by
      intro hd0
      have h0 : tan.natDegree = 0 := by rw [Polynomial.natDegree, hd0]; rfl
      omega
    obtain ⟨x, hx⟩ := hsp.exists_eval_eq_zero hdeg0
    refine ⟨x.val, x.val_lt, (heval x.val).mpr ?_⟩
    simpa using hx

private lemma localABOfMin_spec {p : ℕ} [Fact p.Prime] (a : Tuple5)
    [(curveOf a).IsElliptic] :
    let cMin := minModel p (scaleToInt a)
    let ab := localABOfMin p cMin
    LocalComparison.poly (curveOf a) ⟨p, Fact.out⟩ =
      1 - C ab.1 * X + C ab.2 * X ^ 2 := by
  have hp : Nat.Prime p := Fact.out
  intro cMin ab
  obtain ⟨u0, hu0⟩ := scaleToInt_eq_smul a
  have hΔ0 : zDisc (scaleToInt a) ≠ 0 := by
    intro h0
    have hq0 : ((zCurveOf (scaleToInt a)).baseChange ℚ).Δ = 0 := by
      rw [show ((zCurveOf (scaleToInt a)).baseChange ℚ).Δ = ((zCurveOf (scaleToInt a)).Δ : ℚ) by
        simp [baseChange]]
      rw [← zDisc_eq, h0, Int.cast_zero]
    rw [hu0, variableChange_Δ] at hq0
    have hu_ne : (((⟨u0, 0, 0, 0⟩ : VariableChange ℚ).u⁻¹ : ℚˣ) : ℚ) ^ 12 ≠ 0 :=
      pow_ne_zero 12 (Units.ne_zero _)
    rcases (inferInstance : (curveOf a).IsElliptic) with ⟨hu⟩
    exact hu.ne_zero ((mul_eq_zero.mp hq0).resolve_left hu_ne)
  obtain ⟨C1, hC1⟩ := (minModel_spec (p := p) (scaleToInt a) hΔ0).1
  have hMin : IsMinimal ℤ_[p] ((zCurveOf cMin).baseChange ℚ_[p]) :=
    (minModel_spec (p := p) (scaleToInt a) hΔ0).2
  have hsmul_q : (zCurveOf cMin).baseChange ℚ =
      (C1 * ⟨u0, 0, 0, 0⟩) • curveOf a := by
    rw [mul_smul, ← hu0]; exact hC1
  let Cp : VariableChange ℚ_[p] := (C1 * ⟨u0, 0, 0, 0⟩).map (algebraMap ℚ ℚ_[p])
  have hsmul_p : (zCurveOf cMin).baseChange ℚ_[p] = Cp • (curveOf a).baseChange ℚ_[p] := by
    have h1 := congrArg (WeierstrassCurve.map · (algebraMap ℚ ℚ_[p])) hsmul_q
    rw [← map_variableChange] at h1
    have h2 : ((zCurveOf cMin).baseChange ℚ).map (algebraMap ℚ ℚ_[p]) =
        (zCurveOf cMin).baseChange ℚ_[p] := by
      ext <;> simp [baseChange, zCurveOf]
    rw [h2] at h1
    exact h1
  have _ : ((curveOf a).baseChange ℚ_[p]).IsElliptic := by unfold baseChange; infer_instance
  have hpoly : LocalComparison.poly (curveOf a) ⟨p, hp⟩ =
      redPolyAux (((zCurveOf cMin).baseChange ℚ_[p]).reduction ℤ_[p]) :=
    localPoly_eq_redPolyAux ((curveOf a).baseChange ℚ_[p]) ((zCurveOf cMin).baseChange ℚ_[p])
      Cp hsmul_p
  rw [hpoly, redPolyAux_map _ PadicInt.residueField]
  -- Identify the reduction mod p with `(zCurveOf cMin).map (Int.castRingHom (ZMod p))`
  let Wp := (zCurveOf cMin).map (Int.castRingHom (ZMod p))
  have hred_eq : (((zCurveOf cMin).baseChange ℚ_[p]).reduction ℤ_[p]).map
      PadicInt.residueField.toRingHom = Wp := by
    have hint : integralModel ℤ_[p] ((zCurveOf cMin).baseChange ℚ_[p]) =
        (zCurveOf cMin).map (Int.castRingHom ℤ_[p]) := by
      have h_inj := IsFractionRing.injective ℤ_[p] ℚ_[p]
      apply WeierstrassCurve.ext
      · exact h_inj (by simp [integralModel_a₁_eq, baseChange, zCurveOf])
      · exact h_inj (by simp [integralModel_a₂_eq, baseChange, zCurveOf])
      · exact h_inj (by simp [integralModel_a₃_eq, baseChange, zCurveOf])
      · exact h_inj (by simp [integralModel_a₄_eq, baseChange, zCurveOf])
      · exact h_inj (by simp [integralModel_a₆_eq, baseChange, zCurveOf])
    unfold reduction
    rw [hint]
    ext <;> simp [Wp, zCurveOf]
  rw [hred_eq]
  have hEll_iff : Wp.IsElliptic ↔ ¬ ((p : ℤ) ∣ zDisc cMin) := by
    rw [isElliptic_iff, isUnit_iff_ne_zero, ne_eq, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [Wp, zDisc_eq]
  have hC4_iff : Wp.c₄ ≠ 0 ↔ ¬ ((p : ℤ) ∣ zC4 cMin) := by
    rw [ne_eq, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [Wp, zC4_eq]
  unfold redPolyAux
  dsimp only [ab, localABOfMin]
  rw [Nat.card_zmod]
  by_cases hΔ : ¬ ((p : ℤ) ∣ zDisc cMin)
  · have hE : Wp.IsElliptic := hEll_iff.mpr hΔ
    rw [ite_eq_left hE, ite_eq_left hΔ, countAffineMod_spec cMin hE]
    simp only [Int.ofNat_eq_natCast]
    push_cast
    ring
  · have hnE : ¬ Wp.IsElliptic := fun h => hΔ (hEll_iff.mp h)
    rw [ite_eq_right hnE, ite_eq_right hΔ]
    by_cases hc4 : ¬ ((p : ℤ) ∣ zC4 cMin)
    · have hC4 : Wp.c₄ ≠ 0 := hC4_iff.mpr hc4
      have hsp_iff := hasSplitRootMod_spec cMin hc4
      dsimp only at hsp_iff
      rw [ite_eq_left hC4, ite_eq_left hc4, ← hsp_iff]
      cases hsp : hasSplitRootMod p cMin <;> simp
    · have hnC4 : ¬ Wp.c₄ ≠ 0 := fun h => hc4 (hC4_iff.mp h)
      rw [ite_eq_right hnC4, ite_eq_right hc4]
      simp

end LocalMatch

/-! ### Prime-power recurrence, Euler product, and `|a_n| ≤ n^2` bound -/

def primePowPair (ab : ℤ × ℤ) (k : ℕ) : ℤ × ℤ :=
  Nat.rec (motive := fun _ => ℤ × ℤ) (1, ab.1) (fun _ p => (p.2, ab.1 * p.2 - ab.2 * p.1)) k

def primePowCoeff (ab : ℤ × ℤ) (k : ℕ) : ℤ :=
  (primePowPair ab k).1

private lemma primrec_primePowPair : Primrec₂ primePowPair := by
  let S := ((ℤ × ℤ) × ℕ) × ℕ × ℤ × ℤ
  have ha : Primrec (fun x : S => x.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hb : Primrec (fun x : S => x.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hp1 : Primrec (fun x : S => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp2 : Primrec (fun x : S => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hstep : Primrec (fun x : S => (x.2.2.2, x.1.1.1 * x.2.2.2 - x.1.1.2 * x.2.2.1)) :=
    hp2.pair (primrec_int_sub.comp (primrec_int_mul.comp ha hp2) (primrec_int_mul.comp hb hp1))
  exact Primrec.nat_rec' Primrec.snd ((Primrec.const (1 : ℤ)).pair (Primrec.fst.comp Primrec.fst))
    hstep.to₂

private lemma primrec_primePowCoeff : Primrec₂ primePowCoeff :=
  Primrec.fst.comp primrec_primePowPair

private lemma primePowCoeff_zero (ab : ℤ × ℤ) : primePowCoeff ab 0 = 1 := rfl
private lemma primePowCoeff_one (ab : ℤ × ℤ) : primePowCoeff ab 1 = ab.1 := rfl
private lemma primePowCoeff_succ_succ (ab : ℤ × ℤ) (k : ℕ) :
    primePowCoeff ab (k + 2) = ab.1 * primePowCoeff ab (k + 1) - ab.2 * primePowCoeff ab k := by
  unfold primePowCoeff primePowPair
  rfl

private lemma primePowCoeff_eq_invOfUnit (ab : ℤ × ℤ) (k : ℕ) :
    primePowCoeff ab k =
      PowerSeries.coeff k
        (PowerSeries.invOfUnit ((1 - Polynomial.C ab.1 * Polynomial.X +
          Polynomial.C ab.2 * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) 1) := by
  let P : PowerSeries ℤ := ((1 - Polynomial.C ab.1 * Polynomial.X +
    Polynomial.C ab.2 * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ)
  let S : PowerSeries ℤ := PowerSeries.mk (primePowCoeff ab)
  have hPeq : P = 1 - PowerSeries.C ab.1 * PowerSeries.X +
      PowerSeries.C ab.2 * (PowerSeries.X * PowerSeries.X) := by
    simp only [P, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow, sq]
  have hPS : P * S = 1 := by
    rw [hPeq]
    have hexp : (1 - PowerSeries.C ab.1 * PowerSeries.X +
        PowerSeries.C ab.2 * (PowerSeries.X * PowerSeries.X)) * S =
        S - PowerSeries.C ab.1 * (PowerSeries.X * S) +
        PowerSeries.C ab.2 * (PowerSeries.X * (PowerSeries.X * S)) := by ring
    rw [hexp]
    ext n
    rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
    cases n with
    | zero =>
      simp [S, primePowCoeff_zero]
    | succ n =>
      cases n with
      | zero =>
        simp [S, primePowCoeff_zero, primePowCoeff_one]
      | succ n =>
        simp [S, primePowCoeff_succ_succ]
  have hmul := PowerSeries.mul_invOfUnit P (u := (1 : ℤˣ)) (by simp [P])
  have hEq : S = PowerSeries.invOfUnit P 1 := by
    calc S = 1 * S := (one_mul S).symm
      _ = (PowerSeries.invOfUnit P 1 * P) * S := by rw [mul_comm (PowerSeries.invOfUnit P 1) P, hmul]
      _ = PowerSeries.invOfUnit P 1 * (P * S) := mul_assoc _ _ _
      _ = PowerSeries.invOfUnit P 1 := by rw [hPS, mul_one]
  simpa only [S, P, PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff k) hEq

private lemma abs_primePowCoeff_le {p : ℕ} (hp : 2 ≤ p) {ab : ℤ × ℤ}
    (ha : |ab.1| ≤ (p : ℤ)) (hb0 : 0 ≤ ab.2) (hb : ab.2 ≤ (p : ℤ)) (k : ℕ) :
    |primePowCoeff ab k| ≤ (p : ℤ) ^ (2 * k) := by
  have hboth : ∀ n, |primePowCoeff ab n| ≤ (p : ℤ) ^ (2 * n) ∧
      |primePowCoeff ab (n + 1)| ≤ (p : ℤ) ^ (2 * (n + 1)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [primePowCoeff_zero], ?_⟩
      rw [primePowCoeff_one]
      have hp1 : (1 : ℤ) ≤ (p : ℤ) := by omega
      have hsq : (p : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
      exact ha.trans hsq
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [primePowCoeff_succ_succ]
      have h1 : |ab.1 * primePowCoeff ab (m + 1) - ab.2 * primePowCoeff ab m| ≤
          |ab.1| * |primePowCoeff ab (m + 1)| + |ab.2| * |primePowCoeff ab m| := by
        calc |ab.1 * primePowCoeff ab (m + 1) - ab.2 * primePowCoeff ab m|
            ≤ |ab.1 * primePowCoeff ab (m + 1)| + |ab.2 * primePowCoeff ab m| := abs_sub _ _
          _ = |ab.1| * |primePowCoeff ab (m + 1)| + |ab.2| * |primePowCoeff ab m| := by
              rw [abs_mul, abs_mul]
      have hb_abs : |ab.2| ≤ (p : ℤ) := by rwa [abs_of_nonneg hb0]
      have h2 : |ab.1| * |primePowCoeff ab (m + 1)| ≤ (p : ℤ) * (p : ℤ) ^ (2 * (m + 1)) :=
        mul_le_mul ha ih.2 (abs_nonneg _) (by omega)
      have h3 : |ab.2| * |primePowCoeff ab m| ≤ (p : ℤ) * (p : ℤ) ^ (2 * m) :=
        mul_le_mul hb_abs ih.1 (abs_nonneg _) (by omega)
      have hpow_pos : (0 : ℤ) ≤ (p : ℤ) ^ (2 * m) := pow_nonneg (by omega) _
      have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
      have h4 : (p : ℤ) * (p : ℤ) ^ (2 * (m + 1)) + (p : ℤ) * (p : ℤ) ^ (2 * m) ≤
          (p : ℤ) ^ (2 * (m + 2)) := by
        have e1 : (p : ℤ) ^ (2 * (m + 1)) = (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * m) := by
          rw [show 2 * (m + 1) = 2 + 2 * m by omega, pow_add]
        have e2 : (p : ℤ) ^ (2 * (m + 2)) = (p : ℤ) ^ 4 * (p : ℤ) ^ (2 * m) := by
          rw [show 2 * (m + 2) = 4 + 2 * m by omega, pow_add]
        rw [e1, e2]
        have hp2sq : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
        have hp3le : (p : ℤ) ≤ (p : ℤ) * (p : ℤ) ^ 2 := by nlinarith
        have hpoly : (p : ℤ) * (p : ℤ) ^ 2 + (p : ℤ) ≤ (p : ℤ) ^ 4 := by
          have : (p : ℤ) ^ 4 = (p : ℤ) * ((p : ℤ) * (p : ℤ) ^ 2) := by ring
          nlinarith
        nlinarith
      linarith
  exact (hboth k).1

/-- Total computable Dirichlet coefficient function on `Tuple5 × ℕ`. -/
def dirichletCoeff (x : Tuple5 × ℕ) : ℤ :=
  let c0 := scaleToInt x.1
  if x.2 = 0 ∨ zDisc c0 = 0 then 0
  else
    Nat.rec (motive := fun _ => ℤ) 1
      (fun p acc =>
        if Nat.Prime p ∧ x.2 % p = 0 then
          acc * primePowCoeff (localABOfMin p (minModel p c0)) (valAux p x.2)
        else acc)
      (x.2 + 1)

private lemma dirichletCoeff_computable : Computable dirichletCoeff := by
  have hc0 : Computable (fun x : Tuple5 × ℕ => scaleToInt x.1) := scaleToInt_computable.comp fst
  have hn : Computable (fun x : Tuple5 × ℕ => x.2) := snd
  -- First build the product loop as a Primrec function of `(c0, n) : ZTuple5 × ℕ`
  let loop : ZTuple5 × ℕ → ℤ := fun cn =>
    Nat.rec (motive := fun _ => ℤ) 1
      (fun p acc =>
        if Nat.Prime p ∧ cn.2 % p = 0 then
          acc * primePowCoeff (localABOfMin p (minModel p cn.1)) (valAux p cn.2)
        else acc)
      (cn.2 + 1)
  have hloopP : Primrec loop := by
    let S := (ZTuple5 × ℕ) × ℕ × ℤ
    have hc : Primrec (fun x : S => x.1.1) := Primrec.fst.comp Primrec.fst
    have hnn : Primrec (fun x : S => x.1.2) := Primrec.snd.comp Primrec.fst
    have hp : Primrec (fun x : S => x.2.1) := Primrec.fst.comp Primrec.snd
    have hacc : Primrec (fun x : S => x.2.2) := Primrec.snd.comp Primrec.snd
    have hcond : PrimrecPred (fun x : S => Nat.Prime x.2.1 ∧ x.1.2 % x.2.1 = 0) :=
      PrimrecPred.and (primrec_nat_prime.comp hp)
        (Primrec.eq.comp (Primrec.nat_mod.comp hnn hp) (Primrec.const 0))
    have hfac : Primrec (fun x : S =>
        primePowCoeff (localABOfMin x.2.1 (minModel x.2.1 x.1.1)) (valAux x.2.1 x.1.2)) :=
      primrec_primePowCoeff.comp
        (primrec_localABOfMin.comp hp (primrec_minModel.comp hp hc))
        (primrec_valAux.comp hp hnn)
    have hstep : Primrec (fun x : S =>
        if Nat.Prime x.2.1 ∧ x.1.2 % x.2.1 = 0 then
          x.2.2 * primePowCoeff (localABOfMin x.2.1 (minModel x.2.1 x.1.1)) (valAux x.2.1 x.1.2)
        else x.2.2) :=
      Primrec.ite hcond (primrec_int_mul.comp hacc hfac) hacc
    exact Primrec.nat_rec' (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
      (Primrec.const (1 : ℤ)) hstep.to₂
  have hzeroP : PrimrecPred (fun cn : ZTuple5 × ℕ => cn.2 = 0 ∨ zDisc cn.1 = 0) :=
    PrimrecPred.or (Primrec.eq.comp Primrec.snd (Primrec.const 0))
      (Primrec.eq.comp (primrec_zDisc.comp Primrec.fst) (Primrec.const 0))
  have hwrapP : Primrec (fun cn : ZTuple5 × ℕ => if cn.2 = 0 ∨ zDisc cn.1 = 0 then 0 else loop cn) :=
    Primrec.ite hzeroP (Primrec.const (0 : ℤ)) hloopP
  exact (hwrapP.to_comp.comp (hc0.pair hn)).of_eq fun x => rfl

private lemma lfun_isMultiplicative (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    E.LFunction.IsMultiplicative := by
  rw [LocalComparison.formalEuler]
  exact ArithmeticFunction.isMultiplicative_eulerProduct _ fun v =>
    ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _
      (LocalComparison.place v).property.isPrimePow _
      (by simp [LocalComparison.locSer, PowerSeries.constantCoeff_invOfUnit])

private lemma lfun_atPower (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ) :
    E.LFunction ((p : ℕ) ^ k) = PowerSeries.coeff k (LocalComparison.locSer E p) := by
  classical
  have hcc : ∀ q : Nat.Primes, (LocalComparison.locSer E q).constantCoeff = 1 := fun q => by
    simp [LocalComparison.locSer, PowerSeries.constantCoeff_invOfUnit]
  have hign : ∀ {q : Nat.Primes}, q ≠ p → ∀ (f : ArithmeticFunction ℤ),
      (ArithmeticFunction.ofPowerSeries (q : ℕ) (LocalComparison.locSer E q) * f) ((p : ℕ) ^ k) =
        f ((p : ℕ) ^ k) := by
    intro q hpq f
    conv_rhs => rw [← one_mul f]
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    apply Finset.sum_congr rfl
    intro d hd
    congr 1
    by_cases hn : d.1 = 1
    · simp [hn, hcc q]
    · rw [ArithmeticFunction.one_apply_ne hn,
        ArithmeticFunction.ofPowerSeries_apply q.property.one_lt,
        Function.extend_apply', Pi.zero_apply]
      rintro ⟨i, hi⟩
      have hi0 : i ≠ 0 := by intro h; apply hn; rw [← hi, h, pow_zero]
      have hdq : (q : ℕ) ∣ d.1 := hi ▸ dvd_pow_self (q : ℕ) hi0
      have hdp := Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hd)
      have h := q.property.dvd_of_dvd_pow (hdq.trans hdp)
      exact hpq (Subtype.ext ((p.property.dvd_iff_eq q.property.ne_one).mp h).symm)
  let q := fun v => (LocalComparison.place v : ℕ)
  have hin : Function.Injective q := fun _ _ e => LocalComparison.place.injective (Subtype.ext e)
  let _ : Northcott q := ⟨fun b => (Set.finite_Iic b).preimage hin.injOn⟩
  let f := fun v => ArithmeticFunction.ofPowerSeries (q v)
    (LocalComparison.locSer E (LocalComparison.place v))
  have st := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q
    (fun v => LocalComparison.locSer E (LocalComparison.place v))
    (fun v => hcc (LocalComparison.place v)) ((p : ℕ) ^ k)
  obtain ⟨s, hs, hm⟩ :=
    (st.and (Filter.eventually_ge_atTop ({LocalComparison.place.symm p} : Finset _))).exists
  rw [LocalComparison.formalEuler, ← hs]
  change (∏ v ∈ s, f v) _ = _
  rw [← Finset.prod_erase_mul s f (Finset.singleton_subset_iff.mp hm)]
  have key (t : Finset _) (ht : LocalComparison.place.symm p ∉ t) :
      ((∏ v ∈ t, f v) * f (LocalComparison.place.symm p)) ((p : ℕ) ^ k) =
        PowerSeries.coeff k (LocalComparison.locSer E p) := by
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, one_mul]
      unfold f q
      rw [Equiv.apply_symm_apply, ArithmeticFunction.ofPowerSeries_apply_pow p.property.one_lt]
    | @insert v t hv ih =>
      rw [Finset.prod_insert hv, mul_assoc]
      have hne : LocalComparison.place v ≠ p := fun e =>
        ht (Finset.mem_insert.mpr (.inl (by rw [← e, Equiv.symm_apply_apply])))
      rw [hign hne]
      exact ih (fun h => ht (Finset.mem_insert_of_mem h))
  exact key _ (Finset.notMem_erase _ _)

private lemma dirichletCoeff_spec (a : Tuple5) [(curveOf a).IsElliptic] :
    (∀ n : ℕ, dirichletCoeff (a, n) = (curveOf a).LFunction n) ∧
    (∀ n : ℕ, 0 < n → |dirichletCoeff (a, n)| ≤ (n : ℤ) ^ 2) := by
  have hΔ0 : zDisc (scaleToInt a) ≠ 0 := by
    obtain ⟨u0, hu0⟩ := scaleToInt_eq_smul a
    intro h0
    have hq0 : ((zCurveOf (scaleToInt a)).baseChange ℚ).Δ = 0 := by
      rw [show ((zCurveOf (scaleToInt a)).baseChange ℚ).Δ = ((zCurveOf (scaleToInt a)).Δ : ℚ) by
        simp [baseChange]]
      rw [← zDisc_eq, h0, Int.cast_zero]
    rw [hu0, variableChange_Δ] at hq0
    have hu_ne : (((⟨u0, 0, 0, 0⟩ : VariableChange ℚ).u⁻¹ : ℚˣ) : ℚ) ^ 12 ≠ 0 :=
      pow_ne_zero 12 (Units.ne_zero _)
    rcases (inferInstance : (curveOf a).IsElliptic) with ⟨hu⟩
    exact hu.ne_zero ((mul_eq_zero.mp hq0).resolve_left hu_ne)
  have hloop_prod : ∀ (n m : ℕ) (f : ℕ → ℤ),
      Nat.rec (motive := fun _ => ℤ) 1
        (fun p acc => if Nat.Prime p ∧ n % p = 0 then acc * f p else acc) m =
      ∏ p ∈ (Finset.range m).filter (fun p => Nat.Prime p ∧ n % p = 0), f p := by
    intro n m f
    induction m with
    | zero => simp
    | succ k ih =>
      change (if Nat.Prime k ∧ n % k = 0 then _ * f k else _) = _
      rw [ih, Finset.range_add_one, Finset.filter_insert]
      by_cases hk : Nat.Prime k ∧ n % k = 0
      · rw [ite_eq_left hk, ite_eq_left hk, Finset.prod_insert (by simp), mul_comm]
      · rw [ite_eq_right hk, ite_eq_right hk]
  have hpf_eq : ∀ n : ℕ, 0 < n →
      (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ n % p = 0) = n.primeFactors := by
    intro n hn
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors, ne_eq, hn.ne',
      not_false_eq_true, and_true]
    constructor
    · rintro ⟨_, hp, hmod⟩
      exact ⟨hp, Nat.dvd_of_mod_eq_zero hmod⟩
    · rintro ⟨hp, hdvd⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hdvd), hp, Nat.mod_eq_zero_of_dvd hdvd⟩
  have hlfun_prod : ∀ n : ℕ, n ≠ 0 →
      (curveOf a).LFunction n =
        ∏ p ∈ n.primeFactors, (curveOf a).LFunction (p ^ n.factorization p) := by
    intro n hn0
    have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
    conv_lhs => rw [← hfac]
    exact (lfun_isMultiplicative (curveOf a)).map_prod (fun p => p ^ n.factorization p)
      n.primeFactors fun p hp q hq hpq =>
        Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
  have heq : ∀ n : ℕ, dirichletCoeff (a, n) = (curveOf a).LFunction n := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      simp [dirichletCoeff]
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      rw [dirichletCoeff, ite_eq_right (by tauto), hloop_prod n (n + 1), hpf_eq n hn, hlfun_prod n hn0]
      apply Finset.prod_congr rfl
      intro p hp
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      letI : Fact p.Prime := ⟨hp_prime⟩
      rw [valAux_spec hp_prime hn, lfun_atPower (curveOf a) ⟨p, hp_prime⟩ (n.factorization p)]
      unfold LocalComparison.locSer
      rw [localABOfMin_spec (p := p) a, primePowCoeff_eq_invOfUnit]
  refine ⟨heq, fun n hn => ?_⟩
  rw [heq n, hlfun_prod n hn.ne']
  have hprod_abs : |∏ p ∈ n.primeFactors, (curveOf a).LFunction (p ^ n.factorization p)| =
      ∏ p ∈ n.primeFactors, |(curveOf a).LFunction (p ^ n.factorization p)| := by
    exact Finset.abs_prod n.primeFactors _
  rw [hprod_abs]
  have hprod_mono : ∀ (s : Finset ℕ) (f g : ℕ → ℤ),
      (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    intro s f g hf hfg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx]
      have hfx := hf x (Finset.mem_insert_self x s)
      have hle := hfg x (Finset.mem_insert_self x s)
      have hsp : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul hle (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hsp (hfx.trans hle)
  have hle_prod : ∏ p ∈ n.primeFactors, |(curveOf a).LFunction (p ^ n.factorization p)| ≤
      ∏ p ∈ n.primeFactors, (p : ℤ) ^ (2 * n.factorization p) := by
    refine hprod_mono n.primeFactors _ _ (fun _ _ => abs_nonneg _) fun p hp => ?_
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    letI : Fact p.Prime := ⟨hp_prime⟩
    obtain ⟨ap, bp, hpoly, hshape⟩ := LocalComparison.polyShape (curveOf a) ⟨p, hp_prime⟩
    have hcoeff : (curveOf a).LFunction (p ^ n.factorization p) =
        primePowCoeff (ap, bp) (n.factorization p) := by
      rw [lfun_atPower (curveOf a) ⟨p, hp_prime⟩ (n.factorization p)]
      unfold LocalComparison.locSer
      rw [hpoly, primePowCoeff_eq_invOfUnit]
    rw [hcoeff]
    have hap : |ap| ≤ (p : ℤ) := by
      rcases hshape with ⟨_, hsq⟩ | ⟨_, h1⟩
      · have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp_prime.two_le
        by_cases hp4 : (4 : ℤ) ≤ (p : ℤ)
        · have h1 : |ap| ^ 2 ≤ (p : ℤ) ^ 2 := by rw [sq_abs]; nlinarith
          nlinarith [abs_nonneg ap]
        · have hcases : (p : ℤ) = 2 ∨ (p : ℤ) = 3 := by omega
          rcases hcases with hp2' | hp3'
          · rw [hp2'] at hsq ⊢
            have h1 : |ap| ^ 2 ≤ 8 := by rw [sq_abs]; linarith
            have : |ap| ≤ 2 := by nlinarith [abs_nonneg ap]
            exact this
          · rw [hp3'] at hsq ⊢
            have h1 : |ap| ^ 2 ≤ 12 := by rw [sq_abs]; linarith
            have : |ap| ≤ 3 := by nlinarith [abs_nonneg ap]
            exact this
      · have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp_prime.two_le
        linarith
    have hbp0 : 0 ≤ bp := by
      rcases hshape with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Int.natCast_nonneg p
      · exact le_rfl
    have hbp : bp ≤ (p : ℤ) := by
      rcases hshape with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact le_rfl
      · exact Int.natCast_nonneg p
    exact abs_primePowCoeff_le hp_prime.two_le hap hbp0 hbp (n.factorization p)
  have hprod_eq : (∏ p ∈ n.primeFactors, (p : ℤ) ^ (2 * n.factorization p)) = (n : ℤ) ^ 2 := by
    have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne'
    have hnat : ∏ p ∈ n.primeFactors, p ^ (2 * n.factorization p) = n ^ 2 := by
      calc ∏ p ∈ n.primeFactors, p ^ (2 * n.factorization p)
          = ∏ p ∈ n.primeFactors, (p ^ n.factorization p) ^ 2 := by
            apply Finset.prod_congr rfl
            intro p _
            rw [mul_comm, pow_mul]
        _ = (∏ p ∈ n.primeFactors, p ^ n.factorization p) ^ 2 := Finset.prod_pow _ _ _
        _ = n ^ 2 := by rw [hfac]
    exact_mod_cast hnat
  exact hle_prod.trans_eq hprod_eq

end RankDirichletAux

open RankDirichletAux

theorem Conjectures.CenterManuscripts.RankDirichletCoefficients : (by
  classical
  exact let A := ℚ × ℚ × ℚ × ℚ × ℚ; let W := fun a : A => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩ : WeierstrassCurve ℚ); let B := fun (b : ℕ → ℤ) => ∀ n : ℕ, 0 < n → |b n| ≤ (n : ℤ)^2; ∃ c : A × ℕ → ℤ, Computable c ∧ ∀ a : A, ∀ [h : (W a).IsElliptic], (∀ n : ℕ, c (a,n) = (W a).LFunction n) ∧ B (fun n => c (a,n))) := by
  classical
  exact ⟨dirichletCoeff, dirichletCoeff_computable, fun a h => @dirichletCoeff_spec a h⟩


