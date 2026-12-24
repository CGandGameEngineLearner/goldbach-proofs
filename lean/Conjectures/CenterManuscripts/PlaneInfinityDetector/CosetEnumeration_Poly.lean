import Mathlib
import Conjectures.CenterManuscripts.FieldMordellWeil

namespace Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

def shortE (A B : ℚ) : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, A, B⟩

theorem isElliptic_shortE_iff (A B : ℚ) :
    (shortE A B).IsElliptic ↔ 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
  have hΔ : (shortE A B).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
    simp [shortE, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  constructor
  · intro h
    have hne : (shortE A B).Δ ≠ 0 := h.isUnit.ne_zero
    rw [hΔ] at hne
    intro hz
    exact hne (by simp [hz])
  · intro h
    refine ⟨IsUnit.mk0 _ ?_⟩
    rw [hΔ]
    exact mul_ne_zero (by norm_num) h

lemma shortE_equation_iff (A B x y : ℚ) :
    (shortE A B).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + A * x + B := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [shortE]

lemma shortE_nonsingular_iff (A B : ℚ) [(shortE A B).IsElliptic] (x y : ℚ) :
    (shortE A B).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 + A * x + B := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, shortE_equation_iff]

def toOpt {A B : ℚ} : (shortE A B).toAffine.Point → Option (ℚ × ℚ)
  | .zero => none
  | .some x y _ => some (x, y)

theorem toOpt_injective {A B : ℚ} : Function.Injective (@toOpt A B) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [toOpt] at h
  · simp [toOpt] at h
  · simp [toOpt] at h
    rcases h with ⟨rfl, rfl⟩
    rfl

def onCurve (A B : ℚ) : Option (ℚ × ℚ) → Bool
  | none => true
  | some (x, y) => decide (y ^ 2 = x ^ 3 + A * x + B)

theorem onCurve_iff {A B : ℚ} [(shortE A B).IsElliptic] (p : Option (ℚ × ℚ)) :
    onCurve A B p = true ↔ ∃ P : (shortE A B).toAffine.Point, toOpt P = p := by
  cases p with
  | none =>
    simp only [onCurve, true_iff]
    exact ⟨0, rfl⟩
  | some u =>
    rcases u with ⟨x, y⟩
    simp only [onCurve, decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨.some x y ((shortE_nonsingular_iff A B x y).mpr h), rfl⟩
    · rintro ⟨P, hP⟩
      cases P with
      | zero => simp [toOpt] at hP
      | some x' y' h' =>
        simp [toOpt] at hP
        rcases hP with ⟨rfl, rfl⟩
        exact (shortE_nonsingular_iff A B x' y').mp h'

def ofOpt (A B : ℚ) [(shortE A B).IsElliptic] (p : Option (ℚ × ℚ))
    (hp : onCurve A B p = true) : (shortE A B).toAffine.Point :=
  match p, hp with
  | none, _ => 0
  | some (x, y), hp =>
    .some x y ((shortE_nonsingular_iff A B x y).mpr (of_decide_eq_true hp))

theorem toOpt_ofOpt (A B : ℚ) [(shortE A B).IsElliptic] (p : Option (ℚ × ℚ))
    (hp : onCurve A B p = true) : toOpt (ofOpt A B p hp) = p := by
  cases p with
  | none => rfl
  | some u => rcases u with ⟨x, y⟩; rfl

theorem ofOpt_toOpt (A B : ℚ) [(shortE A B).IsElliptic] (P : (shortE A B).toAffine.Point)
    (hp : onCurve A B (toOpt P) = true) : ofOpt A B (toOpt P) hp = P :=
  toOpt_injective (toOpt_ofOpt A B (toOpt P) hp)

def bitStep (s : ℕ × List Bool) : ℕ × List Bool :=
  if s.1 = 0 then s else (s.1 / 2, decide (s.1 % 2 = 1) :: s.2)

def bits (m : ℕ) : List Bool :=
  (bitStep^[m] (m, [])).2

def evalBits (bs : List Bool) (acc : ℕ) : ℕ :=
  bs.foldl (fun n b => 2 * n + if b then 1 else 0) acc

private lemma bitStep_evalBits (s : ℕ × List Bool) :
    evalBits (bitStep s).2 (bitStep s).1 = evalBits s.2 s.1 := by
  unfold bitStep
  split_ifs with h
  · rfl
  · simp only [evalBits, List.foldl_cons]
    congr 1
    by_cases hodd : s.1 % 2 = 1 <;> simp [hodd] <;> omega

private lemma bitStep_fst_le (k : ℕ) (s : ℕ × List Bool) :
    (bitStep^[k] s).1 ≤ s.1 - k := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h1 := ih (bitStep s)
    by_cases h : s.1 = 0
    · have hst : bitStep s = s := by simp [bitStep, h]
      rw [hst] at h1 ⊢
      omega
    · have hst : (bitStep s).1 = s.1 / 2 := by simp [bitStep, h]
      rw [hst] at h1
      omega

lemma evalBits_bits (m : ℕ) : evalBits (bits m) 0 = m := by
  have hinv : ∀ k s, evalBits (bitStep^[k] s).2 (bitStep^[k] s).1 = evalBits s.2 s.1 := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih =>
      intro s
      rw [Function.iterate_succ_apply', bitStep_evalBits, ih]
  have h0 : (bitStep^[m] (m, [])).1 = 0 := by
    have hle := bitStep_fst_le m (m, [])
    omega
  have hev := hinv m (m, [])
  rw [h0] at hev
  simpa [bits, evalBits] using hev

noncomputable def doublePair (W : WeierstrassCurve ℚ) (p : ℚ[X] × ℚ[X]) : ℚ[X] × ℚ[X] :=
  let f := p.1
  let g := p.2
  let f2 := f ^ 2
  let g2 := g ^ 2
  let fg := f * g
  (f2 ^ 2 - C W.b₄ * f2 * g2 - C (2 * W.b₆) * fg * g2 - C W.b₈ * g2 ^ 2,
   C 4 * f2 * fg + C W.b₂ * f2 * g2 + C (2 * W.b₄) * fg * g2 + C W.b₆ * g2 ^ 2)

noncomputable def addOnePair (W : WeierstrassCurve ℚ) (p q : ℚ[X] × ℚ[X]) : ℚ[X] × ℚ[X] :=
  let s := p.1 * q.1
  let t := p.1 * q.2 + p.2 * q.1
  let u := p.2 * q.2
  let T := C 2 * t * s + C W.b₂ * s * u + C W.b₄ * t * u + C W.b₆ * u ^ 2
  let U := t ^ 2 - C 4 * s * u
  (T - X * U, U)

noncomputable def ladderStep (W : WeierstrassCurve ℚ)
    (st : (ℚ[X] × ℚ[X]) × (ℚ[X] × ℚ[X])) (b : Bool) :
    (ℚ[X] × ℚ[X]) × (ℚ[X] × ℚ[X]) :=
  if b then
    (addOnePair W st.2 st.1, doublePair W st.2)
  else
    (doublePair W st.1, addOnePair W st.2 st.1)

noncomputable def mulPolyPair (W : WeierstrassCurve ℚ) (m : ℕ) : ℚ[X] × ℚ[X] :=
  ((bits m).foldl (ladderStep W) ((1, 0), (X, 1))).1

noncomputable def phiPoly (A B : ℚ) (m : ℕ) : ℚ[X] :=
  (mulPolyPair (shortE A B) m).1

noncomputable def psiSq (A B : ℚ) (m : ℕ) : ℚ[X] :=
  (mulPolyPair (shortE A B) m).2

private def GoodDeg (k : ℕ) (p : ℚ[X] × ℚ[X]) : Prop :=
  if k = 0 then p.1 = 1 ∧ p.2 = 0
  else
    p.1.natDegree ≤ k ^ 2 ∧ p.1.coeff (k ^ 2) = 1 ∧
    p.2.natDegree ≤ k ^ 2 - 1 ∧ p.2.coeff (k ^ 2 - 1) = (k : ℚ) ^ 2

private def GoodEval (W : WeierstrassCurve ℚ) (k : ℕ) (p : ℚ[X] × ℚ[X]) : Prop :=
  ∀ {x y : ℚ} (h : W.toAffine.Nonsingular x y),
    ∃ t : ℚ, t ≠ 0 ∧ t • (k • Point.some x y h).xRep = ![p.1.eval x, p.2.eval x]

private lemma coeff_eq_zero_of_lt {p : ℚ[X]} {n d : ℕ} (h : p.natDegree ≤ n) (hlt : n < d) :
    p.coeff d = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h hlt)

private lemma deg_C_mul_le {a : ℚ} {p : ℚ[X]} {d : ℕ} (h : p.natDegree ≤ d) :
    (C a * p).natDegree ≤ d :=
  (Polynomial.natDegree_C_mul_le a p).trans h

private lemma nd_add {p q : ℚ[X]} {d : ℕ} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (p + q).natDegree ≤ d :=
  (Polynomial.natDegree_add_le_of_le hp hq).trans (max_le le_rfl le_rfl)

private lemma nd_sub {p q : ℚ[X]} {d : ℕ} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (p - q).natDegree ≤ d :=
  (Polynomial.natDegree_sub_le_of_le hp hq).trans (max_le le_rfl le_rfl)

private lemma goodDeg_double (W : WeierstrassCurve ℚ) (k : ℕ) (p : ℚ[X] × ℚ[X])
    (hp : GoodDeg k p) : GoodDeg (2 * k) (doublePair W p) := by
  by_cases hk : k = 0
  · subst hk
    simp only [GoodDeg, ↓reduceIte] at hp
    rcases hp with ⟨h1, h2⟩
    simp [GoodDeg, doublePair, h1, h2]
  · have h2k : 2 * k ≠ 0 := by omega
    simp only [GoodDeg, hk, h2k, ↓reduceIte] at hp ⊢
    rcases hp with ⟨hf_d, hf_c, hg_d, hg_c⟩
    have hk_pos : 1 ≤ k := by omega
    have hk1 : 1 ≤ k ^ 2 := by nlinarith
    have h4k : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    have hf2_d : (p.1 ^ 2).natDegree ≤ 2 * k ^ 2 := by
      simpa using Polynomial.natDegree_pow_le_of_le 2 hf_d
    have hf2_c : (p.1 ^ 2).coeff (2 * k ^ 2) = 1 := by
      rw [Polynomial.coeff_pow_of_natDegree_le hf_d, hf_c, one_pow]
    have hg2_d : (p.2 ^ 2).natDegree ≤ 2 * (k ^ 2 - 1) := by
      simpa using Polynomial.natDegree_pow_le_of_le 2 hg_d
    have hfg_d : (p.1 * p.2).natDegree ≤ 2 * k ^ 2 - 1 := by
      have := Polynomial.natDegree_mul_le_of_le hf_d hg_d
      omega
    have hfg_c : (p.1 * p.2).coeff (2 * k ^ 2 - 1) = (k : ℚ) ^ 2 := by
      have heq : 2 * k ^ 2 - 1 = k ^ 2 + (k ^ 2 - 1) := by omega
      rw [heq, Polynomial.coeff_mul_add_eq_of_natDegree_le hf_d hg_d, hf_c, hg_c, one_mul]
    have hf4_d : ((p.1 ^ 2) ^ 2).natDegree ≤ 4 * k ^ 2 := by
      have := Polynomial.natDegree_pow_le_of_le 2 hf2_d
      omega
    have hf4_c : ((p.1 ^ 2) ^ 2).coeff (4 * k ^ 2) = 1 := by
      have heq : 4 * k ^ 2 = 2 * (2 * k ^ 2) := by ring
      rw [heq, Polynomial.coeff_pow_of_natDegree_le hf2_d, hf2_c, one_pow]
    have ht2_d : (C W.b₄ * p.1 ^ 2 * p.2 ^ 2).natDegree ≤ 4 * k ^ 2 - 2 := by
      have h1 := deg_C_mul_le (a := W.b₄) hf2_d
      have h2 := Polynomial.natDegree_mul_le_of_le h1 hg2_d
      omega
    have ht3_d : (C (2 * W.b₆) * (p.1 * p.2) * p.2 ^ 2).natDegree ≤ 4 * k ^ 2 - 3 := by
      have h1 := deg_C_mul_le (a := 2 * W.b₆) hfg_d
      have h2 := Polynomial.natDegree_mul_le_of_le h1 hg2_d
      omega
    have ht4_d : (C W.b₈ * (p.2 ^ 2) ^ 2).natDegree ≤ 4 * k ^ 2 - 4 := by
      have h1 := Polynomial.natDegree_pow_le_of_le 2 hg2_d
      have h2 := deg_C_mul_le (a := W.b₈) h1
      omega
    have hg1_d : (C 4 * p.1 ^ 2 * (p.1 * p.2)).natDegree ≤ 4 * k ^ 2 - 1 := by
      have h1 := deg_C_mul_le (a := (4 : ℚ)) hf2_d
      have h2 := Polynomial.natDegree_mul_le_of_le h1 hfg_d
      omega
    have hg1_c : (C 4 * p.1 ^ 2 * (p.1 * p.2)).coeff (4 * k ^ 2 - 1) = ((2 * k : ℕ) : ℚ) ^ 2 := by
      have heq : 4 * k ^ 2 - 1 = 2 * k ^ 2 + (2 * k ^ 2 - 1) := by omega
      rw [mul_assoc, Polynomial.coeff_C_mul, heq,
        Polynomial.coeff_mul_add_eq_of_natDegree_le hf2_d hfg_d, hf2_c, hfg_c]
      push_cast
      ring
    have hgb2_d : (C W.b₂ * p.1 ^ 2 * p.2 ^ 2).natDegree ≤ 4 * k ^ 2 - 2 := by
      have h1 := deg_C_mul_le (a := W.b₂) hf2_d
      have h2 := Polynomial.natDegree_mul_le_of_le h1 hg2_d
      omega
    have hgb4_d : (C (2 * W.b₄) * (p.1 * p.2) * p.2 ^ 2).natDegree ≤ 4 * k ^ 2 - 3 := by
      have h1 := deg_C_mul_le (a := 2 * W.b₄) hfg_d
      have h2 := Polynomial.natDegree_mul_le_of_le h1 hg2_d
      omega
    have hgb6_d : (C W.b₆ * (p.2 ^ 2) ^ 2).natDegree ≤ 4 * k ^ 2 - 4 := by
      have h1 := Polynomial.natDegree_pow_le_of_le 2 hg2_d
      have h2 := deg_C_mul_le (a := W.b₆) h1
      omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [doublePair]
      rw [h4k]
      exact nd_sub (nd_sub (nd_sub hf4_d (ht2_d.trans (by omega))) (ht3_d.trans (by omega)))
        (ht4_d.trans (by omega))
    · dsimp [doublePair]
      rw [h4k, hf4_c, coeff_eq_zero_of_lt ht2_d (by omega), coeff_eq_zero_of_lt ht3_d (by omega),
        coeff_eq_zero_of_lt ht4_d (by omega)]
      ring
    · dsimp [doublePair]
      rw [h4k]
      exact nd_add (nd_add (nd_add hg1_d (hgb2_d.trans (by omega))) (hgb4_d.trans (by omega)))
        (hgb6_d.trans (by omega))
    · dsimp [doublePair]
      rw [h4k, hg1_c, coeff_eq_zero_of_lt hgb2_d (by omega), coeff_eq_zero_of_lt hgb4_d (by omega),
        coeff_eq_zero_of_lt hgb6_d (by omega)]
      push_cast
      ring

private lemma goodDeg_addOne (W : WeierstrassCurve ℚ) (k : ℕ) (p q : ℚ[X] × ℚ[X])
    (hp : GoodDeg (k + 1) p) (hq : GoodDeg k q) : GoodDeg (2 * k + 1) (addOnePair W p q) := by
  by_cases hk : k = 0
  · subst hk
    simp only [GoodDeg, ↓reduceIte] at hq
    rcases hq with ⟨hq1, hq2⟩
    have hp1 : p.1.natDegree ≤ 1 ∧ p.1.coeff 1 = 1 := by
      simp only [GoodDeg, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hp
      exact ⟨by simpa using hp.1, by simpa using hp.2.1⟩
    have hp2 : p.2.natDegree ≤ 0 ∧ p.2.coeff 0 = 1 := by
      simp only [GoodDeg, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hp
      exact ⟨by simpa using hp.2.2.1, by simpa using hp.2.2.2⟩
    have hp2eq : p.2 = 1 := by
      rw [Polynomial.eq_C_of_natDegree_le_zero hp2.1, hp2.2, map_one]
    have hres : addOnePair W p q = (C 2 * p.1 - X, 1) := by
      ext <;> simp [addOnePair, hq1, hq2, hp2eq]
    rw [hres]
    simp only [GoodDeg, Nat.mul_zero, zero_add, one_ne_zero, ↓reduceIte, one_pow, Nat.sub_self,
      Nat.cast_one]
    refine ⟨?_, ?_, by simp, by simp⟩
    · exact nd_sub (deg_C_mul_le (a := (2 : ℚ)) hp1.1) Polynomial.natDegree_X_le
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hp1.2, Polynomial.coeff_X_one]
      ring
  · have hkp : k + 1 ≠ 0 := by omega
    have h2k1 : 2 * k + 1 ≠ 0 := by omega
    simp only [GoodDeg, hk, hkp, h2k1, ↓reduceIte] at hp hq ⊢
    rcases hp with ⟨hfa_d, hfa_c, hga_d, hga_c⟩
    rcases hq with ⟨hfb_d, hfb_c, hgb_d, hgb_c⟩
    set a := k + 1
    set b := k
    have ha_ge : 2 ≤ a := by omega
    have hb_ge : 1 ≤ b := by omega
    have ha1 : 4 ≤ a ^ 2 := by nlinarith
    have hb1 : 1 ≤ b ^ 2 := by nlinarith
    have hD_add : (2 * k + 1) ^ 2 + 1 = 2 * (a ^ 2 + b ^ 2) := by
      dsimp [a, b]
      ring
    have hD : (2 * k + 1) ^ 2 = 2 * (a ^ 2 + b ^ 2) - 1 := by omega
    have hD1 : (2 * k + 1) ^ 2 - 1 = 2 * (a ^ 2 + b ^ 2 - 1) := by omega
    have hs_d : (p.1 * q.1).natDegree ≤ a ^ 2 + b ^ 2 :=
      Polynomial.natDegree_mul_le_of_le hfa_d hfb_d
    have hs_c : (p.1 * q.1).coeff (a ^ 2 + b ^ 2) = 1 := by
      rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hfa_d hfb_d, hfa_c, hfb_c, mul_one]
    have hfg1_d : (p.1 * q.2).natDegree ≤ a ^ 2 + b ^ 2 - 1 := by
      have := Polynomial.natDegree_mul_le_of_le hfa_d hgb_d
      omega
    have hfg1_c : (p.1 * q.2).coeff (a ^ 2 + b ^ 2 - 1) = (b : ℚ) ^ 2 := by
      have heq : a ^ 2 + b ^ 2 - 1 = a ^ 2 + (b ^ 2 - 1) := by omega
      rw [heq, Polynomial.coeff_mul_add_eq_of_natDegree_le hfa_d hgb_d, hfa_c, hgb_c, one_mul]
    have hfg2_d : (p.2 * q.1).natDegree ≤ a ^ 2 + b ^ 2 - 1 := by
      have := Polynomial.natDegree_mul_le_of_le hga_d hfb_d
      omega
    have hfg2_c : (p.2 * q.1).coeff (a ^ 2 + b ^ 2 - 1) = (a : ℚ) ^ 2 := by
      have heq : a ^ 2 + b ^ 2 - 1 = (a ^ 2 - 1) + b ^ 2 := by omega
      rw [heq, Polynomial.coeff_mul_add_eq_of_natDegree_le hga_d hfb_d, hga_c, hfb_c, mul_one]
    have ht_d : (p.1 * q.2 + p.2 * q.1).natDegree ≤ a ^ 2 + b ^ 2 - 1 :=
      nd_add hfg1_d hfg2_d
    have ht_c : (p.1 * q.2 + p.2 * q.1).coeff (a ^ 2 + b ^ 2 - 1) = (b : ℚ) ^ 2 + (a : ℚ) ^ 2 := by
      rw [Polynomial.coeff_add, hfg1_c, hfg2_c]
    have hdiff_d : (p.1 * q.2 - p.2 * q.1).natDegree ≤ a ^ 2 + b ^ 2 - 1 :=
      nd_sub hfg1_d hfg2_d
    have hdiff_c : (p.1 * q.2 - p.2 * q.1).coeff (a ^ 2 + b ^ 2 - 1) = (b : ℚ) ^ 2 - (a : ℚ) ^ 2 := by
      rw [Polynomial.coeff_sub, hfg1_c, hfg2_c]
    have hu_d : (p.2 * q.2).natDegree ≤ a ^ 2 + b ^ 2 - 2 := by
      have := Polynomial.natDegree_mul_le_of_le hga_d hgb_d
      omega
    have hUeq : (p.1 * q.2 + p.2 * q.1) ^ 2 - C 4 * (p.1 * q.1) * (p.2 * q.2) =
        (p.1 * q.2 - p.2 * q.1) ^ 2 := by
      rw [map_ofNat]
      ring
    have hU_d : ((p.1 * q.2 + p.2 * q.1) ^ 2 - C 4 * (p.1 * q.1) * (p.2 * q.2)).natDegree ≤
        (2 * k + 1) ^ 2 - 1 := by
      rw [hUeq, hD1]
      exact Polynomial.natDegree_pow_le_of_le 2 hdiff_d
    have hU_c : ((p.1 * q.2 + p.2 * q.1) ^ 2 - C 4 * (p.1 * q.1) * (p.2 * q.2)).coeff
        ((2 * k + 1) ^ 2 - 1) = ((2 * k + 1 : ℕ) : ℚ) ^ 2 := by
      rw [hUeq, hD1, Polynomial.coeff_pow_of_natDegree_le hdiff_d, hdiff_c]
      simp only [a, b]
      push_cast
      ring
    have hT1_d : (C 2 * (p.1 * q.2 + p.2 * q.1) * (p.1 * q.1)).natDegree ≤ (2 * k + 1) ^ 2 := by
      have h1 := deg_C_mul_le (a := (2 : ℚ)) ht_d
      have h2 := Polynomial.natDegree_mul_le_of_le h1 hs_d
      omega
    have hT1_c : (C 2 * (p.1 * q.2 + p.2 * q.1) * (p.1 * q.1)).coeff ((2 * k + 1) ^ 2) =
        2 * ((b : ℚ) ^ 2 + (a : ℚ) ^ 2) := by
      have heq : (2 * k + 1) ^ 2 = (a ^ 2 + b ^ 2 - 1) + (a ^ 2 + b ^ 2) := by omega
      rw [mul_assoc, Polynomial.coeff_C_mul, heq,
        Polynomial.coeff_mul_add_eq_of_natDegree_le ht_d hs_d, ht_c, hs_c, mul_one]
    have hT2_d : (C W.b₂ * (p.1 * q.1) * (p.2 * q.2)).natDegree ≤ (2 * k + 1) ^ 2 - 1 := by
      have h1 := deg_C_mul_le (a := W.b₂) hs_d
      have h2 := Polynomial.natDegree_mul_le_of_le h1 hu_d
      omega
    have hT3_d : (C W.b₄ * (p.1 * q.2 + p.2 * q.1) * (p.2 * q.2)).natDegree ≤ (2 * k + 1) ^ 2 - 2 := by
      have h1 := deg_C_mul_le (a := W.b₄) ht_d
      have h2 := Polynomial.natDegree_mul_le_of_le h1 hu_d
      omega
    have hT4_d : (C W.b₆ * (p.2 * q.2) ^ 2).natDegree ≤ (2 * k + 1) ^ 2 - 3 := by
      have h1 := Polynomial.natDegree_pow_le_of_le 2 hu_d
      have h2 := deg_C_mul_le (a := W.b₆) h1
      omega
    have hT_d : (C 2 * (p.1 * q.2 + p.2 * q.1) * (p.1 * q.1) +
        C W.b₂ * (p.1 * q.1) * (p.2 * q.2) +
        C W.b₄ * (p.1 * q.2 + p.2 * q.1) * (p.2 * q.2) +
        C W.b₆ * (p.2 * q.2) ^ 2).natDegree ≤ (2 * k + 1) ^ 2 := by
      exact nd_add (nd_add (nd_add hT1_d (hT2_d.trans (by omega))) (hT3_d.trans (by omega)))
        (hT4_d.trans (by omega))
    have hT_c : (C 2 * (p.1 * q.2 + p.2 * q.1) * (p.1 * q.1) +
        C W.b₂ * (p.1 * q.1) * (p.2 * q.2) +
        C W.b₄ * (p.1 * q.2 + p.2 * q.1) * (p.2 * q.2) +
        C W.b₆ * (p.2 * q.2) ^ 2).coeff ((2 * k + 1) ^ 2) =
        2 * ((b : ℚ) ^ 2 + (a : ℚ) ^ 2) := by
      simp only [Polynomial.coeff_add]
      rw [hT1_c, coeff_eq_zero_of_lt hT2_d (by omega), coeff_eq_zero_of_lt hT3_d (by omega),
        coeff_eq_zero_of_lt hT4_d (by omega)]
      ring
    have hXU_d : (X * ((p.1 * q.2 + p.2 * q.1) ^ 2 - C 4 * (p.1 * q.1) * (p.2 * q.2))).natDegree ≤
        (2 * k + 1) ^ 2 := by
      have h1 := Polynomial.natDegree_mul_le_of_le Polynomial.natDegree_X_le hU_d
      omega
    have hXU_c : (X * ((p.1 * q.2 + p.2 * q.1) ^ 2 - C 4 * (p.1 * q.1) * (p.2 * q.2))).coeff
        ((2 * k + 1) ^ 2) = ((2 * k + 1 : ℕ) : ℚ) ^ 2 := by
      have heq : (2 * k + 1) ^ 2 = ((2 * k + 1) ^ 2 - 1) + 1 := by omega
      rw [heq, Polynomial.coeff_X_mul, hU_c]
    refine ⟨?_, ?_, hU_d, hU_c⟩
    · dsimp [addOnePair]
      exact nd_sub hT_d hXU_d
    · dsimp [addOnePair]
      change (C 2 * (p.1 * q.2 + p.2 * q.1) * (p.1 * q.1) +
          C W.b₂ * (p.1 * q.1) * (p.2 * q.2) +
          C W.b₄ * (p.1 * q.2 + p.2 * q.1) * (p.2 * q.2) +
          C W.b₆ * (p.2 * q.2) ^ 2).coeff ((2 * k + 1) ^ 2) -
        (X * ((p.1 * q.2 + p.2 * q.1) ^ 2 - C 4 * (p.1 * q.1) * (p.2 * q.2))).coeff
          ((2 * k + 1) ^ 2) = 1
      rw [hT_c, hXU_c]
      simp only [a, b]
      push_cast
      ring

private lemma addSubMap_eval_smul (W : WeierstrassCurve ℚ) (c : ℚ) (v : Fin 3 → ℚ) (i : Fin 3) :
    (WeierstrassCurve.addSubMap W i).eval (c • v) =
      c ^ 2 * (WeierstrassCurve.addSubMap W i).eval v :=
  (WeierstrassCurve.isHomogeneous_addSubMap W i).eval_smul c v

private lemma doublePair_eval (W : WeierstrassCurve ℚ) (p : ℚ[X] × ℚ[X]) (x : ℚ) :
    (doublePair W p).1.eval x =
      (WeierstrassCurve.addSubMap W 0).eval
        ![(p.1.eval x) ^ 2, 2 * p.1.eval x * p.2.eval x, (p.2.eval x) ^ 2] ∧
    (doublePair W p).2.eval x =
      (WeierstrassCurve.addSubMap W 1).eval
        ![(p.1.eval x) ^ 2, 2 * p.1.eval x * p.2.eval x, (p.2.eval x) ^ 2] := by
  constructor
  · simp only [doublePair, WeierstrassCurve.addSubMap, eval_sub, eval_mul, eval_pow, eval_C,
      MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring
  · simp only [doublePair, WeierstrassCurve.addSubMap, eval_add, eval_mul, eval_pow, eval_C,
      MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring

private lemma addOnePair_eval (W : WeierstrassCurve ℚ) (p q : ℚ[X] × ℚ[X]) (x : ℚ) :
    let v : Fin 3 → ℚ :=
      ![p.1.eval x * q.1.eval x, p.1.eval x * q.2.eval x + p.2.eval x * q.1.eval x,
        p.2.eval x * q.2.eval x]
    (addOnePair W p q).1.eval x =
      (WeierstrassCurve.addSubMap W 1).eval v - x * (WeierstrassCurve.addSubMap W 2).eval v ∧
    (addOnePair W p q).2.eval x = (WeierstrassCurve.addSubMap W 2).eval v := by
  constructor
  · simp only [addOnePair, WeierstrassCurve.addSubMap, eval_sub, eval_add, eval_mul, eval_pow,
      eval_C, eval_X, MvPolynomial.eval_add, MvPolynomial.eval_sub, MvPolynomial.eval_mul,
      MvPolynomial.eval_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · simp only [addOnePair, WeierstrassCurve.addSubMap, eval_sub, eval_add, eval_mul, eval_pow,
      eval_C, MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_pow,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

private lemma goodEval_double (W : WeierstrassCurve ℚ) (k : ℕ) (p : ℚ[X] × ℚ[X])
    (hp : GoodEval W k p) : GoodEval W (2 * k) (doublePair W p) := by
  intro x y h
  obtain ⟨t₁, ht₁, hrep⟩ := hp h
  set Q := k • Point.some x y h
  have hf : p.1.eval x = t₁ * Q.xRep 0 := by
    have := congrFun hrep 0
    simpa [Pi.smul_apply, smul_eq_mul] using this.symm
  have hg : p.2.eval x = t₁ * Q.xRep 1 := by
    have := congrFun hrep 1
    simpa [Pi.smul_apply, smul_eq_mul] using this.symm
  have hsym : ![(p.1.eval x) ^ 2, 2 * p.1.eval x * p.2.eval x, (p.2.eval x) ^ 2] =
      t₁ ^ 2 • Q.sym2x Q := by
    ext i
    fin_cases i <;>
      simp [Point.sym2x, hf, hg, Pi.smul_apply, smul_eq_mul] <;>
      ring
  obtain ⟨t₂, ht₂, hadd⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x Q Q
  have hQ2 : Q + Q = (2 * k) • Point.some x y h := by
    dsimp [Q]
    rw [two_mul, add_nsmul]
  have hQ0 : Q - Q = 0 := sub_self Q
  rw [hQ2, hQ0] at hadd
  obtain ⟨hd0, hd1⟩ := doublePair_eval W p x
  have h0 : t₂ * ((2 * k) • Point.some x y h).xRep 0 =
      (WeierstrassCurve.addSubMap W 0).eval (Q.sym2x Q) := by
    have := congrFun hadd 0
    simpa [Point.sym2x_eq, Point.xRep_zero, Pi.smul_apply, smul_eq_mul] using this
  have h1 : t₂ * ((2 * k) • Point.some x y h).xRep 1 =
      (WeierstrassCurve.addSubMap W 1).eval (Q.sym2x Q) := by
    have := congrFun hadd 1
    simpa [Point.sym2x_eq, Point.xRep_zero, Pi.smul_apply, smul_eq_mul] using this
  refine ⟨(t₁ ^ 2) ^ 2 * t₂, mul_ne_zero (pow_ne_zero 2 (pow_ne_zero 2 ht₁)) ht₂, ?_⟩
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
    rw [hd0, hsym, addSubMap_eval_smul, ← h0]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.smul_apply, smul_eq_mul]
    rw [hd1, hsym, addSubMap_eval_smul, ← h1]
    ring

private lemma goodEval_addOne (W : WeierstrassCurve ℚ) (k : ℕ) (p q : ℚ[X] × ℚ[X])
    (hp : GoodEval W (k + 1) p) (hq : GoodEval W k q) :
    GoodEval W (2 * k + 1) (addOnePair W p q) := by
  intro x y h
  obtain ⟨ta, hta, hrepa⟩ := hp h
  obtain ⟨tb, htb, hrepb⟩ := hq h
  set P := Point.some x y h
  set Qa := (k + 1) • P
  set Qb := k • P
  have hfa : p.1.eval x = ta * Qa.xRep 0 := by
    have := congrFun hrepa 0
    simpa [Pi.smul_apply, smul_eq_mul] using this.symm
  have hga : p.2.eval x = ta * Qa.xRep 1 := by
    have := congrFun hrepa 1
    simpa [Pi.smul_apply, smul_eq_mul] using this.symm
  have hfb : q.1.eval x = tb * Qb.xRep 0 := by
    have := congrFun hrepb 0
    simpa [Pi.smul_apply, smul_eq_mul] using this.symm
  have hgb : q.2.eval x = tb * Qb.xRep 1 := by
    have := congrFun hrepb 1
    simpa [Pi.smul_apply, smul_eq_mul] using this.symm
  have hsym : ![p.1.eval x * q.1.eval x,
      p.1.eval x * q.2.eval x + p.2.eval x * q.1.eval x,
      p.2.eval x * q.2.eval x] = (ta * tb) • Qa.sym2x Qb := by
    ext i
    fin_cases i <;>
      simp [Point.sym2x, hfa, hga, hfb, hgb, Pi.smul_apply, smul_eq_mul] <;>
      ring
  obtain ⟨t₂, ht₂, hadd⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x Qa Qb
  have hQsum : Qa + Qb = (2 * k + 1) • P := by
    dsimp [Qa, Qb]
    rw [← add_nsmul]
    congr 1
    omega
  have hQdiff : Qa - Qb = P := by
    dsimp [Qa, Qb]
    rw [add_nsmul, one_nsmul, add_sub_cancel_left]
  rw [hQsum, hQdiff] at hadd
  obtain ⟨he1, he2⟩ := addOnePair_eval W p q x
  have h1 : t₂ * (((2 * k + 1) • P).xRep 0 + ((2 * k + 1) • P).xRep 1 * x) =
      (WeierstrassCurve.addSubMap W 1).eval (Qa.sym2x Qb) := by
    have := congrFun hadd 1
    simpa [Point.sym2x_eq, P, Point.xRep_some, Pi.smul_apply, smul_eq_mul] using this
  have h2 : t₂ * ((2 * k + 1) • P).xRep 1 =
      (WeierstrassCurve.addSubMap W 2).eval (Qa.sym2x Qb) := by
    have := congrFun hadd 2
    simpa [Point.sym2x_eq, P, Point.xRep_some, Pi.smul_apply, smul_eq_mul] using this
  refine ⟨(ta * tb) ^ 2 * t₂, mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hta htb)) ht₂, ?_⟩
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
    rw [he1, hsym, addSubMap_eval_smul, addSubMap_eval_smul, ← h1, ← h2]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.smul_apply, smul_eq_mul]
    rw [he2, hsym, addSubMap_eval_smul, ← h2]
    ring

private lemma mulPolyPair_good (W : WeierstrassCurve ℚ) (m : ℕ) :
    GoodDeg m (mulPolyPair W m) ∧ GoodEval W m (mulPolyPair W m) := by
  have hstep : ∀ (bs : List Bool) (k : ℕ) (st : (ℚ[X] × ℚ[X]) × (ℚ[X] × ℚ[X])),
      GoodDeg k st.1 → GoodEval W k st.1 →
      GoodDeg (k + 1) st.2 → GoodEval W (k + 1) st.2 →
      GoodDeg (evalBits bs k) (bs.foldl (ladderStep W) st).1 ∧
      GoodEval W (evalBits bs k) (bs.foldl (ladderStep W) st).1 := by
    intro bs
    induction bs with
    | nil =>
      intro k st hd1 he1 _ _
      exact ⟨hd1, he1⟩
    | cons b bs ih =>
      intro k st hd1 he1 hd2 he2
      simp only [evalBits, List.foldl_cons]
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ladderStep]
        exact ih (2 * k) _ (goodDeg_double W k st.1 hd1) (goodEval_double W k st.1 he1)
          (goodDeg_addOne W k st.2 st.1 hd2 hd1) (goodEval_addOne W k st.2 st.1 he2 he1)
      | true =>
        simp only [↓reduceIte, ladderStep]
        have h2k2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        exact ih (2 * k + 1) _ (goodDeg_addOne W k st.2 st.1 hd2 hd1)
          (goodEval_addOne W k st.2 st.1 he2 he1)
          (h2k2 ▸ goodDeg_double W (k + 1) st.2 hd2)
          (h2k2 ▸ goodEval_double W (k + 1) st.2 he2)
  have hd0 : GoodDeg 0 (1, 0) := by simp [GoodDeg]
  have he0 : GoodEval W 0 (1, 0) := by
    intro x y h
    refine ⟨1, one_ne_zero, ?_⟩
    simp
  have hd1 : GoodDeg 1 (X, 1) := by
    simp [GoodDeg]
  have he1 : GoodEval W 1 (X, 1) := by
    intro x y h
    refine ⟨1, one_ne_zero, ?_⟩
    simp
  have hres := hstep (bits m) 0 ((1, 0), (X, 1)) hd0 he0 hd1 he1
  rw [evalBits_bits] at hres
  exact hres

theorem natDegree_phiPoly (A B : ℚ) {m : ℕ} (hm : 1 ≤ m) :
    (phiPoly A B m).natDegree = m ^ 2 := by
  have hd := (mulPolyPair_good (shortE A B) m).1
  have hm0 : m ≠ 0 := by omega
  simp only [GoodDeg, hm0, ↓reduceIte] at hd
  dsimp only [phiPoly]
  exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hd.1 (by rw [hd.2.1]; exact one_ne_zero)

theorem leadingCoeff_phiPoly (A B : ℚ) {m : ℕ} (hm : 1 ≤ m) :
    (phiPoly A B m).leadingCoeff = 1 := by
  have hd := (mulPolyPair_good (shortE A B) m).1
  have hm0 : m ≠ 0 := by omega
  simp only [GoodDeg, hm0, ↓reduceIte] at hd
  rw [Polynomial.leadingCoeff, natDegree_phiPoly A B hm]
  exact hd.2.1

theorem natDegree_psiSq (A B : ℚ) {m : ℕ} (hm : 1 ≤ m) :
    (psiSq A B m).natDegree = m ^ 2 - 1 := by
  have hd := (mulPolyPair_good (shortE A B) m).1
  have hm0 : m ≠ 0 := by omega
  simp only [GoodDeg, hm0, ↓reduceIte] at hd
  dsimp only [psiSq]
  exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hd.2.2.1
    (by rw [hd.2.2.2]; positivity)

theorem leadingCoeff_psiSq (A B : ℚ) {m : ℕ} (hm : 1 ≤ m) :
    (psiSq A B m).leadingCoeff = (m : ℚ) ^ 2 := by
  have hd := (mulPolyPair_good (shortE A B) m).1
  have hm0 : m ≠ 0 := by omega
  simp only [GoodDeg, hm0, ↓reduceIte] at hd
  rw [Polynomial.leadingCoeff, natDegree_psiSq A B hm]
  exact hd.2.2.2

theorem psiSq_ne_zero (A B : ℚ) {m : ℕ} (hm : 1 ≤ m) :
    psiSq A B m ≠ 0 := by
  intro h
  have hlc := leadingCoeff_psiSq A B hm
  rw [h, Polynomial.leadingCoeff_zero] at hlc
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  exact pow_ne_zero 2 hm0 hlc.symm

theorem phiPoly_sub_C_mul_psiSq_ne_zero (A B : ℚ) {m : ℕ} (hm : 1 ≤ m) (x₀ : ℚ) :
    phiPoly A B m - C x₀ * psiSq A B m ≠ 0 := by
  intro h
  have hdeg1 := natDegree_phiPoly A B hm
  have hdeg2 : (C x₀ * psiSq A B m).natDegree ≤ m ^ 2 - 1 :=
    (Polynomial.natDegree_C_mul_le x₀ _).trans (natDegree_psiSq A B hm).le
  have hm1 : 1 ≤ m ^ 2 := by nlinarith
  have hc : (phiPoly A B m - C x₀ * psiSq A B m).coeff (m ^ 2) = 1 := by
    rw [Polynomial.coeff_sub, ← hdeg1, ← Polynomial.leadingCoeff, leadingCoeff_phiPoly A B hm,
      coeff_eq_zero_of_lt hdeg2 (by omega), sub_zero]
  rw [h, Polynomial.coeff_zero] at hc
  exact zero_ne_one hc

theorem xRep_nsmul_eq (A B : ℚ) (m : ℕ) {x y : ℚ}
    (h : (shortE A B).toAffine.Nonsingular x y) :
    ∃ t : ℚ, t ≠ 0 ∧ t • (m • Point.some x y h).xRep =
      ![(phiPoly A B m).eval x, (psiSq A B m).eval x] :=
  (mulPolyPair_good (shortE A B) m).2 h

theorem nsmul_eq_zero_iff_eval_psiSq (A B : ℚ) (m : ℕ) {x y : ℚ}
    (h : (shortE A B).toAffine.Nonsingular x y) :
    m • Point.some x y h = 0 ↔ (psiSq A B m).eval x = 0 := by
  obtain ⟨t, ht, hrep⟩ := xRep_nsmul_eq A B m h
  have h1 := congrFun hrep 1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  cases hmP : m • Point.some x y h with
  | zero =>
    rw [hmP, ← Point.zero_def] at h1
    simp only [Point.xRep_zero, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero] at h1
    exact ⟨fun _ => h1.symm, fun _ => rfl⟩
  | some x' y' h' =>
    rw [hmP] at h1
    simp only [Point.xRep_some, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one] at h1
    constructor
    · intro h0
      exact (Point.some_ne_zero h' h0).elim
    · intro hz
      exact (ht (h1.trans hz)).elim

theorem nsmul_some_x_eq (A B : ℚ) (m : ℕ) {x y x' y' : ℚ}
    (h : (shortE A B).toAffine.Nonsingular x y)
    (h' : (shortE A B).toAffine.Nonsingular x' y')
    (hm : m • Point.some x y h = Point.some x' y' h') :
    (psiSq A B m).eval x ≠ 0 ∧ x' * (psiSq A B m).eval x = (phiPoly A B m).eval x := by
  obtain ⟨t, ht, hrep⟩ := xRep_nsmul_eq A B m h
  rw [hm] at hrep
  have h0 := congrFun hrep 0
  have h1 := congrFun hrep 1
  simp only [Point.xRep_some, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one] at h0 h1
  refine ⟨h1 ▸ ht, ?_⟩
  rw [← h1, ← h0, mul_comm]

theorem fieldMordellWeil_rat (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Module.Finite ℤ E.toAffine.Point := by
  have h := Conjectures.CenterManuscripts.FieldMordellWeil ℚ E
  have heq : (@Point.instAddCommGroup ℚ Rat.instField E.toAffine
      (fun a b => Classical.propDecidable (a = b))) =
      (@Point.instAddCommGroup ℚ Rat.instField E.toAffine instDecidableEqRat) := by
    congr 1
    exact Subsingleton.elim _ _
  convert h

theorem finite_of_finrank_eq_zero (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (h : Module.finrank ℤ E.toAffine.Point = 0) :
    Finite E.toAffine.Point := by
  have hm : Module.Finite ℤ E.toAffine.Point := fieldMordellWeil_rat E
  have hfg : AddGroup.FG E.toAffine.Point := AddGroup.fg_def.mpr
    ((Submodule.fg_iff_addSubgroup_fg (⊤ : Submodule ℤ E.toAffine.Point)).mp hm.fg_top)
  refine AddCommGroup.finite_of_fg_isAddTorsion E.toAffine.Point ?_
  intro g
  by_contra hnt
  have hli : LinearIndependent ℤ (fun _ : Unit => g) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf _
    have hf0 : f () • g = 0 := by simpa using hf
    by_contra hne
    have hpos : 0 < (f ()).natAbs := Int.natAbs_pos.mpr hne
    have hns : (f ()).natAbs • g = 0 := by
      rcases Int.natAbs_eq (f ()) with heq | heq
      · have : ((f ()).natAbs : ℤ) • g = 0 := by rw [← heq]; exact hf0
        simpa using this
      · have : -(((f ()).natAbs : ℤ) • g) = 0 := by rw [← neg_smul, ← heq]; exact hf0
        simpa using neg_eq_zero.mp this
    exact hnt (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨(f ()).natAbs, hpos, hns⟩)
  have hle := hli.fintype_card_le_finrank
  simp [h] at hle

theorem infinite_of_finrank_pos (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (h : 0 < Module.finrank ℤ E.toAffine.Point) :
    Infinite E.toAffine.Point := by
  by_contra hni
  have hfin : Finite E.toAffine.Point := not_infinite_iff_finite.mp hni
  have hr0 : Module.rank ℤ E.toAffine.Point = 0 := by
    rw [rank_eq_zero_iff]
    intro g
    obtain ⟨n, hn, hng⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite g)
    exact ⟨(n : ℤ), by exact_mod_cast hn.ne', by simpa using hng⟩
  have hfr0 : Module.finrank ℤ E.toAffine.Point = 0 := by
    simp [Module.finrank, hr0]
  omega


end Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration
