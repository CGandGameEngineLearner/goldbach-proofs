import Mathlib

/-!
The assertion uses a common polynomial denominator in q^(-s) for every g.
For GL₂ over the rational function field over the two-element field, take
the constant section and the two trivial characters. The real part of every
summand is nonnegative at positive real integers. A single summand at a
suitable translate of diag(t,1) grows faster than the allowed pole order.
-/

namespace Eis
noncomputable section
variable {R : Type} [CommRing R]
abbrev GL₂ (R : Type) [CommRing R] := Matrix.GeneralLinearGroup (Fin 2) R
def up (x : GL₂ R) : Prop := x.val 1 0 = 0

theorem up_one : up (1 : GL₂ R) := by
  change (1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0
  simp

theorem up_mul {x y : GL₂ R} (hx : up x) (hy : up y) : up (x * y) := by
  change (x.val * y.val) 1 0 = 0
  unfold up at *
  simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy]

theorem up_inv {x : GL₂ R} (hx : up x) : up x⁻¹ := by
  have h := congrArg (fun w : GL₂ R => w.val 1 1) (mul_inv_cancel x)
  have h' := congrArg (fun w : GL₂ R => w.val 1 0) (mul_inv_cancel x)
  change (x.val * (x⁻¹).val) 1 1 = (1 : Matrix (Fin 2) (Fin 2) R) 1 1 at h
  change (x.val * (x⁻¹).val) 1 0 = (1 : Matrix (Fin 2) (Fin 2) R) 1 0 at h'
  unfold up at hx
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hx, zero_mul, zero_add, Matrix.one_apply, ite_true, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)] at h h'
  unfold up
  calc
    _ = (x.val 1 1 * (x⁻¹).val 1 0) * (x⁻¹).val 1 1 := by rw [mul_right_comm, h, one_mul]
    _ = 0 := by rw [h', zero_mul]

theorem up_diag {x y : GL₂ R} (hx : up x) (hy : up y) (i : Fin 2) :
    (x * y).val i i = x.val i i * y.val i i := by
  change (x.val * y.val) i i = _
  unfold up at hx hy
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy]

def ent (x : GL₂ R) (hx : up x) (i : Fin 2) : Rˣ where
  val := x.val i i
  inv := (x⁻¹).val i i
  val_inv := by rw [← up_diag hx (up_inv hx), mul_inv_cancel]; exact Matrix.one_apply_eq _
  inv_val := by rw [← up_diag (up_inv hx) hx, inv_mul_cancel]; exact Matrix.one_apply_eq _

theorem up_M (x : GL₂ R) (h : x ∈ Subgroup.closure { g : GL₂ R |
    ∀ i j : Fin 2, (i.1 < 1 ∧ 1 ≤ j.1) ∨ (1 ≤ i.1 ∧ j.1 < 1) → g.val i j = 0 }) : up x := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx 1 0 (by decide)
  | one => exact up_one
  | mul _ _ _ _ hx hy => exact up_mul hx hy
  | inv _ _ hx => exact up_inv hx

theorem up_N (x : GL₂ R) (h : x ∈ Subgroup.closure { u : GL₂ R |
    (∀ i : Fin 2, u.val i i = 1) ∧ (∀ i j : Fin 2, i ≠ j → ¬ (i.1 < 1 ∧ 1 ≤ j.1) → u.val i j = 0) }) :
    up x ∧ ∀ i, x.val i i = 1 := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact ⟨hx.2 1 0 (by decide) (by decide), hx.1⟩
  | one => exact ⟨up_one, fun i => Matrix.one_apply_eq _⟩
  | mul x y _ _ hx hy =>
    refine ⟨up_mul hx.1 hy.1, fun i => ?_⟩
    rw [up_diag hx.1 hy.1, hx.2, hy.2, one_mul]
  | inv x _ hx =>
    refine ⟨up_inv hx.1, fun i => ?_⟩
    have e := (ent x hx.1 i).val_inv
    change x.val i i * (x⁻¹).val i i = 1 at e
    rwa [hx.2 i, one_mul] at e

theorem int_entries {O : Subring R} {x : GL₂ R}
    (h : x ∈ (Matrix.GeneralLinearGroup.map O.subtype).range) (i : Fin 2) :
    x.val i i ∈ O := by
  obtain ⟨y,rfl⟩ := h
  exact (y.val i i).property

theorem val_independent (O : Subring R) (A : Rˣ → ℝ)
    (hA : ∀ a b : Rˣ, (a⁻¹ * b).val ∈ O → (b⁻¹ * a).val ∈ O → A a = A b)
    {x u k g : GL₂ R} (hx : up x) (hu : up u ∧ ∀ i, u.val i i = 1)
    (hk : k ∈ (Matrix.GeneralLinearGroup.map O.subtype).range)
    (hg : up g) (he : g = x * u * k)
    (i : Fin 2) (a b : Rˣ) (ha : a.val = x.val i i) (hb : b.val = g.val i i) :
    A a = A b := by
  have hk' : up k := by
    have t := up_mul (up_inv (up_mul hx hu.1)) hg
    rwa [he, inv_mul_cancel_left] at t
  have h : b = a * ent k hk' i := by
    apply Units.ext
    change b.val = a.val * k.val i i
    rw [hb, he, up_diag (up_mul hx hu.1) hk', up_diag hx hu.1, hu.2, mul_one, ha]
  apply hA
  · rw [h, inv_mul_cancel_left]
    exact int_entries hk i
  · rw [h, mul_inv_rev, inv_mul_cancel_right]
    exact int_entries ((Matrix.GeneralLinearGroup.map O.subtype).range.inv_mem hk) i
end
end Eis

namespace Eis
noncomputable section
variable {R : Type} [CommRing R]
def M₂ (R : Type) [CommRing R] := Subgroup.closure { g : GL₂ R |
    ∀ i j : Fin 2, (i.1 < 1 ∧ 1 ≤ j.1) ∨ (1 ≤ i.1 ∧ j.1 < 1) → g.val i j = 0 }
def N₂ (R : Type) [CommRing R] := Subgroup.closure { u : GL₂ R |
    (∀ i : Fin 2, u.val i i = 1) ∧ (∀ i j : Fin 2, i ≠ j → ¬ (i.1 < 1 ∧ 1 ≤ j.1) → u.val i j = 0) }
def K₂ (O : Subring R) : Subgroup (GL₂ R) := (Matrix.GeneralLinearGroup.map O.subtype).range
def block (A : Rˣ → ℝ) (x : M₂ R) : ℝ :=
  let a := (x.val.val 0 0)
  let b := (x.val.val 1 1)
  @dite ℝ (IsUnit a ∧ IsUnit b) (Classical.propDecidable _)
    (fun h => A h.1.unit / A h.2.unit) (fun _ => (1 : ℝ))

def twist₂ (O : Subring R) (A : Rˣ → ℝ) (s : ℂ) (g : GL₂ R) : ℂ :=
  @dite ℂ (∃ (x : M₂ R) (u : N₂ R) (k : K₂ O), g = x.1 * u.1 * k.1) (Classical.propDecidable _)
    (fun h => ((block A (Classical.choose h) : ℂ) ^ (s + ((1 : ℂ) / 2))) * (1 : ℂ))
    (fun _ => 0)

def diag₂ (t : Rˣ) : GL₂ R :=
  ⟨Matrix.diagonal ![t.val, 1], Matrix.diagonal ![t.inv, 1],
   by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
      fin_cases i <;> simp,
   by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
      fin_cases i <;> simp⟩

theorem diag_mem (t : Rˣ) : diag₂ t ∈ M₂ R := by
  apply Subgroup.subset_closure
  intro i j h
  change Matrix.diagonal _ i j = _
  exact Matrix.diagonal_apply_ne _ (by intro hij; subst j; omega)

theorem diag_twist (O : Subring R) (A : Rˣ → ℝ)
    (hA : ∀ a b : Rˣ, (a⁻¹ * b).val ∈ O → (b⁻¹ * a).val ∈ O → A a = A b)
    (h1 : A 1 = 1) (t : Rˣ) (s : ℂ) :
    twist₂ O A s (diag₂ t) = (A t : ℂ) ^ (s + 1 / 2) := by
  have h : ∃ (x : M₂ R) (u : N₂ R) (k : K₂ O), diag₂ t = x.1 * u.1 * k.1 :=
    ⟨⟨_, diag_mem t⟩, 1, 1, by simp⟩
  rw [twist₂, dite_eq_left h, mul_one]
  let x := Classical.choose h
  have hs : ∃ (u : N₂ R) (k : K₂ O), diag₂ t = x.1 * u.1 * k.1 := Classical.choose_spec h
  obtain ⟨u,k,he⟩ := hs
  have hx := up_M x.1 x.2
  have hu := up_N u.1 u.2
  have hg : up (diag₂ t) := by simp [up, diag₂]
  have p : IsUnit (x.1.val 0 0) ∧ IsUnit (x.1.val 1 1) :=
    ⟨(ent x.1 hx 0).isUnit, (ent x.1 hx 1).isUnit⟩
  have z : block A x = A t := by
    unfold block
    dsimp only
    rw [dite_eq_left p]
    have h0 := val_independent O A hA hx hu k.2 hg he 0 p.1.unit t p.1.unit_spec
      (by simp [diag₂])
    have h2 := val_independent O A hA hx hu k.2 hg he 1 p.2.unit 1 p.2.unit_spec
      (by simp [diag₂])
    rw [h0,h2,h1,div_one]
  change (block A x : ℂ) ^ _ = _
  rw [z]

theorem real_re (a : ℝ) (ha : 0 ≤ a) (j : ℕ) :
    ((a : ℂ) ^ ((j : ℂ) + 1 / 2)).re = a ^ ((j : ℝ) + 1 / 2) := by
  simpa using congrArg Complex.re (Complex.ofReal_cpow ha ((j : ℝ) + 1/2)).symm

theorem nn_twist (O : Subring R) (A : Rˣ → ℝ) (hp : ∀ a, 0 < A a)
    (j : ℕ) (g : GL₂ R) : 0 ≤ (twist₂ O A j g).re := by
  have hb (x : M₂ R) : 0 ≤ block A x := by
    unfold block
    dsimp only
    split
    · exact (div_pos (hp _) (hp _)).le
    · exact zero_le_one
  unfold twist₂
  split
  · rw [mul_one, real_re _ (hb _)]
    exact Real.rpow_nonneg (hb _) _
  · exact le_rfl
end
end Eis

namespace Eis
open Polynomial Filter Topology

theorem growth {q : ℕ} (hq : 1 < q) (Q : Polynomial ℂ) (hQ : Q ≠ 0) :
    ∃ d : ℕ, ∀ P : Polynomial ℂ, ∃ j : ℕ, 0 < j ∧ Q.eval ((q : ℂ) ^ (-(j : ℂ))) ≠ 0 ∧
      ‖P.eval ((q : ℂ) ^ (-(j : ℂ))) / Q.eval ((q : ℂ) ^ (-(j : ℂ)))‖ < ((q : ℝ) ^ d) ^ j := by
  obtain ⟨R,hR,hnd⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ 0
  have h0 : R.eval 0 ≠ 0 := fun h => hnd (dvd_iff_isRoot.mpr h)
  let e := Q.rootMultiplicity 0
  refine ⟨e + 1, fun P => ?_⟩
  let z := fun j : ℕ => ((q : ℂ)^j)⁻¹
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hqt := tendsto_pow_atTop_atTop_of_one_lt hqR
  have hz : Tendsto z atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [z,norm_inv,norm_pow,Complex.norm_natCast]
    exact hqt.inv_tendsto_atTop
  have hPt := (P.continuous.tendsto _).comp hz
  have hRt := (R.continuous.tendsto _).comp hz
  have hbound := (hPt.div hRt h0).norm.eventually_lt_const (lt_add_one _)
  have hbig := hqt.eventually (eventually_gt_atTop (‖P.eval 0 / R.eval 0‖ + 1))
  obtain ⟨j,hj,hne,ha,hb⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((hRt.eventually_ne h0).and (hbound.and hbig))).exists
  have hquot : ‖P.eval (z j) / R.eval (z j)‖ < (q : ℝ)^j := lt_trans ha hb
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hnz : z j ≠ 0 := inv_ne_zero (pow_ne_zero _ hq0)
  have he : Q.eval (z j) = (z j)^e * R.eval (z j) := by
    rw [hR,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_zero]
  refine ⟨j,hj,?_⟩
  rw [Complex.cpow_neg,Complex.cpow_natCast,he]
  refine ⟨mul_ne_zero (pow_ne_zero _ hnz) hne, ?_⟩
  rw [norm_div,norm_mul,norm_pow,show ‖z j‖ = ((q : ℝ)^j)⁻¹ by simp [z],inv_pow]
  calc
    _ = ‖P.eval (z j) / R.eval (z j)‖ * ((q : ℝ)^j)^e := by
      rw [norm_div]
      simp only [div_eq_mul_inv,mul_inv,inv_inv]
      ring
    _ < (q : ℝ)^j * ((q : ℝ)^j)^e := mul_lt_mul_of_pos_right hquot (by positivity)
    _ = _ := by rw [pow_succ,mul_pow,← pow_mul,← pow_mul,mul_comm e j,mul_comm]
end Eis

namespace Eis

theorem contradiction {R : Type} [CommRing R] {I : Type} (i : I) (γ : I → GL₂ R)
    {q : ℕ} (hq : 1 < q) (O : Subring R) (A : Rˣ → ℝ)
    (hA : ∀ a b : Rˣ, (a⁻¹ * b).val ∈ O → (b⁻¹ * a).val ∈ O → A a = A b)
    (h1 : A 1 = 1) (hp : ∀ a, 0 < A a) (ht : ∀ d : ℕ, ∃ t, (q : ℝ) ^ d ≤ A t)
    (Q : Polynomial ℂ) (hQ : Q ≠ 0)
    (E : ℂ → GL₂ R → ℂ)
    (hE : ∀ s : ℂ, 1 / 2 < s.re → ∀ g : GL₂ R,
      Summable (fun c : I => twist₂ O A s (γ c * g)) ∧
      E s g = ∑' c : I, twist₂ O A s (γ c * g))
    (hP : ∀ g : GL₂ R, ∃ P : Polynomial ℂ, ∀ s : ℂ,
      Q.eval ((q : ℂ) ^ (-s)) ≠ 0 →
      E s g = P.eval ((q : ℂ) ^ (-s)) / Q.eval ((q : ℂ) ^ (-s))) : False := by
  obtain ⟨d,hd⟩ := growth hq Q hQ
  obtain ⟨t,ht⟩ := ht d
  let g := (γ i)⁻¹ * diag₂ t
  obtain ⟨P,hP⟩ := hP g
  obtain ⟨j,hj,hne,hlt⟩ := hd P
  rw [← hP j hne] at hlt
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨hs,he⟩ := hE j (by rw [Complex.natCast_re]; linarith) g
  have hb : 1 ≤ A t := le_trans (one_le_pow₀ (by exact_mod_cast hq.le : (1:ℝ) ≤ q)) ht
  have hsum := (Complex.hasSum_re hs.hasSum).summable
  apply hlt.not_ge
  calc
    ((q : ℝ)^d)^j ≤ A t ^ j := pow_le_pow_left₀ (by positivity) ht _
    _ = A t ^ (j : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ A t ^ ((j : ℝ) + 1 / 2) := Real.rpow_le_rpow_of_exponent_le hb (by linarith)
    _ = (twist₂ O A j (γ i * g)).re := by
      rw [show γ i * g = diag₂ t from mul_inv_cancel_left _ _, diag_twist O A hA h1,
        real_re _ (hp _).le]
    _ ≤ ∑' c : I, (twist₂ O A j (γ c * g)).re :=
      hsum.le_tsum i (fun c _ => nn_twist O A hp _ _)
    _ = (E j g).re := by rw [he,Complex.re_tsum hs]
    _ ≤ ‖E j g‖ := Complex.re_le_norm _
end Eis

noncomputable section
namespace Eis
abbrev K2 := ZMod 2
abbrev F2 := RatFunc K2
local instance : DecidableEq F2 := Classical.decEq _
abbrev V2 := (RatFunc.inftyValuation K2).valuationSubring
abbrev A2 : Subring F2 := V2.toSubring
instance : IsDedekindDomain A2 := inferInstanceAs (IsDedekindDomain V2)
instance : IsFractionRing A2 F2 := inferInstanceAs (IsFractionRing V2 F2)

local instance : IsLocalRing A2 := inferInstanceAs (IsLocalRing V2)

lemma integral₂ (x : F2) : x ∈ A2 ↔ IsIntegral (RatFunc.inftyValuation K2).valuationSubring x := by
  rw [IsIntegrallyClosed.isIntegral_iff]
  exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩

private lemma bit (u : K2) (h : u ≠ 0) : u = 1 := by
  have p : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
  exact p u h

private lemma reduce_one (x : F2) (hx : RatFunc.inftyValuation K2 x = 1) :
    RatFunc.inftyValuation K2 (x - 1) < 1 := by
  have nx : x ≠ 0 := by intro h; simp [h] at hx
  have he : x.num.natDegree = x.denom.natDegree := by
    rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_ne_zero _ nx,
      ← WithZero.exp_zero, WithZero.exp_injective.eq_iff] at hx
    unfold RatFunc.intDegree at hx
    omega
  have ne := RatFunc.num_ne_zero nx
  have de := RatFunc.denom_ne_zero x
  have eq : x.num.degree = x.denom.degree := by
    rw [Polynomial.degree_eq_natDegree ne, Polynomial.degree_eq_natDegree de, he]
  have lc : x.num.leadingCoeff = x.denom.leadingCoeff :=
    (bit _ (Polynomial.leadingCoeff_ne_zero.mpr ne)).trans
      (bit _ (Polynomial.leadingCoeff_ne_zero.mpr de)).symm
  let j := algebraMap (Polynomial K2) F2
  have nzd : j x.denom ≠ 0 := by simp [j, de]
  have sub : x - 1 = j (x.num - x.denom) / j x.denom := by
    rw [map_sub, sub_div,div_self nzd]
    exact congrArg (· - 1) (RatFunc.num_div_denom x).symm
  rw [sub]
  by_cases h : x.num - x.denom = 0
  · simp [h]
  have lt := Polynomial.degree_sub_lt_left eq ne lc
  rw [Polynomial.degree_eq_natDegree h,Polynomial.degree_eq_natDegree ne,
    he] at lt
  have ltn : (x.num - x.denom).natDegree < x.denom.natDegree := WithBot.coe_lt_coe.mp lt
  rw [map_div₀,div_lt_one₀ (by exact lt_of_le_of_ne' zero_le ((RatFunc.inftyValuation K2).ne_zero_iff.mpr nzd)),
    RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial _ h,
    RatFunc.inftyValuation_apply,RatFunc.inftyValuation.polynomial _ de,
    WithZero.exp_lt_exp]
  exact_mod_cast ltn

lemma place₂ : ∃ w : IsDedekindDomain.HeightOneSpectrum A2,
    1 ≤ Nat.log (Fintype.card K2) (Nat.card (A2 ⧸ w.asIdeal)) ∧
    ∃ u : (w.adicCompletion F2)ˣ, 1 < Valued.v (u : w.adicCompletion F2) := by
  classical
  let v := RatFunc.inftyValuation K2
  let I := IsLocalRing.maximalIdeal A2
  have mem (x : A2) : x ∈ I ↔ v x.val < 1 := Valuation.mem_maximalIdeal_iff F2 v (a := x)
  have lt : v (1 / RatFunc.X) < 1 := by
    rw [show v = _ from rfl,RatFunc.inftyValuation.X_inv,← WithZero.exp_zero, WithZero.exp_lt_exp]
    decide
  let a : A2 := ⟨1 / RatFunc.X, (v.mem_valuationSubring_iff _).mpr lt.le⟩
  have an : a ≠ 0 := fun h => (by simpa [a, RatFunc.X_ne_zero] using congrArg Subtype.val h : False)
  have ai := (mem a).mpr lt
  have bot : I ≠ ⊥ := fun h => an (by rwa [h,Ideal.mem_bot] at ai)
  let w : IsDedekindDomain.HeightOneSpectrum A2 := ⟨I,inferInstance,bot⟩
  refine ⟨w,?_,?_⟩
  · have two (x : A2 ⧸ I) : x = 0 ∨ x = 1 := by
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
      rcases lt_or_eq_of_le ((v.mem_valuationSubring_iff _).mp b.property) with less|same
      · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.mpr ((mem b).mpr less))
      · right
        rw [← (Ideal.Quotient.mk I).map_one,Ideal.Quotient.eq]
        exact (mem _).mpr (reduce_one b.val same)
    have fin : Finite (A2 ⧸ I) := by
      apply Finite.of_surjective (fun b : Bool => if b then (1 : A2 ⧸ I) else 0)
      intro x
      rcases two x with rfl|rfl
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
    change 1 ≤ Nat.log (Fintype.card K2) (Nat.card (A2 ⧸ I))
    rw [show Fintype.card K2 = 2 from ZMod.card 2,
      Nat.le_log_iff_pow_le (by decide) (Nat.card_pos.ne')]
    let := Fintype.ofFinite (A2 ⧸ I)
    rw [Nat.card_eq_fintype_card,pow_one]
    exact Fintype.one_lt_card
  · let z := algebraMap A2 (w.adicCompletion F2) a
    have vz : Valued.v z = w.valuation F2 (algebraMap A2 F2 a) :=
      w.valuedAdicCompletion_eq_valuation a
    have zn : z ≠ 0 := by
      have nz := (w.valuation F2).ne_zero_iff.mpr (show algebraMap A2 F2 a ≠ 0 from fun h => an (Subtype.ext h))
      exact Valued.v.ne_zero_iff.mp (by rwa [vz])
    refine ⟨(Units.mk0 z zn)⁻¹,?_⟩
    change 1 < Valued.v z⁻¹
    rw [map_inv₀, one_lt_inv₀ (by exact lt_of_le_of_ne' zero_le (Valued.v.ne_zero_iff.mpr zn)),
      vz, w.valuation_lt_one_iff_mem]
    exact ai
end Eis
end

noncomputable section
namespace Eis
abbrev q : ℕ := Fintype.card K2
abbrev Afin := FunctionField.ringOfIntegers K2 F2
abbrev FinP := IsDedekindDomain.HeightOneSpectrum Afin
abbrev InfP := IsDedekindDomain.HeightOneSpectrum A2
abbrev A := IsDedekindDomain.FiniteAdeleRing Afin F2 × (∀ w : InfP, w.adicCompletion F2)
def O_A : Subring A :=
  { carrier := { a : A | (∀ v : FinP, a.1 v ∈ v.adicCompletionIntegers F2) ∧ (∀ w : InfP, a.2 w ∈ w.adicCompletionIntegers F2) }
    mul_mem' := fun ha hb => ⟨fun v => Subring.mul_mem _ (ha.1 v) (hb.1 v), fun w => Subring.mul_mem _ (ha.2 w) (hb.2 w)⟩
    one_mem' := ⟨fun v => Subring.one_mem _, fun w => Subring.one_mem _⟩, add_mem' := fun ha hb =>
      ⟨fun v => Subring.add_mem _ (ha.1 v) (hb.1 v), fun w => Subring.add_mem _ (ha.2 w) (hb.2 w)⟩
    zero_mem' := ⟨fun v => Subring.zero_mem _, fun w => Subring.zero_mem _⟩
    neg_mem' := fun ha => ⟨fun v => Subring.neg_mem _ (ha.1 v), fun w => Subring.neg_mem _ (ha.2 w)⟩ }
abbrev G := Matrix.GeneralLinearGroup (Fin (1 + 1)) A
def K0 : Subgroup G := (Matrix.GeneralLinearGroup.map O_A.subtype).range
def diagEmb : F2 →+* A := RingHom.prod (IsDedekindDomain.FiniteAdeleRing.algebraMap Afin F2) (RingHom.pi (fun w : InfP => (algebraMap F2 (w.adicCompletion F2))))
def G_F : Subgroup G := (Matrix.GeneralLinearGroup.map diagEmb).range
def P : Subgroup G := Subgroup.closure { g : G | ∀ i j : Fin (1 + 1), 1 ≤ i.1 → j.1 < 1 → g.val i j = 0 }
def P_F : Subgroup G := P ⊓ G_F
def resDegFin : FinP → ℕ := fun v => Nat.log q (Nat.card (Afin ⧸ v.asIdeal))
def resDegInf : InfP → ℕ := fun w => Nat.log q (Nat.card (A2 ⧸ w.asIdeal))
def evalFin : ∀ v : FinP, A →+* v.adicCompletion F2 := fun v =>
  { toFun := fun a => a.1 v
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
def evalInf : ∀ w : InfP, A →+* w.adicCompletion F2 := fun w =>
  { toFun := fun a => a.2 w
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
def adelicNorm : Aˣ → ℝ := fun a =>
  let eFin : FinP → ℤ := fun v =>
    Multiplicative.toAdd (WithZero.unzero (Valued.v.ne_zero_iff.mpr (Units.map (evalFin v).toMonoidHom a).ne_zero))
  let eInf : InfP → ℤ := fun w =>
    Multiplicative.toAdd (WithZero.unzero (Valued.v.ne_zero_iff.mpr (Units.map (evalInf w).toMonoidHom a).ne_zero))
  (q : ℝ) ^ ((∑' v : FinP, (resDegFin v : ℤ) * eFin v) + (∑' w : InfP, (resDegInf w : ℤ) * eInf w))
abbrev H := P_F.subgroupOf G_F
abbrev C := G_F ⧸ H
def γ (c : C) : G := (Quotient.out c).1

theorem q_pos : 1 < q := by rw [show q = 2 from ZMod.card 2]; decide

theorem normpos (a : Aˣ) : 0 < adelicNorm a := by
  unfold adelicNorm
  have h : 0 < q := Nat.lt_trans Nat.zero_lt_one q_pos
  exact zpow_pos (by exact_mod_cast h) _

theorem normone : adelicNorm 1 = 1 := by
  have z : Multiplicative.toAdd (One.one : Multiplicative ℤ) = 0 := rfl
  simp [adelicNorm, z]

end Eis
end

namespace Eis
open IsDedekindDomain
variable {D F R : Type*} [CommRing D] [IsDedekindDomain D] [Field F] [Algebra D F]
    [IsFractionRing D F] [CommRing R] (w : HeightOneSpectrum D)
    (f : R →+* w.adicCompletion F)

theorem eq_exp (a b : Rˣ)
    (hab : f (a⁻¹*b).val ∈ w.adicCompletionIntegers F)
    (hba : f (b⁻¹*a).val ∈ w.adicCompletionIntegers F) :
    Multiplicative.toAdd (WithZero.unzero (Valued.v.ne_zero_iff.mpr (Units.map f.toMonoidHom a).ne_zero)) =
    Multiplicative.toAdd (WithZero.unzero (Valued.v.ne_zero_iff.mpr (Units.map f.toMonoidHom b).ne_zero)) := by
  have step (x y : Rˣ) (h : f (x⁻¹*y).val ∈ w.adicCompletionIntegers F) :
      Valued.v (f y.val) ≤ Valued.v (f x.val) := by
    have hi := (w.mem_adicCompletionIntegers D F).mp h
    have hl := mul_le_mul_of_nonneg_left hi (show 0 ≤ Valued.v (f x.val) from zero_le)
    rwa [mul_one, ← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel_left] at hl
  apply congrArg Multiplicative.toAdd
  apply le_antisymm
  · exact (WithZero.unzero_le_unzero _ _).mpr (step b a hba)
  · exact (WithZero.unzero_le_unzero _ _).mpr (step a b hab)

theorem le_exp (t : Rˣ) (u : (w.adicCompletion F)ˣ) (d : ℕ)
    (hu : 1 < Valued.v u.val) (ht : Units.map f.toMonoidHom t = u^d) :
    (d : ℤ) ≤ Multiplicative.toAdd (WithZero.unzero (Valued.v.ne_zero_iff.mpr
      (Units.map f.toMonoidHom t).ne_zero)) := by
  have hz := Valued.v.ne_zero_iff.mpr u.ne_zero
  have hx : 0 < Multiplicative.toAdd (WithZero.unzero hz) := by
    change (1 : Multiplicative ℤ) < WithZero.unzero hz
    apply WithZero.coe_lt_coe.mp
    rwa [WithZero.coe_unzero, WithZero.coe_one]
  have he : WithZero.unzero (Valued.v.ne_zero_iff.mpr (Units.map f.toMonoidHom t).ne_zero) =
      (WithZero.unzero hz)^d := by
    apply WithZero.coe_injective
    rw [WithZero.coe_unzero, WithZero.coe_pow, WithZero.coe_unzero, ht, Units.val_pow_eq_pow_val, map_pow]
  rw [he, toAdd_pow, nsmul_eq_mul]
  nlinarith
end Eis

namespace Eis
noncomputable section
open IsDedekindDomain
theorem norminv (a b : Aˣ) (hab : (a⁻¹*b).val ∈ O_A) (hba : (b⁻¹*a).val ∈ O_A) :
    adelicNorm a = adelicNorm b := by
  unfold adelicNorm
  dsimp only
  apply congrArg ((q : ℝ) ^ · : ℤ → ℝ)
  apply congrArg₂ (· + ·)
  · apply tsum_congr
    intro v
    exact congrArg ((resDegFin v : ℤ) * ·)
      (eq_exp v (evalFin v) a b (hab.1 v) (hba.1 v))
  · apply tsum_congr
    intro w
    exact congrArg ((resDegInf w : ℤ) * ·)
      (eq_exp w (evalInf w) a b (hab.2 w) (hba.2 w))

theorem at_one {D F R : Type} [CommRing D] [IsDedekindDomain D] [Field F] [Algebra D F]
    [IsFractionRing D F] [CommRing R] (w : HeightOneSpectrum D)
    (f : R →+* w.adicCompletion F) (t : Rˣ) (h : Units.map f.toMonoidHom t = 1) :
    Multiplicative.toAdd (WithZero.unzero (Valued.v.ne_zero_iff.mpr
      (Units.map f.toMonoidHom t).ne_zero)) = 0 := by
  change WithZero.unzero _ = (1 : Multiplicative ℤ)
  apply WithZero.coe_injective
  rw [WithZero.coe_unzero, h, Units.val_one, map_one, WithZero.coe_one]

theorem unbounded (d : ℕ) : ∃ t : Aˣ, (q : ℝ) ^ d ≤ adelicNorm t := by
  classical
  obtain ⟨w,hw,u,hu⟩ := place₂
  let v : ∀ i : InfP, (i.adicCompletion F2)ˣ :=
    Function.update (fun _ => 1) w (u ^ d)
  let t : Aˣ := ⟨(1,fun i => (v i).val), (1,fun i => (v i).inv),
    by apply Prod.ext; · exact one_mul _
       exact funext (fun i => (v i).val_inv),
    by apply Prod.ext; · exact one_mul _
       exact funext (fun i => (v i).inv_val)⟩
  have hv (i : InfP) : Units.map (evalInf i).toMonoidHom t = v i := Units.ext rfl
  have hvw : Units.map (evalInf w).toMonoidHom t = u ^ d := by rw [hv];simp [v]
  refine ⟨t,?_⟩
  unfold adelicNorm
  dsimp only
  rw [← zpow_natCast]
  apply zpow_le_zpow_right₀ (by exact_mod_cast q_pos.le : (1:ℝ) ≤ q)
  have hzero (i : FinP) := at_one i (evalFin i) t (Units.ext rfl)
  simp only [hzero,mul_zero,tsum_zero,zero_add]
  rw [tsum_eq_single w]
  · have h := le_exp w (evalInf w) t u d hu hvw
    have hw' : 1 ≤ (resDegInf w : ℤ) := by exact_mod_cast (show 1 ≤ resDegInf w from hw)
    exact le_trans h (le_mul_of_one_le_left (by omega) hw')
  · intro i hi
    have hvi : Units.map (evalInf i).toMonoidHom t = 1 := by rw [hv];simp [v, hi]
    rw [at_one i (evalInf i) t hvi, mul_zero]
end
end Eis

namespace Eis
noncomputable section
def rawBlk {R : Type} [CommRing R] (A : Rˣ → ℝ) (x : M₂ R) : ℝ :=
  let d1 : R := Matrix.det (Matrix.of fun i j : Fin 1 =>
    x.1.val ⟨i.1, Nat.lt_add_right 1 i.2⟩ ⟨j.1, Nat.lt_add_right 1 j.2⟩)
  let d2 : R := Matrix.det (Matrix.of fun i j : Fin 1 =>
    x.1.val ⟨1+i.1, Nat.add_lt_add_left i.2 1⟩ ⟨1+j.1, Nat.add_lt_add_left j.2 1⟩)
  @dite ℝ (IsUnit d1 ∧ IsUnit d2) (Classical.propDecidable _)
    (fun h => A h.1.unit / A h.2.unit) (fun _ => (1 : ℝ))
theorem rawBlk_eq {R : Type} [CommRing R] (A : Rˣ → ℝ) : rawBlk A = block A := by
  funext x
  let F : R → R → ℝ := fun a b =>
    @dite ℝ (IsUnit a ∧ IsUnit b) (Classical.propDecidable _)
      (fun h => A h.1.unit / A h.2.unit) (fun _ => (1 : ℝ))
  let y : Matrix (Fin 1) (Fin 1) R := Matrix.of fun i j =>
    x.1.val ⟨i.1, Nat.lt_add_right 1 i.2⟩ ⟨j.1, Nat.lt_add_right 1 j.2⟩
  let z : Matrix (Fin 1) (Fin 1) R := Matrix.of fun i j =>
    x.1.val ⟨1+i.1, Nat.add_lt_add_left i.2 1⟩ ⟨1+j.1, Nat.add_lt_add_left j.2 1⟩
  exact congrArg₂ F (Matrix.det_fin_one y) (Matrix.det_fin_one z)
def rawTw {R : Type} [CommRing R] (O : Subring R) (A : Rˣ → ℝ) (s : ℂ) (g : GL₂ R) : ℂ :=
  @dite ℂ (∃ (x : M₂ R) (u : N₂ R) (k : K₂ O), g = x.1 * u.1 * k.1) (Classical.propDecidable _)
    (fun h => ((rawBlk A (Classical.choose h) : ℂ) ^ (s + (((1 : ℕ) : ℂ) / 2))) * (1 : ℂ))
    (fun _ => 0)
theorem rawTw_eq {R : Type} [CommRing R] (O : Subring R) (A : Rˣ → ℝ) :
    rawTw O A = twist₂ O A := by
  funext s g
  simp only [rawTw,rawBlk_eq,Nat.cast_one,twist₂]
end
end Eis

namespace Eis
theorem transport_sum {I : Type} {f g : I → ℂ} {e : ℂ} (h : Summable f) (he : e = ∑' i : I, f i)
    (hfg : ∀ i, f i = g i) : Summable g ∧ e = ∑' i : I, g i := by
  rw [← funext hfg]
  exact ⟨h,he⟩
end Eis

open Eis
set_option maxHeartbeats 3200000 in

theorem Conjectures.Cuts.Refuteed3f241b4a5f95e8b1bb0095 : ¬ (∀ (k : Type) [Field k] [Fintype k] (F : Type) [Field F]
  [Algebra (Polynomial k) F] [Algebra (RatFunc k) F] [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
  (Ainf : Subring F) [IsDedekindDomain Ainf] [IsFractionRing Ainf F],
  let _ : DecidableEq (RatFunc k) := Classical.decEq _
  (∀ x : F, x ∈ Ainf ↔ IsIntegral (RatFunc.inftyValuation k).valuationSubring x) →
∀ (m : ℕ), 1 ≤ m →
let q : ℕ := Fintype.card k
let Afin := FunctionField.ringOfIntegers k F
let FinP := IsDedekindDomain.HeightOneSpectrum Afin
let InfP := IsDedekindDomain.HeightOneSpectrum Ainf
let A := IsDedekindDomain.FiniteAdeleRing Afin F × (∀ w : InfP, w.adicCompletion F)
let O_A : Subring A :=
  { carrier := { a : A | (∀ v : FinP, a.1 v ∈ v.adicCompletionIntegers F) ∧ (∀ w : InfP, a.2 w ∈ w.adicCompletionIntegers F) }
    mul_mem' := fun ha hb => ⟨fun v => Subring.mul_mem _ (ha.1 v) (hb.1 v), fun w => Subring.mul_mem _ (ha.2 w) (hb.2 w)⟩
    one_mem' := ⟨fun v => Subring.one_mem _, fun w => Subring.one_mem _⟩
  /- Addition is checked separately at the finite and infinite places.
  -/add_mem' := fun ha hb => ⟨fun v => Subring.add_mem _ (ha.1 v) (hb.1 v), fun w => Subring.add_mem _ (ha.2 w) (hb.2 w)⟩
    zero_mem' := ⟨fun v => Subring.zero_mem _, fun w => Subring.zero_mem _⟩
    neg_mem' := fun ha => ⟨fun v => Subring.neg_mem _ (ha.1 v), fun w => Subring.neg_mem _ (ha.2 w)⟩ }
let G := Matrix.GeneralLinearGroup (Fin (m + m)) A
let K0 : Subgroup G := (Matrix.GeneralLinearGroup.map O_A.subtype).range
let diagEmb : F →+* A := RingHom.prod (IsDedekindDomain.FiniteAdeleRing.algebraMap Afin F) (RingHom.pi (fun w : InfP => (algebraMap F (w.adicCompletion F))))
let G_F : Subgroup G := (Matrix.GeneralLinearGroup.map diagEmb).range
let P : Subgroup G := Subgroup.closure { g : G | ∀ i j : Fin (m + m), m ≤ i.1 → j.1 < m → g.val i j = 0 }
let N : Subgroup G := Subgroup.closure { u : G | (∀ i : Fin (m + m), u.val i i = 1) ∧ (∀ i j : Fin (m + m), i ≠ j → ¬ (i.1 < m ∧ m ≤ j.1) → u.val i j = 0) }
let M : Subgroup G := Subgroup.closure { g : G | (∀ i j : Fin (m + m), (i.1 < m ∧ m ≤ j.1) ∨ (m ≤ i.1 ∧ j.1 < m) → g.val i j = 0) }
let P_F : Subgroup G := P ⊓ G_F
let M_F : Subgroup G := M ⊓ G_F
let N_F : Subgroup N := G_F.comap N.subtype
let resDegFin : FinP → ℕ := fun v => Nat.log q (Nat.card (Afin ⧸ v.asIdeal))
let resDegInf : InfP → ℕ := fun w => Nat.log q (Nat.card (Ainf ⧸ w.asIdeal))
let evalFin : ∀ v : FinP, A →+* v.adicCompletion F := fun v =>
  { toFun := fun a => a.1 v
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
let evalInf : ∀ w : InfP, A →+* w.adicCompletion F := fun w =>
  { toFun := fun a => a.2 w
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
let adelicNorm : Aˣ → ℝ := fun a =>
  let eFin : FinP → ℤ := fun v =>
    Multiplicative.toAdd (WithZero.unzero (Valued.v.ne_zero_iff.mpr (Units.map (evalFin v).toMonoidHom a).ne_zero))
  let eInf : InfP → ℤ := fun w =>
    Multiplicative.toAdd (WithZero.unzero (Valued.v.ne_zero_iff.mpr (Units.map (evalInf w).toMonoidHom a).ne_zero))
  (q : ℝ) ^ ((∑' v : FinP, (resDegFin v : ℤ) * eFin v) + (∑' w : InfP, (resDegInf w : ℤ) * eInf w))
let blkNorm : M → ℝ := fun x =>
  let d1 : A := Matrix.det (Matrix.of fun i j : Fin m => x.1.val ⟨i.1, Nat.lt_add_right m i.2⟩ ⟨j.1, Nat.lt_add_right m j.2⟩)
  let d2 : A := Matrix.det (Matrix.of fun i j : Fin m => x.1.val ⟨m + i.1, Nat.add_lt_add_left i.2 m⟩ ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩)
  @dite ℝ (IsUnit d1 ∧ IsUnit d2) (Classical.propDecidable _) (fun h => adelicNorm h.1.unit / adelicNorm h.2.unit) (fun _ => (1 : ℝ))
let blkDiag : Aˣ → Aˣ → G := fun z₁ z₂ =>
  Units.mk
    (Matrix.diagonal (fun i : Fin (m + m) => if i.1 < m then (z₁ : A) else (z₂ : A)))
    (Matrix.diagonal (fun i : Fin (m + m) => if i.1 < m then z₁.inv else z₂.inv))
    (by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      by_cases h : i.1 < m
      · simp only [h, ite_true, z₁.val_inv]
      · simp only [h, ite_false, z₂.val_inv])
    (by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      by_cases h : i.1 < m
      · simp only [h, ite_true, z₁.inv_val]
      · simp only [h, ite_false, z₂.inv_val])
∀ (K : Subgroup G), K ≤ K0 → (K.subgroupOf K0).FiniteIndex →
∀ (ω₁ ω₂ : Aˣ →* ℂˣ), (∀ a : Aˣ, ‖(ω₁ a : ℂ)‖ = 1) → (∀ a : Aˣ, ‖(ω₂ a : ℂ)‖ = 1) →
let isCuspSec : (Aˣ →* ℂˣ) → (Aˣ →* ℂˣ) → (G → ℂ) → Prop := fun ψ₁ ψ₂ f =>
  (∀ γ ∈ M_F, ∀ g : G, f (γ * g) = f g) ∧
  (∀ u ∈ N, ∀ g : G, f (u * g) = f g) ∧
  (∀ h ∈ K, ∀ g : G, f (g * h) = f g) ∧
  (∀ z₁ z₂ : Aˣ, ∀ g : G, f (blkDiag z₁ z₂ * g) = (ψ₁ z₁ : ℂ) * (ψ₂ z₂ : ℂ) * f g) ∧
  (∀ (r : ℕ) (side : Bool), 1 ≤ r → r < m →
    let shift : ℕ := if side then m else 0
    let Nr : Subgroup G := Subgroup.closure { u : G | (∀ i : Fin (m + m), u.val i i = 1) ∧
      (∀ i j : Fin (m + m), i ≠ j → ¬ (shift ≤ i.1 ∧ i.1 < shift + r ∧ shift + r ≤ j.1 ∧ j.1 < shift + m) → u.val i j = 0) }
    let NrF : Subgroup Nr := G_F.comap Nr.subtype
    ∀ g : G,
      let Hg : Subgroup Nr := NrF ⊔ ((K.map (MulAut.conj g).toMonoidHom).comap Nr.subtype)
      ∀ S : Finset (Nr ⧸ Hg), (∀ x : Nr ⧸ Hg, x ∈ S) → Finset.sum S (fun x => f ((Quotient.out x).1 * g)) = 0)
let twist : (G → ℂ) → ℂ → G → ℂ := fun f s g =>
  @dite ℂ (∃ (x : M) (u : N) (k₁ : K0), g = x.1 * u.1 * k₁.1) (Classical.propDecidable _)
    (fun h => ((blkNorm (Classical.choose h) : ℂ) ^ (s + ((m : ℂ) / 2))) * f g)
    (fun _ => 0)
∃ (Q : Polynomial ℂ) (E : (G → ℂ) → ℂ → G → ℂ) (Mop : (G → ℂ) → ℂ → G → ℂ),
  Q ≠ 0 ∧
  (∀ f : G → ℂ, (isCuspSec ω₁ ω₂ f ∨ isCuspSec ω₂ ω₁ f) →
    (∀ s : ℂ, ((m : ℝ) / 2) < s.re → ∀ g : G,
      Summable (fun γ : G_F ⧸ (P_F.subgroupOf G_F) => twist f s ((Quotient.out γ).1 * g)) ∧
      E f s g = ∑' γ : G_F ⧸ (P_F.subgroupOf G_F), twist f s ((Quotient.out γ).1 * g) ∧
      let Hg : Subgroup N := N_F ⊔ ((K.map (MulAut.conj g).toMonoidHom).comap N.subtype)
      ∀ S : Finset (N ⧸ Hg), (∀ x : N ⧸ Hg, x ∈ S) →
        ((S.card : ℂ)⁻¹) * Finset.sum S (fun x => E f s ((Quotient.out x).1 * g)) =
          twist f s g + twist (Mop f s) (-s) g) ∧
    (∀ g : G, ∃ P_E P_M : Polynomial ℂ,
      (∀ s : ℂ, Polynomial.eval ((q : ℂ) ^ (-s)) Q ≠ 0 →
        E f s g = Polynomial.eval ((q : ℂ) ^ (-s)) P_E / Polynomial.eval ((q : ℂ) ^ (-s)) Q ∧
        Mop f s g = Polynomial.eval ((q : ℂ) ^ (-s)) P_M / Polynomial.eval ((q : ℂ) ^ (-s)) Q) ∧
      (∀ s₀ : ℂ, s₀.re = 0 →
        Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) Q ≤ Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) P_E ∧
        Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) Q ≤ Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) P_M)) ∧
    (∀ s : ℂ, Polynomial.eval ((q : ℂ) ^ (-s)) Q ≠ 0 → Polynomial.eval ((q : ℂ) ^ s) Q ≠ 0 →
      (isCuspSec ω₁ ω₂ f → isCuspSec ω₂ ω₁ (Mop f s)) ∧
      (isCuspSec ω₂ ω₁ f → isCuspSec ω₁ ω₂ (Mop f s)) ∧
      (∀ g : G, E (Mop f s) (-s) g = E f s g) ∧
      (∀ g : G, Mop (Mop f s) (-s) g = f g)))) := by
  classical
  intro H₀
  have hs := H₀ K2 F2 A2 integral₂ 1 le_rfl (K₂ O_A) le_rfl
    (show ((K₂ O_A).subgroupOf (K₂ O_A)).FiniteIndex by rw [Subgroup.subgroupOf_self]; infer_instance) 1 1 (by simp) (by simp)
  obtain ⟨Q,E,Mop,hQ,h⟩ := hs
  have h' := h (fun _ => 1) (Or.inl ⟨fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => by simp,
    fun r _ hr hr' => by omega⟩)
  apply Eis.contradiction (QuotientGroup.mk (1 : G_F) : C) γ q_pos O_A adelicNorm
    norminv normone normpos unbounded Q hQ (E (fun _ => 1))
  · intro s hs g
    rw [← rawTw_eq]
    have y := h'.1 s hs g
    refine transport_sum y.1 y.2.1 ?_
    intro c
    delta rawTw rawBlk γ C H P_F P G_F diagEmb K₂ O_A M₂ N₂ adelicNorm evalFin evalInf resDegFin resDegInf q FinP InfP Afin A G GL₂
    with_reducible rfl
  · intro g
    obtain ⟨P,_,he,_⟩ := h'.2.1 g
    exact ⟨P,fun s hne => (he s hne).1⟩
