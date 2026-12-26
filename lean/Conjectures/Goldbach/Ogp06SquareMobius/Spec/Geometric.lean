import Conjectures.Goldbach.Ogp06SquareMobius.Spec.Compare

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Spec.Geometric.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Transfer the polynomial-family bound to ordinary moments of the marked trace. -/
noncomputable section
namespace OGP.Spec
open R43 Filter Finset Geo Dw
variable {p : ℕ} [hp : Fact p.Prime] {M w : ℕ} {Z : Pencil} {a : ℤ}
  (g : Models Z a (cover M) (exclude M) fibre disc)
  {A : Multiset ℂ} {F : Type} [Field F] [Fintype F] [DecidableEq F]

abbrev root (p w : ℕ) := Real.sqrt p ^ w
abbrev stretch (p w : ℕ) := (p:ℂ)^(w+2)
def lifted (Z : Pencil) (w p : ℕ) [Fact p.Prime] (n : ℕ) :=
  (Z.count w (GaloisField p n):ℂ)

theorem stretch_norm (p w : ℕ) : ‖stretch p w‖ = (p:ℝ)^(w+2) := by
  rw [stretch,norm_pow,Complex.norm_natCast]

theorem root_ident (p w n : ℕ) :
    (2 * Real.sqrt ((p:ℝ)^n))^w = 2^w * root p w ^ n := by
  have e : Real.sqrt ((p:ℝ)^n) = Real.sqrt p ^ n := by
    have z := Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (p:ℝ) ^ n)
    rwa [← pow_mul,mul_comm n,pow_mul,Real.sq_sqrt (by positivity)] at z
  rw [mul_pow,e,root,← pow_mul,← pow_mul,mul_comm n]

include g in
theorem close (b : 3 < p) (d : Z.R.leadingCoeff.natAbs < p) :
    Small (radius p w) (fun n => lifted Z w p n - raw p M w n) := by
  have pp : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_lt.le
  have t : 1 ≤ Real.sqrt p := Real.one_le_sqrt.mpr pp
  apply Small.of_bound (rad_pos w).le
  refine ⟨Z.R.natDegree*((M:ℝ)^2*2^w),by positivity,fun n hn => ?_⟩
  have u := count_error (F:=GaloisField p n) g w (by rw [ringChar.eq _ p];exact b)
    (by rw [ringChar.eq _ p];exact d)
  rw [card_eq hn,Nat.cast_pow,root_ident,← mul_assoc,← mul_assoc] at u
  dsimp only
  rw [lifted,raw,← Complex.ofReal_intCast,← Complex.ofReal_intCast,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact u.trans (by
    rw [mul_assoc (Z.R.natDegree:ℝ) ((M:ℝ)^2) (2^w)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ t (Nat.le_succ w)) n)
      (by positivity))

include g in
theorem count_size (w : ℕ) (e : 3 < ringChar F) :
    |(Z.count w F:ℝ)| ≤ (Fintype.card F:ℝ) * ((M:ℝ)^2 * (2*Real.sqrt (Fintype.card F))^w) := by
  rw [Pencil.count,Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro s _
  by_cases b : atS s Z.R = 0
  · rw [Pencil.value,ite_eq_left b,Int.cast_zero,abs_zero]
    positivity
  rw [exact_value g w s (by omega) b,Int.cast_mul,Int.cast_pow,card_univ]
  exact each_bound _ _ _ e

include g in
theorem geom_growth (w : ℕ) (b : 3 < p) : Growth (Z.terms w p) := by
  suffices Bound ((p:ℝ)^(w+2)*p*root p w) (fun n => (Z.terms w p n:ℂ)) from this.growth
  refine ⟨(M:ℝ)^2*2^w,by positivity,fun n hn => ?_⟩
  have u := count_size (F:=GaloisField p n) g w (by rw [ringChar.eq _ p];exact b)
  rw [card_eq hn,Nat.cast_pow,root_ident] at u
  dsimp only
  rw [Pencil.terms_eq,Int.cast_mul,Int.cast_pow,Int.cast_pow,Int.cast_natCast,
    norm_mul,norm_pow,norm_pow,Complex.norm_natCast,← Complex.ofReal_intCast,
    Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ ((p:ℝ)^n)^(w+2))).trans
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm n]
  exact le_of_eq (by ring)

theorem terms_lifted (Z : Pencil) (p w : ℕ) [Fact p.Prime] (n : ℕ) :
    (Z.terms w p n:ℂ) = stretch p w ^ n * lifted Z w p n := by
  rw [Pencil.terms_eq,Int.cast_mul,Int.cast_pow,Int.cast_pow,Int.cast_natCast,
    stretch,← pow_mul,← pow_mul,mul_comm n,lifted]

include g in
theorem geom_bound (b : 3 < p) (d : Z.threshold w ≤ p)
    (h : Fits p w (raw p M w) A) (x : ℂ) (e : x ∈ A) (k : x ≠ pole p w) :
    ‖x‖ ≤ radius p w := by
  obtain ⟨c,t⟩ := h.approx (close g b (max_le_iff.mp d).2)
  let s := stretch p w
  have z : 0 < ‖s‖ := by rw [show s = stretch p w from rfl,stretch_norm]; positivity
  have q : Small (‖s‖ * radius p w) (fun n =>
      ps (A.map (s * ·)) n + 2 * (Z.terms w p n:ℂ) - c*(s * pole p w)^n) := by
    refine (t.pow_mul z).congr fun n _ => ?_
    rw [ps_times,terms_lifted,mul_pow]
    unfold s
    ring
  have y : (‖s‖*radius p w)^2 = (p:ℝ)^(w+1+2*(w+2)) := by
    rw [mul_pow,rad_sq,stretch_norm,← pow_mul,← pow_add]
    congr 1
    omega
  have t := compare _ (mul_pos z (rad_pos w)).le y (Z.bounded w d) (geom_growth g w b) q
    (x:=s*x) (Multiset.mem_map.mpr ⟨x,e,rfl⟩) (fun v =>
      k (mul_left_cancel₀ (norm_pos_iff.mp z) v))
  rw [norm_mul] at t
  exact le_of_mul_le_mul_left t z
end OGP.Spec
