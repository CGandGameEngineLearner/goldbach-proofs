import Mathlib
import Conjectures.MathEncyclopedia.ExactRank28.Selmer
import Conjectures.MathEncyclopedia.ExactRank28.Filtration
import Conjectures.MathEncyclopedia.ExactRank28.Upper
import Conjectures.MathEncyclopedia.ExactRank28.Foundations

/-
SPDX-License-Identifier: Apache-2.0
Port for Lean4 v4.36.0. Changes include module layout, explicit types and replacement proofs.
Copyright 2026 Touko Ursin and upstream contributors.
Source ToukoUrsin/elkies-rank-28 735c85d71cfe76cd33e8e3d6c03b0d310c110da8,
including MichaelStollBayreuth/EllipticCurves and the Bach class group library.
AxiomMath/DedekindZetaZeroFree 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4.
Project reference lsernau/abc-lean 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Distributed AS IS without warranties or conditions of any kind.
See the entry file for notices and license.
-/

-- Elkies28.Primes
section
namespace Elkies28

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

theorem prime_110129 : Nat.Prime 110129 :=
  prime_of_cert 110129 3 [(2, 4), (6883, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 6883)])
    (by decide +kernel) (by decide +kernel)

theorem prime_133451 : Nat.Prime 133451 :=
  prime_of_cert 133451 10 [(2, 1), (5, 2), (17, 1), (157, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 17),
        (by norm_num : Nat.Prime 157)])
    (by decide +kernel) (by decide +kernel)

theorem prime_228913 : Nat.Prime 228913 :=
  prime_of_cert 228913 5 [(2, 4), (3, 1), (19, 1), (251, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 19),
        (by norm_num : Nat.Prime 251)])
    (by decide +kernel) (by decide +kernel)

theorem prime_491669 : Nat.Prime 491669 :=
  prime_of_cert 491669 2 [(2, 2), (101, 1), (1217, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 101),
        (by norm_num : Nat.Prime 1217)])
    (by decide +kernel) (by decide +kernel)

theorem prime_557201 : Nat.Prime 557201 :=
  prime_of_cert 557201 13 [(2, 4), (5, 2), (7, 1), (199, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 7),
        (by norm_num : Nat.Prime 199)])
    (by decide +kernel) (by decide +kernel)

theorem prime_20650099 : Nat.Prime 20650099 :=
  prime_of_cert 20650099 2 [(2, 1), (3, 1), (7, 1), (491669, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 7),
        prime_491669])
    (by decide +kernel) (by decide +kernel)

theorem prime_35021023 : Nat.Prime 35021023 :=
  prime_of_cert 35021023 6 [(2, 1), (3, 1), (53, 1), (110129, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 53),
        prime_110129])
    (by decide +kernel) (by decide +kernel)

theorem prime_66347009 : Nat.Prime 66347009 :=
  prime_of_cert 66347009 3 [(2, 13), (7, 1), (13, 1), (89, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 7),
        (by norm_num : Nat.Prime 13),
        (by norm_num : Nat.Prime 89)])
    (by decide +kernel) (by decide +kernel)

theorem prime_108121747 : Nat.Prime 108121747 :=
  prime_of_cert 108121747 5 [(2, 1), (3, 1), (1093, 1), (16487, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 1093),
        (by norm_num : Nat.Prime 16487)])
    (by decide +kernel) (by decide +kernel)

theorem prime_131642843 : Nat.Prime 131642843 :=
  prime_of_cert 131642843 2 [(2, 1), (2269, 1), (29009, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 2269),
        (by norm_num : Nat.Prime 29009)])
    (by decide +kernel) (by decide +kernel)

theorem prime_826993751 : Nat.Prime 826993751 :=
  prime_of_cert 826993751 11 [(2, 1), (5, 5), (11, 1), (23, 1), (523, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 11),
        (by norm_num : Nat.Prime 23),
        (by norm_num : Nat.Prime 523)])
    (by decide +kernel) (by decide +kernel)

theorem prime_2126675137 : Nat.Prime 2126675137 :=
  prime_of_cert 2126675137 5 [(2, 6), (3, 1), (83, 1), (133451, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 83),
        prime_133451])
    (by decide +kernel) (by decide +kernel)

theorem prime_131906128687 : Nat.Prime 131906128687 :=
  prime_of_cert 131906128687 3 [(2, 1), (3, 1), (167, 1), (131642843, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 167),
        prime_131642843])
    (by decide +kernel) (by decide +kernel)

theorem prime_3165747088489 : Nat.Prime 3165747088489 :=
  prime_of_cert 3165747088489 11 [(2, 3), (3, 1), (131906128687, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        prime_131906128687])
    (by decide +kernel) (by decide +kernel)

theorem prime_5879072497091 : Nat.Prime 5879072497091 :=
  prime_of_cert 5879072497091 10 [(2, 1), (5, 1), (13, 1), (163, 1), (251, 1), (359, 1), (3079, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 13),
        (by norm_num : Nat.Prime 163),
        (by norm_num : Nat.Prime 251),
        (by norm_num : Nat.Prime 359),
        (by norm_num : Nat.Prime 3079)])
    (by decide +kernel) (by decide +kernel)

theorem prime_21314039986111 : Nat.Prime 21314039986111 :=
  prime_of_cert 21314039986111 3 [(2, 1), (3, 1), (5, 1), (6571, 1), (108121747, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 6571),
        prime_108121747])
    (by decide +kernel) (by decide +kernel)

theorem prime_1534610878999993 : Nat.Prime 1534610878999993 :=
  prime_of_cert 1534610878999993 5 [(2, 3), (3, 2), (21314039986111, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        prime_21314039986111])
    (by decide +kernel) (by decide +kernel)

theorem prime_61585391959582189 : Nat.Prime 61585391959582189 :=
  prime_of_cert 61585391959582189 2 [(2, 2), (3, 1), (263, 1), (557201, 1), (35021023, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 263),
        prime_557201,
        prime_35021023])
    (by decide +kernel) (by decide +kernel)

theorem prime_246341567838328757 : Nat.Prime 246341567838328757 :=
  prime_of_cert 246341567838328757 2 [(2, 2), (61585391959582189, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        prime_61585391959582189])
    (by decide +kernel) (by decide +kernel)

theorem prime_300056102106530459 : Nat.Prime 300056102106530459 :=
  prime_of_cert 300056102106530459 2 [(2, 1), (13, 2), (151, 1), (5879072497091, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 13),
        (by norm_num : Nat.Prime 151),
        prime_5879072497091])
    (by decide +kernel) (by decide +kernel)

theorem prime_902952106431033941423 : Nat.Prime 902952106431033941423 :=
  prime_of_cert 902952106431033941423 5 [(2, 1), (7, 1), (89, 1), (228913, 1), (3165747088489, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 7),
        (by norm_num : Nat.Prime 89),
        prime_228913,
        prime_3165747088489])
    (by decide +kernel) (by decide +kernel)

theorem prime_199078249069668953220471311 : Nat.Prime 199078249069668953220471311 :=
  prime_of_cert 199078249069668953220471311 13 [(2, 1), (5, 1), (66347009, 1), (300056102106530459, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 5),
        prime_66347009,
        prime_300056102106530459])
    (by decide +kernel) (by decide +kernel)

theorem prime_69579653504499553203099067411 : Nat.Prime 69579653504499553203099067411 :=
  prime_of_cert 69579653504499553203099067411 2 [(2, 1), (3, 2), (5, 1), (12917, 1), (34031, 1), (826993751, 1), (2126675137, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 12917),
        (by norm_num : Nat.Prime 34031),
        prime_826993751,
        prime_2126675137])
    (by decide +kernel) (by decide +kernel)

theorem prime_315574902691581877528345013999136728634663121 : Nat.Prime 315574902691581877528345013999136728634663121 :=
  prime_of_cert 315574902691581877528345013999136728634663121 14 [(2, 4), (3, 1), (5, 1), (19, 1), (49943, 1), (1534610878999993, 1), (902952106431033941423, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 19),
        (by norm_num : Nat.Prime 49943),
        prime_1534610878999993,
        prime_902952106431033941423])
    (by decide +kernel) (by decide +kernel)

theorem prime_376018840263193489397987439236873583997122096511452343225772113000611087671413 : Nat.Prime 376018840263193489397987439236873583997122096511452343225772113000611087671413 :=
  prime_of_cert 376018840263193489397987439236873583997122096511452343225772113000611087671413 5 [(2, 2), (3, 2), (3061, 1), (246341567838328757, 1), (199078249069668953220471311, 1), (69579653504499553203099067411, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 3061),
        prime_246341567838328757,
        prime_199078249069668953220471311,
        prime_69579653504499553203099067411])
    (by decide +kernel) (by decide +kernel)

theorem prime_48463 : Nat.Prime 48463 := by norm_num

theorem prime_P45 : Nat.Prime 315574902691581877528345013999136728634663121 := prime_315574902691581877528345013999136728634663121

theorem prime_P78 : Nat.Prime 376018840263193489397987439236873583997122096511452343225772113000611087671413 := prime_376018840263193489397987439236873583997122096511452343225772113000611087671413

theorem squarefree_cofactor_nat :
    Squarefree (48463 * 20650099 * 315574902691581877528345013999136728634663121 *
      376018840263193489397987439236873583997122096511452343225772113000611087671413 : ℕ) := by
  have c1 : Nat.Coprime 48463 20650099 := by norm_num
  have c2 : Nat.Coprime (48463 * 20650099) 315574902691581877528345013999136728634663121 := by norm_num
  have c3 : Nat.Coprime (48463 * 20650099 * 315574902691581877528345013999136728634663121)
      376018840263193489397987439236873583997122096511452343225772113000611087671413 := by norm_num
  have h12 : Squarefree (48463 * 20650099 : ℕ) :=
    (Nat.squarefree_mul c1).mpr
      ⟨prime_48463.prime.irreducible.squarefree, prime_20650099.prime.irreducible.squarefree⟩
  have h123 : Squarefree (48463 * 20650099 * 315574902691581877528345013999136728634663121 : ℕ) :=
    (Nat.squarefree_mul c2).mpr ⟨h12, prime_P45.prime.irreducible.squarefree⟩
  exact (Nat.squarefree_mul c3).mpr ⟨h123, prime_P78.prime.irreducible.squarefree⟩

theorem squarefree_cofactor_int :
    Squarefree (48463 * 20650099 * 315574902691581877528345013999136728634663121 *
      376018840263193489397987439236873583997122096511452343225772113000611087671413 : ℤ) := by
  have h := Int.squarefree_natCast.mpr squarefree_cofactor_nat
  push_cast at h
  exact h

end Elkies28
end

-- Elkies28.Model
section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace Elkies28

theorem isElliptic_E_model : E.IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [E.Δ_eq_discr_f, E.discr_f, show E.a₂ = -3 from rfl,
    show E.a₄ = -321084198649208425360531331349416684014883684994863304024 from rfl,
    show E.a₆ = 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472
      from rfl]
  norm_num

instance instIsEllipticE_model : E.IsElliptic := isElliptic_E_model

def modelChange : VariableChange ℚ := ⟨Units.mk0 2 (by norm_num), 0, 1, 4⟩

theorem modelChange_smul : modelChange • E = elkies28 := by
  ext <;>
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, modelChange, E, elkies28, Units.val_inv_eq_inv_val, Units.val_mk0] <;>
    norm_num

instance instIsEllipticElkies28_model : elkies28.IsElliptic := by
  rw [← modelChange_smul]
  infer_instance

noncomputable def pointEquiv : elkies28.Point ≃+ E.Point :=
  (Point.equivOfEq modelChange_smul.symm).trans (Point.equivVariableChange E modelChange)

theorem pointEquiv_some {x y : ℚ} (h : elkies28.Nonsingular x y) :
    ∃ h', pointEquiv (.some x y h) = .some (4 * x) (8 * y + 4 * x + 4) h' := by
  have key : ∀ X Y : ℚ, ∀ hXY : E.Nonsingular X Y, X = 4 * x → Y = 8 * y + 4 * x + 4 →
      pointEquiv (.some x y h) = .some X Y hXY →
      ∃ h', pointEquiv (.some x y h) = .some (4 * x) (8 * y + 4 * x + 4) h' := by
    intro X Y hXY hX hY hP
    subst hX hY
    exact ⟨hXY, hP⟩
  have h2 : (modelChange • E).toAffine.Nonsingular x y := by
    rw [modelChange_smul]
    exact h
  have e1 : pointEquiv (.some x y h) =
      Point.equivVariableChange E modelChange (.some x y h2) := by
    rw [pointEquiv, AddEquiv.trans_apply, Point.equivOfEq_some]
  refine key _ _ _ ?_ ?_ (e1.trans (Point.equivVariableChange_some E modelChange h2))
  · show (2 : ℚ) ^ 2 * x + 0 = 4 * x
    ring
  · show (2 : ℚ) ^ 3 * y + (2 : ℚ) ^ 2 * 1 * x + 4 = 8 * y + 4 * x + 4
    ring

theorem finrank_elkies28_eq : Module.finrank ℤ elkies28.Point = Module.finrank ℤ E.Point :=
  pointEquiv.toIntLinearEquiv.finrank_eq

instance instIsAddFGPointE_model : IsAddFG E.Point := fg_point_of_numberField

instance instIsAddFGPointElkies28_model : IsAddFG elkies28.Point := fg_point_of_numberField

end Elkies28
end

-- Elkies28.Lower.Character
section
open Polynomial

namespace Elkies28.Lower

def gI (x : ℤ) : ℤ :=
  x * x * x - 3 * (x * x) - 321084198649208425360531331349416684014883684994863304024 * x
    + 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472

def dgI (x : ℤ) : ℤ :=
  3 * (x * x) - 6 * x - 321084198649208425360531331349416684014883684994863304024

theorem eval_gZ (x : ℤ) : gZ.eval x = gI x := by
  simp only [gZ, gI, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
  ring

theorem eval_derivative_gZ (x : ℤ) : (derivative gZ).eval x = dgI x := by
  unfold gZ dgI
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_X,
    derivative_ofNat, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_ofNat,
    eval_zero, eval_one]
  push_cast
  ring

def chiT (p : ℕ) (a : ℤ) : ℕ := (a % (p : ℤ)).toNat ^ (p / 2) % p

def chi (p : ℕ) (a : ℤ) : ℤ :=
  if chiT p a = 1 then 1 else if chiT p a + 1 = p then -1 else 0

def psi (L : List (ℕ × ℤ)) (x : ℤ) : ℤ := (L.map fun q => chi q.1 (x - q.2)).prod

theorem chi_eq_legendreSym (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ) :
    chi p a = legendreSym p a := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < p := hp.pos
  have h3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hT : ((chiT p a : ℕ) : ZMod p) = ((legendreSym p a : ℤ) : ZMod p) := by
    rw [legendreSym.eq_pow, chiT, ZMod.natCast_mod, Nat.cast_pow]
    congr 1
    have h0 : 0 ≤ a % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hpos.ne')
    calc (((a % (p : ℤ)).toNat : ℕ) : ZMod p)
        = (((a % (p : ℤ)).toNat : ℤ) : ZMod p) := (Int.cast_natCast _).symm
      _ = ((a % (p : ℤ) : ℤ) : ZMod p) := by rw [Int.toNat_of_nonneg h0]
      _ = (a : ZMod p) := ZMod.intCast_mod a p
  have hlt : chiT p a < p := Nat.mod_lt _ hpos
  rcases quadraticChar_isQuadratic (ZMod p) (a : ZMod p) with h | h | h
  · have hl : legendreSym p a = 0 := h
    rw [hl, Int.cast_zero, ZMod.natCast_eq_zero_iff] at hT
    have h0 : chiT p a = 0 := Nat.eq_zero_of_dvd_of_lt hT hlt
    rw [hl, chi, h0, if_neg (show ¬ ((0 : ℕ) = 1) by norm_num),
      if_neg (show ¬ (0 + 1 = p) by omega)]
  · have hl : legendreSym p a = 1 := h
    have hone : ((1 : ℕ) : ZMod p) = 1 := Nat.cast_one
    rw [hl, Int.cast_one, ← hone, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt (show 1 < p by omega)] at hT
    rw [hl, chi, if_pos hT]
  · have hl : legendreSym p a = -1 := h
    have hT' : ((chiT p a + 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add, hT, hl, Int.cast_neg, Int.cast_one, Nat.cast_one, neg_add_cancel]
    rw [ZMod.natCast_eq_zero_iff] at hT'
    have hle : p ≤ chiT p a + 1 := Nat.le_of_dvd (by omega) hT'
    have heq : chiT p a + 1 = p := by omega
    have hne : ¬ (chiT p a = 1) := by omega
    rw [hl, chi, if_neg hne, if_pos heq]

def Good (ℓ : ℕ) (r : ℤ) : Prop :=
  Nat.Prime ℓ ∧ ℓ ≠ 2 ∧ (ℓ : ℤ) ∣ gI r ∧ ¬ (ℓ : ℤ) ∣ dgI r

theorem aeval_intCast_padic (p : ℕ) [Fact p.Prime] (F : ℤ[X]) (r : ℤ) :
    aeval (r : ℤ_[p]) F = ((F.eval r : ℤ) : ℤ_[p]) := by
  rw [aeval_def, eval₂_at_intCast, eq_intCast, Int.cast_id]

theorem exists_padic_root {p : ℕ} [Fact p.Prime] {r : ℤ} (h0 : (p : ℤ) ∣ gI r)
    (h1 : ¬ (p : ℤ) ∣ dgI r) :
    ∃ ρ : ℤ_[p], aeval ρ gZ = 0 ∧ ‖ρ - (r : ℤ_[p])‖ < 1 := by
  have hd : ‖aeval (r : ℤ_[p]) (derivative gZ)‖ = 1 := by
    rw [aeval_intCast_padic, eval_derivative_gZ, PadicInt.norm_intCast_eq_one_iff]
    exact ((Nat.prime_iff_prime_int.mp Fact.out).coprime_iff_not_dvd.mpr h1).symm
  have hn : ‖aeval (r : ℤ_[p]) gZ‖ < 1 := by
    rw [aeval_intCast_padic, eval_gZ, PadicInt.norm_int_lt_one_iff_dvd]
    exact h0
  obtain ⟨z, hz, hzr, -⟩ := hensels_lemma (F := gZ) (a := (r : ℤ_[p]))
    (by rw [hd, one_pow]; exact hn)
  rw [hd] at hzr
  exact ⟨z, hz, hzr⟩

theorem isSquare_zmod_of_isSquare {p : ℕ} [Fact p.Prime] {r : ℤ} (h0 : (p : ℤ) ∣ gI r)
    (h1 : ¬ (p : ℤ) ∣ dgI r) (S : Multiset ℤ)
    (hS : IsSquare ((S.map fun x : ℤ => AdjoinRoot.of E.f (x : ℚ) - θ).prod)) :
    IsSquare ((S.map fun x : ℤ => ((x - r : ℤ) : ZMod p)).prod) := by
  obtain ⟨ρ, hρ, hρr⟩ := exists_padic_root h0 h1

  have hroot : E.f.eval₂ (algebraMap ℚ ℚ_[p]) (ρ : ℚ_[p]) = 0 := by
    have h := congrArg (PadicInt.Coe.ringHom (p := p)) hρ
    rw [aeval_def, hom_eval₂, map_zero] at h
    have hc : (algebraMap ℚ ℚ_[p]).comp (algebraMap ℤ ℚ) =
        (PadicInt.Coe.ringHom (p := p)).comp (algebraMap ℤ ℤ_[p]) := RingHom.ext_int _ _
    rw [f_eq_map, eval₂_map, hc]
    exact h

  obtain ⟨φ, hφof, hφroot⟩ : ∃ φ : K →+* ℚ_[p],
      (∀ q : ℚ, φ (AdjoinRoot.of E.f q) = algebraMap ℚ ℚ_[p] q) ∧ φ θ = (ρ : ℚ_[p]) :=
    ⟨AdjoinRoot.lift (algebraMap ℚ ℚ_[p]) (ρ : ℚ_[p]) hroot,
      fun q => AdjoinRoot.lift_of hroot, AdjoinRoot.lift_root hroot⟩
  have hφ : ∀ x : ℤ, φ (AdjoinRoot.of E.f (x : ℚ) - θ) = (((x : ℤ_[p]) - ρ : ℤ_[p]) : ℚ_[p]) := by
    intro x
    rw [map_sub, hφof, hφroot, map_intCast, PadicInt.coe_sub, PadicInt.coe_intCast]
  have hprod : φ ((S.map fun x : ℤ => AdjoinRoot.of E.f (x : ℚ) - θ).prod) =
      ((S.map fun x : ℤ => (((x : ℤ_[p]) - ρ : ℤ_[p]) : ℚ_[p])).prod) := by
    rw [map_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => hφ x)
  have hT : (PadicInt.Coe.ringHom (p := p)) ((S.map fun x : ℤ => (x : ℤ_[p]) - ρ).prod) =
      ((S.map fun x : ℤ => (((x : ℤ_[p]) - ρ : ℤ_[p]) : ℚ_[p])).prod) := by
    refine (map_multiset_prod (PadicInt.Coe.ringHom (p := p)) _).trans ?_
    exact congrArg Multiset.prod (Multiset.map_map _ _ _)
  obtain ⟨w, hw⟩ := hS
  obtain ⟨T, hTdef⟩ : ∃ T : ℤ_[p], T = (S.map fun x : ℤ => (x : ℤ_[p]) - ρ).prod := ⟨_, rfl⟩
  rw [← hTdef] at hT
  have hTc : (T : ℚ_[p]) = φ w * φ w := by
    rw [← map_mul, ← hw, hprod]
    exact hT

  have hc : ‖φ w‖ ≤ 1 := by
    have hsq : ‖φ w‖ * ‖φ w‖ ≤ 1 := by
      rw [← norm_mul, ← hTc]
      exact T.2
    by_contra hcon
    have hcon' : 1 < ‖φ w‖ := not_le.mp hcon
    nlinarith [mul_pos (sub_pos.mpr hcon') (sub_pos.mpr hcon')]
  obtain ⟨c, hcdef⟩ : ∃ c : ℤ_[p], (c : ℚ_[p]) = φ w := ⟨⟨φ w, hc⟩, rfl⟩
  have hTsq : T = c * c := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul, hcdef]
    exact hTc

  have hρ' : PadicInt.toZMod (ρ - (r : ℤ_[p])) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
      PadicInt.mem_nonunits]
    exact hρr
  have hz : PadicInt.toZMod T = (S.map fun x : ℤ => ((x - r : ℤ) : ZMod p)).prod := by
    rw [hTdef, map_multiset_prod, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => ?_)
    show PadicInt.toZMod ((x : ℤ_[p]) - ρ) = ((x - r : ℤ) : ZMod p)
    have hx : (x : ℤ_[p]) - ρ = ((x - r : ℤ) : ℤ_[p]) - (ρ - (r : ℤ_[p])) := by
      push_cast
      ring
    rw [hx, map_sub, hρ', sub_zero, map_intCast]
  rw [← hz, hTsq, map_mul]
  exact ⟨_, rfl⟩

theorem chi_prod_eq_zero_or_one {q : ℕ × ℤ} (hq : Good q.1 q.2) (S : Multiset ℤ)
    (hS : IsSquare ((S.map fun x : ℤ => AdjoinRoot.of E.f (x : ℚ) - θ).prod)) :
    (S.map fun x : ℤ => chi q.1 (x - q.2)).prod = 0 ∨
      (S.map fun x : ℤ => chi q.1 (x - q.2)).prod = 1 := by
  obtain ⟨hp, hp2, h0, h1⟩ := hq
  have : Fact (Nat.Prime q.1) := ⟨hp⟩
  have hsq := isSquare_zmod_of_isSquare h0 h1 S hS
  have heq : (S.map fun x : ℤ => chi q.1 (x - q.2)).prod =
      legendreSym q.1 ((S.map fun x : ℤ => x - q.2).prod) := by
    have h := map_multiset_prod (legendreSym.hom q.1) (S.map fun x : ℤ => x - q.2)
    rw [Multiset.map_map] at h
    have h2 : (S.map fun x : ℤ => chi q.1 (x - q.2)) =
        S.map (⇑(legendreSym.hom q.1) ∘ fun x : ℤ => x - q.2) :=
      Multiset.map_congr rfl fun x _ => chi_eq_legendreSym q.1 hp2 (x - q.2)
    rw [h2]
    exact h.symm
  rw [heq]
  by_cases hz : (((S.map fun x : ℤ => x - q.2).prod : ℤ) : ZMod q.1) = 0
  · left
    exact (legendreSym.eq_zero_iff q.1 _).mpr hz
  · right
    rw [legendreSym.eq_one_iff q.1 hz, Int.cast_multiset_prod, Multiset.map_map]
    exact hsq

theorem psi_prod_eq_zero_or_one (L : List (ℕ × ℤ)) (hL : ∀ q ∈ L, Good q.1 q.2)
    (S : Multiset ℤ)
    (hS : IsSquare ((S.map fun x : ℤ => AdjoinRoot.of E.f (x : ℚ) - θ).prod)) :
    (S.map (psi L)).prod = 0 ∨ (S.map (psi L)).prod = 1 := by
  induction L with
  | nil =>
    right
    have h1 : psi [] = fun _ => 1 := by
      funext x
      simp [psi]
    rw [h1]
    simp
  | cons q L ih =>
    have hq := hL q List.mem_cons_self
    have ih' := ih fun q' hq' => hL q' (List.mem_cons_of_mem _ hq')
    have hsplit : (S.map (psi (q :: L))).prod =
        (S.map fun x => chi q.1 (x - q.2)).prod * (S.map (psi L)).prod := by
      rw [← Multiset.prod_map_mul]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => ?_)
      simp [psi]
    have hchi := chi_prod_eq_zero_or_one hq S hS
    rw [hsplit]
    rcases hchi with h | h <;> rcases ih' with h' | h' <;> rw [h, h'] <;> norm_num

end Elkies28.Lower
end

-- Elkies28.Lower.Data
section
namespace Elkies28.Lower

def Xs : List ℤ :=
  [-8496600365017524293168549852,
    9338039464138807027539018148,
    -6686944216249476255516154652,
    8556521040556626665971928548,
    6138827057868482895541909348,
    -10924317951502708133366300252,
    11102905067378286598821834148,
    5977542917308755830167335268,
    7473752914483549434036261028,
    8035780435302975099466170148,
    9393442163672100678606531748,
    -5888336028361924697880034652,
    11696514430832244853453155748,
    21499975564264247573175738148,
    6838763072933418093336034228,
    9803816045414372576290380748,
    11877018837094236669858699748,
    10847659739766770405331531748,
    80314344311987418115113315748,
    8632329800962939097271242788,
    8018581832988236089612899748,
    11902997803791985059788365348,
    -8409961870745140600589391452,
    1246332719660252139608778148,
    11095724033367460925775087268,
    8626324752575073637453845548,
    15465321999489650035262636548,
    8923473159094304095114714948]

def Ys : List ℤ :=
  [2078835936415188295643759071041951862742400,
    150976033563965091486410671229456562470400,
    2013675018089147615523839328454297492238400,
    293116073371526390140412234170196352148800,
    683436682768147693139226131385144124305600,
    2100174523874646608812321078283083780800000,
    102766043792123584896023279879259944793600,
    707892844221873225431849264868224034626880,
    473899225715509143454715606693908904974080,
    381525423041012458837649309227430863862400,
    139943440049613856300886331912269041440000,
    1973147605228023825263551170473380507718400,
    226802115451922724526337684042992460352000,
    2289511267418128591584964519579412325590400,
    575190679797495554492350537651821183407280,
    35561825388270878672439514777462008273000,
    262135144602942043429506554581953616200000,
    16547492902237901248943078622458056440000,
    22236868329102533151592725792415107354048000,
    279954987215720846809558260873504481280640,
    384394638245645182761351924235197416640000,
    267191918608614481559475267265898651318400,
    2076611131678997906611548400232897036428800,
    1344835081839846074653595443577420836569600,
    101057302677210463743346297651079981594880,
    281000743712191897500785779204638878544200,
    969582045247569275666294903370242041216800,
    228470080244788808780255259110244234943200]

def xP (i : Fin 28) : ℤ := Xs.getD i 0

def yP (i : Fin 28) : ℤ := Ys.getD i 0

def chars : List (ℕ × ℤ) :=
  [(41, 1), (41, 15), (43, 8), (59, 31), (59, 41), (67, 33), (83, 38), (101, 88), (103, 40), (107, 102), (131, 18), (131, 29), (137, 49), (137, 69), (139, 40), (157, 11), (163, 121), (173, 68), (181, 139), (193, 81), (197, 167), (211, 52), (211, 173), (227, 41), (229, 137), (239, 148), (251, 35), (251, 95)]

def Ls : List (List (ℕ × ℤ)) :=
  [[(41, 1), (41, 15), (59, 41), (67, 33), (101, 88), (103, 40), (137, 49), (139, 40), (157, 11), (181, 139), (193, 81), (211, 52), (251, 35), (251, 95)],
   [(41, 15), (67, 33), (83, 38), (101, 88), (103, 40), (107, 102), (131, 18), (131, 29), (137, 49), (157, 11), (163, 121), (173, 68), (211, 173), (251, 35), (251, 95)],
   [(41, 15), (67, 33), (83, 38), (101, 88), (131, 18), (137, 69), (173, 68), (211, 52), (211, 173), (239, 148), (251, 35), (251, 95)],
   [(41, 1), (41, 15), (43, 8), (83, 38), (137, 69), (163, 121), (173, 68), (181, 139), (193, 81), (211, 52), (227, 41), (251, 35), (251, 95)],
   [(41, 1), (83, 38), (101, 88), (103, 40), (107, 102), (211, 173), (229, 137), (239, 148), (251, 35), (251, 95)],
   [(41, 1), (41, 15), (59, 41), (67, 33), (103, 40), (107, 102), (137, 49), (139, 40), (157, 11), (181, 139), (193, 81), (211, 173), (229, 137), (239, 148), (251, 35), (251, 95)],
   [(41, 1), (43, 8), (59, 31), (59, 41), (107, 102), (131, 18), (139, 40), (173, 68), (181, 139), (227, 41), (229, 137), (251, 35), (251, 95)],
   [(41, 1), (41, 15), (59, 31), (83, 38), (101, 88), (103, 40), (137, 69), (157, 11), (163, 121), (193, 81), (211, 52), (211, 173), (229, 137), (239, 148)],
   [(41, 1), (41, 15), (67, 33), (83, 38), (101, 88), (107, 102), (131, 18), (131, 29), (137, 69), (157, 11), (181, 139), (211, 173), (227, 41), (229, 137)],
   [(41, 1), (43, 8), (67, 33), (107, 102), (131, 18), (131, 29), (137, 69), (173, 68), (181, 139), (211, 52), (211, 173), (227, 41), (229, 137), (251, 95)],
   [(41, 1), (59, 41), (101, 88), (103, 40), (137, 49), (137, 69), (139, 40), (157, 11), (163, 121), (181, 139), (193, 81), (211, 173), (227, 41), (251, 95)],
   [(41, 15), (59, 31), (67, 33), (83, 38), (103, 40), (131, 18), (137, 49), (139, 40), (163, 121), (173, 68), (181, 139), (193, 81), (211, 52), (229, 137), (251, 35), (251, 95)],
   [(43, 8), (59, 31), (67, 33), (103, 40), (131, 18), (131, 29), (137, 49), (163, 121), (173, 68), (181, 139), (197, 167), (211, 52), (227, 41), (229, 137), (251, 35), (251, 95)],
   [(41, 15), (59, 41), (67, 33), (103, 40), (107, 102), (131, 18), (131, 29), (139, 40), (181, 139), (197, 167), (211, 52), (211, 173), (251, 35), (251, 95)],
   [(43, 8), (59, 31), (107, 102), (131, 18), (131, 29), (137, 49), (139, 40), (173, 68), (193, 81), (211, 52), (251, 35), (251, 95)],
   [(41, 1), (41, 15), (43, 8), (101, 88), (131, 18), (137, 49), (137, 69), (139, 40), (173, 68), (193, 81), (197, 167), (251, 35), (251, 95)],
   [(41, 1), (41, 15), (83, 38), (107, 102), (131, 18), (137, 69), (139, 40), (163, 121), (211, 52), (211, 173), (227, 41), (229, 137), (239, 148), (251, 35), (251, 95)],
   [(41, 1), (43, 8), (59, 41), (67, 33), (83, 38), (101, 88), (131, 18), (137, 69), (157, 11), (163, 121), (193, 81), (211, 52), (229, 137), (239, 148), (251, 35), (251, 95)],
   [(43, 8), (59, 41), (67, 33), (107, 102), (137, 49), (137, 69), (163, 121), (181, 139), (211, 52), (227, 41), (229, 137)],
   [(41, 1), (41, 15), (59, 31), (59, 41), (67, 33), (131, 29), (137, 49), (137, 69), (139, 40), (157, 11), (173, 68), (197, 167), (227, 41)],
   [(41, 1), (41, 15), (59, 31), (59, 41), (67, 33), (103, 40), (107, 102), (157, 11), (163, 121), (173, 68), (197, 167), (211, 52), (229, 137)],
   [(67, 33), (83, 38), (101, 88), (107, 102), (131, 18), (139, 40), (157, 11), (163, 121), (193, 81), (211, 173), (229, 137), (251, 35), (251, 95)],
   [(59, 31), (83, 38), (137, 69), (139, 40), (157, 11), (193, 81), (211, 52), (227, 41), (251, 95)],
   [(83, 38), (101, 88), (107, 102), (131, 18), (131, 29), (137, 69), (139, 40), (157, 11), (163, 121), (193, 81), (197, 167), (211, 52), (227, 41), (251, 35), (251, 95)],
   [(43, 8), (59, 31), (59, 41), (83, 38), (139, 40), (157, 11), (163, 121), (173, 68), (181, 139), (193, 81), (211, 52), (227, 41), (239, 148)],
   [(59, 31), (103, 40), (107, 102), (131, 18), (131, 29), (157, 11), (163, 121), (173, 68), (193, 81), (197, 167), (227, 41), (229, 137), (239, 148)],
   [(41, 1), (41, 15), (59, 31), (59, 41), (83, 38), (101, 88), (131, 18), (137, 49), (137, 69), (157, 11), (163, 121), (193, 81), (211, 52), (227, 41), (229, 137), (239, 148), (251, 35)],
   [(43, 8), (59, 31), (59, 41), (67, 33), (83, 38), (101, 88), (131, 18), (137, 49), (137, 69), (181, 139), (197, 167), (211, 52), (229, 137), (239, 148), (251, 35), (251, 95)]]

theorem onCurve : ∀ i : Fin 28, yP i * yP i = gI (xP i) := by
  decide +kernel

theorem cert : ∀ i₀ i : Fin 28, psi (Ls.getD i₀ []) (xP i) = if i = i₀ then -1 else 1 := by
  decide +kernel

theorem Ls_sub : ∀ i₀ : Fin 28, ∀ q ∈ Ls.getD i₀ [], q ∈ chars := by
  decide +kernel

theorem chars_arith :
    ∀ q ∈ chars, q.1 ≠ 2 ∧ gI q.2 % (q.1 : ℤ) = 0 ∧ dgI q.2 % (q.1 : ℤ) ≠ 0 := by
  decide +kernel

theorem chars_prime : ∀ q ∈ chars, Nat.Prime q.1 := by
  intro q hq
  simp only [chars, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [(by norm_num : Nat.Prime 41),
    (by norm_num : Nat.Prime 41),
    (by norm_num : Nat.Prime 43),
    (by norm_num : Nat.Prime 59),
    (by norm_num : Nat.Prime 59),
    (by norm_num : Nat.Prime 67),
    (by norm_num : Nat.Prime 83),
    (by norm_num : Nat.Prime 101),
    (by norm_num : Nat.Prime 103),
    (by norm_num : Nat.Prime 107),
    (by norm_num : Nat.Prime 131),
    (by norm_num : Nat.Prime 131),
    (by norm_num : Nat.Prime 137),
    (by norm_num : Nat.Prime 137),
    (by norm_num : Nat.Prime 139),
    (by norm_num : Nat.Prime 157),
    (by norm_num : Nat.Prime 163),
    (by norm_num : Nat.Prime 173),
    (by norm_num : Nat.Prime 181),
    (by norm_num : Nat.Prime 193),
    (by norm_num : Nat.Prime 197),
    (by norm_num : Nat.Prime 211),
    (by norm_num : Nat.Prime 211),
    (by norm_num : Nat.Prime 227),
    (by norm_num : Nat.Prime 229),
    (by norm_num : Nat.Prime 239),
    (by norm_num : Nat.Prime 251),
    (by norm_num : Nat.Prime 251)]

theorem chars_good : ∀ q ∈ chars, Good q.1 q.2 := fun q hq =>
  ⟨chars_prime q hq, (chars_arith q hq).1, Int.dvd_of_emod_eq_zero (chars_arith q hq).2.1,
    fun h => (chars_arith q hq).2.2 (Int.emod_eq_zero_of_dvd h)⟩

theorem Ls_good (i₀ : Fin 28) : ∀ q ∈ Ls.getD i₀ [], Good q.1 q.2 := fun q hq =>
  chars_good q (Ls_sub i₀ q hq)

end Elkies28.Lower
end

-- Elkies28.Lower
section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace Elkies28

open Lower

theorem f_eval_int (x : ℤ) : E.f.eval (x : ℚ) = ((gI x : ℤ) : ℚ) := by
  rw [eval_f (W := E), show E.a₂ = -3 from rfl,
    show E.a₄ = -321084198649208425360531331349416684014883684994863304024 from rfl,
    show E.a₆ = 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472
      from rfl]
  simp only [gI]
  push_cast
  ring

theorem eval_f_ne_zero (x : ℚ) : E.f.eval x ≠ 0 :=
  irreducible_f.not_isRoot_of_natDegree_ne_one (by rw [natDegree_f (W := E)]; norm_num)

theorem equation_pt (i : Fin 28) : E.Equation (xP i : ℚ) (yP i : ℚ) := by
  rw [equation_iff_eval_f_eq_sq (W := E), f_eval_int, ← onCurve i]
  push_cast
  ring

noncomputable def pt (i : Fin 28) : E.Point :=
  .some (xP i : ℚ) (yP i : ℚ) (equation_iff_nonsingular.mp (equation_pt i))

noncomputable def ptUnit (i : Fin 28) : Kˣ :=
  (isUnit_mk_sub_X_of_eval_f_ne_zero (W := E) (eval_f_ne_zero (xP i : ℚ))).unit

theorem coe_ptUnit (i : Fin 28) :
    ((ptUnit i : Kˣ) : K) = AdjoinRoot.of E.f (xP i : ℚ) - θ := by
  simp only [ptUnit, IsUnit.unit_spec, map_sub, AdjoinRoot.mk_C, AdjoinRoot.mk_X]

theorem μ_pt (i : Fin 28) :
    μ (W := E) (Multiplicative.ofAdd (pt i)) = (QuotientGroup.mk (ptUnit i) : E.M) := by
  show E.μX (xP i : ℚ) = _
  exact μX_of_eval_f_ne_zero (W := E) (eval_f_ne_zero _)

theorem eq_of_prod_μ_eq (I J : Finset (Fin 28))
    (h : ∏ i ∈ I, μ (W := E) (Multiplicative.ofAdd (pt i)) =
      ∏ i ∈ J, μ (W := E) (Multiplicative.ofAdd (pt i))) : I = J := by
  have h1 : (∏ i ∈ I, μ (W := E) (Multiplicative.ofAdd (pt i))) *
      (∏ i ∈ J, μ (W := E) (Multiplicative.ofAdd (pt i))) = 1 := by
    rw [h]
    exact WeierstrassCurve.Affine.M.mul_self _
  simp only [μ_pt] at h1
  rw [← QuotientGroup.mk_prod, ← QuotientGroup.mk_prod, ← QuotientGroup.mk_mul,
    Units.modPow.mk_eq_one_iff_isSquare] at h1
  obtain ⟨S, hSdef⟩ : ∃ S : Multiset ℤ, S = I.val.map xP + J.val.map xP := ⟨_, rfl⟩
  have e : Units.coeHom K ((∏ i ∈ I, ptUnit i) * ∏ i ∈ J, ptUnit i) =
      (S.map fun x : ℤ => AdjoinRoot.of E.f (x : ℚ) - θ).prod := by
    rw [map_mul, map_prod, map_prod, hSdef, Multiset.map_add, Multiset.prod_add,
      Multiset.map_map, Multiset.map_map]
    simp only [Units.coeHom_apply, coe_ptUnit] <;> rfl
  have hS : IsSquare ((S.map fun x : ℤ => AdjoinRoot.of E.f (x : ℚ) - θ).prod) := by
    rw [← e]
    exact h1
  have hpsi : ∀ i₀ : Fin 28, (S.map (psi (Ls.getD i₀ []))).prod =
      (if i₀ ∈ I then (-1 : ℤ) else 1) * (if i₀ ∈ J then (-1 : ℤ) else 1) := by
    intro i₀
    have hf : ∀ T : Finset (Fin 28), (T.val.map (psi (Ls.getD i₀ []) ∘ xP)).prod =
        if i₀ ∈ T then (-1 : ℤ) else 1 := by
      intro T
      refine Eq.trans ?_ (Finset.prod_ite_eq' T i₀ (fun _ => (-1 : ℤ)))
      show (T.val.map (psi (Ls.getD i₀ []) ∘ xP)).prod =
        (T.val.map fun x => if x = i₀ then (-1 : ℤ) else 1).prod
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun i _ => cert i₀ i)
    rw [hSdef, Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_map, hf, hf]
  ext i₀
  have key := psi_prod_eq_zero_or_one (Ls.getD i₀ []) (Ls_good i₀) S hS
  rw [hpsi i₀] at key
  by_cases hI : i₀ ∈ I <;> by_cases hJ : i₀ ∈ J
  · exact iff_of_true hI hJ
  · rw [if_pos hI, if_neg hJ] at key
    norm_num at key
  · rw [if_neg hI, if_pos hJ] at key
    norm_num at key
  · exact iff_of_false hI hJ

noncomputable def rangeElt (I : Finset (Fin 28)) : (μ (W := E)).range :=
  ⟨∏ i ∈ I, μ (W := E) (Multiplicative.ofAdd (pt i)),
    prod_mem fun i _ => MonoidHom.mem_range.mpr ⟨_, rfl⟩⟩

theorem rangeElt_injective : Function.Injective rangeElt := fun I J h =>
  eq_of_prod_μ_eq I J (congrArg Subtype.val h)

theorem twentyeight_le_finrank : 28 ≤ Module.finrank ℤ E.Point := by
  have hcard := card_range_μ (W := E)
  have hempty : IsEmpty {x : ℚ // E.f.eval x = 0} := ⟨fun x => eval_f_ne_zero x.1 x.2⟩
  have h0 : Nat.card {x : ℚ // E.f.eval x = 0} = 0 := Nat.card_eq_zero.mpr (Or.inl hempty)
  have hker : Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker = 1 := by
    have h2 := card_ker_nsmul_two (W := E)
    rw [h0] at h2
    exact h2
  rw [hker, mul_one] at hcard
  have hfin : Finite (μ (W := E)).range :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hle := Nat.card_le_card_of_injective rangeElt rangeElt_injective
  have hfs : Nat.card (Finset (Fin 28)) = 2 ^ 28 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]
  rw [hfs, hcard] at hle
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hle

theorem twentyeight_le_finrank_elkies28 : 28 ≤ Module.finrank ℤ elkies28.Point := by
  rw [finrank_elkies28_eq]
  exact twentyeight_le_finrank

end Elkies28
end

-- Elkies28.MainCond
section
open NumberField

namespace Elkies28

theorem finrank_E_eq_of_classGroup
    (hcl : Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 20) :
    Module.finrank ℤ E.Point = 28 :=
  le_antisymm (finrank_point_le_of_classGroup hcl squarefree_cofactor_int) twentyeight_le_finrank

theorem rank_elkies28_of_classGroup
    (hcl : Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 20) :
    Module.finrank ℤ elkies28.Point = 28 :=
  finrank_elkies28_eq.trans (finrank_E_eq_of_classGroup hcl)

end Elkies28
end

-- Elkies28.Field
section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField
open scoped Matrix

namespace Elkies28

noncomputable section

instance instNumberFieldK : NumberField K := inferInstance

theorem finrank_K : Module.finrank ℚ K = 3 := by
  rw [AdjoinRoot.finrank_eq_natDegree E.f_ne_zero, natDegree_f]

theorem aeval_θ_gZ : aeval θ gZ = 0 := by
  have h : eval₂ (AdjoinRoot.of E.f) θ (gZ.map (algebraMap ℤ ℚ)) = 0 := by
    rw [← f_eq_map]
    exact AdjoinRoot.eval₂_root E.f
  rw [eval₂_map] at h
  rw [aeval_def, RingHom.ext_int (algebraMap ℤ K) ((AdjoinRoot.of E.f).comp (algebraMap ℤ ℚ))]
  exact h

theorem θ_rel : θ ^ 3 - 3 * θ ^ 2 - 321084198649208425360531331349416684014883684994863304024 * θ
    + 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 = 0 := by
  have h := aeval_θ_gZ
  simpa only [gZ, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat] using h

theorem θ_cube : θ ^ 3 = 3 * θ ^ 2 + 321084198649208425360531331349416684014883684994863304024 * θ
    - 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 := by
  linear_combination θ_rel

theorem isIntegral_θ : IsIntegral ℤ θ :=
  ⟨gZ, gZ_monic, by rw [← aeval_def]; exact aeval_θ_gZ⟩

def θ' : 𝓞 K := ⟨θ, isIntegral_θ⟩

@[simp] theorem coe_θ' : (θ' : K) = θ := rfl

@[simp] theorem algebraMap_θ' : algebraMap (𝓞 K) K θ' = θ := rfl

theorem minpoly_θ : minpoly ℚ θ = E.f := by
  have h : minpoly ℚ θ = E.f * C E.f.leadingCoeff⁻¹ := AdjoinRoot.minpoly_root E.f_ne_zero
  rw [h, E.monic_f.leadingCoeff, inv_one, map_one, mul_one]

theorem minpoly_int_θ : minpoly ℤ θ = gZ := by
  have h : minpoly ℚ θ = (minpoly ℤ θ).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ isIntegral_θ
  have h2 : gZ.map (algebraMap ℤ ℚ) = (minpoly ℤ θ).map (algebraMap ℤ ℚ) :=
    f_eq_map.symm.trans (minpoly_θ.symm.trans h)
  exact (Polynomial.map_injective _ (algebraMap ℤ ℚ).injective_int h2).symm

theorem minpoly_θ' : minpoly ℤ θ' = gZ :=
  (RingOfIntegers.minpoly_coe θ').symm.trans minpoly_int_θ

theorem norm_algebraMap_add_mul_θ (A B : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ K A + algebraMap ℚ K B * θ) =
      A ^ 3 + 3 * A ^ 2 * B + E.a₄ * A * B ^ 2 - E.a₆ * B ^ 3 := by
  by_cases hB : B = 0
  · subst hB
    rw [map_zero, zero_mul, add_zero, Algebra.norm_algebraMap, finrank_K]
    ring
  · have h1 : AdjoinRoot.mk E.f (C (-A / B) - X) = algebraMap ℚ K (-A / B) - θ := by
      rw [map_sub, AdjoinRoot.mk_X]
      rfl
    have key : algebraMap ℚ K A + algebraMap ℚ K B * θ =
        algebraMap ℚ K (-B) * AdjoinRoot.mk E.f (C (-A / B) - X) := by
      rw [h1, mul_sub, ← map_mul, show (-B) * (-A / B) = A by field_simp, map_neg]
      ring
    have hn : Algebra.norm ℚ (AdjoinRoot.mk E.f (C (-A / B) - X)) = E.f.eval (-A / B) :=
      E.norm_mk_C_sub_X (-A / B)
    rw [key, map_mul, Algebra.norm_algebraMap, finrank_K, hn]
    simp only [f, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    rw [show E.a₂ = -3 from rfl]
    field_simp
    ring

theorem norm_ratCast_add_mul_θ (A B : ℚ) :
    Algebra.norm ℚ ((A : K) + (B : K) * θ) =
      A ^ 3 + 3 * A ^ 2 * B + E.a₄ * A * B ^ 2 - E.a₆ * B ^ 3 := by
  rw [← eq_ratCast (algebraMap ℚ K) A, ← eq_ratCast (algebraMap ℚ K) B]
  exact norm_algebraMap_add_mul_θ A B

theorem norm_intCast_add_mul_θ (A B : ℤ) :
    Algebra.norm ℚ ((A : K) + (B : K) * θ) =
      ((A ^ 3 + 3 * A ^ 2 * B - 321084198649208425360531331349416684014883684994863304024 * A * B ^ 2
        - 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 * B ^ 3 : ℤ) : ℚ) := by
  have h := norm_ratCast_add_mul_θ A B
  rw [Rat.cast_intCast, Rat.cast_intCast] at h
  rw [h, show E.a₄ = -321084198649208425360531331349416684014883684994863304024 from rfl,
    show E.a₆ = 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 from rfl]
  push_cast
  ring

theorem norm_θ' (A B : ℤ) :
    Algebra.norm ℤ ((A : 𝓞 K) + (B : 𝓞 K) * θ') =
      A ^ 3 + 3 * A ^ 2 * B - 321084198649208425360531331349416684014883684994863304024 * A * B ^ 2
        - 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 * B ^ 3 := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, ← norm_intCast_add_mul_θ]
  simp

private lemma cubic_root_real {a b c r₁ r₂ r₃ : ℝ} (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (h1 : r₁ ^ 3 + a * r₁ ^ 2 + b * r₁ + c = 0) (h2 : r₂ ^ 3 + a * r₂ ^ 2 + b * r₂ + c = 0)
    (h3 : r₃ ^ 3 + a * r₃ ^ 2 + b * r₃ + c = 0) {z : ℂ}
    (hz : z ^ 3 + a * z ^ 2 + b * z + c = 0) : z = r₁ ∨ z = r₂ ∨ z = r₃ := by
  have h1' : (r₁ : ℂ) ^ 3 + a * r₁ ^ 2 + b * r₁ + c = 0 := by exact_mod_cast h1
  have h2' : (r₂ : ℂ) ^ 3 + a * r₂ ^ 2 + b * r₂ + c = 0 := by exact_mod_cast h2
  have h3' : (r₃ : ℂ) ^ 3 + a * r₃ ^ 2 + b * r₃ + c = 0 := by exact_mod_cast h3
  have n12 : (r₂ : ℂ) - r₁ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h12.symm)
  have n13 : (r₃ : ℂ) - r₁ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h13.symm)
  have n23 : (r₃ : ℂ) - r₂ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h23.symm)
  by_cases hz1 : z = r₁
  · exact Or.inl hz1
  right
  have e1 : (z - r₁) * (z ^ 2 + z * r₁ + r₁ ^ 2 + a * (z + r₁) + b) = 0 := by
    linear_combination hz - h1'
  have Qz := (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr hz1)
  have e2 : ((r₂ : ℂ) - r₁) * (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2 + a * (r₂ + r₁) + b) = 0 := by
    linear_combination h2' - h1'
  have Q2 := (mul_eq_zero.mp e2).resolve_left n12
  have e3 : ((r₃ : ℂ) - r₁) * (r₃ ^ 2 + r₃ * r₁ + r₁ ^ 2 + a * (r₃ + r₁) + b) = 0 := by
    linear_combination h3' - h1'
  have Q3 := (mul_eq_zero.mp e3).resolve_left n13
  have e4 : ((r₃ : ℂ) - r₂) * (r₃ + r₂ + r₁ + a) = 0 := by
    linear_combination Q3 - Q2
  have S := (mul_eq_zero.mp e4).resolve_left n23
  have e5 : (z - r₂) * (z + r₂ + r₁ + a) = 0 := by
    linear_combination Qz - Q2
  rcases mul_eq_zero.mp e5 with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · right
    linear_combination h - S

private def gR (x : ℝ) : ℝ :=
  x ^ 3 + (-3) * x ^ 2 + (-321084198649208425360531331349416684014883684994863304024) * x
    + 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472

private lemma continuous_gR : Continuous gR := by
  unfold gR
  fun_prop

private lemma exists_real_roots :
    ∃ r₁ r₂ r₃ : ℝ, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧ gR r₁ = 0 ∧ gR r₂ = 0 ∧ gR r₃ = 0 := by
  have ha : gR (-30000000000000000000000000000) < 0 := by unfold gR; norm_num
  have hb : 0 < gR 0 := by unfold gR; norm_num
  have hc : gR 10000000000000000000000000000 < 0 := by unfold gR; norm_num
  have hd : 0 < gR 20000000000000000000000000000 := by unfold gR; norm_num
  obtain ⟨r₁, hr₁, e₁⟩ := intermediate_value_Icc
    (show (-30000000000000000000000000000 : ℝ) ≤ 0 by norm_num) continuous_gR.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (gR (-30000000000000000000000000000)) (gR 0) from ⟨ha.le, hb.le⟩)
  obtain ⟨r₂, hr₂, e₂⟩ := intermediate_value_Icc'
    (show (0 : ℝ) ≤ 10000000000000000000000000000 by norm_num) continuous_gR.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (gR 10000000000000000000000000000) (gR 0) from ⟨hc.le, hb.le⟩)
  obtain ⟨r₃, hr₃, e₃⟩ := intermediate_value_Icc
    (show (10000000000000000000000000000 : ℝ) ≤ 20000000000000000000000000000 by norm_num)
    continuous_gR.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (gR 10000000000000000000000000000) (gR 20000000000000000000000000000)
      from ⟨hc.le, hd.le⟩)
  have k1 : r₁ < 0 := lt_of_le_of_ne hr₁.2 (fun h => by rw [h] at e₁; exact hb.ne' e₁)
  have k2 : 0 < r₂ := lt_of_le_of_ne hr₂.1 (fun h => by rw [← h] at e₂; exact hb.ne' e₂)
  have k3 : r₂ < 10000000000000000000000000000 :=
    lt_of_le_of_ne hr₂.2 (fun h => by rw [h] at e₂; exact hc.ne e₂)
  have k4 : 10000000000000000000000000000 < r₃ :=
    lt_of_le_of_ne hr₃.1 (fun h => by rw [← h] at e₃; exact hc.ne e₃)
  exact ⟨r₁, r₂, r₃, (k1.trans k2).ne, (k1.trans (k2.trans (k3.trans k4))).ne, (k3.trans k4).ne,
    e₁, e₂, e₃⟩

instance instIsTotallyRealK : IsTotallyReal K := by
  obtain ⟨r₁, r₂, r₃, h12, h13, h23, h1, h2, h3⟩ := exists_real_roots
  refine ⟨fun v => ?_⟩
  rw [← InfinitePlace.mk_embedding v, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
  generalize v.embedding = φ
  have hz : (φ θ) ^ 3 + ((-3 : ℝ) : ℂ) * (φ θ) ^ 2
      + ((-321084198649208425360531331349416684014883684994863304024 : ℝ) : ℂ) * φ θ
      + ((2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 : ℝ) : ℂ) = 0 := by
    have h := congrArg φ θ_rel
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at h
    push_cast
    linear_combination h
  have hreal : (starRingEnd ℂ) (φ θ) = φ θ := by
    rcases cubic_root_real h12 h13 h23 h1 h2 h3 hz with h | h | h <;>
      rw [h, Complex.conj_ofReal]
  have hext : (ComplexEmbedding.conjugate φ).toRatAlgHom = φ.toRatAlgHom :=
    AdjoinRoot.algHom_ext (by exact hreal)
  exact RingHom.ext fun x => DFunLike.congr_fun hext x

def discG : ℤ :=
  916934470036767889844159096776454877259154028088522485107820294076097417291031964038238480296259732769745142969143654792799004352159040588166071604599786332094464000000

theorem discG_factorisation : discG = 2 ^ 23 * 3 ^ 6 * 5 ^ 6 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17 ^ 5 * 19 ^ 3
    * 48463 * 20650099 * 315574902691581877528345013999136728634663121
    * 376018840263193489397987439236873583997122096511452343225772113000611087671413 := by
  unfold discG
  norm_num

theorem discr_f_E : E.f.discr = (discG : ℚ) := by
  rw [discr_f, show E.a₂ = -3 from rfl,
    show E.a₄ = -321084198649208425360531331349416684014883684994863304024 from rfl,
    show E.a₆ = 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 from rfl]
  unfold discG
  norm_num

theorem discr_powerBasis :
    Algebra.discr ℚ (AdjoinRoot.powerBasis E.f_ne_zero).basis = (discG : ℚ) := by
  have hder : (derivative E.f).natDegree = E.f.natDegree - 1 := by
    rw [natDegree_f]
    exact E.natDegree_derivative_f (by norm_num)
  exact (AdjoinRoot.discr_powerBasis_eq_discr E.monic_f hder).trans discr_f_E

theorem exists_discr_mul_sq_eq_discG : ∃ k : ℤ, NumberField.discr K * k ^ 2 = discG := by
  obtain ⟨q, hq⟩ := NumberField.exists_eq_discr_mul_sq (AdjoinRoot.powerBasis E.f_ne_zero)
    isIntegral_θ discr_powerBasis
  exact ⟨q, hq.symm⟩

theorem exists_eq_discr_mul_sq_of_isIntegral {F : Type*} [Field F] [NumberField F]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → F) (hv : ∀ i, IsIntegral ℤ (v i))
    (hcard : Fintype.card ι = Module.finrank ℚ F) {d : ℤ}
    (hd : Algebra.discr ℚ v = (d : ℚ)) : ∃ q : ℤ, d = NumberField.discr F * q ^ 2 := by
  have hc : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) = Fintype.card ι := by
    rw [hcard, Module.finrank_eq_card_basis (integralBasis F)]
  let b := (integralBasis F).reindex (Fintype.equivOfCardEq hc)
  have hP (i j : ι) : IsIntegral ℤ (b.toMatrix v i j) := by
    rw [Module.Basis.toMatrix_apply, Module.Basis.repr_reindex_apply,
      ← IsIntegralClosure.algebraMap_mk' (𝓞 F) (v j) (hv j), integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.det hP)
  rw [eq_intCast (algebraMap ℤ ℚ)] at hq
  have key : Algebra.discr ℚ v = (b.toMatrix v).det ^ 2 * Algebra.discr ℚ b := by
    nth_rw 1 [← b.toMatrix_map_vecMul v]
    rw [Algebra.discr_of_matrix_vecMul]
  have hb : Algebra.discr ℚ ⇑b = (NumberField.discr F : ℚ) := by
    rw [Module.Basis.coe_reindex, Algebra.discr_reindex, ← coe_discr]
  refine ⟨q, ?_⟩
  have h : (d : ℚ) = ((NumberField.discr F * q ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [← hd, key, hb, ← hq]
    ring
  exact_mod_cast h

def ω₂ : K := (θ - 1) / 3

def ω₃ : K := (θ ^ 2 - 86179398620255 * θ + 231686890412236) / 576208144512000

theorem isIntegral_ω₂ : IsIntegral ℤ ω₂ := by
  refine ⟨X ^ 3 - 35676022072134269484503481261046298223875964999429256003 * X
    + 81734190921553911625559669772737848345984148653181341176726216553622238508296306498, by monicity!, ?_⟩
  rw [← aeval_def]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
  unfold ω₂
  linear_combination (1 / 27 : K) * θ_rel

theorem isIntegral_ω₃ : IsIntegral ℤ ω₃ := by
  refine ⟨X ^ 3 - 1114472961575854947295269276311470353946082 * X ^ 2
    + 310512495520912546005841277893131876111513812669920995845843572691359596740191106346 * X
    - 25456394134274919537573492454230228076376500486824924312982520162986041456394418592780004607944612123051664380783411984561140,
    by monicity!, ?_⟩
  rw [← aeval_def]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
  unfold ω₃
  linear_combination ((1 / 191310222933967866776914901732425728000000000 : K) * θ ^ 3
    - (43089699310127 / 31885037155661311129485816955404288000000000 : K) * θ ^ 2
    - (107028066216402808453510443775712005925079257959388743493 / 63770074311322622258971633910808576000000000 : K) * θ
    - (11259301810622081342076352188316830819876598221545039024848154770045141833374481937 / 976072565989631973351606641491968000000000 : K)) * θ_rel

def ωv : Fin 3 → K := ![1, ω₂, ω₃]

theorem isIntegral_ωv (i : Fin 3) : IsIntegral ℤ (ωv i) := by
  fin_cases i
  · exact isIntegral_one
  · exact isIntegral_ω₂
  · exact isIntegral_ω₃

def dK0 : ℤ :=
  306857685279835483763547906751169295699723521438004940739313592138718590279183628405386093894635252000652937961768347407095588228329388184

theorem dK0_factorisation : dK0 = 2 ^ 3 * 17 * 19 * 48463 * 20650099
    * 315574902691581877528345013999136728634663121
    * 376018840263193489397987439236873583997122096511452343225772113000611087671413 := by
  unfold dK0
  norm_num

theorem discG_eq_dK0_mul_sq :
    discG = dK0 * (2 ^ 10 * 3 ^ 3 * 5 ^ 3 * 7 ^ 2 * 11 * 13 ^ 2 * 17 ^ 2 * 19) ^ 2 := by
  unfold discG dK0
  norm_num

theorem dK0_pos : 0 < dK0 := by
  unfold dK0
  norm_num

private def Pω : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, -1 / 3, 231686890412236 / 576208144512000;
     0, 1 / 3, -86179398620255 / 576208144512000;
     0, 0, 1 / 576208144512000]

private lemma det_Pω : Pω.det = 1 / 1728624433536000 := by
  unfold Pω
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.empty_val', Matrix.head_cons,
    Matrix.tail_cons, Matrix.head_fin_const]
  norm_num

private lemma discr_pow_θ : Algebra.discr ℚ (fun i : Fin 3 => θ ^ (i : ℕ)) = (discG : ℚ) := by
  have hdim : (AdjoinRoot.powerBasis E.f_ne_zero).dim = 3 := by
    rw [AdjoinRoot.powerBasis_dim, natDegree_f]
  have h : Algebra.discr ℚ ((AdjoinRoot.powerBasis E.f_ne_zero).basis ∘ (finCongr hdim).symm) =
      Algebra.discr ℚ (AdjoinRoot.powerBasis E.f_ne_zero).basis :=
    Algebra.discr_reindex ℚ _ (finCongr hdim)
  rw [discr_powerBasis] at h
  rw [← h]
  congr 1
  funext i
  simp [PowerBasis.coe_basis]

theorem discr_ωv : Algebra.discr ℚ ωv = (dK0 : ℚ) := by
  have hω : ωv = (fun i : Fin 3 => θ ^ (i : ℕ)) ᵥ* Pω.map (algebraMap ℚ K) := by
    funext j
    fin_cases j
    · simp [ωv, Pω, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · simp [ωv, Pω, Matrix.vecMul, dotProduct, Fin.sum_univ_three, ω₂]
      ring
    · simp [ωv, Pω, Matrix.vecMul, dotProduct, Fin.sum_univ_three, ω₃]
      ring
  rw [hω, Algebra.discr_of_matrix_vecMul, discr_pow_θ, det_Pω]
  unfold discG dK0
  norm_num

theorem exists_discr_mul_sq_eq_dK0 : ∃ q : ℤ, NumberField.discr K * q ^ 2 = dK0 := by
  obtain ⟨q, hq⟩ := exists_eq_discr_mul_sq_of_isIntegral ωv isIntegral_ωv
    (by rw [finrank_K, Fintype.card_fin]) discr_ωv
  exact ⟨q, hq.symm⟩

theorem discr_pos : 0 < NumberField.discr K := by
  obtain ⟨q, hq⟩ := exists_discr_mul_sq_eq_dK0
  have h := dK0_pos
  rw [← hq] at h
  by_contra hd
  exact absurd h (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hd) (sq_nonneg q)))

theorem discr_le_dK0 : NumberField.discr K ≤ dK0 := by
  obtain ⟨q, hq⟩ := exists_discr_mul_sq_eq_dK0
  have hq0 : q ≠ 0 := by
    rintro rfl
    have h := dK0_pos
    rw [← hq] at h
    simp at h
  have h1 : 1 ≤ q ^ 2 := by
    have : 0 < q ^ 2 := by positivity
    linarith
  rw [← hq]
  exact le_mul_of_one_le_right discr_pos.le h1

theorem abs_discr_le_dK0 : |NumberField.discr K| ≤ dK0 := by
  rw [abs_of_pos discr_pos]
  exact discr_le_dK0

private lemma dvd_of_mul_sq_eq {p : ℤ} (hp : Prime p) {d m : ℤ} (hm : ¬ p ∣ m) :
    ∀ (n : ℕ) (q : ℤ), d * q ^ 2 = p ^ (2 * n + 1) * m → p ∣ d := by
  intro n
  induction n with
  | zero =>
    intro q h
    by_contra hd
    have h1 : p ∣ d * q ^ 2 := ⟨m, by rw [h]; ring⟩
    obtain ⟨q', rfl⟩ : p ∣ q := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd h1).resolve_left hd)
    apply hm
    refine ⟨d * q' ^ 2, ?_⟩
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination -h
  | succ n ih =>
    intro q h
    by_contra hd
    have h1 : p ∣ d * q ^ 2 := ⟨p ^ (2 * n + 2) * m, by rw [h]; ring⟩
    obtain ⟨q', rfl⟩ : p ∣ q := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd h1).resolve_left hd)
    apply hd
    apply ih q'
    apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
    linear_combination h

theorem two_dvd_discr : (2 : ℤ) ∣ NumberField.discr K := by
  obtain ⟨q, hq⟩ := exists_discr_mul_sq_eq_dK0
  refine dvd_of_mul_sq_eq Int.prime_two
    (m := 38357210659979435470443488343896161962465440179750617592414199017339823784897953550673261736829406500081617245221043425886948528541173523)
    (by norm_num) 1 q ?_
  rw [hq]
  unfold dK0
  norm_num

theorem seventeen_dvd_discr : (17 : ℤ) ∣ NumberField.discr K := by
  obtain ⟨q, hq⟩ := exists_discr_mul_sq_eq_dK0
  refine dvd_of_mul_sq_eq (Int.prime_iff_natAbs_prime.mpr (by norm_num))
    (m := 18050452075284440221385170985362899747042560084588525925841976008159917075246095788552123170272661882391349291868726318064446366372316952)
    (by norm_num) 0 q ?_
  rw [hq]
  unfold dK0
  norm_num

theorem nineteen_dvd_discr : (19 : ℤ) ∣ NumberField.discr K := by
  obtain ⟨q, hq⟩ := exists_discr_mul_sq_eq_dK0
  refine dvd_of_mul_sq_eq (Int.prime_iff_natAbs_prime.mpr (by norm_num))
    (m := 16150404488412393882291995092166805036827553759894996881016504849406241593641243600283478626033434315823838840093070916162925696227862536)
    (by norm_num) 0 q ?_
  rw [hq]
  unfold dK0
  norm_num

theorem p48463_dvd_discr : (48463 : ℤ) ∣ NumberField.discr K := by
  obtain ⟨q, hq⟩ := exists_discr_mul_sq_eq_dK0
  refine dvd_of_mul_sq_eq (Int.prime_iff_natAbs_prime.mpr (by norm_num))
    (m := 6331793023127653751594988068241117877550368764583392293900781877694707101895954200222563479244686709461918122315340515591184784852968)
    (by norm_num) 0 q ?_
  rw [hq]
  unfold dK0
  norm_num

end

end Elkies28
end
