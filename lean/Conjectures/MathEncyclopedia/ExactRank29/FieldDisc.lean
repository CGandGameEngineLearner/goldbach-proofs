import Mathlib
import Conjectures.MathEncyclopedia.ExactRank29.Defs
import Conjectures.MathEncyclopedia.ExactRank28.Ideals
import Conjectures.MathEncyclopedia.ExactRank28.Upper

namespace Conjectures.MathEncyclopedia.ExactRank29

open Polynomial NumberField WeierstrassCurve WeierstrassCurve.Affine
open scoped Matrix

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

def p1 : ℕ := 678146849364709860535420504397393

def p2 : ℕ := 159788990966780131363155786084695062643236502969

def p3 : ℕ := 4402149008473369392540402625019227412319473055901

def rem29 : ℕ := p1 * p2 * p3

theorem prime_241871010697 : Nat.Prime 241871010697 :=
  prime_of_cert 241871010697 5 [(2, 3), (3, 2), (7, 1), (61, 1), (193, 1), (40763, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 7),
        (by norm_num : Nat.Prime 61),
        (by norm_num : Nat.Prime 193),
        (by norm_num : Nat.Prime 40763)])
    (by decide +kernel) (by decide +kernel)

theorem prime_111263 : Nat.Prime 111263 :=
  prime_of_cert 111263 5 [(2, 1), (55631, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 55631)])
    (by decide +kernel) (by decide +kernel)

theorem prime_222527 : Nat.Prime 222527 :=
  prime_of_cert 222527 5 [(2, 1), (111263, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        prime_111263])
    (by decide +kernel) (by decide +kernel)

theorem prime_2219754890833 : Nat.Prime 2219754890833 :=
  prime_of_cert 2219754890833 5 [(2, 4), (3, 1), (71, 1), (2927, 1), (222527, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 71),
        (by norm_num : Nat.Prime 2927),
        prime_222527])
    (by decide +kernel) (by decide +kernel)

theorem prime_42384178085294366283463781524837 : Nat.Prime 42384178085294366283463781524837 :=
  prime_of_cert 42384178085294366283463781524837 2
    [(2, 2), (3, 1), (31, 1), (137, 1), (1549, 1), (241871010697, 1), (2219754890833, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 31),
        (by norm_num : Nat.Prime 137),
        (by norm_num : Nat.Prime 1549),
        prime_241871010697,
        prime_2219754890833])
    (by decide +kernel) (by decide +kernel)

theorem prime_p1 : Nat.Prime p1 :=
  prime_of_cert 678146849364709860535420504397393 3
    [(2, 4), (42384178085294366283463781524837, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        prime_42384178085294366283463781524837])
    (by decide +kernel) (by decide +kernel)

theorem prime_291721 : Nat.Prime 291721 :=
  prime_of_cert 291721 14 [(2, 3), (3, 1), (5, 1), (11, 1), (13, 1), (17, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 11),
        (by norm_num : Nat.Prime 13),
        (by norm_num : Nat.Prime 17)])
    (by decide +kernel) (by decide +kernel)

theorem prime_331222109 : Nat.Prime 331222109 :=
  prime_of_cert 331222109 2 [(2, 2), (7, 1), (29, 1), (41, 1), (9949, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 7),
        (by norm_num : Nat.Prime 29),
        (by norm_num : Nat.Prime 41),
        (by norm_num : Nat.Prime 9949)])
    (by decide +kernel) (by decide +kernel)

theorem prime_2649776873 : Nat.Prime 2649776873 :=
  prime_of_cert 2649776873 3 [(2, 3), (331222109, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        prime_331222109])
    (by decide +kernel) (by decide +kernel)

theorem prime_321617 : Nat.Prime 321617 :=
  prime_of_cert 321617 3 [(2, 4), (20101, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 20101)])
    (by decide +kernel) (by decide +kernel)

theorem prime_2955016997 : Nat.Prime 2955016997 :=
  prime_of_cert 2955016997 2 [(2, 2), (2297, 1), (321617, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 2297),
        prime_321617])
    (by decide +kernel) (by decide +kernel)

theorem prime_184652554012711 : Nat.Prime 184652554012711 :=
  prime_of_cert 184652554012711 3
    [(2, 1), (3, 1), (5, 1), (7, 1), (31, 1), (53, 1), (73, 1), (1889, 1), (3881, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 7),
        (by norm_num : Nat.Prime 31),
        (by norm_num : Nat.Prime 53),
        (by norm_num : Nat.Prime 73),
        (by norm_num : Nat.Prime 1889),
        (by norm_num : Nat.Prime 3881)])
    (by decide +kernel) (by decide +kernel)

theorem prime_p2 : Nat.Prime p2 :=
  prime_of_cert 159788990966780131363155786084695062643236502969 3
    [(2, 3), (23, 1), (1031, 1), (1997, 1), (291721, 1), (2649776873, 1), (2955016997, 1),
      (184652554012711, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 23),
        (by norm_num : Nat.Prime 1031),
        (by norm_num : Nat.Prime 1997),
        prime_291721,
        prime_2649776873,
        prime_2955016997,
        prime_184652554012711])
    (by decide +kernel) (by decide +kernel)

theorem prime_336631 : Nat.Prime 336631 :=
  prime_of_cert 336631 6 [(2, 1), (3, 1), (5, 1), (7, 2), (229, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 7),
        (by norm_num : Nat.Prime 229)])
    (by decide +kernel) (by decide +kernel)

theorem prime_130356988441 : Nat.Prime 130356988441 :=
  prime_of_cert 130356988441 17 [(2, 3), (3, 1), (5, 1), (7, 1), (461, 1), (336631, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 7),
        (by norm_num : Nat.Prime 461),
        prime_336631])
    (by decide +kernel) (by decide +kernel)

theorem prime_19899743 : Nat.Prime 19899743 :=
  prime_of_cert 19899743 5 [(2, 1), (29, 2), (11831, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 29),
        (by norm_num : Nat.Prime 11831)])
    (by decide +kernel) (by decide +kernel)

theorem prime_213949 : Nat.Prime 213949 :=
  prime_of_cert 213949 2 [(2, 2), (3, 3), (7, 1), (283, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 7),
        (by norm_num : Nat.Prime 283)])
    (by decide +kernel) (by decide +kernel)

theorem prime_3872904799 : Nat.Prime 3872904799 :=
  prime_of_cert 3872904799 6 [(2, 1), (3, 1), (7, 1), (431, 1), (213949, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 7),
        (by norm_num : Nat.Prime 431),
        prime_213949])
    (by decide +kernel) (by decide +kernel)

theorem prime_15491619197 : Nat.Prime 15491619197 :=
  prime_of_cert 15491619197 2 [(2, 2), (3872904799, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        prime_3872904799])
    (by decide +kernel) (by decide +kernel)

theorem prime_6782143294831660163 : Nat.Prime 6782143294831660163 :=
  prime_of_cert 6782143294831660163 2 [(2, 1), (11, 1), (19899743, 1), (15491619197, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 11),
        prime_19899743,
        prime_15491619197])
    (by decide +kernel) (by decide +kernel)

theorem prime_979007091416396757701203123 : Nat.Prime 979007091416396757701203123 :=
  prime_of_cert 979007091416396757701203123 5
    [(2, 1), (3, 3), (31, 1), (53, 1), (1627, 1), (6782143294831660163, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 31),
        (by norm_num : Nat.Prime 53),
        (by norm_num : Nat.Prime 1627),
        prime_6782143294831660163])
    (by decide +kernel) (by decide +kernel)

theorem prime_p3 : Nat.Prime p3 :=
  prime_of_cert 4402149008473369392540402625019227412319473055901 2
    [(2, 2), (3, 2), (5, 2), (7, 1), (31, 1), (239, 1), (739, 1), (130356988441, 1),
      (979007091416396757701203123, 1)]
    (by norm_num) (by decide +kernel)
    (by
      intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [(by norm_num : Nat.Prime 2),
        (by norm_num : Nat.Prime 3),
        (by norm_num : Nat.Prime 5),
        (by norm_num : Nat.Prime 7),
        (by norm_num : Nat.Prime 31),
        (by norm_num : Nat.Prime 239),
        (by norm_num : Nat.Prime 739),
        prime_130356988441,
        prime_979007091416396757701203123])
    (by decide +kernel) (by decide +kernel)

theorem prime_233 : Nat.Prime 233 := by norm_num

theorem prime_4139 : Nat.Prime 4139 := by norm_num

theorem squarefree_rem29 : Squarefree rem29 := by
  unfold rem29
  have c1 : Nat.Coprime p1 p2 := by unfold p1 p2; norm_num
  have c2 : Nat.Coprime (p1 * p2) p3 := by unfold p1 p2 p3; norm_num
  have h12 : Squarefree (p1 * p2) :=
    (Nat.squarefree_mul c1).mpr
      ⟨prime_p1.prime.irreducible.squarefree, prime_p2.prime.irreducible.squarefree⟩
  exact (Nat.squarefree_mul c2).mpr ⟨h12, prime_p3.prime.irreducible.squarefree⟩

theorem squarefree_rem29_int : Squarefree (rem29 : ℤ) :=
  Int.squarefree_natCast.mpr squarefree_rem29

theorem squarefree_cofactor29_nat : Squarefree (233 * 4139 * rem29 : ℕ) := by
  have c1 : Nat.Coprime 233 4139 := by norm_num
  have c2 : Nat.Coprime (233 * 4139) rem29 := by unfold rem29 p1 p2 p3; norm_num
  have h12 : Squarefree (233 * 4139 : ℕ) :=
    (Nat.squarefree_mul c1).mpr
      ⟨prime_233.prime.irreducible.squarefree, prime_4139.prime.irreducible.squarefree⟩
  exact (Nat.squarefree_mul c2).mpr ⟨h12, squarefree_rem29⟩

theorem squarefree_cofactor29_int :
    Squarefree (233 * 4139 * (p1 : ℤ) * (p2 : ℤ) * (p3 : ℤ)) := by
  have h := Int.squarefree_natCast.mpr squarefree_cofactor29_nat
  convert h using 1
  unfold rem29
  push_cast
  ring

def oddDK0 : ℕ := 3 * 5 * 11 * 13 * 31 * 233 * 4139 * rem29

theorem squarefree_oddDK0 : Squarefree oddDK0 := by
  have h35 : Squarefree (3 * 5 : ℕ) :=
    (Nat.squarefree_mul (by norm_num)).mpr
      ⟨(by norm_num : Nat.Prime 3).prime.irreducible.squarefree,
       (by norm_num : Nat.Prime 5).prime.irreducible.squarefree⟩
  have h11 : Squarefree (3 * 5 * 11 : ℕ) :=
    (Nat.squarefree_mul (by norm_num)).mpr
      ⟨h35, (by norm_num : Nat.Prime 11).prime.irreducible.squarefree⟩
  have h13 : Squarefree (3 * 5 * 11 * 13 : ℕ) :=
    (Nat.squarefree_mul (by norm_num)).mpr
      ⟨h11, (by norm_num : Nat.Prime 13).prime.irreducible.squarefree⟩
  have h31 : Squarefree (3 * 5 * 11 * 13 * 31 : ℕ) :=
    (Nat.squarefree_mul (by norm_num)).mpr
      ⟨h13, (by norm_num : Nat.Prime 31).prime.irreducible.squarefree⟩
  have h233 : Squarefree (3 * 5 * 11 * 13 * 31 * 233 : ℕ) :=
    (Nat.squarefree_mul (by norm_num)).mpr ⟨h31, prime_233.prime.irreducible.squarefree⟩
  have h4139 : Squarefree (3 * 5 * 11 * 13 * 31 * 233 * 4139 : ℕ) :=
    (Nat.squarefree_mul (by norm_num)).mpr ⟨h233, prime_4139.prime.irreducible.squarefree⟩
  have hc : Nat.Coprime (3 * 5 * 11 * 13 * 31 * 233 * 4139) rem29 := by
    unfold rem29 p1 p2 p3
    norm_num
  exact (Nat.squarefree_mul hc).mpr ⟨h4139, squarefree_rem29⟩

def I29 : ℤ := 247410002836793212416000

def dK0 : ℤ :=
  -244717860092505692690155302603593262554964680730184798848388419088858762657364988867641676927554569006563556682490166649488715374161498696840

theorem discG_factorisation :
    discG = -(2 ^ 27 * 3 ^ 7 * 5 ^ 7 * 7 ^ 4 * 11 ^ 5 * 13 ^ 3 * 17 ^ 4 * 31 ^ 3 * 41 ^ 2 * 43 ^ 2 * 61 ^ 2 * 241 ^ 2) *
      (233 * 4139 * (p1 : ℤ) * (p2 : ℤ) * (p3 : ℤ)) := by
  unfold discG p1 p2 p3
  norm_num

theorem dK0_factorisation :
    dK0 = -(2 ^ 3 * 3 * 5 * 11 * 13 * 31 * 233 * 4139 * (p1 : ℤ) * (p2 : ℤ) * (p3 : ℤ)) := by
  unfold dK0 p1 p2 p3
  norm_num

theorem dK0_eq_neg_eight_mul_oddDK0 : dK0 = -(8 * (oddDK0 : ℤ)) := by
  unfold dK0 oddDK0 rem29 p1 p2 p3
  norm_num

theorem discG_eq_dK0_mul_sq : discG = dK0 * I29 ^ 2 := by
  unfold discG dK0 I29
  norm_num

theorem dK0_neg : dK0 < 0 := by
  unfold dK0
  norm_num

noncomputable section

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

def ω₃ : K :=
  (θ ^ 2 + 11910658081753376510832693928937 * θ
    - 288065954577396503663302956216502203484831998174084207285889128) / 247410002836793212416000

theorem isIntegral_ω₃ : IsIntegral ℤ ω₃ := by
  refine ⟨X ^ 3
    + 46249450123787940127745060456615574892791660637303681396114248276946217546742 * X
    - 824808517694745881660523069148213571386747831948888409745717875895019319166301111135351968174996493690469903893288,
    by monicity!, ?_⟩
  rw [← aeval_def]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
  unfold ω₃
  linear_combination ((1 / 15144389221955880148427018822540528207963095906374012471607296000000000 : K) * θ ^ 3
    + (3573197424526012953249808178681 / 1514438922195588014842701882254052820796309590637401247160729600000000 : K) * θ ^ 2
    - (197200122569202656046716543072758683469871901373266055933519 / 458920885513814549952333903713349339635245330496182196109312000000000 : K) * θ
    - (114676102794516574099838211563323867526205534051781469454062495027210621177369529545888891 / 248333812507475405818362502009388170798292927757674348544000000000 : K)) * θ_rel

def ωv : Fin 3 → K := ![1, θ, ω₃]

theorem isIntegral_ωv (i : Fin 3) : IsIntegral ℤ (ωv i) := by
  fin_cases i
  · exact isIntegral_one
  · exact isIntegral_θ
  · exact isIntegral_ω₃

private def Pω : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, -288065954577396503663302956216502203484831998174084207285889128 / 247410002836793212416000;
     0, 1, 11910658081753376510832693928937 / 247410002836793212416000;
     0, 0, 1 / 247410002836793212416000]

private lemma det_Pω : Pω.det = 1 / 247410002836793212416000 := by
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
    · simp [ωv, Pω, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · simp [ωv, Pω, Matrix.vecMul, dotProduct, Fin.sum_univ_three, ω₃]
      ring
  rw [hω, Algebra.discr_of_matrix_vecMul, discr_pow_θ, det_Pω]
  unfold discG dK0
  norm_num

theorem exists_discr_mul_sq_eq_dK0 : ∃ q : ℤ, NumberField.discr K * q ^ 2 = dK0 := by
  obtain ⟨q, hq⟩ := exists_eq_discr_mul_sq_of_isIntegral ωv isIntegral_ωv
    (by rw [finrank_K, Fintype.card_fin]) discr_ωv
  exact ⟨q, hq.symm⟩

theorem discr_neg : NumberField.discr K < 0 := by
  obtain ⟨q, hq⟩ := exists_discr_mul_sq_eq_dK0
  have h := dK0_neg
  rw [← hq] at h
  by_contra hd
  exact absurd h (not_lt.mpr (mul_nonneg (not_lt.mp hd) (sq_nonneg q)))

theorem abs_discr_le_abs_dK0 : |NumberField.discr K| ≤ |dK0| := by
  obtain ⟨q, hq⟩ := exists_discr_mul_sq_eq_dK0
  have hq0 : q ≠ 0 := by
    rintro rfl
    have h := dK0_neg
    rw [← hq] at h
    simp at h
  have h1 : 1 ≤ q ^ 2 := by
    have : 0 < q ^ 2 := by positivity
    linarith
  rw [abs_of_neg discr_neg, abs_of_neg dK0_neg, ← hq]
  nlinarith [discr_neg]

theorem abs_discr_real_le_abs_dK0_real : |(NumberField.discr K : ℝ)| ≤ |(dK0 : ℝ)| := by
  exact_mod_cast abs_discr_le_abs_dK0

theorem oddDK0_dvd_discr_natAbs : oddDK0 ∣ (NumberField.discr K).natAbs := by
  obtain ⟨q, hq⟩ := exists_discr_mul_sq_eq_dK0
  rw [dK0_eq_neg_eight_mul_oddDK0] at hq
  have hnat : (NumberField.discr K).natAbs * q.natAbs ^ 2 = 8 * oddDK0 := by
    have h := congrArg Int.natAbs hq
    simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg] using h
  have hcop8 : Nat.Coprime oddDK0 8 := by
    unfold oddDK0 rem29 p1 p2 p3
    norm_num
  have hcopq : Nat.Coprime oddDK0 q.natAbs := by
    by_contra hnc
    set g := Nat.gcd oddDK0 q.natAbs
    have hg1 : g ≠ 1 := hnc
    have hrp : g.minFac.Prime := Nat.minFac_prime hg1
    have hro : g.minFac ∣ oddDK0 := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _)
    have hrq : g.minFac ∣ q.natAbs := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right _ _)
    have hr2 : g.minFac ^ 2 ∣ 8 * oddDK0 := by
      rw [← hnat]
      exact (pow_dvd_pow_of_dvd hrq 2).trans (dvd_mul_left _ _)
    have hrcop : Nat.Coprime (g.minFac ^ 2) 8 :=
      (hcop8.coprime_dvd_left hro).pow_left 2
    have hdvd : g.minFac * g.minFac ∣ oddDK0 := by
      rw [← pow_two]
      exact hrcop.dvd_of_dvd_mul_left hr2
    exact hrp.not_isUnit (squarefree_oddDK0 g.minFac hdvd)
  have hdvd : oddDK0 ∣ (NumberField.discr K).natAbs * q.natAbs ^ 2 := by
    rw [hnat]
    exact dvd_mul_left oddDK0 8
  exact (hcopq.pow_right 2).dvd_of_dvd_mul_right hdvd

theorem oddDK0_le_abs_discr : (oddDK0 : ℤ) ≤ |NumberField.discr K| := by
  have hpos : 0 < (NumberField.discr K).natAbs := Int.natAbs_pos.mpr discr_neg.ne
  have hle : oddDK0 ≤ (NumberField.discr K).natAbs :=
    Nat.le_of_dvd hpos oddDK0_dvd_discr_natAbs
  rw [← Int.natCast_natAbs]
  exact_mod_cast hle

private lemma exp_nat_lt_of_nat_lt {D p q n : ℕ} (hq : 0 < q) (hn : n ≠ 0)
    (ha : Real.exp 1 < (p : ℝ) / q) (h : p ^ n < D * q ^ n) : Real.exp (n : ℝ) < (D : ℝ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : Real.exp (n : ℝ) < ((p : ℝ) / q) ^ n := by
    rw [← Real.exp_one_pow]
    exact pow_lt_pow_left₀ ha (Real.exp_pos 1).le hn
  have h2 : ((p : ℝ) / q) ^ n < (D : ℝ) := by
    rw [div_pow, div_lt_iff₀ (pow_pos hq' n)]
    exact_mod_cast h
  exact h1.trans h2

private lemma oddDK0_gt_pow :
    28 ^ 300 < 30589732511563211586269412825449157819370585091273099856048552386107345332170623608455209615944321125820444585311270831186089421770187337105 * 10 ^ 300 := by
  decide +kernel

theorem three_hundred_le_log_abs_discr :
    (300 : ℝ) ≤ Real.log |(NumberField.discr K : ℝ)| := by
  have hpos : (0 : ℝ) < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast discr_neg.ne)
  rw [Real.le_log_iff_exp_le hpos]
  have hodd : (oddDK0 : ℝ) =
      ((30589732511563211586269412825449157819370585091273099856048552386107345332170623608455209615944321125820444585311270831186089421770187337105 : ℕ) : ℝ) := by
    unfold oddDK0 rem29 p1 p2 p3
    norm_num
  have h1 : Real.exp 1 < ((28 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp ((300 : ℕ) : ℝ) < (oddDK0 : ℝ) := by
    rw [hodd]
    exact exp_nat_lt_of_nat_lt (n := 300) (by norm_num) (by norm_num) h1 oddDK0_gt_pow
  have h3 : Real.exp (300 : ℝ) < (oddDK0 : ℝ) := by
    simpa only [Nat.cast_ofNat] using h2
  have h4 : (oddDK0 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    exact_mod_cast oddDK0_le_abs_discr
  linarith

private lemma lt_exp_of_nat_lt {D p q s t n : ℕ} {x : ℝ} (hq : 0 < q) (ht : 0 < t)
    (ha : (p : ℝ) / q ≤ Real.exp 1) (hS : (s : ℝ) / t ≤ Real.exp x)
    (h : D * (q ^ n * t) < p ^ n * s) : (D : ℝ) < Real.exp (n + x) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have h' : (D : ℝ) * ((q : ℝ) ^ n * t) < (p : ℝ) ^ n * s := by exact_mod_cast h
  have h3 : (D : ℝ) < ((p : ℝ) / q) ^ n * ((s : ℝ) / t) := by
    rw [div_pow, div_mul_div_comm, lt_div_iff₀ (by positivity)]
    exact h'
  have h1 : ((p : ℝ) / q) ^ n ≤ Real.exp n := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by positivity) ha n
  calc (D : ℝ) < ((p : ℝ) / q) ^ n * ((s : ℝ) / t) := h3
    _ ≤ Real.exp n * Real.exp x := mul_le_mul h1 hS (by positivity) (Real.exp_pos _).le
    _ = Real.exp (n + x) := (Real.exp_add _ _).symm

private lemma abs_dK0_key :
    244717860092505692690155302603593262554964680730184798848388419088858762657364988867641676927554569006563556682490166649488715374161498696840
      * (10000000000 ^ 323 * 40320000000000000000000000000)
    < 27182818283 ^ 323 * 52135579510379392280119444801 := by
  decide +kernel

theorem abs_dK0_lt_exp : |(dK0 : ℝ)| < Real.exp (323257 / 1000) := by
  have hS : ∑ i ∈ Finset.range 9, (257 / 1000 : ℝ) ^ i / (i.factorial : ℝ) =
      ((52135579510379392280119444801 : ℕ) : ℝ) /
        ((40320000000000000000000000000 : ℕ) : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have h2 : ((52135579510379392280119444801 : ℕ) : ℝ) /
      ((40320000000000000000000000000 : ℕ) : ℝ)
      ≤ Real.exp (257 / 1000) := by
    rw [← hS]
    exact Real.sum_le_exp_of_nonneg (by norm_num) 9
  have ha : ((27182818283 : ℕ) : ℝ) / ((10000000000 : ℕ) : ℝ) ≤ Real.exp 1 :=
    le_of_lt (lt_of_le_of_lt (by norm_num) Real.exp_one_gt_d9)
  have h4 := lt_exp_of_nat_lt (n := 323) (by norm_num) (by norm_num) ha h2 abs_dK0_key
  have he : ((323 : ℕ) : ℝ) + 257 / 1000 = 323257 / 1000 := by norm_num
  rw [he] at h4
  have hd : |(dK0 : ℝ)| =
      ((244717860092505692690155302603593262554964680730184798848388419088858762657364988867641676927554569006563556682490166649488715374161498696840 : ℕ) : ℝ) := by
    unfold dK0
    norm_num
  rw [hd]
  exact h4

theorem bach_bound_dK0_lt : (51 : ℝ) / 10 * (Real.log |(dK0 : ℝ)|) ^ 2 < 533000 := by
  have hpos : (0 : ℝ) < |(dK0 : ℝ)| := abs_pos.mpr (by exact_mod_cast dK0_neg.ne)
  have hl : Real.log |(dK0 : ℝ)| < 323257 / 1000 :=
    (Real.log_lt_iff_lt_exp hpos).mpr abs_dK0_lt_exp
  have h1 : (1 : ℝ) ≤ |(dK0 : ℝ)| := by
    unfold dK0
    norm_num
  have hl0 : 0 ≤ Real.log |(dK0 : ℝ)| := Real.log_nonneg h1
  have hsq : (Real.log |(dK0 : ℝ)|) ^ 2 < (323257 / 1000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hl hl0 two_ne_zero
  have : (51 : ℝ) / 10 * (323257 / 1000 : ℝ) ^ 2 < 533000 := by norm_num
  linarith

theorem bach_bound_discr_lt :
    (51 : ℝ) / 10 * (Real.log |(NumberField.discr K : ℝ)|) ^ 2 < 533000 := by
  have h1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    rw [abs_of_neg (by exact_mod_cast discr_neg)]
    have hneg : NumberField.discr K ≤ -1 := Int.le_sub_one_of_lt discr_neg
    have hneg' : (NumberField.discr K : ℝ) ≤ -1 := by exact_mod_cast hneg
    linarith
  have h2 : |(NumberField.discr K : ℝ)| ≤ |(dK0 : ℝ)| := abs_discr_real_le_abs_dK0_real
  have hl0 : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := Real.log_nonneg h1
  have hl : Real.log |(NumberField.discr K : ℝ)| ≤ Real.log |(dK0 : ℝ)| :=
    Real.log_le_log (by linarith) h2
  have hsq : (Real.log |(NumberField.discr K : ℝ)|) ^ 2 ≤ (Real.log |(dK0 : ℝ)|) ^ 2 :=
    pow_le_pow_left₀ hl0 hl 2
  have := bach_bound_dK0_lt
  linarith

end

end Conjectures.MathEncyclopedia.ExactRank29
