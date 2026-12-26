import Mathlib
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W1PlaceAndPnt

/-!
Wave 2 (part 1/4) of verbatim `OAI` signature port `ClosureShaInitialV2`
(carrier prime 619):
- `NSA.ScaleExt` (`coefficient_surj`, `res`, `res_approx`, `EmbedStd (G.R)`)
- `NSA.HFinset` and `NSA.Scale.Light`
- `HPrime`, `Square.Roof`, `Square.Roof.Speed`, `Square.Roof.fast`

Defeq-anchored directly onto `W1` (`ShaAvArenaV2.NSA`, `ClosureShaAvImpossibleV1`).
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/NSA/{Coefficient,Residue,StdPart,HMeasure,RSum}.lean
- OAI/NumberTheory/RankCircuits/Square/{HPrime,Roof,WC/Clip}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2

open Filter Polynomial IntermediateField
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
private abbrev Scale := W1.Scale
private abbrev Grow := @W1.Grow
private abbrev Much := @W1.Much

/-! ## 1. `Scale.res`, `coefficient_surj`, and `EmbedStd (G.R)` -/

namespace ScaleExt

open scoped Classical

variable {G : Scale} {x y : Hy ℝ}

/-- Standard ring embedding `ℝ →+* Hy ℝ`. -/
def stdHom : ℝ →+* Hy ℝ where
  toFun := Conjectures.Bsd.ShaAvArenaV2.NSA.std
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := (hyMap₂_std (· + ·) a b).symm
  map_mul' a b := (hyMap₂_std (· * ·) a b).symm

theorem std_mem (G : Scale) (x : ℝ) :
    Conjectures.Bsd.ShaAvArenaV2.NSA.std x ∈ G.coefficient :=
  G.coefficientChoice.property.1 ⟨x, rfl⟩

theorem mod_mem (h : x ∈ G.coefficient) : G.Mod x :=
  G.coefficientChoice.property.2.1 x h

theorem two_le_v (G : Scale) : (2 : Hy ℝ) ≤ G.v := by
  unfold W1.Scale.v
  split
  · exact le_rfl
  · exact le_max_left _ _

theorem v_pos (G : Scale) : (0 : Hy ℝ) < G.v :=
  lt_of_lt_of_le (by norm_num) (two_le_v G)

theorem mod_iff {x : Hy ℝ} : G.Mod x ↔ ∃ n : ℕ, |x| ≤ G.v ^ n := by
  unfold W1.Scale.Mod W1.Grow Conjectures.Bsd.ShaAvArenaV2.Growth.Grow
  rw [abs_of_pos (v_pos G), max_eq_right (two_le_v G), abs_one]
  simp

theorem tiny_iff {x : Hy ℝ} : G.Tiny x ↔ ∀ n : ℕ, |x| < (G.v ^ n)⁻¹ := by
  have hp : (0 : Hy ℝ) < G.v := v_pos G
  unfold W1.Scale.Tiny W1.Much Conjectures.Bsd.ShaAvArenaV2.Growth.Much
    Conjectures.Bsd.ShaAvArenaV2.Growth.Grow
  rw [abs_of_pos hp, max_eq_right (two_le_v G), abs_one]
  constructor
  · intro h n
    have hn : ¬ (1 : Hy ℝ) ≤ G.v ^ n * |x| := fun hle => h ⟨n, hle⟩
    rw [not_le] at hn
    exact lt_of_lt_of_eq (lt_div_iff₀ (pow_pos hp n) |>.mpr (by rwa [mul_comm])) (one_div _)
  · intro h ⟨n, hn⟩
    have hlt := h n
    have : G.v ^ n * |x| < 1 := by
      have := mul_lt_mul_of_pos_left hlt (pow_pos hp n)
      rwa [mul_inv_cancel₀ (pow_pos hp n).ne'] at this
    exact this.not_ge hn

theorem mod_zero (G : Scale) : G.Mod 0 :=
  mod_iff.mpr ⟨0, by simp⟩

theorem mod_one (G : Scale) : G.Mod 1 :=
  mod_iff.mpr ⟨0, by simp⟩

theorem mod_neg (hx : G.Mod x) : G.Mod (-x) := by
  obtain ⟨n, hn⟩ := mod_iff.mp hx
  exact mod_iff.mpr ⟨n, by simpa using hn⟩

theorem mod_abs (hx : G.Mod x) : G.Mod |x| := by
  obtain ⟨n, hn⟩ := mod_iff.mp hx
  exact mod_iff.mpr ⟨n, by simpa using hn⟩

theorem mod_mul (hx : G.Mod x) (hy : G.Mod y) : G.Mod (x * y) := by
  obtain ⟨n, hn⟩ := mod_iff.mp hx
  obtain ⟨m, hm⟩ := mod_iff.mp hy
  refine mod_iff.mpr ⟨n + m, ?_⟩
  rw [abs_mul, pow_add]
  exact mul_le_mul hn hm (abs_nonneg _) (pow_nonneg (v_pos G).le _)

theorem mod_add (hx : G.Mod x) (hy : G.Mod y) : G.Mod (x + y) := by
  obtain ⟨n, hn⟩ := mod_iff.mp hx
  obtain ⟨m, hm⟩ := mod_iff.mp hy
  refine mod_iff.mpr ⟨max n m + 1, ?_⟩
  have hv1 : (1 : Hy ℝ) ≤ G.v := le_trans (by norm_num) (two_le_v G)
  have h1 : |x| ≤ G.v ^ max n m := hn.trans (pow_le_pow_right₀ hv1 (le_max_left _ _))
  have h2 : |y| ≤ G.v ^ max n m := hm.trans (pow_le_pow_right₀ hv1 (le_max_right _ _))
  calc |x + y| ≤ |x| + |y| := abs_add_le x y
    _ ≤ G.v ^ max n m + G.v ^ max n m := add_le_add h1 h2
    _ = 2 * G.v ^ max n m := by ring
    _ ≤ G.v * G.v ^ max n m := mul_le_mul_of_nonneg_right (two_le_v G) (pow_nonneg (v_pos G).le _)
    _ = G.v ^ (max n m + 1) := by rw [pow_succ']

theorem mod_sub (hx : G.Mod x) (hy : G.Mod y) : G.Mod (x - y) :=
  sub_eq_add_neg x y ▸ mod_add hx (mod_neg hy)

theorem mod_two (G : Scale) : G.Mod 2 := by
  rw [show (2 : Hy ℝ) = 1 + 1 by norm_num]
  exact mod_add (mod_one G) (mod_one G)

theorem tiny_neg (hx : G.Tiny x) : G.Tiny (-x) :=
  tiny_iff.mpr fun n => by rw [abs_neg]; exact tiny_iff.mp hx n

theorem tiny_abs (hx : G.Tiny x) : G.Tiny |x| :=
  tiny_iff.mpr fun n => by rw [abs_abs]; exact tiny_iff.mp hx n

theorem tiny_mul_mod (hx : G.Tiny x) (hy : G.Mod y) : G.Tiny (x * y) := by
  obtain ⟨m, hm⟩ := mod_iff.mp hy
  refine tiny_iff.mpr fun n => ?_
  have h1 := tiny_iff.mp hx (n + m)
  rw [abs_mul]
  have hp : (0 : Hy ℝ) < G.v ^ m := pow_pos (v_pos G) m
  calc |x| * |y| ≤ |x| * G.v ^ m := mul_le_mul_of_nonneg_left hm (abs_nonneg _)
    _ < (G.v ^ (n + m))⁻¹ * G.v ^ m := mul_lt_mul_of_pos_right h1 hp
    _ = (G.v ^ n)⁻¹ := by
      rw [pow_add, mul_inv_rev]
      calc (G.v ^ m)⁻¹ * (G.v ^ n)⁻¹ * G.v ^ m
          = (G.v ^ n)⁻¹ * ((G.v ^ m)⁻¹ * G.v ^ m) := by ring
        _ = (G.v ^ n)⁻¹ := by rw [inv_mul_cancel₀ hp.ne', mul_one]

theorem mod_of_tiny (hx : G.Tiny x) : G.Mod x :=
  mod_iff.mpr ⟨0, by simpa using (tiny_iff.mp hx 0).le⟩

theorem tiny_of_abs_le {x y : Hy ℝ} (hy : G.Tiny y) (h : |x| ≤ |y|) : G.Tiny x :=
  tiny_iff.mpr fun n => lt_of_le_of_lt h (tiny_iff.mp hy n)

theorem tiny_add (hx : G.Tiny x) (hy : G.Tiny y) : G.Tiny (x + y) := by
  refine tiny_iff.mpr fun n => ?_
  have hv2 : (2 : Hy ℝ) ≤ G.v := two_le_v G
  have h1 := tiny_iff.mp hx (n + 1)
  have h2 := tiny_iff.mp hy (n + 1)
  have hstep : (G.v ^ (n + 1))⁻¹ + (G.v ^ (n + 1))⁻¹ ≤ (G.v ^ n)⁻¹ := by
    rw [pow_succ', mul_inv_rev]
    have hpos : (0 : Hy ℝ) < (G.v ^ n)⁻¹ := inv_pos.mpr (pow_pos (v_pos G) n)
    have hinv : G.v⁻¹ ≤ (2 : Hy ℝ)⁻¹ := inv_anti₀ (by norm_num) hv2
    calc (G.v ^ n)⁻¹ * G.v⁻¹ + (G.v ^ n)⁻¹ * G.v⁻¹
        = (G.v ^ n)⁻¹ * (2 * G.v⁻¹) := by ring
      _ ≤ (G.v ^ n)⁻¹ * (2 * (2 : Hy ℝ)⁻¹) := mul_le_mul_of_nonneg_left (by linarith) hpos.le
      _ = (G.v ^ n)⁻¹ := by norm_num
  calc |x + y| ≤ |x| + |y| := abs_add_le x y
    _ < (G.v ^ (n + 1))⁻¹ + (G.v ^ (n + 1))⁻¹ := add_lt_add h1 h2
    _ ≤ (G.v ^ n)⁻¹ := hstep

theorem nontiny_mem (h : x ∈ G.coefficient) (hx : x ≠ 0) : ¬ G.Tiny x := by
  intro ht
  have h1 : G.Tiny (x * x⁻¹) := tiny_mul_mod ht (mod_mem (G.coefficient.inv_mem h))
  rw [mul_inv_cancel₀ hx] at h1
  have := tiny_iff.mp h1 0
  simp at this

theorem mod_inv_of_nontiny (hx : ¬ G.Tiny x) : G.Mod x⁻¹ := by
  by_cases hz : x = 0
  · subst hz; rw [inv_zero]; exact mod_zero G
  have hpos : 0 < |x| := abs_pos.mpr hz
  have ⟨n, hn⟩ : ∃ n : ℕ, (G.v ^ n)⁻¹ ≤ |x| := by
    by_contra h
    push Not at h
    exact hx (tiny_iff.mpr h)
  refine mod_iff.mpr ⟨n, ?_⟩
  rw [abs_inv]
  exact (inv_le_iff_one_le_mul₀ hpos).mpr (by
    have := mul_le_mul_of_nonneg_right hn (pow_nonneg (v_pos G).le n)
    rwa [inv_mul_cancel₀ (pow_pos (v_pos G) n).ne', mul_comm] at this)

theorem eqMod_refl (x : Hy ℝ) : G.EqMod x x := by
  change G.Tiny (x - x)
  rw [sub_self]
  exact tiny_iff.mpr fun n => by rw [abs_zero]; exact inv_pos.mpr (pow_pos (v_pos G) n)

theorem eqMod_trans {a b c : Hy ℝ} (h1 : G.EqMod a b) (h2 : G.EqMod b c) : G.EqMod a c := by
  change G.Tiny (a - c)
  rw [show a - c = (a - b) + (b - c) by ring]
  exact tiny_add h1 h2

private theorem mod_eval (hx : G.Mod x) (p : Polynomial G.coefficient) :
    G.Mod (aeval x p) := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact mod_mem a.property
  | add p q h g => rw [map_add]; exact mod_add h g
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact mod_mul h hx

private theorem denominator (hx : G.Mod x) (hn : x ∉ G.coefficient) :
    ∃ p : Polynomial G.coefficient, aeval x p ≠ 0 ∧ G.Tiny (aeval x p) := by
  let L := IntermediateField.adjoin G.coefficient {x}
  have hnot : ¬ G.IsModField L.toSubfield := by
    intro h
    have hl : G.coefficient ≤ L.toSubfield := fun z hz => L.algebraMap_mem ⟨z, hz⟩
    have hl' := G.coefficientChoice.property.2.2 h hl
    exact hn (hl' (mem_adjoin_simple_self G.coefficient x))
  unfold W1.Scale.IsModField at hnot
  push Not at hnot
  obtain ⟨z, hz, h⟩ := hnot
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff G.coefficient _).mp hz
  have hr := mod_eval hx r
  have hne : aeval x s ≠ 0 := fun hs => h (by rw [hs, div_zero]; exact mod_zero G)
  have ht : G.Tiny (aeval x s) := by
    by_contra hnt
    exact h (by rw [div_eq_mul_inv]; exact mod_mul hr (mod_inv_of_nontiny hnt))
  exact ⟨s, hne, ht⟩

private theorem shift (hx : G.Mod x) {d : Hy ℝ} (hd : G.Mod d)
    (p : Polynomial G.coefficient) :
    ∃ m, G.Mod m ∧ aeval (x + d) p =
      aeval x p + d * (aeval x (derivative p) + d * m) := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨0, mod_zero G, by simp⟩
  | add p q h g =>
    obtain ⟨m, hm, e⟩ := h
    obtain ⟨n, hn, f⟩ := g
    exact ⟨m + n, mod_add hm hn, by simp only [map_add, e, f]; ring⟩
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc]
    generalize C a * X ^ n = p at *
    obtain ⟨m, hm, e⟩ := h
    refine ⟨aeval x (derivative p) + (x + d) * m,
      mod_add (mod_eval hx _) (mod_mul (mod_add hx hd) hm), ?_⟩
    rw [derivative_mul, derivative_X, mul_one]
    simp only [map_add, map_mul, aeval_X, e]
    ring

private theorem lift_poly (p : Polynomial G.coefficient) :
    ∃ fp : Hy (Polynomial ℝ), ∀ y : Hy ℝ,
      aeval y p = hyMap₂ (fun (q : Polynomial ℝ) (r : ℝ) => q.eval r) fp y := by
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨hyMap Polynomial.C (a : Hy ℝ), fun y => ?_⟩
    obtain ⟨j, a0, y0, ha, hy⟩ := hy_pair_germ (a : Hy ℝ) y
    rw [aeval_C]
    change (a : Hy ℝ) = _
    rw [← ha, ← hy, hyMap_germ, hyMap₂_germ]
    exact germ_eq.mpr (Eventually.of_forall fun _ => Polynomial.eval_C.symm)
  | add p q ih1 ih2 =>
    obtain ⟨fp, hp⟩ := ih1
    obtain ⟨fq, hq⟩ := ih2
    refine ⟨hyMap₂ (· + ·) fp fq, fun y => ?_⟩
    rw [map_add, hp y, hq y]
    obtain ⟨j, a0, b0, y0, ha, hb, hy⟩ := hy_triple_germ fp fq y
    rw [← ha, ← hb, ← hy]
    change hyMap₂ (· + ·)
        (hyMap₂ (fun (q : Polynomial ℝ) (r : ℝ) => q.eval r) (germ j a0) (germ j y0))
        (hyMap₂ (fun (q : Polynomial ℝ) (r : ℝ) => q.eval r) (germ j b0) (germ j y0)) =
      hyMap₂ (fun (q : Polynomial ℝ) (r : ℝ) => q.eval r)
        (hyMap₂ (· + ·) (germ j a0) (germ j b0)) (germ j y0)
    simp only [hyMap₂_germ, germ_eq]
    exact Eventually.of_forall fun _ => Polynomial.eval_add.symm
  | monomial n a ih =>
    obtain ⟨fp, hp⟩ := ih
    refine ⟨hyMap₂ (· * ·) fp (Conjectures.Bsd.ShaAvArenaV2.NSA.std Polynomial.X), fun y => ?_⟩
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, hp y]
    obtain ⟨j, a0, y0, ha, hy⟩ := hy_pair_germ fp y
    rw [← ha, ← hy, ← germ_const j (Polynomial.X : Polynomial ℝ)]
    change hyMap₂ (· * ·)
        (hyMap₂ (fun (q : Polynomial ℝ) (r : ℝ) => q.eval r) (germ j a0) (germ j y0)) (germ j y0) =
      hyMap₂ (fun (q : Polynomial ℝ) (r : ℝ) => q.eval r)
        (hyMap₂ (· * ·) (germ j a0) (germ j fun _ => Polynomial.X)) (germ j y0)
    simp only [hyMap₂_germ, germ_eq]
    exact Eventually.of_forall fun _ => by simp [Polynomial.eval_mul]

private theorem iv (p : Polynomial G.coefficient) {a b : Hy ℝ}
    (h : min (aeval a p) (aeval b p) ≤ 0 ∧ 0 ≤ max (aeval a p) (aeval b p)) :
    ∃ z, (min a b ≤ z ∧ z ≤ max a b) ∧ aeval z p = 0 := by
  obtain ⟨fp, hp⟩ := lift_poly p
  rw [hp a, hp b] at h
  obtain ⟨j, fp0, a0, b0, hfp, ha, hb⟩ := hy_triple_germ fp a b
  rw [← hfp, ← ha, ← hb] at h
  let ev : Polynomial ℝ → ℝ → ℝ := fun q r => q.eval r
  have h1 : ∀ᶠ s in base j, min (ev (fp0 s) (a0 s)) (ev (fp0 s) (b0 s)) ≤ 0 := by
    have := h.1
    change hyPred₂ (· ≤ ·)
      (hyMap₂ min (hyMap₂ ev (germ j fp0) (germ j a0))
        (hyMap₂ ev (germ j fp0) (germ j b0)))
      (Conjectures.Bsd.ShaAvArenaV2.NSA.std 0) at this
    rw [← germ_const j (0 : ℝ)] at this
    simp only [hyMap₂_germ] at this
    exact (hyPred₂_iff (· ≤ ·)).mp this
  have h2 : ∀ᶠ s in base j, 0 ≤ max (ev (fp0 s) (a0 s)) (ev (fp0 s) (b0 s)) := by
    have := h.2
    change hyPred₂ (· ≤ ·)
      (Conjectures.Bsd.ShaAvArenaV2.NSA.std 0)
      (hyMap₂ max (hyMap₂ ev (germ j fp0) (germ j a0))
        (hyMap₂ ev (germ j fp0) (germ j b0))) at this
    rw [← germ_const j (0 : ℝ)] at this
    simp only [hyMap₂_germ] at this
    exact (hyPred₂_iff (· ≤ ·)).mp this
  have hmem : ∀ᶠ s in base j, ∃ z : ℝ,
      (min (a0 s) (b0 s) ≤ z ∧ z ≤ max (a0 s) (b0 s)) ∧ ev (fp0 s) z = 0 :=
    (h1.and h2).mono fun s ⟨hs1, hs2⟩ => by
      have hz := intermediate_value_uIcc (fp0 s).continuous.continuousOn ⟨hs1, hs2⟩
      obtain ⟨z, ⟨hlo, hhi⟩, hev⟩ := hz
      exact ⟨z, ⟨hlo, hhi⟩, hev⟩
  let z0 : Sample → ℝ := fun s =>
    if hs : ∃ z : ℝ, (min (a0 s) (b0 s) ≤ z ∧ z ≤ max (a0 s) (b0 s)) ∧ ev (fp0 s) z = 0
    then hs.choose else 0
  refine ⟨germ j z0, ⟨?_, ?_⟩, ?_⟩
  · rw [← ha, ← hb]
    change hyPred₂ (· ≤ ·) (hyMap₂ min (germ j a0) (germ j b0)) (germ j z0)
    rw [hyMap₂_germ]
    exact (hyPred₂_iff (· ≤ ·)).mpr (hmem.mono fun s hs => by
      simp only [z0, dite_eq_left hs]; exact hs.choose_spec.1.1)
  · rw [← ha, ← hb]
    change hyPred₂ (· ≤ ·) (germ j z0) (hyMap₂ max (germ j a0) (germ j b0))
    rw [hyMap₂_germ]
    exact (hyPred₂_iff (· ≤ ·)).mpr (hmem.mono fun s hs => by
      simp only [z0, dite_eq_left hs]; exact hs.choose_spec.1.2)
  · rw [hp (germ j z0), ← hfp]
    change hyMap₂ ev (germ j fp0) (germ j z0) = Conjectures.Bsd.ShaAvArenaV2.NSA.std 0
    rw [hyMap₂_germ, ← germ_const j (0 : ℝ)]
    exact germ_eq.mpr (hmem.mono fun s hs => by
      simp only [z0, dite_eq_left hs]; exact hs.choose_spec.2)

private theorem newton (hx : G.Mod x) (p : Polynomial G.coefficient)
    (hp : G.Tiny (aeval x p)) (hder : ¬ G.Tiny (aeval x (derivative p))) :
    ∃ z, G.EqMod x z ∧ aeval z p = 0 := by
  let d : Hy ℝ := -(2 * aeval x p) / aeval x (derivative p)
  have hd : G.Tiny d := by
    show G.Tiny (-(2 * aeval x p) / aeval x (derivative p))
    rw [div_eq_mul_inv]
    exact tiny_mul_mod (tiny_neg (by
      rw [mul_comm]
      exact tiny_mul_mod hp (mod_two G))) (mod_inv_of_nontiny hder)
  obtain ⟨m, hm, e⟩ := shift hx (mod_of_tiny hd) p
  have hd_ne : aeval x (derivative p) ≠ 0 := by
    intro hz
    exact hder (by
      rw [hz]
      exact tiny_iff.mpr fun n => by
        rw [abs_zero]
        exact inv_pos.mpr (pow_pos (v_pos G) n))
  have hd' : d * aeval x (derivative p) = -(2 * aeval x p) :=
    div_mul_cancel₀ _ hd_ne
  rw [mul_add, hd'] at e
  have hsmall : G.Tiny (d * m) := tiny_mul_mod hd hm
  have hratio : G.Tiny (d * m / aeval x (derivative p)) := by
    rw [div_eq_mul_inv]
    exact tiny_mul_mod hsmall (mod_inv_of_nontiny hder)
  have hdm_le : |d * (d * m)| ≤ |aeval x p| := by
    have h1 : |d * m / aeval x (derivative p)| ≤ (1 / 2 : Hy ℝ) := by
      have := tiny_iff.mp hratio 1
      have hv2 : (2 : Hy ℝ) ≤ G.v := two_le_v G
      have : (G.v ^ 1)⁻¹ ≤ (2 : Hy ℝ)⁻¹ := by
        rw [pow_one]
        exact inv_anti₀ (by norm_num) hv2
      rw [one_div]; exact (tiny_iff.mp hratio 1).le.trans this
    have h2 : |d| = 2 * |aeval x p| / |aeval x (derivative p)| := by
      simp [d, abs_div, abs_mul, abs_neg]
    rw [abs_mul, h2]
    have hpos : 0 < |aeval x (derivative p)| := abs_pos.mpr hd_ne
    have h3 : 2 * |aeval x p| / |aeval x (derivative p)| * |d * m| =
        2 * |aeval x p| * |d * m / aeval x (derivative p)| := by
      rw [abs_div]; ring
    rw [h3]
    calc 2 * |aeval x p| * |d * m / aeval x (derivative p)|
        ≤ 2 * |aeval x p| * (1 / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = |aeval x p| := by ring
  have hsign : min (aeval x p) (aeval (x + d) p) ≤ 0 ∧
      0 ≤ max (aeval x p) (aeval (x + d) p) := by
    rw [e]
    rcases le_total 0 (aeval x p) with hpos | hneg
    · have hle : aeval x p + (-(2 * aeval x p) + d * (d * m)) ≤ 0 := by
        have := (abs_le.mp hdm_le).2
        rw [abs_of_nonneg hpos] at this
        linarith
      exact ⟨(min_le_right _ _).trans hle, hpos.trans (le_max_left _ _)⟩
    · have hge : 0 ≤ aeval x p + (-(2 * aeval x p) + d * (d * m)) := by
        have := (abs_le.mp hdm_le).1
        rw [abs_of_nonpos hneg] at this
        linarith
      exact ⟨(min_le_left _ _).trans hneg, hge.trans (le_max_right _ _)⟩
  obtain ⟨z, ⟨hlo, hhi⟩, hz⟩ := iv p hsign
  have hxz : |x - z| ≤ |d| := by
    rcases le_total x (x + d) with hle | hle
    · rw [min_eq_left hle] at hlo
      rw [max_eq_right hle] at hhi
      rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right hle] at hlo
      rw [max_eq_left hle] at hhi
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      linarith
  exact ⟨z, tiny_of_abs_le hd hxz, hz⟩

private theorem lift_induct (n : ℕ) :
    ∀ x, G.Mod x → ∀ p : Polynomial G.coefficient,
      p.natDegree = n → p ≠ 0 → G.Tiny (aeval x p) →
      ∃ z ∈ G.coefficient, G.EqMod x z := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx p pn pne pe
    have pd : p.natDegree ≠ 0 := by
      intro h0
      have eq := eq_C_of_natDegree_eq_zero h0
      rw [eq, aeval_C] at pe
      have hc : (p.coeff 0 : Hy ℝ) ≠ 0 := by
        intro h
        have : p.coeff 0 = 0 := Subtype.ext h
        exact pne (eq.trans (by rw [this, map_zero]))
      exact nontiny_mem (p.coeff 0).property hc pe
    subst n
    by_cases hd : G.Tiny (aeval x (derivative p))
    · exact ih _ (natDegree_derivative_lt pd) _ hx _ rfl (derivative_ne_zero.mpr pd) hd
    obtain ⟨z, e, hz⟩ := newton hx p pe hd
    by_cases h : z ∈ G.coefficient
    · exact ⟨z, h, e⟩
    have zm : G.Mod z := by
      have hdiff : G.Mod (z - x) := mod_of_tiny (by
        have := tiny_neg e; simpa [sub_eq_add_neg, add_comm] using this)
      simpa using mod_add hx hdiff
    obtain ⟨q, qn, qt⟩ := denominator zm h
    have ev : aeval z q = aeval z (q % p) := by
      calc aeval z q = aeval z (q % p + p * (q / p)) := by rw [EuclideanDomain.mod_add_div]
        _ = aeval z (q % p) := by rw [map_add, map_mul, hz, zero_mul, add_zero]
    rw [ev] at qn qt
    have pn' : q % p ≠ 0 := fun h => qn (by rw [h, map_zero])
    obtain ⟨w, hw, ew⟩ := ih _ (natDegree_mod_lt q pd) _ zm _ rfl pn' qt
    exact ⟨w, hw, eqMod_trans e ew⟩

/-- Every moderate hyperreal lies infinitely close at scale `G` to a unique
element of the coefficient field `G.coefficient` (verbatim `NSA.Scale.coefficient_surj`). -/
theorem coefficient_surj (hx : G.Mod x) : ∃ z ∈ G.coefficient, G.EqMod x z := by
  by_cases h : x ∈ G.coefficient
  · exact ⟨x, h, eqMod_refl x⟩
  obtain ⟨p, n, t⟩ := denominator hx h
  exact lift_induct _ x hx p rfl (fun h => n (by rw [h, map_zero])) t

/-- Residue of a moderate hyperreal in `G.R` (verbatim `NSA.Scale.res`). -/
def res (G : Scale) (x : Hy ℝ) : G.R :=
  if h : G.Mod x then ⟨(coefficient_surj h).choose, (coefficient_surj h).choose_spec.1⟩ else 0

theorem res_approx (hx : G.Mod x) : G.EqMod x (res G x).val := by
  have heq : res G x = ⟨(coefficient_surj hx).choose, (coefficient_surj hx).choose_spec.1⟩ := by
    unfold res
    exact dite_eq_left hx
  rw [heq]
  exact (coefficient_surj hx).choose_spec.2

theorem res_val (x : G.R) : res G x.val = x := by
  apply Subtype.ext
  by_contra hne
  have h1 : G.EqMod x.val (res G x.val).val := res_approx (mod_mem x.property)
  exact nontiny_mem (G.coefficient.sub_mem x.property (res G x.val).property)
    (sub_ne_zero.mpr (Ne.symm hne)) h1

end ScaleExt

/-- `EmbedStd` instance on the residue field `G.R` (verbatim `NSA.StdPart`). -/
instance instEmbedStdScaleR (G : Scale) : EmbedStd G.R where
  up := G.ofReal
  mono _ _ h := Conjectures.Bsd.ShaAvArenaV2.NSA.std_strictMono h
  add a b := Subtype.ext (hyMap₂_std (· + ·) a b).symm
  mul a b := Subtype.ext (hyMap₂_std (· * ·) a b).symm
  zero := rfl
  one := rfl

/-! ## 2. `HFinset` and `Scale.Light` (`NSA/HMeasure.lean`, `NSA/RSum.lean`) -/

/-- Internal finite subset of an internal type (verbatim `NSA.HFinset`). -/
abbrev HFinset (I : Obj.{0}) : Obj.{0} := obj₁ Finset I

namespace HFinset

def mem {I : Obj.{0}} (i : I) (s : HFinset I) : Prop := by
  classical
  let st := obj_single_tok I
  let j := st.choose
  let α := st.choose_spec.choose
  have hI : I.token = GermKit.g j α := st.choose_spec.choose_spec
  have hS : (HFinset I).token = GermKit.g j (fun k => Finset (α k)) := by
    rw [HFinset, obj₁, Obj.token_ofToken, hI]; rfl
  let ps := GermKit.exists_pay ((tok_payload s).trans hS)
  let rs := ps.choose
  let sv := ps.choose_spec.choose
  let pi := GermKit.exists_pay ((tok_payload i).trans (hI.trans (GermKit.g_reidx rs α).symm))
  let ri := pi.choose
  let iv := pi.choose_spec.choose
  exact Truth (germ ri.stage (fun k => iv k ∈ sv (ri k)))

instance {I : Obj.{0}} : Membership I (HFinset I) := ⟨fun s i => mem i s⟩

def card {I : Obj.{0}} (s : HFinset I) : Hy ℕ := by
  classical
  let st := obj_single_tok I
  let j := st.choose
  let α := st.choose_spec.choose
  have hI : I.token = GermKit.g j α := st.choose_spec.choose_spec
  have hS : (HFinset I).token = GermKit.g j (fun k => Finset (α k)) := by
    rw [HFinset, obj₁, Obj.token_ofToken, hI]; rfl
  let ps := GermKit.exists_pay ((tok_payload s).trans hS)
  let rs := ps.choose
  let sv := ps.choose_spec.choose
  exact germ rs.stage (fun k => (sv k).card)

end HFinset

/-- Light hyperfinite subset at scale `G` (verbatim `NSA.Scale.Light`). -/
class Light (G : Scale) {I : Obj.{0}} (s : HFinset I) : Prop where
  bound : G.Mod (hnatToReal (HFinset.card s))

/-! ## 3. `HPrime`, `Square.Roof`, and `Square.Roof.Speed` -/

/-- Internal primes index (verbatim `RankCircuits.hPrimes` / `HPrime`). -/
abbrev hPrimes : Obj.{0} := fixed Nat.Primes
abbrev HPrime : Type := hPrimes

namespace HPrime

def nat (p : HPrime) : Hy ℕ :=
  Conjectures.Bsd.ShaAvArenaV2.NSA.hyMap (fun q : Nat.Primes => q.val) p

def num (p : HPrime) : Hy ℝ := hnatToReal p.nat

def log (p : HPrime) : Hy ℝ := hlog p.num

end HPrime

/-- Parameters on a finest HX scale `G` (verbatim `Square.Roof`). -/
structure Roof (G : Scale) where
  h : Scale
  r : Scale
  gaps : ⊥ < r ∧ r < h ∧ h < G
  bar : Hy ℝ
  bar_bounds : 0 < bar ∧ r.Mod bar
  primes : HFinset hPrimes
  [small : Light r primes]
  pays : HFinset hPrimes
  only {p : HPrime} : p ∈ pays → p ∈ primes

namespace Roof

/-- Speed at which we clip for degree (verbatim `Square.Roof.Speed`). -/
structure Speed {G : Scale} (t : Roof G) where
  rate : G.R
  nonneg : 0 ≤ rate
  le : rate ≤ ScaleExt.res G t.h.v

theorem le_of_lt_scale {a b : Scale} (h : a < b) : a ≤ b := by
  change W1.Grow b.v a.v 1
  change W1.Much a.v 1 b.v at h
  refine ⟨1, ?_⟩
  have h1 : ¬ W1.Grow a.v b.v 1 := h
  have ha : (2 : Hy ℝ) ≤ a.v := ScaleExt.two_le_v a
  have hb : (2 : Hy ℝ) ≤ b.v := ScaleExt.two_le_v b
  have hle : a.v ≤ b.v := by
    by_contra hgt
    push Not at hgt
    exact h1 ⟨1, by
      change |b.v| ≤ max 2 |a.v| ^ 1 * |1|
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith), max_eq_right ha, pow_one, abs_one, mul_one]
      exact hgt.le⟩
  change |a.v| ≤ max 2 |b.v| ^ 1 * |1|
  rw [abs_of_pos (by linarith), abs_of_pos (by linarith), max_eq_right hb, pow_one, abs_one, mul_one]
  exact hle

theorem le_trans_scale {a b c : Scale} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  have h1' : ∃ n : ℕ, |a.v| ≤ b.v ^ n := ScaleExt.mod_iff.mp h1
  have h2' : ∃ m : ℕ, |b.v| ≤ c.v ^ m := ScaleExt.mod_iff.mp h2
  obtain ⟨n, hn⟩ := h1'
  obtain ⟨m, hm⟩ := h2'
  apply ScaleExt.mod_iff.mpr
  refine ⟨m * n, ?_⟩
  rw [pow_mul]
  exact hn.trans (pow_le_pow_left₀ (ScaleExt.v_pos b).le ((le_abs_self b.v).trans hm) n)

theorem r_le_G {G : Scale} (t : Roof G) : t.r ≤ G :=
  le_trans_scale (le_of_lt_scale t.gaps.2.1) (le_of_lt_scale t.gaps.2.2)

theorem h_le_G {G : Scale} (t : Roof G) : t.h ≤ G :=
  le_of_lt_scale t.gaps.2.2

theorem h_mod_G {G : Scale} (t : Roof G) : G.Mod t.h.v :=
  t.h_le_G

/-- Fastest clipping speed (verbatim `Square.Roof.fast`). -/
def fast {G : Scale} (t : Roof G) : t.Speed where
  rate := ScaleExt.res G t.h.v
  nonneg := by
    have hpos : (0 : Hy ℝ) < t.h.v := ScaleExt.v_pos t.h
    by_contra hlt
    push Not at hlt
    have hmod : G.Mod t.h.v := t.h_mod_G
    have heq : G.EqMod t.h.v (ScaleExt.res G t.h.v).val := ScaleExt.res_approx hmod
    have hneg : (ScaleExt.res G t.h.v).val < 0 := hlt
    have h1 : t.h.v ≤ |t.h.v - (ScaleExt.res G t.h.v).val| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h2 : |t.h.v - (ScaleExt.res G t.h.v).val| < (G.v ^ 0)⁻¹ := ScaleExt.tiny_iff.mp heq 0
    have h3 : (2 : Hy ℝ) ≤ t.h.v := ScaleExt.two_le_v t.h
    simp at h2
    linarith
  le := le_rfl

end Roof

end Conjectures.Bsd.ShaInitialV2.W2
