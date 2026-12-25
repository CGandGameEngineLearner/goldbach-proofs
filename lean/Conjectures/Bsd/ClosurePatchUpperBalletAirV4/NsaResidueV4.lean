import Mathlib
import Conjectures.Bsd.ClosureExportErUpperMegaA.M02NsaObjScale

/-!
Verbatim zero-command port of OAI scale residue via `coefficient_surj`,
fixing Bug 3 (`ClosureExportErUpperMegaA/M02NsaObjScale.lean:608`, where
`Scale.res` used a wrong `Classical.epsilon` predicate instead of
`coefficient_surj`).

Sources (openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0):
- OAI/NumberTheory/RankCircuits/NSA/Scale.lean (`Mod`, line 133)
- OAI/NumberTheory/RankCircuits/NSA/Coefficient.lean (`coefficient_surj`, line 177)
- OAI/NumberTheory/RankCircuits/NSA/Residue.lean (`res`, line 52)

No extra public theorems, lemmas, or typeclass instances are exported.
-/

noncomputable section

namespace Conjectures.Bsd.PatchUpperBalletAirV4.NSA

open Filter Polynomial IntermediateField
open Conjectures.Bsd.ErUpperMegaA.Growth
open Conjectures.Bsd.ErUpperMegaA.NSA

/-- Verbatim `Scale.Mod` (OAI/NumberTheory/RankCircuits/NSA/Scale.lean:133):
bounded by a natural power of `max 2 |G.v|`. -/
def ModV4 (G : Scale) (x : HReal) : Prop :=
  Grow G.v x 1

private lemma scale_v_ge_two (G : Scale) : (2 : HReal) ≤ G.v := by
  unfold Scale.v
  split_ifs
  · exact le_refl _
  · exact le_max_left ..

private lemma scale_v_pos (G : Scale) : (0 : HReal) < G.v :=
  lt_of_lt_of_le (by norm_num : (0 : HReal) < 2) (scale_v_ge_two G)

private lemma grow_base (G : Scale) : max (2 : HReal) |G.v| = G.v := by
  rw [abs_of_pos (scale_v_pos G), max_eq_right (scale_v_ge_two G)]

private lemma modV4_iff (G : Scale) (x : HReal) :
    ModV4 G x ↔ ∃ n : ℕ, |x| ≤ G.v ^ n := by
  unfold ModV4 Grow
  rw [grow_base, abs_one]
  simp only [mul_one]

private lemma tiny_iff (G : Scale) (x : HReal) :
    G.Tiny x ↔ ∀ n : ℕ, |x| < (G.v ^ n)⁻¹ := by
  have hp := scale_v_pos G
  unfold Scale.Tiny Much Grow
  rw [grow_base, abs_one]
  constructor
  · intro h n
    have hnot : ¬ (1 : HReal) ≤ G.v ^ n * |x| := fun hn => h ⟨n, hn⟩
    have hlt : G.v ^ n * |x| < 1 := lt_of_not_ge hnot
    exact lt_of_mul_lt_mul_left
      (by rwa [mul_inv_cancel₀ (pow_pos hp n).ne']) (pow_pos hp n).le
  · intro h ⟨n, hn⟩
    have hlt := h n
    have hmul : G.v ^ n * |x| < 1 := by
      have := mul_lt_mul_of_pos_left hlt (pow_pos hp n)
      rwa [mul_inv_cancel₀ (pow_pos hp n).ne'] at this
    exact not_lt_of_ge hn hmul

private lemma mod_zero (G : Scale) : ModV4 G 0 :=
  (modV4_iff G 0).mpr ⟨0, by simp⟩

private lemma mod_one (G : Scale) : ModV4 G 1 :=
  (modV4_iff G 1).mpr ⟨0, by simp⟩

private lemma mod_add {G : Scale} {x y : HReal} (hx : ModV4 G x) (hy : ModV4 G y) :
    ModV4 G (x + y) := by
  obtain ⟨m, hm⟩ := (modV4_iff G x).mp hx
  obtain ⟨n, hn⟩ := (modV4_iff G y).mp hy
  refine (modV4_iff G (x + y)).mpr ⟨max m n + 1, ?_⟩
  have h1 : (1 : HReal) ≤ G.v := by linarith [scale_v_ge_two G]
  have h2 : (2 : HReal) ≤ G.v := scale_v_ge_two G
  have hmx : |x| ≤ G.v ^ max m n := hm.trans (pow_le_pow_right₀ h1 (le_max_left m n))
  have hny : |y| ≤ G.v ^ max m n := hn.trans (pow_le_pow_right₀ h1 (le_max_right m n))
  calc |x + y| ≤ |x| + |y| := abs_add_le x y
    _ ≤ G.v ^ max m n + G.v ^ max m n := add_le_add hmx hny
    _ = 2 * G.v ^ max m n := by ring
    _ ≤ G.v * G.v ^ max m n := mul_le_mul_of_nonneg_right h2 (pow_nonneg (scale_v_pos G).le _)
    _ = G.v ^ (max m n + 1) := by rw [pow_succ, mul_comm]

private lemma mod_neg {G : Scale} {x : HReal} (hx : ModV4 G x) : ModV4 G (-x) := by
  obtain ⟨n, hn⟩ := (modV4_iff G x).mp hx
  exact (modV4_iff G (-x)).mpr ⟨n, by rwa [abs_neg]⟩

private lemma mod_sub {G : Scale} {x y : HReal} (hx : ModV4 G x) (hy : ModV4 G y) :
    ModV4 G (x - y) := by
  rw [sub_eq_add_neg]; exact mod_add hx (mod_neg hy)

private lemma mod_mul {G : Scale} {x y : HReal} (hx : ModV4 G x) (hy : ModV4 G y) :
    ModV4 G (x * y) := by
  obtain ⟨m, hm⟩ := (modV4_iff G x).mp hx
  obtain ⟨n, hn⟩ := (modV4_iff G y).mp hy
  refine (modV4_iff G (x * y)).mpr ⟨m + n, ?_⟩
  rw [abs_mul, pow_add]
  exact mul_le_mul hm hn (abs_nonneg y) (pow_nonneg (scale_v_pos G).le m)

private lemma mod_of_tiny {G : Scale} {x : HReal} (hx : G.Tiny x) : ModV4 G x := by
  refine (modV4_iff G x).mpr ⟨0, ?_⟩
  have h := (tiny_iff G x).mp hx 0
  simpa using h.le

private lemma mod_mem {G : Scale} {x : HReal} (h : x ∈ G.coefficient) : ModV4 G x :=
  (G.coefficientChoice.property.2.1 x h).1

private lemma nontiny_mem {G : Scale} {x : HReal} (h : x ∈ G.coefficient) (hx : x ≠ 0) :
    ¬ G.Tiny x := by
  intro ht
  have hinv := (G.coefficientChoice.property.2.1 x⁻¹ (G.coefficient.inv_mem h)).1
  obtain ⟨n, hn⟩ := (modV4_iff G x⁻¹).mp hinv
  have hlt := (tiny_iff G x).mp ht n
  have hpos : 0 < |x| := abs_pos.mpr hx
  have : G.v ^ n * |x| < 1 := by
    have := mul_lt_mul_of_pos_left hlt (pow_pos (scale_v_pos G) n)
    rwa [mul_inv_cancel₀ (pow_pos (scale_v_pos G) n).ne'] at this
  have hge : 1 ≤ G.v ^ n * |x| := by
    rw [abs_inv] at hn
    calc (1 : HReal) = |x|⁻¹ * |x| := (inv_mul_cancel₀ hpos.ne').symm
      _ ≤ G.v ^ n * |x| := mul_le_mul_of_nonneg_right hn hpos.le
  exact not_lt_of_ge hge this

private lemma tiny_mul_mod {G : Scale} {x y : HReal} (hx : G.Tiny x) (hy : ModV4 G y) :
    G.Tiny (x * y) := by
  obtain ⟨m, hm⟩ := (modV4_iff G y).mp hy
  refine (tiny_iff G (x * y)).mpr fun n => ?_
  have hx' := (tiny_iff G x).mp hx (n + m)
  rw [abs_mul]
  calc |x| * |y|
      ≤ |x| * G.v ^ m := mul_le_mul_of_nonneg_left hm (abs_nonneg x)
    _ < (G.v ^ (n + m))⁻¹ * G.v ^ m :=
        mul_lt_mul_of_pos_right hx' (pow_pos (scale_v_pos G) m)
    _ = (G.v ^ n)⁻¹ := by
        rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_pos (scale_v_pos G) m).ne', mul_one]

private lemma tiny_neg {G : Scale} {x : HReal} (hx : G.Tiny x) : G.Tiny (-x) :=
  (tiny_iff G (-x)).mpr fun n => by simpa [abs_neg] using (tiny_iff G x).mp hx n

private lemma tiny_add {G : Scale} {x y : HReal} (hx : G.Tiny x) (hy : G.Tiny y) :
    G.Tiny (x + y) := by
  refine (tiny_iff G (x + y)).mpr fun n => ?_
  have h1 := (tiny_iff G x).mp hx (n + 1)
  have h2 := (tiny_iff G y).mp hy (n + 1)
  have hp := scale_v_pos G
  have hv : (2 : HReal) ≤ G.v := scale_v_ge_two G
  calc |x + y| ≤ |x| + |y| := abs_add_le x y
    _ < (G.v ^ (n + 1))⁻¹ + (G.v ^ (n + 1))⁻¹ := add_lt_add h1 h2
    _ = 2 * (G.v ^ (n + 1))⁻¹ := by ring
    _ ≤ G.v * (G.v ^ (n + 1))⁻¹ := mul_le_mul_of_nonneg_right hv (by positivity)
    _ = (G.v ^ n)⁻¹ := by
        rw [pow_succ]
        field_simp [hp.ne']

private lemma tiny_of_abs_le {G : Scale} {x y : HReal} (h : |x| ≤ |y|) (hy : G.Tiny y) :
    G.Tiny x :=
  (tiny_iff G x).mpr fun n => lt_of_le_of_lt h ((tiny_iff G y).mp hy n)

private lemma tiny_trans_almostEq {G : Scale} {x y z : HReal}
    (h1 : AlmostEq G.v x y) (h2 : AlmostEq G.v y z) : AlmostEq G.v x z := by
  unfold AlmostEq
  rw [show x - z = (x - y) + (y - z) by ring]
  exact tiny_add h1 h2

private lemma mod_of_almostEq {G : Scale} {x y : HReal}
    (hx : ModV4 G x) (h : AlmostEq G.v x y) : ModV4 G y := by
  rw [show y = x - (x - y) by ring]
  exact mod_sub hx (mod_of_tiny h)

private lemma tiny_div_nontiny {G : Scale} {x y : HReal}
    (hx : G.Tiny x) (hy : ¬ G.Tiny y) : G.Tiny (x / y) := by
  rw [div_eq_mul_inv]
  have hinv_mod : ModV4 G y⁻¹ := by
    unfold Scale.Tiny Much Grow at hy
    push Not at hy
    obtain ⟨n, hn⟩ := hy
    rw [grow_base, abs_one] at hn
    refine (modV4_iff G y⁻¹).mpr ⟨n, ?_⟩
    rw [abs_inv]
    by_cases h0 : |y| = 0
    · rw [h0, inv_zero]; exact pow_nonneg (scale_v_pos G).le n
    · have hpos : 0 < |y| := lt_of_le_of_ne (abs_nonneg y) (Ne.symm h0)
      exact (inv_le_iff_one_le_mul₀ hpos).mpr hn
  exact tiny_mul_mod hx hinv_mod

private lemma mod_eval {G : Scale} {x : HReal} (hx : ModV4 G x) (p : Polynomial G.coefficient) :
    ModV4 G (aeval x p) := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact mod_mem a.property
  | add p q hp hq => rw [map_add]; exact mod_add hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact mod_mul ih hx

private lemma tiny_of_not_mod_div {G : Scale} {a b : HReal}
    (ha : ModV4 G a) (hnb : ¬ Grow G.v (a / b) 1) : b ≠ 0 ∧ G.Tiny b := by
  have hb0 : b ≠ 0 := by
    intro h0; subst h0; rw [div_zero] at hnb; exact hnb (mod_zero G)
  refine ⟨hb0, ?_⟩
  by_contra hnt
  unfold Scale.Tiny Much Grow at hnt
  push Not at hnt
  obtain ⟨n, hn⟩ := hnt
  rw [grow_base, abs_one] at hn
  have hpos : 0 < |b| := abs_pos.mpr hb0
  have hinv : ModV4 G b⁻¹ :=
    (modV4_iff G b⁻¹).mpr ⟨n, by rw [abs_inv]; exact (inv_le_iff_one_le_mul₀ hpos).mpr hn⟩
  exact hnb (by rw [div_eq_mul_inv]; exact mod_mul ha hinv)

private lemma denominator {G : Scale} {x : HReal} (hx : ModV4 G x) (hn : x ∉ G.coefficient) :
    ∃ p : Polynomial G.coefficient, aeval x p ≠ 0 ∧ G.Tiny (aeval x p) := by
  let K := G.coefficient
  let L := IntermediateField.adjoin K {x}
  have hnot : ¬ G.IsModField L.toSubfield := by
    intro h
    have hl : K ≤ L.toSubfield := fun z hz => L.algebraMap_mem ⟨z, hz⟩
    have hl' := G.coefficientChoice.property.2.2 h hl
    exact hn (hl' (mem_adjoin_simple_self K x))
  unfold Scale.IsModField at hnot
  push Not at hnot
  obtain ⟨z, hz, hzbad⟩ := hnot
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff K _).mp hz
  change ¬ (Grow G.v (aeval x r / aeval x s) 1 ∧
    (aeval x r / aeval x s = 0 ∨ Grow G.v 1 (aeval x r / aeval x s))) at hzbad
  by_cases h1 : Grow G.v (aeval x r / aeval x s) 1
  · have h2 : aeval x r / aeval x s ≠ 0 ∧ ¬ Grow G.v 1 (aeval x r / aeval x s) := by
      tauto
    have hinv_bad : ¬ Grow G.v (aeval x s / aeval x r) 1 := by
      intro hg
      obtain ⟨n, hn'⟩ := (modV4_iff G (aeval x s / aeval x r)).mp hg
      have hpos : 0 < |aeval x r / aeval x s| := abs_pos.mpr h2.1
      have hinv_eq : |aeval x s / aeval x r| = |aeval x r / aeval x s|⁻¹ := by
        rw [← abs_inv, inv_div]
      rw [hinv_eq] at hn'
      exact h2.2 ⟨n, by rw [grow_base, abs_one]; exact (inv_le_iff_one_le_mul₀ hpos).mp hn'⟩
    exact ⟨r, tiny_of_not_mod_div (mod_eval hx s) hinv_bad⟩
  · exact ⟨s, tiny_of_not_mod_div (mod_eval hx r) h1⟩

private lemma shift {G : Scale} {x d : HReal} (hx : ModV4 G x) (hd : ModV4 G d)
    (p : Polynomial G.coefficient) :
    ∃ m : HReal, ModV4 G m ∧ aeval (x + d) p =
      aeval x p + d * (aeval x (derivative p) + d * m) := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨0, mod_zero G, by simp⟩
  | add p q hp hq =>
    obtain ⟨m, hm, em⟩ := hp
    obtain ⟨n, hn, en⟩ := hq
    refine ⟨m + n, mod_add hm hn, ?_⟩
    simp only [map_add, em, en]; ring
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    generalize C a * X ^ n = p at *
    obtain ⟨m, hm, em⟩ := ih
    refine ⟨aeval x (derivative p) + (x + d) * m,
      mod_add (mod_eval hx _) (mod_mul (mod_add hx hd) hm), ?_⟩
    rw [derivative_mul, derivative_X, mul_one]
    simp only [map_add, map_mul, aeval_X, em]; ring

private lemma iv {G : Scale} (p : Polynomial G.coefficient) {x y : HReal}
    (h : min (aeval x p) (aeval y p) ≤ 0 ∧ 0 ≤ max (aeval x p) (aeval y p)) :
    ∃ z : HReal, (min x y ≤ z ∧ z ≤ max x y) ∧ aeval z p = 0 := by
  let n := p.natDegree
  have hlist : ∀ k : ℕ, ∃ j : ShelfModel.Stage,
      (∃ fx : ShelfModel.Sample → ℝ, GermKit.g j fx = hyEquivG ℝ x) ∧
      (∃ fy : ShelfModel.Sample → ℝ, GermKit.g j fy = hyEquivG ℝ y) ∧
      (∀ i : ℕ, i < k → ∃ fc : ShelfModel.Sample → ℝ,
        GermKit.g j fc = hyEquivG ℝ (p.coeff i).val) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨j, fx, fy, hx, hy⟩ := GermKit.pair_surj (hyEquivG ℝ x) (hyEquivG ℝ y)
      exact ⟨j, ⟨fx, hx⟩, ⟨fy, hy⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨j1, ⟨fx1, hfx1⟩, ⟨fy1, hfy1⟩, hcs1⟩ := ih
      let sc := GermKit.support (hyEquivG ℝ (p.coeff k).val)
      let j := j1.joint sc
      let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j1 sc)
      obtain ⟨fck, hfck⟩ := GermKit.support_le (ShelfModel.Stage.le_joint_right j1 sc)
      refine ⟨j,
        ⟨fun s => fx1 (r1 s), (GermKit.g_reidx r1 fx1).trans hfx1⟩,
        ⟨fun s => fy1 (r1 s), (GermKit.g_reidx r1 fy1).trans hfy1⟩,
        fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · obtain ⟨fci, hfci⟩ := hcs1 i hlt
        exact ⟨fun s => fci (r1 s), (GermKit.g_reidx r1 fci).trans hfci⟩
      · exact ⟨fck, hfck⟩
  obtain ⟨j, ⟨fx, hfx⟩, ⟨fy, hfy⟩, hcs⟩ := hlist (n + 1)
  choose fc hfc using fun i : Fin (n + 1) => hcs i.val i.isLt
  let evalP : ShelfModel.Sample → ℝ → ℝ :=
    fun s t => ∑ i : Fin (n + 1), fc i s * t ^ i.val
  have heval_eq : ∀ (fz : ShelfModel.Sample → ℝ),
      hyVal (aeval ((hyEquivG ℝ).symm (GermKit.g j fz)) p) =
        (↑(fun w : ShelfModel.World => evalP (ShelfModel.trim j w) (fz (ShelfModel.trim j w))) :
          Germ ShelfModel.full ℝ) := by
    intro fz
    let z := (hyEquivG ℝ).symm (GermKit.g j fz)
    have hcoeff : ∀ i : Fin (n + 1),
        hyVal (p.coeff i.val).val =
          (↑(fun w => fc i (ShelfModel.trim j w)) : Germ ShelfModel.full ℝ) := fun i => by
      have := congrArg Subtype.val (hfc i)
      exact this.symm
    have hz_val : hyVal z =
        (↑(fun w => fz (ShelfModel.trim j w)) : Germ ShelfModel.full ℝ) := by
      change ((hyEquivG ℝ) ((hyEquivG ℝ).symm (GermKit.g j fz))).1 = _
      rw [(hyEquivG ℝ).apply_symm_apply]; rfl
    have hsum_eq : aeval z p = ∑ i : Fin (n + 1), (p.coeff i.val).val * z ^ i.val := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
      rfl
    rw [hsum_eq]
    have hterm : ∀ (s : Finset (Fin (n + 1))),
        hyVal (∑ i ∈ s, (p.coeff i.val).val * z ^ i.val) =
          (↑(fun w => ∑ i ∈ s, fc i (ShelfModel.trim j w) * (fz (ShelfModel.trim j w)) ^ i.val) :
            Germ ShelfModel.full ℝ) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => rfl)
      | cons a s ha ih =>
        rw [Finset.sum_cons]
        change hyVal (hyLift2 (· + ·) ((p.coeff a.val).val * z ^ a.val) _) = _
        rw [hyVal_lift2, ih]
        change Germ.map₂ (· + ·)
          (hyVal (hyLift2 (· * ·) (p.coeff a.val).val (hyLift1 (fun t : ℝ => t ^ a.val) z))) _ = _
        rw [hyVal_lift2, hyVal_lift1, hcoeff a, hz_val]
        exact Germ.coe_eq.mpr (Eventually.of_forall fun w => by
          dsimp only; rw [Finset.sum_cons]; rfl)
    exact hterm Finset.univ
  have hx_eq : (hyEquivG ℝ).symm (GermKit.g j fx) = x := by
    rw [hfx, (hyEquivG ℝ).symm_apply_apply]
  have hy_eq : (hyEquivG ℝ).symm (GermKit.g j fy) = y := by
    rw [hfy, (hyEquivG ℝ).symm_apply_apply]
  have h1_ev : ∀ᶠ w in ShelfModel.full,
      min (evalP (ShelfModel.trim j w) (fx (ShelfModel.trim j w)))
          (evalP (ShelfModel.trim j w) (fy (ShelfModel.trim j w))) ≤ 0 := by
    rcases min_le_iff.mp h.1 with hle | hle
    · have hm : hyVal (aeval x p) ≤ hyVal (std (0 : ℝ)) := hle
      rw [← hx_eq, heval_eq fx, hyVal_std] at hm
      exact (Germ.coe_le.mp hm).mono fun _ hw => le_trans (min_le_left _ _) hw
    · have hm : hyVal (aeval y p) ≤ hyVal (std (0 : ℝ)) := hle
      rw [← hy_eq, heval_eq fy, hyVal_std] at hm
      exact (Germ.coe_le.mp hm).mono fun _ hw => le_trans (min_le_right _ _) hw
  have h2_ev : ∀ᶠ w in ShelfModel.full,
      0 ≤ max (evalP (ShelfModel.trim j w) (fx (ShelfModel.trim j w)))
              (evalP (ShelfModel.trim j w) (fy (ShelfModel.trim j w))) := by
    rcases le_max_iff.mp h.2 with hle | hle
    · have hm : hyVal (std (0 : ℝ)) ≤ hyVal (aeval x p) := hle
      rw [← hx_eq, heval_eq fx, hyVal_std] at hm
      exact (Germ.coe_le.mp hm).mono fun _ hw => le_trans hw (le_max_left _ _)
    · have hm : hyVal (std (0 : ℝ)) ≤ hyVal (aeval y p) := hle
      rw [← hy_eq, heval_eq fy, hyVal_std] at hm
      exact (Germ.coe_le.mp hm).mono fun _ hw => le_trans hw (le_max_right _ _)
  have hmem_zero : ∀ s : ShelfModel.Sample,
      min (evalP s (fx s)) (evalP s (fy s)) ≤ 0 ∧
      0 ≤ max (evalP s (fx s)) (evalP s (fy s)) →
      ∃ t ∈ Set.uIcc (fx s) (fy s), evalP s t = 0 := by
    intro s hs
    have hcont : ContinuousOn (evalP s) (Set.uIcc (fx s) (fy s)) := by
      have : Continuous (evalP s) := by
        dsimp [evalP]; fun_prop
      exact this.continuousOn
    have hmem : (0 : ℝ) ∈ Set.uIcc (evalP s (fx s)) (evalP s (fy s)) := hs
    exact intermediate_value_uIcc hcont hmem
  let fw : ShelfModel.Sample → ℝ := fun s =>
    if hs : min (evalP s (fx s)) (evalP s (fy s)) ≤ 0 ∧
        0 ≤ max (evalP s (fx s)) (evalP s (fy s))
    then (hmem_zero s hs).choose else fx s
  let z : HReal := (hyEquivG ℝ).symm (GermKit.g j fw)
  have hxv : hyVal x = (↑(fun w => fx (ShelfModel.trim j w)) : Germ ShelfModel.full ℝ) := by
    rw [← hx_eq]; change ((hyEquivG ℝ) ((hyEquivG ℝ).symm (GermKit.g j fx))).1 = _
    rw [(hyEquivG ℝ).apply_symm_apply]; rfl
  have hyv : hyVal y = (↑(fun w => fy (ShelfModel.trim j w)) : Germ ShelfModel.full ℝ) := by
    rw [← hy_eq]; change ((hyEquivG ℝ) ((hyEquivG ℝ).symm (GermKit.g j fy))).1 = _
    rw [(hyEquivG ℝ).apply_symm_apply]; rfl
  have hzv : hyVal z = (↑(fun w => fw (ShelfModel.trim j w)) : Germ ShelfModel.full ℝ) := by
    change ((hyEquivG ℝ) ((hyEquivG ℝ).symm (GermKit.g j fw))).1 = _
    rw [(hyEquivG ℝ).apply_symm_apply]; rfl
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · rcases le_total x y with hxy | hxy
    · rw [min_eq_left hxy]
      have hxy_ev : ∀ᶠ w in ShelfModel.full, fx (ShelfModel.trim j w) ≤ fy (ShelfModel.trim j w) := by
        have hm : hyVal x ≤ hyVal y := hxy
        rw [hxv, hyv] at hm; exact Germ.coe_le.mp hm
      change hyVal x ≤ hyVal z
      rw [hxv, hzv]
      refine Germ.coe_le.mpr ((h1_ev.and (h2_ev.and hxy_ev)).mono fun w ⟨hw1, hw2, hle⟩ => ?_)
      dsimp only [fw]; rw [dite_eq_left ⟨hw1, hw2⟩]
      have hmem := ((hmem_zero (ShelfModel.trim j w) ⟨hw1, hw2⟩).choose_spec.1).1
      rwa [min_eq_left hle] at hmem
    · rw [min_eq_right hxy]
      have hxy_ev : ∀ᶠ w in ShelfModel.full, fy (ShelfModel.trim j w) ≤ fx (ShelfModel.trim j w) := by
        have hm : hyVal y ≤ hyVal x := hxy
        rw [hxv, hyv] at hm; exact Germ.coe_le.mp hm
      change hyVal y ≤ hyVal z
      rw [hyv, hzv]
      refine Germ.coe_le.mpr ((h1_ev.and (h2_ev.and hxy_ev)).mono fun w ⟨hw1, hw2, hle⟩ => ?_)
      dsimp only [fw]; rw [dite_eq_left ⟨hw1, hw2⟩]
      have hmem := ((hmem_zero (ShelfModel.trim j w) ⟨hw1, hw2⟩).choose_spec.1).1
      rwa [min_eq_right hle] at hmem
  · rcases le_total x y with hxy | hxy
    · rw [max_eq_right hxy]
      have hxy_ev : ∀ᶠ w in ShelfModel.full, fx (ShelfModel.trim j w) ≤ fy (ShelfModel.trim j w) := by
        have hm : hyVal x ≤ hyVal y := hxy
        rw [hxv, hyv] at hm; exact Germ.coe_le.mp hm
      change hyVal z ≤ hyVal y
      rw [hzv, hyv]
      refine Germ.coe_le.mpr ((h1_ev.and (h2_ev.and hxy_ev)).mono fun w ⟨hw1, hw2, hle⟩ => ?_)
      dsimp only [fw]; rw [dite_eq_left ⟨hw1, hw2⟩]
      have hmem := ((hmem_zero (ShelfModel.trim j w) ⟨hw1, hw2⟩).choose_spec.1).2
      rwa [max_eq_right hle] at hmem
    · rw [max_eq_left hxy]
      have hxy_ev : ∀ᶠ w in ShelfModel.full, fy (ShelfModel.trim j w) ≤ fx (ShelfModel.trim j w) := by
        have hm : hyVal y ≤ hyVal x := hxy
        rw [hxv, hyv] at hm; exact Germ.coe_le.mp hm
      change hyVal z ≤ hyVal x
      rw [hzv, hxv]
      refine Germ.coe_le.mpr ((h1_ev.and (h2_ev.and hxy_ev)).mono fun w ⟨hw1, hw2, hle⟩ => ?_)
      dsimp only [fw]; rw [dite_eq_left ⟨hw1, hw2⟩]
      have hmem := ((hmem_zero (ShelfModel.trim j w) ⟨hw1, hw2⟩).choose_spec.1).2
      rwa [max_eq_left hle] at hmem
  · apply hyVal_injective
    change hyVal (aeval z p) = hyVal (std (0 : ℝ))
    rw [heval_eq fw, hyVal_std]
    refine Germ.coe_eq.mpr ((h1_ev.and h2_ev).mono fun w hw => ?_)
    dsimp only [fw]
    rw [dite_eq_left hw]
    exact (hmem_zero (ShelfModel.trim j w) hw).choose_spec.2

private lemma newton {G : Scale} {x : HReal} (hx : ModV4 G x) (p : Polynomial G.coefficient)
    (hp : G.Tiny (aeval x p)) (hder : ¬ G.Tiny (aeval x (derivative p))) :
    ∃ z : HReal, AlmostEq G.v x z ∧ aeval z p = 0 := by
  set a := aeval x p
  set b := aeval x (derivative p)
  have h2 : ModV4 G (2 : HReal) := by
    rw [show (2 : HReal) = 1 + 1 by norm_num]
    exact mod_add (mod_one G) (mod_one G)
  have hb0 : b ≠ 0 := by
    intro h0; apply hder; rw [h0]
    exact (tiny_iff G 0).mpr fun n => by
      simp [pow_pos (scale_v_pos G) n]
  let d := -(2 * a) / b
  have hd : G.Tiny d := by
    have hnum : G.Tiny (-(2 * a)) := by
      rw [show -(2 * a) = -(a * 2) by ring]
      exact tiny_neg (tiny_mul_mod hp h2)
    exact tiny_div_nontiny hnum hder
  obtain ⟨m, hm, e⟩ := shift hx (mod_of_tiny hd) p
  have hbd : d * b = -(2 * a) := div_mul_cancel₀ _ hb0
  rw [mul_add, hbd] at e
  have hdm : G.Tiny (d * m) := tiny_mul_mod hd hm
  have hhalf : |d * (d * m)| ≤ |a| := by
    have hdm_abs : |d * m| ≤ |b| / 2 := by
      have htiny_ratio : G.Tiny ((2 * (d * m)) / b) := by
        rw [show 2 * (d * m) = (d * m) * 2 by ring]
        exact tiny_div_nontiny (tiny_mul_mod hdm h2) hder
      have hlt := (tiny_iff G _).mp htiny_ratio 0
      simp only [pow_zero, inv_one] at hlt
      have hbpos : 0 < |b| := abs_pos.mpr hb0
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : HReal) < 2),
        div_lt_one hbpos] at hlt
      linarith
    rw [abs_mul]
    have hd_abs : |d| = 2 * |a| / |b| := by
      dsimp [d]
      rw [abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : HReal) < 2)]
    rw [hd_abs]
    have hbpos : 0 < |b| := abs_pos.mpr hb0
    calc (2 * |a| / |b|) * |d * m|
        ≤ (2 * |a| / |b|) * (|b| / 2) := mul_le_mul_of_nonneg_left hdm_abs (by positivity)
      _ = |a| := by field_simp [hbpos.ne']
  have hsign : min a (aeval (x + d) p) ≤ 0 ∧ 0 ≤ max a (aeval (x + d) p) := by
    rw [e]
    have heq : a + (-(2 * a) + d * (d * m)) = -a + d * (d * m) := by ring
    rw [heq]
    rcases le_total 0 a with ha | ha
    · have ha' : |a| = a := abs_of_nonneg ha
      have hup : -a + d * (d * m) ≤ 0 := by linarith [(abs_le.mp hhalf).2]
      exact ⟨le_trans (min_le_right _ _) hup, le_trans ha (le_max_left _ _)⟩
    · have ha' : |a| = -a := abs_of_nonpos ha
      have hlo : 0 ≤ -a + d * (d * m) := by linarith [(abs_le.mp hhalf).1]
      exact ⟨le_trans (min_le_left _ _) ha, le_trans hlo (le_max_right _ _)⟩
  obtain ⟨z, ⟨hz1, hz2⟩, hz0⟩ := iv p hsign
  have hzx : |x - z| ≤ |d| := by
    rcases le_total 0 d with hd0 | hd0
    · rw [min_eq_left (by linarith)] at hz1
      rw [max_eq_right (by linarith)] at hz2
      rw [abs_of_nonneg hd0, abs_le]; constructor <;> linarith
    · rw [min_eq_right (by linarith)] at hz1
      rw [max_eq_left (by linarith)] at hz2
      rw [abs_of_nonpos hd0, abs_le]; constructor <;> linarith
  exact ⟨z, tiny_of_abs_le hzx hd, hz0⟩

private lemma lift_induct {G : Scale} (n : ℕ) :
    ∀ x : HReal, ModV4 G x → ∀ p : Polynomial G.coefficient,
      p.natDegree = n → p ≠ 0 → G.Tiny (aeval x p) →
      ∃ z ∈ G.coefficient, AlmostEq G.v x z := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx p pn pne pe
    have pd : p.natDegree ≠ 0 := by
      intro h0
      have eq := eq_C_of_natDegree_eq_zero h0
      rw [eq, aeval_C] at pe
      have hc : (p.coeff 0 : HReal) ≠ 0 := by
        intro hc0
        have : p.coeff 0 = 0 := Subtype.ext hc0
        exact pne (eq.trans (by rw [this, map_zero]))
      exact nontiny_mem (p.coeff 0).property hc pe
    subst n
    by_cases hd : G.Tiny (aeval x (derivative p))
    · exact ih _ (natDegree_derivative_lt pd) x hx (derivative p) rfl
        (derivative_ne_zero.mpr pd) hd
    obtain ⟨z, ez, hz⟩ := newton hx p pe hd
    by_cases hmem : z ∈ G.coefficient
    · exact ⟨z, hmem, ez⟩
    have zm : ModV4 G z := mod_of_almostEq hx ez
    obtain ⟨q, qn, qt⟩ := denominator zm hmem
    have ev : aeval z q = aeval z (q % p) := by
      calc aeval z q
          = aeval z (q % p + p * (q / p)) := by rw [EuclideanDomain.mod_add_div]
        _ = aeval z (q % p) := by rw [map_add, map_mul, hz, zero_mul, add_zero]
    rw [ev] at qn qt
    have qne : q % p ≠ 0 := fun h0 => qn (by rw [h0, map_zero])
    obtain ⟨w, hw, ew⟩ := ih _ (natDegree_mod_lt q pd) z zm (q % p) rfl qne qt
    exact ⟨w, hw, tiny_trans_almostEq ez ew⟩

private theorem coefficient_surj_v4 {G : Scale} {x : HReal} (hx : ModV4 G x) :
    ∃ z ∈ G.coefficient, AlmostEq G.v x z := by
  by_cases h : x ∈ G.coefficient
  · exact ⟨x, h, (tiny_iff G (x - x)).mpr fun n => by
      rw [sub_self, abs_zero]; exact inv_pos.mpr (pow_pos (scale_v_pos G) n)⟩
  obtain ⟨p, n, t⟩ := denominator hx h
  exact lift_induct p.natDegree x hx p rfl (fun h0 => n (by rw [h0, map_zero])) t

open Classical in
/-- Verbatim `Scale.res` (OAI/NumberTheory/RankCircuits/NSA/Residue.lean:52):
uses `coefficient_surj_v4` (approximates `x` to within `G.Tiny` error at scale
`G.v`), junk `0` outside `ModV4 G`. Replaces the broken `Classical.epsilon`
shortcut in `ClosureExportErUpperMegaA/M02NsaObjScale.lean:608`. -/
def resV4 (G : Scale) (x : HReal) : G.R :=
  if h : ModV4 G x then
    (⟨(coefficient_surj_v4 h).choose, (coefficient_surj_v4 h).choose_spec.1⟩ : G.R)
  else (0 : G.R)

end Conjectures.Bsd.PatchUpperBalletAirV4.NSA
